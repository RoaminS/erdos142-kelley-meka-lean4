module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CFRelative

@[expose] public section
open Finset
open scoped ComplexConjugate
namespace Erdos142.CF
noncomputable section

variable {M : ℕ} [NeZero M]

lemma gap_small (a x : ZMod M) {w : ℝ} (hw : w ≤ 1/8)
    (hv : ((a*x).val:ℝ) ≤ w*M) : gap a x ≤ 16*w := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let z := (↑(a*x).val / (M:ℂ)) * (2 * Real.pi * Complex.I)
  have hz : ‖z‖ ≤ 8*w := by
    have hu : ((a*x).val:ℝ)/M ≤ w := (div_le_iff₀ hm).mpr hv
    have hn : 0 ≤ ((a*x).val:ℝ)/M := by positivity
    unfold z
    rw [norm_mul,norm_mul,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hn' : ∀ n : ℕ, ‖(n:ℂ)‖ = (n:ℝ) := by intro n ; simp
    rw [hn' (a*x).val]
    rw [hn' M,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le hn]
  unfold gap phase
  rw [norm_sub_rev]
  exact (Complex.norm_exp_sub_one_le (show ‖z‖ ≤ 1 by linarith)).trans (by linarith)

lemma gap_ball {S : Finset ℕ} (a : ZMod M) {x : ZMod M} {w : ℝ}
    (hw : w ≤ 1/8) (hx : x ∈ ball M S w) (ha : a.val ∈ S) : gap a x ≤ 16*w := by
  have h := (mem_filter.mp hx).2 a.val ha
  rw [ZMod.natCast_zmod_val,Nat.cast_min] at h
  rcases min_le_iff.mp h with h|h
  · exact gap_small a x hw h
  · rw [← gap_neg]
    exact gap_small (-a) x hw (by rwa [neg_mul])

lemma coeff_change (Q : Finset (ZMod M)) (a x : ZMod M) :
    ‖coeff Q a * (1-phase a x)‖ ≤
      ((Q.filter fun z => z+(-x) ∉ Q).card:ℝ) +
      ((Q.filter fun z => z+x ∉ Q).card:ℝ) := by
  have he : (∑ z ∈ Q.filter (fun z => z+x ∈ Q), phase a (z+x)) =
      ∑ y ∈ Q.filter (fun y => y+(-x) ∈ Q), phase a y := by
    refine sum_bij' (fun z _ => z+x) (fun y _ => y+(-x)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨hz,hy⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hy,by simpa using hz⟩
    · intro y hy
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hz,by simpa using hy⟩
    · simp
    · simp
  let f := fun z => phase a (z+x)
  have h1 := sum_filter_add_sum_filter_not Q (fun y => y+(-x) ∈ Q) (phase a)
  have h2 := sum_filter_add_sum_filter_not Q (fun z => z+x ∈ Q) f
  have h3 : coeff Q a * (1-phase a x) =
      (∑ y ∈ Q.filter (fun y => y+(-x) ∉ Q), phase a y) -
      (∑ z ∈ Q.filter (fun z => z+x ∉ Q), f z) := by
    have h4 : coeff Q a * phase a x = ∑ z ∈ Q, f z := by
      simp only [coeff,sum_mul,f,phase_add]
    rw [mul_one_sub,h4,coeff,← h1,← h2]
    unfold f
    rw [he]
    ring
  rw [h3]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa using norm_sum_le (Q.filter fun y => y+(-x) ∉ Q) (phase a)
  · simpa [f] using norm_sum_le (Q.filter fun z => z+x ∉ Q) f

lemma gap_shift (Q : Finset (ZMod M)) (a x : ZMod M) (ε : ℝ)
    (hne : Q.Nonempty) (ha : large Q a)
    (hp : ((Q.filter fun z => z+x ∉ Q).card:ℝ) ≤ ε*Q.card)
    (hm : ((Q.filter fun z => z+(-x) ∉ Q).card:ℝ) ≤ ε*Q.card) :
    gap a x ≤ 4*ε := by
  have hq : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hi := coeff_change Q a x
  rw [norm_mul] at hi
  apply le_of_mul_le_mul_left _ hq
  unfold gap
  linarith [mul_le_mul_of_nonneg_right (show (Q.card:ℝ)/2 ≤ ‖coeff Q a‖ from ha)
    (norm_nonneg (1-phase a x))]
end
end Erdos142.CF

