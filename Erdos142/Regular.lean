module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Packing

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

open Real

lemma regularGrid (S : Finset ℕ) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ K : ℕ, 2*K*thin S ε ≤ 1/2 ∧
      (5:ℝ)^S.card < (1+ε)^K := by
  let K := ⌈8*(S.card+1:ℝ)/ε⌉₊
  have hk : 8*(S.card+1:ℝ) ≤ K*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hk' : (K:ℝ)*ε < 8*(S.card+1:ℝ)+ε := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 8*(S.card+1:ℝ)/ε by positivity)
    have hh' : (K:ℝ)-1 < 8*(S.card+1:ℝ)/ε := by unfold K ; linarith
    linarith only [(lt_div_iff₀ he).mp hh']
  refine ⟨K,?_,?_⟩
  · rw [thin,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  · have hh : exp (ε/2) ≤ 1+ε := by
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-(ε/2)))
        (show 0 ≤ 1+ε by positivity)
      rw [exp_neg,inv_mul_eq_div] at hh
      apply (one_le_div (exp_pos _)).mp
      linarith [mul_le_mul_of_nonneg_right he1 he.le]
    calc
      _ ≤ exp 4 ^ S.card :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp 4]) _
      _ < exp (ε/2) ^ K := by
        rw [← exp_nat_mul,← exp_nat_mul,exp_lt_exp]
        linarith
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hh _

/-- A shifted arithmetic progression of radii.  Each tested annulus is inside
one mesh interval, so a single doubling estimate bounds all growth. -/
lemma regularRadius (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}
    (hp : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε := by
  obtain ⟨K,hK,hg⟩ := regularGrid S he he1
  let g (i : ℕ) := R/2+2*(i:ℝ)*thin S ε*R
  have hh := thin_pos S he
  have hstep := mul_pos hh hp
  have hu (i : ℕ) (hi : i ≤ K) : g i ≤ R := by
    have hi' : (i:ℝ) ≤ K := by exact_mod_cast hi
    have hi'' : 2*(i:ℝ)*thin S ε ≤ 1/2 := by
      linarith only [hK,mul_le_mul_of_nonneg_right hi' hh.le]
    unfold g
    linarith only [mul_le_mul_of_nonneg_right hi'' hp.le]
  by_contra! h
  have hb (i : ℕ) (hi : i ≤ K) :
      (1+ε)^i*(ball M S (R/2)).card ≤ ((ball M S (g i)).card:ℝ) := by
    induction i with
    | zero => simp [g]
    | succ i ih =>
      let w := g i + thin S ε*R
      have hnext : g (i+1) = g i + 2*(thin S ε*R) := by
        unfold g
        push_cast
        ring
      have hlow : R/2 ≤ w := by
        unfold w g
        linarith [show 0 ≤ 2*(i:ℝ)*thin S ε*R by positivity]
      have hhigh : w ≤ R := by
        unfold w
        linarith only [hnext,hstep,hu _ hi]
      have h1 : g i ≤ (1-thin S ε)*w := by
        have hle := mul_le_mul_of_nonneg_left hhigh hh.le
        unfold w at *
        linarith only [hle]
      have h2 : (1+thin S ε)*w ≤ g (i+1) := by
        have hle := mul_le_mul_of_nonneg_left hhigh hh.le
        unfold w at *
        linarith only [hle,hnext]
      have hfail := h w hlow hhigh
      unfold Reg at hfail
      rw [pow_succ',mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left
        ((ih (by omega)).trans (by exact_mod_cast card_le_card (ball_mono M S h1)))
        (by positivity)) ((le_of_not_ge hfail).trans
          (by exact_mod_cast card_le_card (ball_mono M S h2)))
  have hp' : 0 < R/2 := by positivity
  have hc : (0:ℝ) < (ball M S (R/2)).card := by
    exact_mod_cast card_pos.mpr (show (ball M S (R/2)).Nonempty from ⟨0,ball_zero S hp'.le⟩)
  have hd := doubling M S hp'
  rw [show 2*(R/2)=R by ring] at hd
  have hb' : ((ball M S (g K)).card:ℝ) ≤ (ball M S R).card := by
    exact_mod_cast card_le_card (ball_mono M S (hu _ le_rfl))
  exact (not_lt_of_ge ((hb K le_rfl).trans (hb'.trans hd))) (mul_lt_mul_of_pos_right hg hc)

end
end Erdos142

