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

abbrev Cloud (H Q : Finset (ZMod M)) (d : ℕ) := ↥H × (Fin d → ↥Q)

def loc {H Q : Finset (ZMod M)} {d : ℕ} (u : Cloud H Q d) : ZMod M :=
  u.1 + ∑ i, (u.2 i : ZMod M)

omit [NeZero M] in
lemma cloudCard (H Q : Finset (ZMod M)) (d : ℕ) :
    Fintype.card (Cloud H Q d) = H.card * Q.card ^ d := by
  simp [Cloud]

lemma cloudSum (H Q : Finset (ZMod M)) (d : ℕ) (b : ZMod M) :
    ∑ i : Cloud H Q d, phase b (loc i) = coeff H b * coeff Q b ^ d := by
  rw [Fintype.sum_prod_type]
  simp only [loc,phase_add,← mul_sum,words,← sum_mul]
  congr 1
  simpa [coeff] using sum_attach H (phase b)

lemma cloudSmall (H Q : Finset (ZMod M)) (d : ℕ) (b : ZMod M) (h : ¬ large Q b) :
    ‖∑ i : Cloud H Q d, phase b (loc i)‖ ≤ (Fintype.card (Cloud H Q d) : ℝ) / 2^d := by
  rw [cloudSum,norm_mul,norm_pow,cloudCard]
  push_cast
  rw [mul_div_assoc,← div_pow]
  exact mul_le_mul (coeff_bound H b)
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) d) (by positivity) (by positivity)

lemma cloudMass (H Q T Λ : Finset (ZMod M)) (d : ℕ)
    (hc : ∀ x ∈ T, ∀ a : Fin d → ZMod M, (∀ i, a i ∈ Q) → x-(∑ i, a i) ∈ H) :
    (Q.card:ℝ)^d * (∑ x ∈ T, rf T Λ x) ≤ ∑ i : Cloud H Q d, rf T Λ (loc i) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have hw : (Q.card:ℝ)^d * (∑ x ∈ T, rf T Λ x) =
      ∑ _w : Fin d → ↥Q, ∑ x ∈ T, rf T Λ x := by simp
  rw [hw]
  refine sum_le_sum fun w _ => ?_
  let y := ∑ i, (w i : ZMod M)
  let f := fun z => rf T Λ (z+y)
  have he : ∑ x ∈ T, rf T Λ x = ∑ z ∈ T.image (fun z => z-y), f z := by
    rw [sum_image (by intro x _ x' _ hh ; exact sub_left_inj.mp hh)]
    simp [f]
  have hi : T.image (fun z => z-y) ⊆ H := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hc x hx (fun i => (w i : ZMod M)) (fun i => (w i).2)
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => rf_nonneg _ _ _)).trans_eq ?_
  exact (show (∑ z : ↥H, f z) = ∑ z ∈ H, f z by simpa using sum_attach H f).symm

lemma depth_growth {L : ℝ} (hl : 0 ≤ L) :
    4 < Real.exp (-(10:ℝ)^19*(1+L)^6)*Real.exp ((depth L:ℝ)/32) := by
  rw [← Real.exp_add]
  have h : (10:ℝ)^22*(1+L)^6 ≤ depth L := Nat.le_ceil _
  have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
  linarith

theorem relative (Q H T P : Finset (ZMod M)) (ζ η L : ℝ)
    (he : 0 ≤ η) (hez : η ≤ ζ) (hl : 0 ≤ L) (hq : Q.Nonempty)
    (ht : T.Nonempty) (htp : T ⊆ P)
    (hdens : Real.exp (-(10:ℝ)^19*(1+L)^6)*(P.card:ℝ) ≤ (T.card:ℝ))
    (hh : H.card ≤ 2*P.card)
    (hc : ∀ x ∈ P, ∀ a : Fin (depth L) → ZMod M, (∀ i, a i ∈ Q) → x-(∑ i, a i) ∈ H) :
    ∃ Λ : Finset (ZMod M), Λ.card ≤ depth L ∧ Flat Q T Λ ζ η := by
  let d := depth L
  let N := (Fintype.card (Cloud H Q d):ℝ)
  let δ := N/2^d
  have hd : 0 ≤ δ := by unfold δ N ; positivity
  rcases greedy (loc : Cloud H Q d → ZMod M) Q T ζ η δ he hez hd (cloudSmall H Q d) d with
    ok|⟨Λ,hΛ,hs,hz,_⟩
  · exact ok
  exfalso
  have hu : ∑ i : Cloud H Q d, rf T Λ (loc i) ≤ 2*N := by
    have heq : spec (loc : Cloud H Q d → ZMod M) T Λ 0 =
        ((∑ i : Cloud H Q d, rf T Λ (loc i) : ℝ) : ℂ) := by simp [spec]
    rw [heq,Complex.norm_real,Real.norm_eq_abs] at hz
    have hδ : 2^d*δ = N := by unfold δ ; field_simp
    change |∑ i : Cloud H Q d, rf T Λ (loc i)| ≤ N + (2^d-1)*δ at hz
    linarith [le_abs_self (∑ i : Cloud H Q d, rf T Λ (loc i))]
  have hlower := cloudMass H Q T Λ d (fun x hx => hc x (htp hx))
  have h1 := rf_lower T Λ hs
  rw [hΛ] at h1
  have hN : N = H.card * (Q.card:ℝ)^d := by unfold N ; rw [cloudCard] ; push_cast ; rfl
  rw [hN] at hu
  have hQ : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr hq
  have hP : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr (ht.mono htp)
  have h2 : (T.card:ℝ)*Real.exp (d/32) ≤ 2*H.card := by
    apply le_of_mul_le_mul_left _ (pow_pos hQ d)
    linarith [mul_le_mul_of_nonneg_left h1 (pow_pos hQ d).le]
  have hh' : (H.card:ℝ) ≤ 2*P.card := by exact_mod_cast hh
  have h3 := mul_lt_mul_of_pos_right (depth_growth hl) hP
  change 4*(P.card:ℝ) < _*Real.exp (d/32)*(P.card:ℝ) at h3
  linarith [mul_le_mul_of_nonneg_right hdens (Real.exp_pos (d/32)).le]
end
end Erdos142.CF

