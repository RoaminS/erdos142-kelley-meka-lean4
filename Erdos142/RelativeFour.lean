module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.ShortWalk

@[expose] public section
open Real Finset
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2600000

open CF
variable {M : ℕ} [NeZero M]
lemma depthGrowthFour {L : ℝ} (hl : 0 ≤ L) :
    4 < Real.exp (-(10:ℝ)^19*(1+L)^4)*Real.exp ((depth4 L:ℝ)/32) := by
  rw [← Real.exp_add]
  have h : (10:ℝ)^22*(1+L)^4 ≤ depth4 L := Nat.le_ceil _
  have hu : (1:ℝ) ≤ (1+L)^4 := one_le_pow₀ (by linarith)
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
  linarith

theorem relativeFour (Q H T P : Finset (ZMod M)) (ζ η L : ℝ)
    (he : 0 ≤ η) (hez : η ≤ ζ) (hl : 0 ≤ L) (hq : Q.Nonempty)
    (ht : T.Nonempty) (htp : T ⊆ P)
    (hdens : Real.exp (-(10:ℝ)^19*(1+L)^4)*(P.card:ℝ) ≤ (T.card:ℝ))
    (hh : H.card ≤ 2*P.card)
    (hc : ∀ x ∈ P, ∀ a : Fin (depth4 L) → ZMod M, (∀ i, a i ∈ Q) → x-(∑ i, a i) ∈ H) :
    ∃ Λ : Finset (ZMod M), Λ.card ≤ depth4 L ∧ Flat Q T Λ ζ η := by
  let d := depth4 L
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
  have h3 := mul_lt_mul_of_pos_right (depthGrowthFour hl) hP
  change 4*(P.card:ℝ) < _*Real.exp (d/32)*(P.card:ℝ) at h3
  linarith [mul_le_mul_of_nonneg_right hdens (Real.exp_pos (d/32)).le]
end
end Erdos142.Seven
