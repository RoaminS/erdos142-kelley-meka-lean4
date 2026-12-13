module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CFBudget
public import Erdos142.CFGeometry
public import Erdos142.Bohr

@[expose] public section
open Finset
open scoped ComplexConjugate
namespace Erdos142
open CF Real
noncomputable section

variable {M : ℕ} [NeZero M]

theorem changSmooth
    (regularRadius : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ},
      0 < R → 0 < ε → ε ≤ 1 → ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    (A X T P : Finset (ZMod M)) (S : Finset ℕ) (r ε β L : ℝ)
    (_ha : A.Nonempty) (_hx : X.Nonempty) (ht : T.Nonempty) (htp : T ⊆ P)
    (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β) (_hb1 : β ≤ 1)
    (hep : ε = exp (-L)/10^6) (hr : 0 < r) (hr1 : r ≤ 1) (hrg : Reg M S r ε)
    (hdens : exp (-(10:ℝ)^19*(1+L)^6)*(P.card:ℝ) ≤ (T.card:ℝ))
    (H : Finset (ZMod M)) (hh : H.card ≤ 2*P.card)
    (hc : ∀ x ∈ P, ∀ a : Fin (depth L) → ZMod M, (∀ i, a i ∈ ball M S r) →
      x-(∑ i, a i) ∈ H)
    (havg : AvgHigh A X T (steps L) (β*A.card)) :
    ∃ (S' : Finset ℕ) (w : ℝ) (c : ZMod M), S'.card ≤ S.card + depth L ∧
      thin S ε*r/(200*depth L) ≤ w ∧ w ≤ thin S ε*r/(100*depth L) ∧
      Reg M S' w ε ∧ 1.16*β < den A (ball M S' w) c := by
  have he : 0 < ε := by rw [hep] ; positivity
  have he1 : ε ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  have hd : (1:ℝ) ≤ depth L := by
    refine le_trans ?_ (Nat.le_ceil ((10:ℝ)^22*(1+L)^6))
    have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
    linarith
  have hd0 : 0 < (depth L:ℝ) := by linarith
  have hη : ε/(depth L:ℝ) ≤ ε := div_le_self he.le hd
  have hQ : (ball M S r).Nonempty := ⟨0,ball_zero S hr.le⟩
  obtain ⟨Λ,hΛ,hf⟩ := relative (ball M S r) H T P (4*ε) (ε/depth L) L
    (by positivity) (by linarith) hl hQ ht htp hdens hh hc
  let S' := S ∪ Λ.image ZMod.val
  let R := thin S ε*r/(100*depth L)
  have ht0 := thin_pos S he
  have hp : 0 < R := by unfold R ; positivity
  obtain ⟨w,hw,hw',hg⟩ := regularRadius M S' hp he he1
  have hw0 : 0 < w := by linarith
  have hR : R ≤ thin S ε*r := div_le_self (by positivity) (by linarith)
  have ht1 : thin S ε*r ≤ ε := by
    refine (mul_le_of_le_one_right ht0.le hr1).trans ?_
    unfold thin
    exact div_le_self he.le (by linarith [Nat.cast_nonneg (α:=ℝ) S.card])
  have hw1 : 16*w ≤ ε/depth L := by
    refine (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    unfold R
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hd0]
    nlinarith [mul_le_mul_of_nonneg_right ht1 hd0.le]
  have hw8 : w ≤ 1/8 := by linarith
  have hflat (x : ZMod M) (hx : x ∈ ball M S' w) (a : ZMod M) (ha : large T a) :
      gap a x ≤ β/100 := by
    have ho : x ∈ ball M S (thin S ε*r) := by
      refine ball_mono M S (hw'.trans hR) ?_
      exact mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hx).2 j (mem_union_left _ hj)⟩
    have hq (b : ZMod M) (hbq : large (ball M S r) b) : gap b x ≤ 4*ε :=
      gap_shift _ b x ε hQ hbq (reg_shift hr he hrg ho) (reg_shift hr he hrg (ball_neg ho))
    have hn (b : ZMod M) (hbΛ : b ∈ Λ) : gap b x ≤ ε/depth L :=
      (gap_ball b hw8 hx (mem_union_right _ (mem_image_of_mem ZMod.val hbΛ))).trans hw1
    have hi : gap a x ≤ 4*ε + Λ.card*(ε/depth L) :=
      le_of_not_gt fun h => hf a ha ⟨x,hq,hn,h⟩
    have hΛ' : (Λ.card:ℝ) ≤ depth L := by exact_mod_cast hΛ
    have hj : (Λ.card:ℝ)*(ε/depth L) ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ hd0,mul_comm]
      exact mul_le_mul_of_nonneg_left hΛ' he.le
    linarith
  obtain ⟨c,hc'⟩ := smooth A X T (ball M S' w) L β ht ⟨0,ball_zero S' hw0.le⟩ hl hb havg hflat
  refine ⟨S',w,c,(card_union_le _ _).trans (add_le_add le_rfl (card_image_le.trans hΛ)),
    ?_,hw',hg,hc'⟩
  refine le_trans (le_of_eq ?_) hw
  unfold R
  ring

end
end Erdos142

