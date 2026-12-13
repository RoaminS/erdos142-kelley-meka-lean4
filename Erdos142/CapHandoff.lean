module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CapFourier
public import Erdos142.RankBudget

@[expose] public section
open Real Finset
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2600000

open CF
variable {M : ℕ} [NeZero M]
theorem changCap
    (regularRadius : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ},
      0 < R → 0 < ε → ε ≤ 1 → ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    (A X T P : Finset (ZMod M)) (S : Finset ℕ) (r ε β L : ℝ)
    (_ha : A.Nonempty) (_hx : X.Nonempty) (ht : T.Nonempty) (htp : T ⊆ P)
    (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β) (hcap : Cap A X (β*A.card))
    (hep : ε = exp (-L)/10^6) (hr : 0 < r) (hr1 : r ≤ 1) (hrg : Reg M S r ε)
    (hdens : exp (-(10:ℝ)^19*(1+L)^4)*(P.card:ℝ) ≤ (T.card:ℝ))
    (H : Finset (ZMod M)) (hh : H.card ≤ 2*P.card)
    (hc : ∀ x ∈ P, ∀ a : Fin (depth4 L) → ZMod M, (∀ i, a i ∈ ball M S r) →
      x-(∑ i, a i) ∈ H)
    (havg : AvgHigh A X T (walkLen L) (β*A.card)) :
    ∃ (S' : Finset ℕ) (w : ℝ) (c : ZMod M), S'.card ≤ S.card + depth4 L ∧
      thin S ε*r/(200*depth4 L) ≤ w ∧ w ≤ thin S ε*r/(100*depth4 L) ∧
      Reg M S' w ε ∧ 1.16*β < den A (ball M S' w) c := by
  have he : 0 < ε := by rw [hep] ; positivity
  have he1 : ε ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  have hd : (1:ℝ) ≤ depth4 L := by
    refine le_trans ?_ (Nat.le_ceil ((10:ℝ)^22*(1+L)^4))
    have hu : (1:ℝ) ≤ (1+L)^4 := one_le_pow₀ (by linarith)
    linarith
  have hd0 : 0 < (depth4 L:ℝ) := by linarith
  have hη : ε/(depth4 L:ℝ) ≤ ε := div_le_self he.le hd
  have hQ : (ball M S r).Nonempty := ⟨0,ball_zero S hr.le⟩
  obtain ⟨Λ,hΛ,hf⟩ := relativeFour (ball M S r) H T P (4*ε) (ε/depth4 L) L
    (by positivity) (by linarith) hl hQ ht htp hdens hh hc
  let S' := S ∪ Λ.image ZMod.val
  let R := thin S ε*r/(100*depth4 L)
  have ht0 := thin_pos S he
  have hp : 0 < R := by unfold R ; positivity
  obtain ⟨w,hw,hw',hg⟩ := regularRadius M S' hp he he1
  have hw0 : 0 < w := by linarith
  have hR : R ≤ thin S ε*r := div_le_self (by positivity) (by linarith)
  have ht1 : thin S ε*r ≤ ε := by
    refine (mul_le_of_le_one_right ht0.le hr1).trans ?_
    unfold thin
    exact div_le_self he.le (by linarith [Nat.cast_nonneg (α:=ℝ) S.card])
  have hw1 : 16*w ≤ ε/depth4 L := by
    refine (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    unfold R
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hd0]
    nlinarith [mul_le_mul_of_nonneg_right ht1 hd0.le]
  have hw8 : w ≤ 1/8 := by linarith
  have hflat (x : ZMod M) (hx : x ∈ ball M S' w) (a : ZMod M) (ha : large T a) :
      gap a x ≤ 1/100000 := by
    have ho : x ∈ ball M S (thin S ε*r) := by
      refine ball_mono M S (hw'.trans hR) ?_
      exact mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hx).2 j (mem_union_left _ hj)⟩
    have hq (b : ZMod M) (hbq : large (ball M S r) b) : gap b x ≤ 4*ε :=
      gap_shift _ b x ε hQ hbq (reg_shift hr he hrg ho) (reg_shift hr he hrg (ball_neg ho))
    have hn (b : ZMod M) (hbΛ : b ∈ Λ) : gap b x ≤ ε/depth4 L :=
      (gap_ball b hw8 hx (mem_union_right _ (mem_image_of_mem ZMod.val hbΛ))).trans hw1
    have hi : gap a x ≤ 4*ε + Λ.card*(ε/depth4 L) :=
      le_of_not_gt fun h => hf a ha ⟨x,hq,hn,h⟩
    have hΛ' : (Λ.card:ℝ) ≤ depth4 L := by exact_mod_cast hΛ
    have hj : (Λ.card:ℝ)*(ε/depth4 L) ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ hd0,mul_comm]
      exact mul_le_mul_of_nonneg_left hΛ' he.le
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  obtain ⟨c,hc'⟩ := smoothCap A X T (ball M S' w) β ht ⟨0,ball_zero S' hw0.le⟩ (le_trans (by positivity) hb) hcap havg hflat
  refine ⟨S',w,c,(card_union_le _ _).trans (add_le_add le_rfl (card_image_le.trans hΛ)),
    ?_,hw',hg,hc'⟩
  refine le_trans (le_of_eq ?_) hw
  unfold R
  ring

theorem handoffCap (A X : Finset (ZMod M)) (S : Finset ℕ) {r ε β L : ℝ}
    (reg : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}, 0 < R → 0 < ε → ε ≤ 1 →
      ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5)
    (ha : A.Nonempty) (hx : X.Nonempty)
    (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β) (hcap : Cap A X (β*A.card))
    (hep : ε = exp (-L)/10^6) (hr : 0 < r) (hr1 : r ≤ 1) (hrg : Reg M S r ε)
    (hX : ∀ x ∈ X, x ∈ ball M S ((1+thin S ε/2)*r))
    (hden : exp (-2000*(1+L)^2) * (ball M S r).card ≤ (X.card:ℝ))
    (hpop : 100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) <
        1.2*(β*A.card) then (1:ℝ) else 0) < (X.card:ℝ)^2) :
    ∃ (S' : Finset ℕ) (w : ℝ) (c : ZMod M), S'.card ≤ S.card + depth4 L ∧
      exp (-480*(1+L))*r ≤ w ∧ w ≤ 1 ∧ Reg M S' w ε ∧ 1.16*β < den A (ball M S' w) c := by
  have he : 0 < ε := by rw [hep] ; positivity
  have he1 : ε ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  obtain ⟨hd,_,hk⟩ := rankBudget hl
  obtain ⟨p,hp,hpl,hpu,hpr,hpg⟩ := selectFour M reg hk (.inr (.inl rfl)) hl hs hep he he1 hr
  have hb' : 0 < β := lt_of_lt_of_le (by positivity) hb
  have ha' := card_pos.mpr ha
  obtain ⟨T,htp,ht,htd,havg⟩ := frontFour A X (β*A.card) hl hx (by positivity)
    he he1 hr hrg hp hpr hX hden hpop
  obtain ⟨q,hq,hql,hqu,hqp,hqg⟩ := selectFour M reg hd (.inr (.inr rfl)) hl hs hep he he1 hp
  let H := ball M S ((1+thin S ε)*p)
  have hc : ∀ x ∈ ball M S p, ∀ a : Fin (depth4 L) → ZMod M, (∀ i, a i ∈ ball M S q) →
      x-(∑ i, a i) ∈ H := by
    intro x hx' a ha''
    refine ball_mono M S ?_ (ball_sub hx' (handoffSum ha''))
    linarith [show 0 ≤ (depth4 L:ℝ)*q by positivity]
  have hq1 := hqu.trans (hpu.trans hr1)
  obtain ⟨S',w,c,hS,hlo,hhi,hg,hc'⟩ := changCap reg A X T (ball M S p) S q ε β L
    ha hx ht htp hl hb hcap hep hq hq1 hqg htd H (handoffSize hp he he1 hpg) hc havg
  obtain ⟨hwl,hwu,_⟩ := ratioFour hd (.inr (.inr rfl)) hl hs hep he1 hq hlo hhi
  refine ⟨S',w,c,hS,?_,hwu.trans hq1,hg,hc'⟩
  let u := exp (-160*(1+L))
  have hu : 0 ≤ u := (exp_pos _).le
  calc
    _ = u*(u*(u*r)) := by
      unfold u
      rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
      ring_nf
    _ ≤ u*(u*p) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpl hu) hu
    _ ≤ u*q := mul_le_mul_of_nonneg_left hql hu
    _ ≤ w := hwl

end
end Erdos142.Seven
