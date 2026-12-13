module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CSHandoff
public import Erdos142.ChangFourier

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section

variable {M : ℕ} [NeZero M]

theorem handoff (A X : Finset (ZMod M)) (S : Finset ℕ) {r ε β L : ℝ}
    (reg : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}, 0 < R → 0 < ε → ε ≤ 1 →
      ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7)
    (ha : A.Nonempty) (hx : X.Nonempty)
    (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β) (hb1 : β ≤ 1)
    (hep : ε = exp (-L)/10^6) (hr : 0 < r) (hr1 : r ≤ 1) (hrg : Reg M S r ε)
    (hX : ∀ x ∈ X, x ∈ ball M S ((1+thin S ε/2)*r))
    (hden : exp (-1000*(1+L)^2) * (ball M S r).card ≤ (X.card:ℝ))
    (hpop : 100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) <
        1.2*(β*A.card) then (1:ℝ) else 0) < (X.card:ℝ)^2) :
    ∃ (S' : Finset ℕ) (w : ℝ) (c : ZMod M), S'.card ≤ S.card + depth L ∧
      exp (-480*(1+L))*r ≤ w ∧ w ≤ 1 ∧ Reg M S' w ε ∧ 1.16*β < den A (ball M S' w) c := by
  have he : 0 < ε := by rw [hep] ; positivity
  have he1 : ε ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  obtain ⟨hd,_,hk⟩ := depthBudget hl
  obtain ⟨p,hp,hpl,hpu,hpr,hpg⟩ := handoffSelect M reg hk (.inr (.inl rfl)) hl hs hep he he1 hr
  have hb' : 0 < β := lt_of_lt_of_le (by positivity) hb
  have ha' := card_pos.mpr ha
  obtain ⟨T,htp,ht,htd,havg⟩ := handoffFront A X (β*A.card) hl hx (by positivity)
    he he1 hr hrg hp hpr hX hden hpop
  obtain ⟨q,hq,hql,hqu,hqp,hqg⟩ := handoffSelect M reg hd (.inr (.inr rfl)) hl hs hep he he1 hp
  let H := ball M S ((1+thin S ε)*p)
  have hc : ∀ x ∈ ball M S p, ∀ a : Fin (depth L) → ZMod M, (∀ i, a i ∈ ball M S q) →
      x-(∑ i, a i) ∈ H := by
    intro x hx' a ha''
    refine ball_mono M S ?_ (ball_sub hx' (handoffSum ha''))
    linarith [show 0 ≤ (depth L:ℝ)*q by positivity]
  have hq1 := hqu.trans (hpu.trans hr1)
  obtain ⟨S',w,c,hS,hlo,hhi,hg,hc'⟩ := changSmooth reg A X T (ball M S p) S q ε β L
    ha hx ht htp hl hb hb1 hep hq hq1 hqg htd H (handoffSize hp he he1 hpg) hc havg
  obtain ⟨hwl,hwu,_⟩ := handoffRatio hd (.inr (.inr rfl)) hl hs hep he1 hq hlo hhi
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
end Erdos142
