module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.AlmostPeriodsGroup
public import Erdos142.RadiusBudget
public import Erdos142.Bohr

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section

variable {M : ℕ} [NeZero M] {S : Finset ℕ} {r p ε L : ℝ}

lemma handoffSum {j : ℕ} {f : Fin j → ZMod M}
    (hf : ∀ i, f i ∈ ball M S p) : (∑ i, f i) ∈ ball M S (j*p) := by
  have aux (I : Finset (Fin j)) : (∑ i ∈ I, f i) ∈ ball M S (I.card*p) := by
    induction I using Finset.induction_on with
    | empty => simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul] ; exact ball_zero S le_rfl
    | @insert i I hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        add_comm ((I.card:ℝ)*p)]
      exact ball_add (hf i) ih
  simpa only [card_univ,Fintype.card_fin] using aux univ

lemma handoffSize (hr : 0 < r) (he : 0 < ε) (he1 : ε ≤ 1) (hrg : Reg M S r ε) :
    (ball M S ((1+thin S ε)*r)).card ≤ 2*(ball M S r).card := by
  have h := reg_large hr he hrg
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (by linarith : 1+ε ≤ 2) (Nat.cast_nonneg _))
  exact_mod_cast hh

omit [NeZero M] in
lemma handoffRatio {D : ℕ} (hd0 : 0 < D) (hd : D = 1 ∨ D = steps L ∨ D = depth L)
    (hl : 0 ≤ L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7)
    (hep : ε = exp (-L)/10^6) (he1 : ε ≤ 1) (hr : 0 < r)
    (hlo : thin S ε*r/(200*D) ≤ p) (hhi : p ≤ thin S ε*r/(100*D)) :
    exp (-160*(1+L))*r ≤ p ∧ p ≤ r ∧ 100*D*p ≤ thin S ε*r := by
  have hh := (le_div_iff₀ (by positivity : 0 < 100*(D:ℝ))).mp hhi
  have hp : exp (-160*(1+L))*r ≤ p := by
    apply le_trans _ hlo
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (shrinkBudget hl hep hs hd) hr.le]
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd0
  refine ⟨hp,?_,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right (thin_le S he1) hr.le]

lemma handoffSelect (M : ℕ) [NeZero M]
    (reg : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}, 0 < R → 0 < ε → ε ≤ 1 →
      ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    {D : ℕ} (hd0 : 0 < D) (hd : D = 1 ∨ D = steps L ∨ D = depth L)
    (hl : 0 ≤ L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7)
    (hep : ε = exp (-L)/10^6) (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ exp (-160*(1+L))*r ≤ p ∧ p ≤ r ∧
      100*D*p ≤ thin S ε*r ∧ Reg M S p ε := by
  have h := thin_pos S he
  let R := thin S ε*r/(100*D)
  obtain ⟨p,hlo,hhi,hg⟩ := reg M S (by unfold R ; positivity : 0 < R) he he1
  have hh : thin S ε*r/(200*D) ≤ p := by
    refine le_trans (le_of_eq ?_) hlo
    unfold R
    ring
  obtain ⟨a,b,c⟩ := handoffRatio hd0 hd hl hs hep he1 hr hh hhi
  exact ⟨p,lt_of_lt_of_le (by positivity) a,a,b,c,hg⟩

lemma handoffFront (A X : Finset (ZMod M)) (m : ℝ)
    (hl : 0 ≤ L) (hx : X.Nonempty) (hm : 0 < m)
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < r) (hrg : Reg M S r ε)
    (hp : 0 < p) (hpr : 100*steps L*p ≤ thin S ε*r)
    (hX : ∀ x ∈ X, x ∈ ball M S ((1+thin S ε/2)*r))
    (hden : exp (-1000*(1+L)^2) * (ball M S r).card ≤ (X.card:ℝ))
    (hpop : 100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) <
        1.2*m then (1:ℝ) else 0) < (X.card:ℝ)^2) :
    ∃ T ⊆ ball M S p, T.Nonempty ∧
      exp (-(10:ℝ)^19*(1+L)^6)*((ball M S p).card:ℝ) ≤ (T.card:ℝ) ∧
      AvgHigh A X T (steps L) m := by
  let Y := ball M S ((1+thin S ε)*r)
  have hy : (Y.card:ℝ) ≤ 2*((ball M S r).card:ℝ) := by
    unfold Y
    exact_mod_cast handoffSize hr he he1 hrg
  have hs : (Y.card:ℝ) ≤ 2*exp (1000*(1+L)^2)*X.card := by
    rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at hden
    linarith
  refine csExtraction A X (ball M S p) Y m L hx ⟨0,ball_zero S hp.le⟩ hm hl hpop hs ?_ ?_
  · intro x hx' t ht
    have hk : (1:ℝ) ≤ steps L := by exact_mod_cast (depthBudget hl).2.2
    refine ball_mono M S ?_ (ball_sub (hX x hx') ht)
    linarith [mul_le_mul_of_nonneg_right hk hp.le]
  · intro x hx' j hj a b ha hb
    have hj' : (j:ℝ) ≤ steps L := by exact_mod_cast hj
    have hsum : (∑ i, (a i-b i)) ∈ ball M S (j*(p+p)) :=
      handoffSum (fun i => ball_sub (ha i) (hb i))
    refine ball_mono M S ?_ (ball_add (hX x hx') hsum)
    linarith [mul_le_mul_of_nonneg_right hj' hp.le,Nat.cast_nonneg (α:=ℝ) j,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hp.le]

end
end Erdos142
