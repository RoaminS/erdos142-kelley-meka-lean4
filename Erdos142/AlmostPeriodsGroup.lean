module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CSWalk
public import Erdos142.CSNumeric

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section

variable {M : ℕ}

lemma csMassEq (X : Finset (ZMod M)) (hx : X.Nonempty)
    (f : ZMod M → ℝ) (v : ZMod M) :
    (X.card:ℝ)*(∑ y ∈ X, csProfile X f (y-v)) =
    ∑ x ∈ X, ∑ y ∈ X, f (x-y+v) := by
  have hc := card_pos.mpr hx
  have e (x y : ZMod M) : x-(y-v) = x-y+v := by abel
  simp only [csProfile,e,← sum_div]
  rw [mul_div_cancel₀ _ (by positivity),sum_comm]

lemma csMassInitial (A X : Finset (ZMod M)) (hx : X.Nonempty) (m : ℝ)
    (hpop : 100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*m then (1:ℝ) else 0) <
      (X.card:ℝ)^2) :
    0.99*(X.card:ℝ)^2 < (X.card:ℝ) * ∑ y ∈ X,
      csProfile X (fun v => 1 - if corr A v < 1.2*m then (1:ℝ) else 0) y := by
  have e := csMassEq X hx (fun v => 1 - if corr A v < 1.2*m then (1:ℝ) else 0) 0
  simp only [sub_zero,add_zero,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at e
  linarith

lemma csMassShift (A X : Finset (ZMod M)) (hx : X.Nonempty) (m : ℝ) (hm : 0 < m)
    (v : ZMod M) (h : 0.986*(X.card:ℝ)^2 < (X.card:ℝ) * ∑ y ∈ X,
      csProfile X (fun v => 1 - if corr A v < 1.2*m then (1:ℝ) else 0) (y-v)) :
    1.18*m*(X.card:ℝ)^2 < ∑ x ∈ X, ∑ y ∈ X, corr A (x-y+v) := by
  let f := fun z => 1 - if corr A z < 1.2*m then (1:ℝ) else 0
  have hf (z) : 1.2*m*f z ≤ corr A z := by
    unfold f
    split
    · simp only [sub_self,mul_zero]
      exact Nat.cast_nonneg _
    · rw [sub_zero,mul_one]
      linarith
  have hc := card_pos.mpr hx
  change _ < (X.card:ℝ) * ∑ y ∈ X, csProfile X f (y-v) at h
  rw [csMassEq X hx] at h
  calc
    _ < 1.2*m*(0.986*(X.card:ℝ)^2) := by
      linarith [show 0 < m*(X.card:ℝ)^2 by positivity]
    _ < 1.2*m*∑ x ∈ X, ∑ y ∈ X, f (x-y+v) :=
      mul_lt_mul_of_pos_left h (by positivity)
    _ ≤ _ := by
      simp only [mul_sum]
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => hf _

/-- Almost-periods for the local correlation. The same fibre works for every walk. -/
theorem csExtraction (A X P Y : Finset (ZMod M)) (m L : ℝ)
    (hx : X.Nonempty) (hp : P.Nonempty) (hm : 0 < m) (hl : 0 ≤ L)
    (hpop : 100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*m then (1:ℝ) else 0) < (X.card:ℝ)^2)
    (hsize : (Y.card:ℝ) ≤ 2*exp (1000*(1+L)^2)*X.card)
    (cover : ∀ x ∈ X, ∀ t ∈ P, x-t ∈ Y)
    (walk : ∀ (x : ZMod M), x ∈ X → ∀ (j : ℕ), j ≤ steps L →
       ∀ a b : Fin j → ZMod M, (∀ i, a i ∈ P) → (∀ i, b i ∈ P) →
         x+(∑ i, (a i-b i)) ∈ Y) :
    ∃ T ⊆ P, T.Nonempty ∧ exp (-(10:ℝ)^19*(1+L)^6)*(P.card:ℝ) ≤ (T.card:ℝ) ∧
      AvgHigh A X T (steps L) m := by
  let f := fun z => 1 - if corr A z < 1.2*m then (1:ℝ) else 0
  have hf (z) : 0 ≤ f z ∧ f z ≤ 1 := by unfold f ; split <;> simp
  obtain ⟨hk,hn,ht,hu,_,_⟩ := csSizes L hl
  obtain ⟨T,htp,htsize,z,good⟩ := csUniformWords X P Y hx hp f hf (csLength L)
    hn (csTolerance L) ht hu (csCost X Y L hl hsize) cover
  have hd := csDensity X Y P T hx L hl hsize htsize
  have hp' := card_pos.mpr hp
  have hpos : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hd
  refine ⟨T,htp,card_pos.mp (by exact_mod_cast hpos),hd,?_⟩
  intro a b ha hb
  let v := ∑ i, (a i-b i)
  have he : (∑ i, (b i-a i)) = -v := by
    unfold v
    rw [← sum_neg_distrib]
    simp
  have hpath := csTrack X T Y f (csLength L) (steps L) (csTolerance L) z good
    (fun x hx' a b ha hb => walk x hx' (steps L) le_rfl a b
      (fun i => htp (ha i)) (fun i => htp (hb i))) b a hb ha
  have err : (steps L:ℝ)*(2*(2*csTolerance L*X.card)) = 0.004*X.card := by
    unfold csTolerance
    field_simp
    ring
  rw [he,err] at hpath
  have changeMass : (∑ y ∈ X, csProfile X f y) - (∑ y ∈ X, csProfile X f (y-v)) ≤
      0.004*X.card := by
    rw [← sum_sub_distrib]
    simp only [sub_eq_add_neg _ v]
    exact le_trans (le_abs_self _) ((abs_sum_le_sum_abs _ _).trans hpath)
  have hstart : 0.99*(X.card:ℝ)^2 < (X.card:ℝ) * ∑ y ∈ X, csProfile X f y :=
    csMassInitial A X hx m hpop
  apply csMassShift A X hx m hm v
  change _ < (X.card:ℝ) * ∑ y ∈ X, csProfile X f (y-v)
  linarith [mul_le_mul_of_nonneg_left changeMass (Nat.cast_nonneg (α:=ℝ) X.card)]

end
end Erdos142
