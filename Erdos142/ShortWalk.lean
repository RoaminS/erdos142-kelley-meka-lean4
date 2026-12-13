module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.LowerThreeClose

@[expose] public section
open Real Finset
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2600000

def walkLen (_L : ℝ) : ℕ := 10
def depth4 (L : ℝ) : ℕ := ⌈(10:ℝ)^22*(1+L)^4⌉₊
def wordLen (L : ℝ) : ℕ := ⌈(10:ℝ)^15*(1+L)^2⌉₊
def tol (L : ℝ) := 1 / (1000*(walkLen L:ℝ))

lemma shortSizes (L : ℝ) (hl : 0 ≤ L) :
    0 < walkLen L ∧ 0 < wordLen L ∧ 0 < tol L ∧ tol L ≤ 1 ∧
    (wordLen L:ℝ) ≤ 2*10^15*(1+L)^2 := by
  refine ⟨by norm_num [walkLen],by unfold wordLen; positivity,by norm_num [tol,walkLen],
    by norm_num [tol,walkLen],?_⟩
  unfold wordLen
  have hu : (1:ℝ) ≤ (1+L)^2 := one_le_pow₀ (by linarith)
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (10:ℝ)^15*(1+L)^2)]

lemma shortTail (L : ℝ) (hl : 0 ≤ L) :
    2000*(1+L)^2 + 8000*(walkLen L:ℝ) ≤ (wordLen L:ℝ)*(tol L)^2/8 := by
  have hu : (1:ℝ) ≤ (1+L)^2 := one_le_pow₀ (by linarith)
  have hn : (10:ℝ)^15*(1+L)^2 ≤ wordLen L := Nat.le_ceil _
  norm_num [tol,walkLen]
  linarith

lemma shortCost {G : Type} (X Y : Finset G) (L : ℝ) (hl : 0 ≤ L)
    (hsize : (Y.card:ℝ) ≤ 2*exp (2000*(1+L)^2)*X.card) :
    4*(Y.card:ℝ)*exp (-((wordLen L:ℝ)*(tol L)^2/8)) ≤ tol L*X.card := by
  have hk := (shortSizes L hl).1
  have he : 8000*(walkLen L:ℝ) ≤
      exp ((wordLen L:ℝ)*(tol L)^2/8-2000*(1+L)^2) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith [shortTail L hl]
  have h : 8*exp (2000*(1+L)^2)*exp (-((wordLen L:ℝ)*(tol L)^2/8)) ≤
      tol L := by
    rw [mul_assoc,exp_neg,← div_eq_mul_inv,← exp_sub,← neg_sub,exp_neg,
      ← div_eq_mul_inv,tol]
    rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
    unfold tol at he
    linarith
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) X.card),
    mul_le_mul_of_nonneg_right hsize
      (exp_pos (-((wordLen L:ℝ)*(tol L)^2/8))).le]

lemma shortDensityCost (L : ℝ) (hl : 0 ≤ L) :
    2*(2*exp (2000*(1+L)^2))^(wordLen L) ≤ exp (10^19*(1+L)^4) := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hn := (shortSizes L hl).2.2.2.2
  have h1 : (1:ℝ) ≤ (1+L)^2 := one_le_pow₀ (by linarith)
  have h2' : 1+2000*(1+L)^2 ≤ 2001*(1+L)^2 := by linarith
  have h6 : (1:ℝ) ≤ (1+L)^4 := one_le_pow₀ (by linarith)
  calc
    _ ≤ exp 1 * (exp 1 * exp (2000*(1+L)^2))^(wordLen L) :=
      mul_le_mul h2 (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) _) (by positivity) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
      linarith [mul_le_mul hn h2' (by positivity) (by positivity)]

lemma shortDensity {G : Type} (X Y P T : Finset G) (hx : X.Nonempty)
    (L : ℝ) (hl : 0 ≤ L)
    (hsize : (Y.card:ℝ) ≤ 2*exp (2000*(1+L)^2)*X.card)
    (h : X.card^(wordLen L) * P.card ≤ 2*Y.card^(wordLen L)*T.card) :
    exp (-(10:ℝ)^19*(1+L)^4)*(P.card:ℝ) ≤ (T.card:ℝ) := by
  have hx' := card_pos.mpr hx
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X.card:ℝ)^(wordLen L))
  calc
    _ ≤ 2*(Y.card:ℝ)^(wordLen L)*T.card := by exact_mod_cast h
    _ ≤ 2*(2*exp (2000*(1+L)^2)*X.card)^(wordLen L)*T.card := by
      gcongr
    _ ≤ _ := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_right (shortDensityCost L hl)
        (by positivity : 0 ≤ (X.card:ℝ)^(wordLen L) * T.card)]

variable {M : ℕ}
theorem shortExtraction (A X P Y : Finset (ZMod M)) (m L : ℝ)
    (hx : X.Nonempty) (hp : P.Nonempty) (hm : 0 < m) (hl : 0 ≤ L)
    (hpop : 100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*m then (1:ℝ) else 0) < (X.card:ℝ)^2)
    (hsize : (Y.card:ℝ) ≤ 2*exp (2000*(1+L)^2)*X.card)
    (cover : ∀ x ∈ X, ∀ t ∈ P, x-t ∈ Y)
    (walk : ∀ (x : ZMod M), x ∈ X → ∀ (j : ℕ), j ≤ walkLen L →
       ∀ a b : Fin j → ZMod M, (∀ i, a i ∈ P) → (∀ i, b i ∈ P) →
         x+(∑ i, (a i-b i)) ∈ Y) :
    ∃ T ⊆ P, T.Nonempty ∧ exp (-(10:ℝ)^19*(1+L)^4)*(P.card:ℝ) ≤ (T.card:ℝ) ∧
      AvgHigh A X T (walkLen L) m := by
  let f := fun z => 1 - if corr A z < 1.2*m then (1:ℝ) else 0
  have hf (z) : 0 ≤ f z ∧ f z ≤ 1 := by unfold f ; split <;> simp
  obtain ⟨hk,hn,ht,hu,_⟩ := shortSizes L hl
  obtain ⟨T,htp,htsize,z,good⟩ := csUniformWords X P Y hx hp f hf (wordLen L)
    hn (tol L) ht hu (shortCost X Y L hl hsize) cover
  have hd := shortDensity X Y P T hx L hl hsize htsize
  have hp' := card_pos.mpr hp
  have hpos : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hd
  refine ⟨T,htp,card_pos.mp (by exact_mod_cast hpos),hd,?_⟩
  intro a b ha hb
  let v := ∑ i, (a i-b i)
  have he : (∑ i, (b i-a i)) = -v := by
    unfold v
    rw [← sum_neg_distrib]
    simp
  have hpath := csTrack X T Y f (wordLen L) (walkLen L) (tol L) z good
    (fun x hx' a b ha hb => walk x hx' (walkLen L) le_rfl a b
      (fun i => htp (ha i)) (fun i => htp (hb i))) b a hb ha
  have err : (walkLen L:ℝ)*(2*(2*tol L*X.card)) = 0.004*X.card := by
    unfold tol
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
end Erdos142.Seven
