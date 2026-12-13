module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Basis

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section

def csLength (L : ℝ) : ℕ := ⌈(10:ℝ)^15 * (1+L)^4⌉₊
def csTolerance (L : ℝ) := 1 / (1000*(steps L:ℝ))

lemma csSizes (L : ℝ) (hl : 0 ≤ L) :
    0 < steps L ∧ 0 < csLength L ∧ 0 < csTolerance L ∧ csTolerance L ≤ 1 ∧
    (steps L:ℝ) ≤ 11*(1+L) ∧ (csLength L:ℝ) ≤ 2*10^15*(1+L)^4 := by
  have hk : 0 < steps L := by unfold steps ; positivity
  have hn : 0 < csLength L := by unfold csLength ; positivity
  have hk' : (1:ℝ) ≤ steps L := by exact_mod_cast hk
  unfold csTolerance
  refine ⟨hk,hn,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · unfold steps
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*(1+L))]
  · unfold csLength
    have hu : (1:ℝ) ≤ (1+L)^4 := one_le_pow₀ (by linarith)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (10:ℝ)^15*(1+L)^4)]

lemma csTailBudget (L : ℝ) (hl : 0 ≤ L) :
    1000*(1+L)^2 + 8000*(steps L:ℝ) ≤ (csLength L:ℝ)*(csTolerance L)^2/8 := by
  obtain ⟨hk,_,_,_,hk',_⟩ := csSizes L hl
  have h1 : 1000*(1+L)^2 + 8000*(steps L:ℝ) ≤ 89000*(1+L)^2 := by nlinarith
  have h2 : (1000*(steps L:ℝ))^2 ≤ (11000*(1+L))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hn : (10:ℝ)^15 * (1+L)^4 ≤ csLength L := Nat.le_ceil _
  unfold csTolerance
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  field_simp
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

lemma csCost {G : Type} (X Y : Finset G) (L : ℝ) (hl : 0 ≤ L)
    (hsize : (Y.card:ℝ) ≤ 2*exp (1000*(1+L)^2)*X.card) :
    4*(Y.card:ℝ)*exp (-((csLength L:ℝ)*(csTolerance L)^2/8)) ≤ csTolerance L*X.card := by
  have hk := (csSizes L hl).1
  have he : 8000*(steps L:ℝ) ≤
      exp ((csLength L:ℝ)*(csTolerance L)^2/8-1000*(1+L)^2) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith [csTailBudget L hl]
  have h : 8*exp (1000*(1+L)^2)*exp (-((csLength L:ℝ)*(csTolerance L)^2/8)) ≤
      csTolerance L := by
    rw [mul_assoc,exp_neg,← div_eq_mul_inv,← exp_sub,← neg_sub,exp_neg,
      ← div_eq_mul_inv,csTolerance]
    rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
    unfold csTolerance at he
    linarith
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) X.card),
    mul_le_mul_of_nonneg_right hsize
      (exp_pos (-((csLength L:ℝ)*(csTolerance L)^2/8))).le]

lemma csDensityCost (L : ℝ) (hl : 0 ≤ L) :
    2*(2*exp (1000*(1+L)^2))^(csLength L) ≤ exp (10^19*(1+L)^6) := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hn := (csSizes L hl).2.2.2.2.2
  have h1 : (1:ℝ) ≤ (1+L)^2 := one_le_pow₀ (by linarith)
  have h2' : 1+1000*(1+L)^2 ≤ 1001*(1+L)^2 := by linarith
  have h6 : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  calc
    _ ≤ exp 1 * (exp 1 * exp (1000*(1+L)^2))^(csLength L) :=
      mul_le_mul h2 (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) _) (by positivity) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
      linarith [mul_le_mul hn h2' (by positivity) (by positivity)]

lemma csDensity {G : Type} (X Y P T : Finset G) (hx : X.Nonempty)
    (L : ℝ) (hl : 0 ≤ L)
    (hsize : (Y.card:ℝ) ≤ 2*exp (1000*(1+L)^2)*X.card)
    (h : X.card^(csLength L) * P.card ≤ 2*Y.card^(csLength L)*T.card) :
    exp (-(10:ℝ)^19*(1+L)^6)*(P.card:ℝ) ≤ (T.card:ℝ) := by
  have hx' := card_pos.mpr hx
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X.card:ℝ)^(csLength L))
  calc
    _ ≤ 2*(Y.card:ℝ)^(csLength L)*T.card := by exact_mod_cast h
    _ ≤ 2*(2*exp (1000*(1+L)^2)*X.card)^(csLength L)*T.card := by
      gcongr
    _ ≤ _ := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_right (csDensityCost L hl)
        (by positivity : 0 ≤ (X.card:ℝ)^(csLength L) * T.card)]

end
end Erdos142
