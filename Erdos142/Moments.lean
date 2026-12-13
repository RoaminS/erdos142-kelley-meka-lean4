module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Gram

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

theorem gramPositive {α γ : Type} (C : Finset α) (Z : Finset γ)
    (F : α → γ → ℝ) (p : ℕ) (a : α → ℝ) :
    0 ≤ gram C C Z F F a a p := by
  induction p generalizing a with
  | zero =>
    have e : gram C C Z F F a a 0 = (∑ x ∈ C, a x)^2 := by
      simp only [gram,pow_zero,mul_one,pow_two,← mul_sum,← sum_mul]
    rw [e]
    exact sq_nonneg _
  | succ p ih =>
    rw [gramSucc]
    exact sum_nonneg fun _ _ => ih _

theorem tensorCompare {α β γ : Type} (C : Finset α) (D : Finset β) (Z : Finset γ)
    (F : α → γ → ℝ) (G : β → γ → ℝ) (p : ℕ) (a : α → ℝ) (b : β → ℝ) :
    2 * gram C D Z F G a b p ≤ gram C C Z F F a a p + gram D D Z G G b b p := by
  induction p generalizing a b with
  | zero =>
    simp only [gram,pow_zero,mul_one,← mul_sum,← sum_mul]
    nlinarith [sq_nonneg ((∑ x ∈ C, a x) - ∑ y ∈ D, b y)]
  | succ p ih =>
    rw [gramSucc,gramSucc,gramSucc,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun z _ => ih (fun x => a x*F x z) (fun y => b y*G y z)
end
end Erdos142
