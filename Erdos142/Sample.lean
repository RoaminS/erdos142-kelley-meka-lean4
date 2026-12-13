module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.VerbatimDefs

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

open Real
theorem betFactor (v : ℝ) (hv : |v| ≤ 1/2) :
    exp (v-2*v^2) ≤ 1+v := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  apply le_of_mul_le_mul_right _ (exp_pos (2*v^2-v))
  rw [← exp_add,show v-2*v^2+(2*v^2-v)=0 by ring,exp_zero]
  calc
    (1:ℝ) ≤ (1+v)*(2*v^2-v+1) := by
      nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1+2*v by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)

theorem betMean {α : Type} [Fintype α] (n : ℕ) (v : α → ℝ)
    (h : ∑ x, v x = 0) :
    ∑ w : Fin n → α, ∏ i, (1+v (w i)) = (Fintype.card α : ℝ)^n := by
  classical
  have e : (∏ _i : Fin n, ∑ x : α, (1+v x)) =
      ∑ w : Fin n → α, ∏ i, (1+v (w i)) := by
    exact Fintype.prod_sum (fun (_ : Fin n) (x : α) => 1+v x)
  rw [← e]
  simp [sum_add_distrib,h]

theorem betProduct {α : Type} (n : ℕ) (v : α → ℝ) (hv : ∀ x, |v x| ≤ 1/2)
    (w : Fin n → α) :
    Real.exp (∑ i, (v (w i)-2*(v (w i))^2)) ≤ ∏ i, (1+v (w i)) := by
  rw [Real.exp_sum]
  have aux (s : Finset (Fin n)) :
      ∏ i ∈ s, Real.exp (v (w i)-2*(v (w i))^2) ≤ ∏ i ∈ s, (1+v (w i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      have h := betFactor _ (hv (w i))
      exact mul_le_mul h ih (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
        ((exp_pos _).le.trans h)
  exact aux univ

theorem sampleTail {α : Type} [Fintype α] (n : ℕ) (v : α → ℝ)
    (h : ∑ x, v x = 0) (hv : ∀ x, |v x| ≤ 1/2) (t : ℝ)
    (S : Finset (Fin n → α)) (hs : ∀ w ∈ S, t ≤ ∑ i, (v (w i)-2*(v (w i))^2)) :
    (S.card:ℝ) * Real.exp t ≤ (Fintype.card α : ℝ)^n := by
  classical
  calc
    _ = ∑ _w ∈ S, Real.exp t := by simp
    _ ≤ ∑ w ∈ S, ∏ i, (1+v (w i)) :=
      sum_le_sum fun w hw => (Real.exp_le_exp.mpr (hs w hw)).trans (betProduct n v hv w)
    _ ≤ ∑ w : Fin n → α, ∏ i, (1+v (w i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
        (Real.exp_pos _).le.trans (betProduct n v hv w)
    _ = _ := betMean n v h
end
end Erdos142
