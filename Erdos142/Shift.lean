module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Moments

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

theorem shiftMoment {α γ : Type} (C : Finset α) (Z : Finset γ)
    (F : α → γ → ℝ) (p j : ℕ) (hj : j ≤ p) :
    (Nat.choose p j:ℝ) * gram C C Z F F (fun _ => 1) (fun _ => 1) j ≤
      ∑ x ∈ C, ∑ y ∈ C, ((∑ z ∈ Z, F x z * F y z)+1)^p := by
  let T := fun i => (Nat.choose p i:ℝ) * gram C C Z F F (fun _ => 1) (fun _ => 1) i
  have hp (i : ℕ) (_ : i ∈ range (p+1)) : 0 ≤ T i :=
    mul_nonneg (by positivity) (gramPositive _ _ _ _ _)
  apply (single_le_sum hp (show j ∈ range (p+1) from mem_range.mpr (by omega))).trans
  apply le_of_eq
  simp only [T,gram,mul_sum,one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [add_pow]
  exact sum_congr rfl fun i _ => by rw [one_pow,mul_one,mul_comm]
end
end Erdos142
