module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.VerbatimDefs

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

def overlap {α β : Type} (Z : Finset β) (B : β → α → Bool) (x y : α) : ℝ :=
  ∑ z ∈ Z, if B z x && B z y then (1:ℝ) else 0

def potential {α β : Type} (Z : Finset β) (B : β → α → Bool)
    (R : α → α → ℝ) (C : Finset α) (p : ℕ) :=
  ∑ x ∈ C, ∑ y ∈ C, R x y * overlap Z B x y ^ p

theorem signedSift {α β : Type} (Z : Finset β) (hz : Z.Nonempty) (B : β → α → Bool)
    (R : α → α → ℝ) (p : ℕ) (C : Finset α) :
    ∃ U ⊆ C, potential Z B R C p ≤ (Z.card : ℝ)^p * (∑ x ∈ U, ∑ y ∈ U, R x y) := by
  induction p generalizing C with
  | zero => exact ⟨C,Subset.refl _,by simp [potential]⟩
  | succ p ih =>
    let F := fun z => C.filter fun x => B z x
    have split : potential Z B R C (p+1) = ∑ z ∈ Z, potential Z B R (F z) p := by
      unfold potential
      simp only [F,sum_filter]
      have move (z : β) (x : α) :
          (if B z x then ∑ y ∈ C, (if B z y then R x y * overlap Z B x y ^ p else 0) else 0) =
            ∑ y ∈ C, if B z x then (if B z y then R x y * overlap Z B x y ^ p else 0) else 0 := by
        cases B z x <;> simp
      simp_rw [move]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [pow_succ,← mul_assoc]
      conv_lhs => rhs; unfold overlap
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      cases B z x <;> cases B z y <;> simp
    obtain ⟨z,hz',hm⟩ := exists_max_image Z (fun z => potential Z B R (F z) p) hz
    obtain ⟨U,hu,h⟩ := ih (F z)
    refine ⟨U,hu.trans (filter_subset _ _),?_⟩
    rw [split,pow_succ',mul_assoc]
    calc
      _ ≤ ∑ _w ∈ Z, potential Z B R (F z) p := sum_le_sum hm
      _ = (Z.card:ℝ) * potential Z B R (F z) p := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
end
end Erdos142
