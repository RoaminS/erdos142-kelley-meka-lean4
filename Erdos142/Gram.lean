module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.VerbatimDefs

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

def gram {α β γ : Type} (C : Finset α) (D : Finset β) (Z : Finset γ)
    (F : α → γ → ℝ) (G : β → γ → ℝ) (a : α → ℝ) (b : β → ℝ) (p : ℕ) :=
  ∑ x ∈ C, ∑ y ∈ D, a x * b y * (∑ z ∈ Z, F x z * G y z)^p

theorem gramSucc {α β γ : Type} (C : Finset α) (D : Finset β) (Z : Finset γ)
    (F : α → γ → ℝ) (G : β → γ → ℝ) (a : α → ℝ) (b : β → ℝ) (p : ℕ) :
    gram C D Z F G a b (p+1) = ∑ z ∈ Z,
      gram C D Z F G (fun x => a x*F x z) (fun y => b y*G y z) p := by
  unfold gram
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [pow_succ,← mul_assoc,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  ring
end
end Erdos142
