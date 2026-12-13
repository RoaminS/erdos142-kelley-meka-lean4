module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.VerbatimDefs

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

theorem largeFibre {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (hb : B.Nonempty) (f : α → β) (hf : ∀ a ∈ A, f a ∈ B) :
    ∃ b ∈ B, A.card ≤ B.card * (A.filter fun a => f a = b).card := by
  obtain ⟨b,hb',h⟩ := exists_max_image B (fun b => (A.filter fun a => f a=b).card) hb
  refine ⟨b,hb',?_⟩
  calc
    _ = ∑ y ∈ B, (A.filter fun a => f a=y).card :=
      card_eq_sum_card_fiberwise (f:=f) hf
    _ ≤ ∑ _y ∈ B, (A.filter fun a => f a=b).card := sum_le_sum h
    _ = _ := by simp

theorem glueProfiles {α : Type} (C : Finset α) (a b g : α → ℝ) (δ : ℝ)
    (ha : ∑ x ∈ C, |a x-g x| ≤ δ) (hb : ∑ x ∈ C, |b x-g x| ≤ δ) :
    ∑ x ∈ C, |a x-b x| ≤ 2*δ := by
  calc
    _ ≤ ∑ x ∈ C, (|a x-g x|+|b x-g x|) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_sub_comm (b x)]
      exact abs_sub_le _ _ _
    _ ≤ _ := by rw [sum_add_distrib] ; linarith

theorem chainProfiles {α : Type} (C : Finset α) (f g : ℕ → α → ℝ) (δ : ℝ)
    (n : ℕ) (h : ∀ j < n, (∑ x ∈ C, |f j x-g j x|) ≤ δ ∧
      (∑ x ∈ C, |f (j+1) x-g j x|) ≤ δ) :
    ∑ x ∈ C, |f 0 x-f n x| ≤ n*(2*δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,b⟩ := h n (Nat.lt_succ_self _)
    calc
      _ ≤ ∑ x ∈ C, (|f 0 x-f n x|+|f n x-f (n+1) x|) :=
        sum_le_sum fun x _ => abs_sub_le _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add (ih fun j hj => h j (by omega)) (glueProfiles C _ _ _ _ a b)
end
end Erdos142
