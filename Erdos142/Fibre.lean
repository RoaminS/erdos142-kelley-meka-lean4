module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Sift

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

theorem popularFibre {α β : Type} (Z : Finset β) (hz : Z.Nonempty) (B : β → α → Bool)
    (p : ℕ) (C : Finset α) (bad : α → α → ℝ)
    (hn : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ bad x y) (q L : ℝ) (hq : 0 ≤ q) (hl : 0 < L)
    (h : (Z.card:ℝ)^p * L ≤ potential Z B (fun x y => 1-q*bad x y) C p) :
    ∃ U ⊆ C, L ≤ (U.card:ℝ)^2 ∧ q * (∑ x ∈ U, ∑ y ∈ U, bad x y) < (U.card:ℝ)^2 := by
  obtain ⟨U,hu,he⟩ := signedSift Z hz B (fun x y => 1-q*bad x y) p C
  have hp : 0 < (Z.card:ℝ)^p := by
    have := card_pos.mpr hz
    positivity
  have hh := le_of_mul_le_mul_left (h.trans he) hp
  have e : (∑ x ∈ U, ∑ y ∈ U, (1-q*bad x y)) =
      (U.card:ℝ)^2-q*(∑ x ∈ U, ∑ y ∈ U, bad x y) := by
    simp only [sum_sub_distrib,← mul_sum]
    simp [pow_two]
  rw [e] at hh
  have b : 0 ≤ ∑ x ∈ U, ∑ y ∈ U, bad x y :=
    sum_nonneg fun x hx => sum_nonneg fun y hy => hn x (hu hx) y (hu hy)
  exact ⟨U,hu,by linarith [mul_nonneg hq b],by linarith⟩
end
end Erdos142
