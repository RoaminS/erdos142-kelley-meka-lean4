module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.VerbatimDefs

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

theorem commonCentre {α : Type} (C : Finset α) (hc : C.Nonempty)
    (a b : α → ℝ) (U V D : ℝ)
    (ha : (C.card:ℝ)*U ≤ ∑ x ∈ C, a x) (hb : (C.card:ℝ)*V ≤ ∑ x ∈ C, b x)
    (cap : ∀ x ∈ C, a x ≤ D ∧ b x ≤ D) :
    ∃ x ∈ C, U+V-D ≤ a x ∧ U+V-D ≤ b x := by
  obtain ⟨x,hx,h⟩ := exists_max_image C (fun y => a y+b y) hc
  have hh : (C.card:ℝ)*(U+V) ≤ (C.card:ℝ)*(a x+b x) := by
    rw [mul_add]
    refine (add_le_add ha hb).trans ?_
    rw [← sum_add_distrib]
    simpa [mul_add] using (sum_le_sum h : ∑ y ∈ C, (a y+b y) ≤ ∑ _y ∈ C, (a x+b x))
  have hp := card_pos.mpr hc
  have h' := le_of_mul_le_mul_left hh (by positivity : 0 < (C.card:ℝ))
  obtain ⟨u,v⟩ := cap x hx
  exact ⟨x,hx,by linarith,by linarith⟩

theorem rawDeficit {α : Type} (C : Finset α) (A B D E : α → ℝ) (a b e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∑ x ∈ C, A x*D x ≤ 1) (h2 : a-e ≤ ∑ x ∈ C, A x*E x)
    (h3 : a-e ≤ ∑ x ∈ C, B x*D x) (h4 : ∑ x ∈ C, B x*E x ≤ b) :
    ∑ x ∈ C, (b*A x-a*B x)*(b*D x-a*E x) ≤ b^2-b*a^2+2*a*b*e := by
  have idn (x : α) : (b*A x-a*B x)*(b*D x-a*E x) =
      b^2*(A x*D x)-a*b*(A x*E x)-a*b*(B x*D x)+a^2*(B x*E x) := by ring
  simp only [idn,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg b),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h4 (sq_nonneg a)]

theorem transferMass {G : Type} [AddCommGroup G] [DecidableEq G] (C D E : Finset G)
    (h : ∀ x ∈ D, ∀ y ∈ E, x+y ∈ C) :
    (∑ y ∈ E, (C.filter fun x => x-y ∈ D).card) = E.card*D.card := by
  have aux (y : G) (hy : y ∈ E) : (C.filter fun x => x-y ∈ D).card = D.card := by
    have e : (C.filter fun x => x-y ∈ D) = D.image (fun x => x+y) := by
      ext x
      simp only [mem_filter,mem_image]
      constructor
      · intro hx
        exact ⟨x-y,hx.2,sub_add_cancel _ _⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨h z hz y hy,by simpa using hz⟩
    rw [e,card_image_of_injective _ (fun _ _ he => add_right_cancel he)]
  rw [sum_congr rfl aux]
  simp
end
end Erdos142
