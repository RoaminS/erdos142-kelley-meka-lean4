module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Sample
public import Erdos142.Basis

@[expose] public section
open Finset Real
namespace Erdos142
noncomputable section

set_option maxHeartbeats 800000 in
lemma csOneTail {α : Type} [Fintype α] (n : ℕ) (g : α → ℝ)
    (hmean : ∑ x, g x = 0) (hg : ∀ x, |g x| ≤ 1) (τ : ℝ)
    (ht : 0 < τ) (hu : τ ≤ 1) (S : Finset (Fin n → α))
    (hs : ∀ w ∈ S, (n:ℝ)*τ ≤ ∑ i, g (w i)) :
    (S.card:ℝ) ≤ exp (-(n*τ^2/8)) * (Fintype.card α:ℝ)^n := by
  let v := fun x => (τ/4)*g x
  have v0 : ∑ x, v x = 0 := by
    unfold v
    rw [← mul_sum,hmean,mul_zero]
  have vb (x : α) : |v x| ≤ 1/2 := by
    unfold v
    rw [abs_mul,abs_of_pos (by positivity : 0 < τ/4)]
    linarith [mul_le_mul_of_nonneg_left (hg x) ht.le]
  have lower (x : α) : (τ/4)*g x-τ^2/8 ≤ v x-2*v x^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hg x)
    have h1 : g x^2 ≤ 1 := by nlinarith
    unfold v
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)]
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  apply sampleTail n v v0 vb
  intro w hw
  refine le_trans ?_ (sum_le_sum fun i _ => lower (w i))
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hs w hw) ht.le]

lemma csTwoTail {α : Type} [Fintype α] (n : ℕ) (hn : 0 < n) (f : α → ℝ)
    (u : ℝ) (hmean : ∑ x, f x = (Fintype.card α:ℝ)*u)
    (hg : ∀ x, |f x-u| ≤ 1) (τ : ℝ) (ht : 0 < τ) (hu : τ ≤ 1) :
    ((univ.filter fun w : Fin n → α => τ < |u-(∑ i, f (w i))/n|).card:ℝ) ≤
      2 * exp (-(n*τ^2/8)) * (Fintype.card α:ℝ)^n := by
  classical
  have hn' : 0 < (n:ℝ) := by positivity
  let U := univ.filter fun w : Fin n → α => u+τ < (∑ i, f (w i))/n
  let D := univ.filter fun w : Fin n → α => (∑ i, f (w i))/n < u-τ
  have hU := csOneTail n (fun x => f x-u) (by
    simp [sum_sub_distrib,hmean]) hg τ ht hu U (by
      intro w hw
      have h := (lt_div_iff₀ hn').mp (mem_filter.mp hw).2
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith)
  have hD := csOneTail n (fun x => u-f x) (by
    simp [sum_sub_distrib,hmean]) (by intro x ; rw [abs_sub_comm] ; exact hg x)
    τ ht hu D (by
      intro w hw
      have h := (div_lt_iff₀ hn').mp (mem_filter.mp hw).2
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith)
  have sub : (univ.filter fun w : Fin n → α => τ < |u-(∑ i, f (w i))/n|) ⊆ U ∪ D := by
    intro w hw
    have ha := (mem_filter.mp hw).2
    rw [lt_abs] at ha
    simp only [U,D,mem_union,mem_filter,mem_univ,true_and]
    rcases ha with h|h
    · right ; linarith
    · left ; linarith
  have cc := (card_le_card sub).trans (card_union_le _ _)
  have cc' := (Nat.cast_le (α:=ℝ)).mpr cc
  rw [Nat.cast_add] at cc'
  linarith

lemma csMarkov {α β : Type} (S : Finset α) (Y : Finset β)
    (bad : α → β → Prop) [∀ w y, Decidable (bad w y)] (q r : ℝ) (hr : 0 < r)
    (h : ∀ y ∈ Y, ((S.filter fun w => bad w y).card:ℝ) ≤ q)
    (cost : 2*Y.card*q ≤ (S.card:ℝ)*r) :
    ∃ W ⊆ S, S.card ≤ 2*W.card ∧
      ∀ w ∈ W, ((Y.filter (bad w)).card:ℝ) ≤ r := by
  let p := fun w => ((Y.filter (bad w)).card:ℝ) ≤ r
  let W := S.filter p
  let D := S.filter (fun w => ¬p w)
  have swap : (∑ w ∈ S, (Y.filter (bad w)).card) =
      ∑ y ∈ Y, (S.filter fun w => bad w y).card := by
    simp only [card_filter]
    rw [sum_comm]
  have tot : (D.card:ℝ)*r ≤ Y.card*q := by
    calc
      _ = ∑ _w ∈ D, r := by simp
      _ ≤ ∑ w ∈ D, ((Y.filter (bad w)).card:ℝ) := sum_le_sum fun w hw =>
        (lt_of_not_ge (mem_filter.mp hw).2).le
      _ ≤ ∑ w ∈ S, ((Y.filter (bad w)).card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = ∑ y ∈ Y, ((S.filter fun w => bad w y).card:ℝ) := by exact_mod_cast swap
      _ ≤ ∑ _y ∈ Y, q := sum_le_sum h
      _ = _ := by simp
  have hd : 2*D.card ≤ S.card := by
    have : 2*(D.card:ℝ) ≤ (S.card:ℝ) := by
      apply le_of_mul_le_mul_right _ hr
      linarith
    exact_mod_cast this
  have split : W.card + D.card = S.card := card_filter_add_card_filter_not _
  exact ⟨W,filter_subset _ _,by omega,fun _ hw => (mem_filter.mp hw).2⟩
end
end Erdos142
