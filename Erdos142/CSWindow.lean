module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CSConcentration
public import Erdos142.Local

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section

variable {G : Type} [AddCommGroup G]

def csProfile (X : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ x ∈ X, f (x-y))/X.card

def csEstimate {n : ℕ} (f : G → ℝ) (w : Fin n → G) (y : G) : ℝ :=
  (∑ i, f (w i-y))/n

lemma csRange {α : Type} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∑ x ∈ S, f x)/S.card ∧ (∑ x ∈ S, f x)/(S.card:ℝ) ≤ 1 := by
  have hp := card_pos.mpr hS
  refine ⟨div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (S.card:ℝ))).mpr
  simpa using sum_le_sum (s:=S) (fun x _ => (hf x).2)

lemma csProfileRange (X : Finset G) (hx : X.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (y : G) :
    0 ≤ csProfile X f y ∧ csProfile X f y ≤ 1 :=
  csRange X hx (fun x => f (x-y)) fun _ => hf _

lemma csEstimateRange {n : ℕ} (hn : 0 < n) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (w : Fin n → G) (y : G) :
    0 ≤ csEstimate f w y ∧ csEstimate f w y ≤ 1 := by
  have hu : (univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,hn⟩,mem_univ _⟩
  simpa only [csEstimate,card_univ,Fintype.card_fin] using
    csRange univ hu (fun i => f (w i-y)) (fun _ => hf _)

lemma csGoodWords (X Y : Finset G) (hx : X.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (hn : 0 < n)
    (τ : ℝ) (ht : 0 < τ) (hu : τ ≤ 1)
    (hcost : 4 * (Y.card:ℝ) * exp (-(n*τ^2/8)) ≤ τ*X.card) :
    ∃ W : Finset (Fin n → ↥X), X.card^n ≤ 2*W.card ∧
      ∀ w ∈ W, ((Y.filter fun y => τ < |csProfile X f y -
        csEstimate f (fun i => (w i).val) y|).card:ℝ) ≤ τ*X.card := by
  classical
  have hp := card_pos.mpr hx
  let bad := fun (w : Fin n → ↥X) y => τ < |csProfile X f y -
    csEstimate f (fun i => (w i).val) y|
  let q := 2 * exp (-(n*τ^2/8)) * (X.card:ℝ)^n
  have hc (y : G) (_ : y ∈ Y) :
      ((univ.filter fun w => bad w y).card:ℝ) ≤ q := by
    have hm : (∑ x : ↥X, f (x.val-y)) = (Fintype.card ↥X:ℝ)*csProfile X f y := by
      have hh : (∑ x : ↥X, f (x.val-y)) = ∑ x ∈ X, f (x-y) := by
        simpa using sum_attach X (fun x => f (x-y))
      rw [hh,Fintype.card_coe,csProfile,mul_div_cancel₀ _ (by positivity)]
    have hb (x : ↥X) : |f (x.val-y)-csProfile X f y| ≤ 1 := by
      obtain ⟨a,b⟩ := csProfileRange X hx f hf y
      obtain ⟨c,d⟩ := hf (x.val-y)
      rw [abs_le]
      constructor <;> linarith
    have hh := csTwoTail n hn (fun x : ↥X => f (x.val-y)) (csProfile X f y) hm hb τ ht hu
    rw [Fintype.card_coe] at hh
    exact hh
  have cost : 2*Y.card*q ≤ ((univ : Finset (Fin n → ↥X)).card:ℝ)*(τ*X.card) := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
    unfold q
    linarith [mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ (X.card:ℝ)^n)]
  obtain ⟨W,_,size,hw⟩ := csMarkov univ Y bad q (τ*X.card) (by positivity) hc cost
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at size
  exact ⟨W,size,hw⟩

lemma csOnTranslate (X Y : Finset G) (hx : X.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (hn : 0 < n)
    (τ : ℝ) (ht : 0 < τ) (w : Fin n → G) (d : G)
    (hd : ∀ x ∈ X, x+d ∈ Y)
    (hw : ((Y.filter fun y => τ < |csProfile X f y-csEstimate f w y|).card:ℝ) ≤
      τ*X.card) :
    ∑ x ∈ X, |csProfile X f (x+d)-csEstimate f w (x+d)| ≤ 2*τ*X.card := by
  let err := fun y => |csProfile X f y-csEstimate f w y|
  let B := X.filter fun x => τ < err (x+d)
  let C := Y.filter fun y => τ < err y
  have hc : B.card ≤ C.card := by
    have maps : Set.MapsTo (fun x => x+d) (↑B : Set G) (↑C : Set G) := by
      intro x hx'
      obtain ⟨h,h'⟩ := mem_filter.mp hx'
      exact mem_filter.mpr ⟨hd _ h,h'⟩
    exact card_le_card_of_injOn _ maps fun _ _ _ _ h => add_right_cancel h
  have hb : (B.card:ℝ) ≤ τ*X.card :=
    le_trans (by exact_mod_cast hc : (B.card:ℝ) ≤ C.card) hw
  have he (y : G) : err y ≤ 1 := by
    obtain ⟨a,b⟩ := csProfileRange X hx f hf y
    obtain ⟨c,d'⟩ := csEstimateRange hn f hf w y
    unfold err
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∑ x ∈ X, (τ + if τ < err (x+d) then (1:ℝ) else 0) := by
      refine sum_le_sum fun x _ => ?_
      change err (x+d) ≤ _
      split
      · linarith [he (x+d)]
      · linarith
    _ = (X.card:ℝ)*τ+B.card := by
      rw [sum_add_distrib,← sum_filter]
      simp [B]
    _ ≤ _ := by linarith

end
end Erdos142
