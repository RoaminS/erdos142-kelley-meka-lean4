module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Glue
public import Erdos142.Iterate
public import Erdos142.Decay

@[expose] public section
open Finset Filter Asymptotics Real
namespace Erdos142
noncomputable section

theorem wordPeriods {G : Type} [AddCommGroup G] [DecidableEq G] (n : ℕ)
    (P Y : Finset G) (W Z : Finset (Fin n → G)) (hz : Z.Nonempty)
    (hcover : ∀ w ∈ W, ∀ t ∈ P, (fun i => w i - t) ∈ Z)
    (u : G → ℝ) (v : (Fin n → G) → G → ℝ) (δ : ℝ)
    (heq : ∀ w y t, v (fun i => w i + t) (y+t) = v w y)
    (h : ∀ w ∈ W, ∀ t ∈ P, ∑ y ∈ Y, |u (y+t)-v w (y+t)| ≤ δ) :
    ∃ T ⊆ P, W.card * P.card ≤ Z.card * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∑ y ∈ Y, |u (y+a)-u (y+b)| ≤ 2*δ := by
  classical
  let f := fun p : (Fin n → G) × G => fun i => p.1 i - p.2
  obtain ⟨z,_,hc⟩ := largeFibre (W ×ˢ P) Z hz f (by
    intro p hp
    obtain ⟨hw,ht⟩ := mem_product.mp hp
    exact hcover _ hw _ ht)
  let A := (W ×ˢ P).filter fun p => f p = z
  let T := A.image Prod.snd
  have rep (p : (Fin n → G) × G) (hp : p ∈ A) : p.1 = fun i => z i + p.2 := by
    have e := (mem_filter.mp hp).2
    funext i
    rw [← e]
    exact (sub_add_cancel _ _).symm
  have inj : Set.InjOn Prod.snd (↑A : Set ((Fin n → G) × G)) := by
    intro p hp q hq e
    exact Prod.ext (by rw [rep p hp,rep q hq,e]) e
  have info (t : G) (ht : t ∈ T) :
      t ∈ P ∧ ∑ y ∈ Y, |u (y+t)-v z y| ≤ δ := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hw,ht⟩ := mem_product.mp (mem_filter.mp hp).1
    have he := h p.1 hw p.2 ht
    rw [rep p hp] at he
    simp_rw [heq] at he
    exact ⟨ht,he⟩
  refine ⟨T,fun t ht => (info t ht).1,?_,fun a ha b hb =>
    glueProfiles Y _ _ _ δ (info a ha).2 (info b hb).2⟩
  rw [card_product] at hc
  unfold T
  rw [card_image_of_injOn inj]
  exact hc

theorem smoothBudget {α : Type} (C : Finset α) (a t b : α → ℝ) (k : ℕ) (η : ℝ)
    (hη : 0 ≤ η) (ha : ∀ x ∈ C, 0 ≤ a x)
    (ht : ∀ x ∈ C, 0 ≤ t x ∧ t x ≤ 1) (hb : ∀ x ∈ C, |1-b x| ≤ 2)
    (flat : ∀ x ∈ C, 1/2 ≤ t x → |1-b x| ≤ η) :
    |(∑ x ∈ C, a x*t x^(2*k)) - (∑ x ∈ C, a x*t x^(2*k)*b x)| ≤
      (η+2*(1/2:ℝ)^(2*k)) * ∑ x ∈ C, a x := by
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  obtain ⟨hl,hu⟩ := ht x hx
  have hax := ha x hx
  rw [← mul_one_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a x*t x^(2*k)),
    mul_assoc,mul_comm (a x)]
  apply mul_le_mul_of_nonneg_right _ hax
  rcases le_total (1/2:ℝ) (t x) with h|h
  · have := mul_le_mul (pow_le_one₀ hl hu (n:=2*k)) (flat x hx h)
      (abs_nonneg _) zero_le_one
    linarith [show 0 ≤ (1/2:ℝ)^(2*k) by positivity]
  · have := mul_le_mul (pow_le_pow_left₀ hl h (2*k)) (hb x hx) (abs_nonneg _) (by positivity)
    linarith

def regularState (N : ℕ) (A : Finset ℕ) (L : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (c : ℕ) (S : Finset ℕ) (w : ℝ), c ≤ 2*N+1 ∧
    (S.card:ℝ) ≤ j*10^23*(1+L)^6 ∧ Real.exp (-(j:ℝ)*1000*(1+L)) ≤ w ∧ w ≤ 1 ∧
    (window N c S w).Nonempty ∧
    ((window N c S w).card:ℝ) ≤ Real.exp t * (A ∩ window N c S w).card ∧
    (let ε := Real.exp (-L)/10^6
     let h := ε/(100*(S.card+1:ℝ))
     ((window N c S ((1+h)*w)).card:ℝ) ≤
       (1+ε)*(window N c S ((1-h)*w)).card)

theorem regularCriterion (step :
    ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Icc 1 N → A.Nonempty →
    (A : Set ℕ).IsAPOfLengthFree 3 →
    ∀ L : ℝ, L = Real.log (((2*N+1:ℕ):ℝ)/A.card) →
    ∀ (j : ℕ) (t : ℝ), t + j / (200:ℝ) ≤ L →
      regularState N A L j t →
      Real.log N ≤ 10^40*(1+L)^9 ∨
        ∃ u : ℝ, u + 1/200 ≤ t ∧ regularState N A L (j+1) u) (N : ℕ) (A : Finset ℕ)
    (hn : 2 ≤ N) (ha : A ⊆ Icc 1 N) (hne : A.Nonempty)
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) :
    Real.log N ≤ 10^40*(1+Real.log (((2*N+1:ℕ):ℝ)/A.card))^9 := by
  let L := Real.log (((2*N+1:ℕ):ℝ)/A.card)
  have init : regularState N A L 0 L := by
    have hp := card_pos.mpr hne
    have hsub : A ⊆ Icc 1 (2*N+1) := ha.trans (Icc_subset_Icc le_rfl (by omega))
    have hw (w : ℝ) : window N 0 ∅ w = Icc 1 (2*N+1) := by simp [window]
    refine ⟨(initialRegion N A ha hne 1).1,0,∅,1,by omega,by simp,by simp,le_rfl,?_,?_,?_⟩
    · rw [hw]
      exact hne.mono hsub
    · unfold L
      rw [hw,inter_eq_left.mpr hsub,Real.exp_log (by positivity),
        div_mul_cancel₀ _ (by positivity)]
      simp [Nat.card_Icc]
    · dsimp only
      rw [hw,hw]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  exact heightExit (regularState N A L) L _ init (fun _ _ h => h.1) (step N A hn ha hne hf L rfl)

open Filter Asymptotics
theorem fromRegularGrowth (step :
    ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Icc 1 N → A.Nonempty →
    (A : Set ℕ).IsAPOfLengthFree 3 →
    ∀ L : ℝ, L = Real.log (((2*N+1:ℕ):ℝ)/A.card) →
    ∀ (j : ℕ) (t : ℝ), t + j / (200:ℝ) ≤ L →
      regularState N A L j t →
      Real.log N ≤ 10^40*(1+L)^9 ∨
        ∃ u : ℝ, u + 1/200 ≤ t ∧ regularState N A L (j+1) u) :
    (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N:ℝ)/Real.log N) := by
  apply logDecay _ (10^40) (by positivity)
  intro N hn hr
  let V := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree (↑(3:ℕ)))}
  have non : V.Nonempty := by
    by_contra he
    have e := Set.not_nonempty_iff_eq_empty.mp he
    change 0 < sSup V at hr
    simp [e] at hr
  have b : BddAbove V := by
    refine ⟨(Icc 1 N).card,?_⟩
    rintro _ ⟨S,hs,_,rfl⟩
    exact card_le_card hs
  obtain ⟨S,hs,hf,e⟩ := Nat.sSup_mem non b
  change S.card = r 3 N at e
  rw [← e] at hr ⊢
  exact regularCriterion step N S hn hs (card_pos.mp hr) (by simpa using hf)
end
end Erdos142
