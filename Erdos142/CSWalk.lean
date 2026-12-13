module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CSWindow

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section

variable {G : Type} [AddCommGroup G]

/-- A common word, retaining control simultaneously on every admissible translate. -/
lemma csUniformWords (X P Y : Finset G) (hx : X.Nonempty) (hp : P.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (hn : 0 < n)
    (τ : ℝ) (ht : 0 < τ) (hu : τ ≤ 1)
    (hcost : 4 * (Y.card:ℝ) * exp (-(n*τ^2/8)) ≤ τ*X.card)
    (cover : ∀ x ∈ X, ∀ t ∈ P, x-t ∈ Y) :
    ∃ T ⊆ P, X.card^n * P.card ≤ 2*Y.card^n*T.card ∧
      ∃ z : Fin n → G, ∀ t ∈ T, ∀ d : G, (∀ x ∈ X, x+d ∈ Y) →
        ∑ x ∈ X, |csProfile X f (x+d) -
          csEstimate f (fun i => z i+t) (x+d)| ≤ 2*τ*X.card := by
  classical
  obtain ⟨W,hwsize,good⟩ := csGoodWords X Y hx f hf n hn τ ht hu hcost
  let F : ((Fin n → ↥X) × ↥P) → Fin n → ↥Y := fun p i =>
    ⟨(p.1 i).val-p.2.val,cover _ (p.1 i).property _ p.2.property⟩
  have ye : Nonempty ↥Y := by
    obtain ⟨x,hx'⟩ := hx
    obtain ⟨p,hp'⟩ := hp
    exact ⟨⟨x-p,cover _ hx' _ hp'⟩⟩
  obtain ⟨z,_,hc⟩ := largeFibre (W ×ˢ (univ:Finset ↥P)) univ
    ⟨fun _ => Classical.choice ye,mem_univ _⟩ F (fun _ _ => mem_univ _)
  let A := (W ×ˢ univ).filter fun p => F p=z
  let T := A.image (fun p => p.2.val)
  have rep (p : (Fin n → ↥X) × ↥P) (hp' : p ∈ A) :
      (fun i => (p.1 i).val) = fun i => (z i).val + p.2.val := by
    have e := (mem_filter.mp hp').2
    funext i
    rw [← e]
    exact (sub_add_cancel _ _).symm
  have inj : Set.InjOn (fun p : (Fin n → ↥X) × ↥P => p.2.val) (↑A:Set _) := by
    intro p hp' q hq e
    change p.2.val = q.2.val at e
    have ee := rep p hp'
    rw [e,← rep q hq] at ee
    exact Prod.ext (funext fun i => Subtype.ext (congrFun ee i)) (Subtype.ext e)
  refine ⟨T,?_,?_,fun i => (z i).val,?_⟩
  · intro t h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact p.2.property
  · simp only [card_product,card_univ,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hc
    unfold T
    rw [card_image_of_injOn inj]
    calc
      _ ≤ 2*W.card*P.card := Nat.mul_le_mul_right _ hwsize
      _ ≤ _ := by
        rw [mul_assoc,mul_assoc]
        exact Nat.mul_le_mul_left _ hc
  · intro t h d hd
    obtain ⟨p,hp',rfl⟩ := mem_image.mp h
    rw [← rep p hp']
    exact csOnTranslate X Y hx f hf n hn τ ht _ d hd
      (good p.1 (mem_product.mp (mem_filter.mp hp').1).1)

/-- The prefix walk is padded by zero differences, so the length-k window suffices. -/
lemma csTrack (X T Y : Finset G) (f : G → ℝ) (n k : ℕ) (τ : ℝ) (z : Fin n → G)
    (good : ∀ t ∈ T, ∀ d : G, (∀ x ∈ X, x+d ∈ Y) →
      ∑ x ∈ X, |csProfile X f (x+d) -
        csEstimate f (fun i => z i+t) (x+d)| ≤ 2*τ*X.card)
    (walk : ∀ x ∈ X, ∀ a b : Fin k → G, (∀ i, a i ∈ T) → (∀ i, b i ∈ T) →
      x+(∑ i, (a i-b i)) ∈ Y)
    (a b : Fin k → G) (ha : ∀ i, a i ∈ T) (hb : ∀ i, b i ∈ T) :
    ∑ y ∈ X, |csProfile X f y - csProfile X f (y+∑ i, (a i-b i))| ≤
      k*(2*(2*τ*X.card)) := by
  let d := fun j : ℕ => ∑ i : Fin k, if i.val < j then a i-b i else 0
  have d0 : d 0 = 0 := by simp [d]
  have dk : d k = ∑ i, (a i-b i) := by simp [d]
  have ds (j : ℕ) (hj : j < k) : d (j+1) = d j + (a ⟨j,hj⟩ - b ⟨j,hj⟩) := by
    calc
      _ = ∑ i : Fin k, ((if i.val < j then a i-b i else 0) +
          (if i = ⟨j,hj⟩ then a i-b i else 0)) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases he : i = ⟨j,hj⟩
        · subst i ; simp
        · have hne : i.val ≠ j := fun h => he (Fin.ext h)
          have iff' : i.val < j+1 ↔ i.val < j := by omega
          simp [he,iff']
      _ = _ := by rw [sum_add_distrib] ; simp [d]
  have cover (j : ℕ) (x : G) (hx : x ∈ X) : x+d j ∈ Y := by
    let a' := fun i : Fin k => if i.val < j then a i else b i
    have ha' (i) : a' i ∈ T := by unfold a' ; split <;> first | exact ha i | exact hb i
    have e : d j = ∑ i, (a' i-b i) := by
      refine sum_congr rfl fun i _ => ?_
      unfold a'
      split <;> simp
    rw [e]
    exact walk x hx a' b ha' hb
  let u := fun j y => csProfile X f (y+d j)
  let g := fun (j : ℕ) y => if hj : j < k then
      csEstimate f (fun i => z i+b ⟨j,hj⟩) (y+d j) else 0
  have h : ∀ j < k, (∑ x ∈ X, |u j x-g j x|) ≤ 2*τ*X.card ∧
      (∑ x ∈ X, |u (j+1) x-g j x|) ≤ 2*τ*X.card := by
    intro j hj
    constructor
    · simp only [u,g,dite_eq_left hj]
      exact good _ (hb ⟨j,hj⟩) _ (cover j)
    · have eqg (x : G) : g j x = csEstimate f
          (fun i => z i+a ⟨j,hj⟩) (x+d (j+1)) := by
        simp only [g,dite_eq_left hj,csEstimate,ds j hj]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        congr 1
        abel
      simp only [eqg,u]
      exact good _ (ha ⟨j,hj⟩) _ (cover (j+1))
  simpa only [u,d0,dk,add_zero] using chainProfiles X u g _ k h

end
end Erdos142
