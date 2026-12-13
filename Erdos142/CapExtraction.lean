module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.ReSift

@[expose] public section
open Real Finset
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2600000

variable {M : ℕ} [NeZero M]
variable {S : Finset ℕ} {u v w ε L : ℝ}
lemma packageCap (A W : Finset (ZMod M)) (ho : Odd M)
    (m q r : ℝ) (hrg : Reg M S r ε)
    (hwr : w ≤ r) (hrv : r ≤ v)
    (hl : (ball M S r).image dbDbl ⊆ W)
    (hu : W ⊆ (ball M S ((1+thin S ε/2)*r)).image dbDbl)
    (hlo : exp (-1000*(1+L)^2) ≤ q)
    (h : DBPopular A W m q)
    {β : ℝ} (hm : m = β*A.card) (hlL : 0 ≤ L)
    (hb : 0.98*exp (-L) ≤ β) (hb1 : β ≤ 1) (ha : A.Nonempty)
    (Z : Finset (ZMod M)) (hz : Z.Nonempty) (hsize : Z.card*(β^2/2) ≤ β*A.card)
    (hs : ∀ x ∈ W, ∀ z, x+z ∈ A → z ∈ Z) :
    ∃ (δ : ℝ) (X : Finset (ZMod M)) (S' : Finset ℕ) (r : ℝ),
      β ≤ δ ∧ Cap A X (δ*A.card) ∧ X.Nonempty ∧ S'.card ≤ S.card ∧ w ≤ r ∧ r ≤ v ∧ Reg M S' r ε ∧
      (∀ x ∈ X, x ∈ ball M S' ((1+thin S' ε/2)*r)) ∧
      exp (-2000*(1+L)^2) * (ball M S' r).card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*(δ*A.card) then (1:ℝ) else 0) < (X.card:ℝ)^2 := by
  rw [hm] at h
  obtain ⟨V,hv,hv',hlv,hpop⟩ := h
  have hh0 : DBPopular A W (β*A.card) (exp (-1000*(1+L)^2)) :=
    ⟨V,hv,hv',(mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg _)).trans hlv,hpop⟩
  obtain ⟨δ,X,hδ,hx,hx',hcard,hcap,hpop'⟩ := resift A W Z hlL hb hb1 ha hz hsize hs hh0
  obtain ⟨T,ht,ht'⟩ := dbLift ho S
  refine ⟨δ,X,T,r,hδ,hcap,hx',ht.le,hwr,hrv,dbReg ho ht ht' hrg,?_,?_,hpop'⟩
  · have hh : thin T ε = thin S ε := by simp [thin,ht]
    rw [hh]
    intro x h
    rw [ht']
    exact hu (hx h)
  · rw [ht']
    have hh : (((ball M S r).image dbDbl).card:ℝ) ≤ W.card := by
      exact_mod_cast card_le_card hl
    exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans hcard

theorem popularCap (A : Finset (ZMod M)) (hf : Free3 A) (ho : Odd M)
    (S : Finset ℕ) (u v w ε L : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : 0 < ε) (he1 : ε ≤ 1) (hl : 0 ≤ L)
    (h1 : Reg M S u ε) (h2 : Reg M S v ε) (h3 : Reg M S w ε)
    (h12 : 100*v ≤ thin S ε*u) (h23 : 100*w ≤ thin S ε*v)
    (hβ : 0.98*exp (-L) ≤ den A (ball M S u) 0)
    (ha : 0.98*exp (-L) ≤ den A (ball M S v) 0)
    (hep : ε = exp (-L)/10^6)
    (hm : 100 ≤ den A (ball M S u) 0 * (cut A (ball M S u) 0).card) :
    ∃ (δ : ℝ) (X : Finset (ZMod M)) (S' : Finset ℕ) (r : ℝ),
      den A (ball M S u) 0 ≤ δ ∧ Cap (cut A (ball M S u) 0) X (δ*(cut A (ball M S u) 0).card) ∧
      X.Nonempty ∧ S'.card ≤ S.card ∧ w ≤ r ∧ r ≤ v ∧ Reg M S' r ε ∧
      (∀ x ∈ X, x ∈ ball M S' ((1+thin S' ε/2)*r)) ∧
      exp (-2000*(1+L)^2) * (ball M S' r).card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if corr (cut A (ball M S u) 0) (x-y) <
        1.2*(δ * (cut A (ball M S u) 0).card) then (1:ℝ) else 0) < (X.card:ℝ)^2 := by
  let p := 2*⌈100*(1+L)⌉₊
  have hp : Even p := even_two_mul _
  have hp' : 200 ≤ p := by
    have hh : (100:ℝ) ≤ (⌈100*(1+L)⌉₊:ℝ) :=
      le_trans (by linarith) (Nat.le_ceil _)
    have h : 100 ≤ ⌈100*(1+L)⌉₊ := by exact_mod_cast hh
    unfold p
    omega
  have hwv : w ≤ v := by
    linarith only [hv,h23,mul_le_mul_of_nonneg_right (thin_le S he1) hv.le]
  have hs (r : ℝ) (hr : 0 < r) :
      (ball M S r).image dbDbl ⊆ (ball M S ((1+thin S ε/2)*r)).image dbDbl :=
    image_mono dbDbl (ball_mono M S (by linarith [mul_pos (thin_pos S he) hr]))
  have h := dbChoose A hf ho hu hv hw he he1 h1 h2 h12 h23 hβ ha hep hm p hp
    (momentScale hl) (junction p hp')
  have hfib := fibreScale hl hβ
  let Z := ball M S ((1+thin S ε)*u)
  have hz : Z.Nonempty := ⟨0,ball_zero S (by have := thin_pos S he; positivity)⟩
  have ht := (dbStats A hu he he1 h1 hβ hep hm).2
  have hn : (cut A (ball M S u) 0).Nonempty := by
    by_contra he'
    norm_num [not_nonempty_iff_eq_empty.mp he'] at hm
  have support (x : ZMod M) (hx : x ∈ ball M S (4*v)) (z)
      (hz' : x+z ∈ cut A (ball M S u) 0) : z ∈ Z := by
    have hh := (dbSupport h12 hv x hx _ (mem_filter.mp hz').1).1
    rwa [add_sub_cancel_left] at hh
  rcases h with h | h
  · exact packageCap _ _ ho _ _ _ h2 hwv le_rfl (hs v hv) (by rfl) hfib h
      rfl hl hβ (den_le_one _ _ _) hn Z hz ht
      (fun x hx => support x (dbContain hv he he1 le_rfl x hx))
  · exact packageCap _ _ ho _ _ _ h3 le_rfl hwv (by rfl) (hs w hw) hfib h
      rfl hl hβ (den_le_one _ _ _) hn Z hz ht
      (fun x hx => support x (dbContain hv he he1 hwv x (hs w hw hx)))

end
end Erdos142.Seven
