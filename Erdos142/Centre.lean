module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Bohr
public import Erdos142.Deficit

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
lemma den_le_one (A B : Finset (ZMod M)) (c : ZMod M) : den A B c ≤ 1 := by
  by_cases h : B = ∅
  · simp [den,h]
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  apply (div_le_iff₀ hb).mpr
  rw [one_mul]
  exact_mod_cast card_le_card (show cut A B c ⊆ B from filter_subset _ _)

omit [NeZero M] in
lemma den_mul (A B : Finset (ZMod M)) (c : ZMod M) : den A B c * B.card = (cut A B c).card := by
  by_cases h : B = ∅
  · simp [h,cut]
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  exact div_mul_cancel₀ _ hb.ne'

lemma den_shift (A B : Finset (ZMod M)) (x : ZMod M) :
    den (cut A univ x) B 0 = den A B x := by
  simp [den,cut]

lemma den_cut (A B C : Finset (ZMod M)) (x y : ZMod M) :
    den (cut (cut A univ x) B 0) C y ≤ den A C (y+x) := by
  have h : cut (cut (cut A univ x) B 0) C y ⊆ cut A C (y+x) := by
    intro z hz
    simp only [cut,mem_filter,mem_univ,add_zero,add_assoc] at hz ⊢
    exact ⟨hz.1,hz.2.2.2⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

lemma free_cut (A : Finset (ZMod M)) (x : ZMod M) (hf : Free3 A) : Free3 (cut A univ x) := by
  intro a ha b hb c hc he
  have h := hf (a+x) (mem_filter.mp ha).2 (b+x) (mem_filter.mp hb).2 (c+x)
    (mem_filter.mp hc).2 (by
      calc
        _ = a+c+(x+x) := by abel
        _ = b+x+(b+x) := by rw [he] ; abel)
  exact add_right_cancel h

omit [NeZero M] in
lemma centreRow (A W : Finset (ZMod M)) (c y : ZMod M) :
    (cut A W c).card ≤ (W.filter fun t => y+(t+c) ∈ A).card +
      (W.filter fun z => z+ -y ∉ W).card := by
  let E := W.filter fun z => z+ -y ∉ W
  let F := cut A W c
  have hs : F ⊆ (F \ E) ∪ E := by
    intro z hz
    by_cases h : z ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  have ht : (F \ E).image (fun z => z+ -y) ⊆ W.filter (fun t => y+(t+c) ∈ A) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hf,he⟩ := mem_sdiff.mp hz
    obtain ⟨hw,ha⟩ := mem_filter.mp hf
    apply mem_filter.mpr
    refine ⟨Classical.byContradiction fun hn => he (mem_filter.mpr ⟨hw,hn⟩),?_⟩
    rwa [show y+(z+ -y+c) = z+c by abel]
  have hh := card_le_card ht
  rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at hh
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right hh _))

lemma centreAverage (A : Finset (ZMod M)) (c : ZMod M) (S : Finset ℕ) {w u ε α : ℝ}
    (hw : 0 < w) (hu : 0 < u) (he : 0 < ε)
    (hr : Reg M S w ε) (hu' : u ≤ thin S ε*w)
    (ha : α ≤ den A (ball M S w) c) :
    (ball M S w).card*(α-ε) ≤ ∑ t ∈ ball M S w, den A (ball M S u) (t+c) := by
  let W := ball M S w
  let U := ball M S u
  have hBound (y : ZMod M) (hy : y ∈ U) :
      W.card*(α-ε) ≤ ∑ t ∈ W, if y+(t+c) ∈ A then (1:ℝ) else 0 := by
    have hl := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) W.card)
    rw [den_mul] at hl
    have herr := reg_shift hw he hr (ball_neg (ball_mono M S hu' hy))
    have hh : ((cut A W c).card:ℝ) ≤ ((W.filter fun t => y+(t+c) ∈ A).card:ℝ) +
        (W.filter fun z => z+ -y ∉ W).card := by exact_mod_cast centreRow A W c y
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold W at *
    linarith only [hl,herr,hh]
  have hp : (0:ℝ) < U.card := by
    exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨0,ball_zero S hu.le⟩)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _y ∈ U, W.card*(α-ε) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ U, ∑ t ∈ W, if y+(t+c) ∈ A then (1:ℝ) else 0 := sum_le_sum hBound
    _ = _ := by
      rw [sum_comm,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,den_mul]
      rfl

lemma centreSelection (A : Finset (ZMod M)) (c : ZMod M) (S : Finset ℕ) {w u v ε α : ℝ}
    (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) (he : 0 < ε) (hea : 1000*ε ≤ α)
    (hr : Reg M S w ε) (hu' : u ≤ thin S ε*w) (hv' : v ≤ thin S ε*w)
    (ha : α ≤ den A (ball M S w) c)
    (hcap : ∀ x, den A (ball M S u) x ≤ 1.01*α ∧ den A (ball M S v) x ≤ 1.01*α) :
    ∃ x, 0.98*α ≤ den A (ball M S u) x ∧ 0.98*α ≤ den A (ball M S v) x := by
  obtain ⟨t,_,h1,h2⟩ := commonCentre (ball M S w) ⟨0,ball_zero S hw.le⟩
    (fun t => den A (ball M S u) (t+c)) (fun t => den A (ball M S v) (t+c))
    (α-ε) (α-ε) (1.01*α)
    (centreAverage A c S hw hu he hr hu' ha) (centreAverage A c S hw hv he hr hv' ha)
    (fun t _ => hcap (t+c))
  exact ⟨t+c,by linarith only [h1,hea,he],by linarith only [h2,hea,he]⟩

end
end Erdos142

