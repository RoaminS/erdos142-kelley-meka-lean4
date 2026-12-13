module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Bohr

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

variable {M : ℕ}

lemma window_val (a x c : ℕ) (hc : c ≤ M) :
    a*(x+M-c)%M = ((a:ZMod M)*((x:ZMod M)-c)).val := by
  rw [← ZMod.val_natCast,Nat.cast_mul,Nat.cast_sub (by omega : c ≤ x+M),
    Nat.cast_add,ZMod.natCast_self,add_zero]

lemma window_mem {N c : ℕ} (hc : c ≤ 2*N+1) (S : Finset ℕ) (u : ℝ)
    {x : ℕ} (hx : x ∈ Icc 1 (2*N+1)) :
    x ∈ window N c S u ↔ (x:ZMod (2*N+1))-c ∈ ball (2*N+1) S u := by
  simp only [window,ball,mem_filter,hx,mem_univ,true_and]
  have hx' := (mem_Icc.mp hx).2
  simp only [show x+2*N+1=x+(2*N+1) by omega,show c+2*N+1=c+(2*N+1) by omega,
    window_val _ _ c hc,window_val _ _ x hx',← mul_neg,neg_sub]

lemma window_inj (M : ℕ) [NeZero M] (c : ℕ) :
    Set.InjOn (fun i : ℕ => (i : ZMod M)-c) (↑(Icc 1 M) : Set ℕ) := by
  intro i hi j hj h
  exact residue_inj M hi hj (sub_left_inj.mp h)

theorem window_card {N c : ℕ} (hc : c ≤ 2*N+1) (S : Finset ℕ) (u : ℝ) :
    (window N c S u).card = (ball (2*N+1) S u).card := by
  let f := fun i : ℕ => (i : ZMod (2*N+1))-c
  have he : (Icc 1 (2*N+1)).image f = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn (window_inj _ c),ZMod.card]
    simp [Nat.card_Icc]
  have hw : window N c S u ⊆ Icc 1 (2*N+1) := filter_subset _ _
  rw [← card_image_of_injOn (f:=f) ((window_inj _ c).mono (show
    (window N c S u : Set ℕ) ⊆ ↑(Icc 1 (2*N+1)) from hw))]
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (window_mem hc S u (hw hi)).mp hi
  · intro hz
    have hh : z ∈ (Icc 1 (2*N+1)).image f := he.symm ▸ mem_univ z
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨i,(window_mem hc S u hi).mpr hz,rfl⟩

theorem window_cut {N c : ℕ} (hc : c ≤ 2*N+1) (S : Finset ℕ) (u : ℝ)
    {A : Finset ℕ} (ha : A ⊆ Icc 1 N) :
    (A ∩ window N c S u).card =
      (cut (A.image (fun i : ℕ => (i : ZMod (2*N+1)))) (ball (2*N+1) S u) c).card := by
  let f := fun i : ℕ => (i : ZMod (2*N+1))-c
  have hi : A ⊆ Icc 1 (2*N+1) := ha.trans (Icc_subset_Icc le_rfl (by omega))
  have hs : A ∩ window N c S u ⊆ Icc 1 (2*N+1) := fun _ hz => hi (mem_inter.mp hz).1
  rw [← card_image_of_injOn (f:=f) ((window_inj _ c).mono (show
    (↑(A ∩ window N c S u : Finset ℕ) : Set ℕ) ⊆ ↑(Icc 1 (2*N+1)) from hs))]
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    obtain ⟨ha',hw⟩ := mem_inter.mp hi'
    exact mem_filter.mpr ⟨(window_mem hc S u (hi ha')).mp hw,
      mem_image.mpr ⟨i,ha',by simp [f]⟩⟩
  · intro hz
    obtain ⟨hb,hz'⟩ := mem_filter.mp hz
    obtain ⟨i,ha',he⟩ := mem_image.mp hz'
    have h : f i = z := sub_eq_iff_eq_add.mpr he
    rw [← h] at hb
    exact mem_image.mpr ⟨i,mem_inter.mpr ⟨ha',(window_mem hc S u (hi ha')).mpr hb⟩,h⟩

end
end Erdos142
