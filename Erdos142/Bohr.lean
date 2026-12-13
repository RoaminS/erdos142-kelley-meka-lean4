module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Basis
public import Erdos142.Glue

@[expose] public section
open Finset Real
namespace Erdos142
noncomputable section
set_option maxHeartbeats 1500000
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v ε : ℝ} {x y : ZMod M}

omit [NeZero M] in
lemma cast_small (z : ℕ) (hz : z < M) : (z : ZMod M).val = z := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hz]

lemma residue_inj (M : ℕ) [NeZero M] :
    Set.InjOn (fun i : ℕ => (i : ZMod M)) (↑(Icc 1 M) : Set ℕ) := by
  intro i hi j hj h
  have ha := mem_Icc.mp hi
  have hb := mem_Icc.mp hj
  have e := congrArg ZMod.val h
  simp only [ZMod.val_natCast] at e
  rcases Nat.eq_or_lt_of_le ha.2 with he|he <;>
    rcases Nat.eq_or_lt_of_le hb.2 with he'|he'
  · omega
  · rw [he,Nat.mod_self,Nat.mod_eq_of_lt he'] at e
    omega
  · rw [he',Nat.mod_self,Nat.mod_eq_of_lt he] at e
    omega
  · rwa [Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt he'] at e

lemma liftAP {A : Finset ℕ} (hf : (A : Set ℕ).IsAPOfLengthFree 3)
    {i j k : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (e : i+k=j+j) (lt : i < j) : False := by
  let T : Finset ℕ := {i,j,k}
  have sub : (T : Set ℕ) ⊆ A := by
    intro x hx
    simp [T] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have ha : (T : Set ℕ).IsAPOfLengthWith 3 i (j-i) := by
    constructor
    · have hcard : T.card = 3 := by
        simp [T,show i ≠ j by omega,show i ≠ k by omega,show j ≠ k by omega]
      simp [ENat.card_eq_coe_fintype_card,hcard]
    · ext x
      simp only [mem_coe,T,mem_insert,mem_singleton,Set.mem_ofPred_eq]
      constructor
      · rintro (rfl|rfl|rfl)
        · exact ⟨0,by norm_num,by simp⟩
        · exact ⟨1,by norm_num,by simp ; omega⟩
        · exact ⟨2,by norm_num,by simp ; omega⟩
      · rintro ⟨n,hn,rfl⟩
        have h : n < 3 := by exact_mod_cast hn
        interval_cases n <;> simp <;> omega
  have := hf T sub ⟨i,j-i,ha⟩
  norm_num at this

theorem embed {N : ℕ} {A : Finset ℕ} (ha : A ⊆ Icc 1 N)
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) :
    Free3 (A.image (fun i : ℕ => (i : ZMod (2*N+1)))) := by
  intro x hx y hy z hz h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have := mem_Icc.mp (ha hi)
  have := mem_Icc.mp (ha hj)
  have := mem_Icc.mp (ha hk)
  rw [← Nat.cast_add,← Nat.cast_add] at h
  have e := congrArg ZMod.val h
  rw [cast_small _ (by omega),cast_small _ (by omega)] at e
  rcases lt_trichotomy i j with l|l|l
  · exact (liftAP hf hi hj hk e l).elim
  · rw [l]
  · exact (liftAP hf hk hj hi (by omega) (by omega)).elim

lemma ball_zero (S : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) : (0 : ZMod M) ∈ ball M S w := by
  simp [ball, mul_nonneg hw (Nat.cast_nonneg M : (0:ℝ) ≤ M)]

lemma ball_mono (M : ℕ) [NeZero M] (S : Finset ℕ) {u v : ℝ} (h : u ≤ v) :
    ball M S u ⊆ ball M S v := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun a ha => ((mem_filter.mp hx).2 a ha).trans
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg M))⟩

lemma ball_neg (h : x ∈ ball M S u) : -x ∈ ball M S u := by
  refine mem_filter.mpr ⟨mem_univ _,fun a ha => ?_⟩
  simpa only [mul_neg,neg_neg,min_comm] using (mem_filter.mp h).2 a ha

lemma small_iff (z : ZMod M) (r : ℝ) :
    ((min z.val (-z).val : ℕ) : ℝ) ≤ r ↔
      ∃ k : ℤ, (k : ZMod M) = z ∧ |(k:ℝ)| ≤ r := by
  constructor
  · intro h
    rcases le_total z.val (-z).val with l|l
    · rw [min_eq_left l] at h
      exact ⟨z.val,by simp,by simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]; exact h⟩
    · rw [min_eq_right l] at h
      exact ⟨-((-z).val:ℤ),by simp,by simp only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]; exact h⟩
  · rintro ⟨k,rfl,hk⟩
    cases k with
    | ofNat n =>
      have hv : ((n:ZMod M).val:ℝ) ≤ n := by
        rw [ZMod.val_natCast]
        exact_mod_cast Nat.mod_le n M
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_min] at *
      exact (min_le_left _ _).trans (hv.trans (by simpa using hk))
    | negSucc n =>
      have hv : (((n+1:ℕ):ZMod M).val:ℝ) ≤ ((n+1:ℕ):ℝ) := by
        rw [ZMod.val_natCast]
        exact_mod_cast Nat.mod_le _ _
      simp only [Int.negSucc_eq,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,neg_neg,Nat.cast_min]
      rw [Nat.cast_add,Nat.cast_one] at hv
      exact (min_le_right _ _).trans (hv.trans (by
        simp only [Int.negSucc_eq,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_neg] at hk
        rw [Nat.cast_add,Nat.cast_one]
        exact (le_abs_self _).trans hk))

lemma ball_add (hx : x ∈ ball M S u) (hy : y ∈ ball M S v) : x+y ∈ ball M S (u+v) := by
  refine mem_filter.mpr ⟨mem_univ _,fun a ha => ?_⟩
  obtain ⟨i,hi,ih⟩ := (small_iff _ _).mp ((mem_filter.mp hx).2 a ha)
  obtain ⟨j,hj,jh⟩ := (small_iff _ _).mp ((mem_filter.mp hy).2 a ha)
  refine (small_iff _ _).mpr ⟨i+j,by rw [Int.cast_add,hi,hj,mul_add],?_⟩
  rw [Int.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ih jh)

lemma ball_sub (hx : x ∈ ball M S u) (hy : y ∈ ball M S v) : x-y ∈ ball M S (u+v) := by
  rw [sub_eq_add_neg]
  exact ball_add hx (ball_neg hy)

lemma thin_pos (S : Finset ℕ) (he : 0 < ε) : 0 < thin S ε := by unfold thin ; positivity
lemma thin_le (S : Finset ℕ) (he : ε ≤ 1) : thin S ε ≤ 1/100 := by
  unfold thin
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) S.card]


lemma reg_large (hu : 0 < u) (he : 0 < ε) (hr : Reg M S u ε) :
    ((ball M S ((1+thin S ε)*u)).card:ℝ) ≤ (1+ε)*(ball M S u).card := by
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast card_le_card (ball_mono M S (show (1-thin S ε)*u ≤ u by
    nlinarith [thin_pos S he]))

lemma reg_shift (hu : 0 < u) (he : 0 < ε) (hr : Reg M S u ε)
    (hx : x ∈ ball M S (thin S ε*u)) :
    (((ball M S u).filter fun z => z+x ∉ ball M S u).card:ℝ) ≤ ε*(ball M S u).card := by
  have hh := thin_pos S he
  let B := ball M S u
  let C := ball M S ((1-thin S ε)*u)
  have hc : C ⊆ B := ball_mono _ _ (by nlinarith)
  have hb : B ⊆ ball M S ((1+thin S ε)*u) := ball_mono _ _ (by nlinarith)
  have h : B.filter (fun z => z+x ∉ B) ⊆ B \ C := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hz,fun hm => hn ?_⟩
    exact ball_mono M S (by linarith) (ball_add hm hx)
  have hp : (B.card:ℝ) ≤ (1+ε)*C.card :=
    le_trans (by exact_mod_cast card_le_card hb) hr
  have hl : (C.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card hc
  refine le_trans (by exact_mod_cast card_le_card h : _ ≤ ((B \ C).card:ℝ)) ?_
  rw [card_sdiff_of_subset hc,Nat.cast_sub (card_le_card hc)]
  change _ ≤ ε*B.card
  nlinarith

end
end Erdos142

