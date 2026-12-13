module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Bohr

@[expose] public section
open Finset Real
namespace Erdos142
noncomputable section
set_option maxHeartbeats 1500000
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v ε : ℝ} {x y : ZMod M}

lemma packing (D : Finset (ZMod M)) (S : Finset ℕ) {w : ℝ} (hw : 0 < w)
    (t : ℝ) (K : ℕ) (hK : 0 < K)
    (hlift : ∀ x ∈ D, ∀ a ∈ S, ∃ z : ℤ, (z : ZMod M) = a*x ∧ t ≤ (z:ℝ) ∧
      (z:ℝ) < t+K*(w*M)) : D.card ≤ K^S.card * (ball M S w).card := by
  classical
  choose! z hz using hlift
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp : 0 < w*M := by positivity
  let q (x : ZMod M) (a : ℕ) := ((z x a:ℝ)-t)/(w*M)
  let f (x : ZMod M) (a : ↥S) : Fin K := ⟨⌊q x a⌋₊ % K, Nat.mod_lt _ hK⟩
  have bounds (x : ZMod M) (hx : x ∈ D) (a : ↥S) :
      ((f x a).val:ℝ)*(w*M) ≤ (z x a:ℝ)-t ∧
      (z x a:ℝ)-t < (((f x a).val:ℝ)+1)*(w*M) := by
    obtain ⟨_,hl,hu⟩ := hz x hx a a.property
    have hq : 0 ≤ q x a := div_nonneg (sub_nonneg.mpr hl) hp.le
    have hc : ⌊q x a⌋₊ < K := by
      have hh := (Nat.floor_le hq).trans_lt ((div_lt_iff₀ hp).mpr
        (show (z x a:ℝ)-t < (K:ℝ)*(w*M) by linarith))
      exact_mod_cast hh
    simp only [f,Nat.mod_eq_of_lt hc]
    exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le hq),
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (q x a))⟩
  obtain ⟨b,_,h⟩ := largeFibre D (univ : Finset (↥S → Fin K))
    ⟨fun _ => ⟨0,hK⟩,mem_univ _⟩ f (fun _ _ => mem_univ _)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  rcases (D.filter fun x => f x = b).eq_empty_or_nonempty with h0|⟨y,hy⟩
  · rw [h0,card_empty]; exact Nat.zero_le _
  obtain ⟨hy,fy⟩ := mem_filter.mp hy
  refine card_le_card_of_injOn (fun x => x-y) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
  intro x hx
  obtain ⟨hx,fx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _, fun a ha => (small_iff _ _).mpr ?_⟩
  refine ⟨z x a-z y a,by rw [Int.cast_sub,(hz x hx a ha).1,(hz y hy a ha).1,mul_sub],?_⟩
  have bx := bounds x hx ⟨a,ha⟩
  have by' := bounds y hy ⟨a,ha⟩
  rw [fx] at bx
  rw [fy] at by'
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith

lemma volume (M : ℕ) [NeZero M] (S : Finset ℕ) {w : ℝ} (hw : 0 < w) (h1 : w ≤ 1) :
    (M:ℝ)*(w/2)^S.card ≤ (ball M S w).card := by
  let K := ⌈1/w⌉₊
  have hk : 1/w ≤ (K:ℝ) := Nat.le_ceil _
  have kp : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hc : (K:ℝ)*w ≤ 2 := by
    have := (lt_div_iff₀ hw).mp (show (K:ℝ) < 2/w by
      apply lt_of_lt_of_le (Nat.ceil_lt_add_one (show 0 ≤ 1/w by positivity))
      field_simp
      linarith)
    exact this.le
  have h : M ≤ K^S.card * (ball M S w).card := by
    conv_lhs => rw [← ZMod.card M,← card_univ]
    apply packing _ _ hw 0 K kp
    intro x _ a _
    refine ⟨((a:ZMod M)*x).val,by simp,by positivity,?_⟩
    rw [zero_add,← mul_assoc]
    have h' : ((((a:ZMod M)*x).val):ℝ) < M := by exact_mod_cast ZMod.val_lt _
    exact h'.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg M) ((div_le_iff₀ hw).mp hk))
  have hc' : (M:ℝ) ≤ (K:ℝ)^S.card * (ball M S w).card := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (w/2)^S.card)).trans ?_
  rw [mul_right_comm,← mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by linarith))

lemma doubling (M : ℕ) [NeZero M] (S : Finset ℕ) {w : ℝ} (hw : 0 < w) :
    ((ball M S (2*w)).card:ℝ) ≤ 5^S.card * (ball M S w).card := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp := mul_pos hw hm
  have hc : (ball M S (2*w)).card ≤ 5^S.card * (ball M S w).card := by
    apply packing _ _ hw (-2*w*M) 5 (by decide)
    intro x hx a ha
    obtain ⟨z,hz,h⟩ := (small_iff _ _).mp ((mem_filter.mp hx).2 a ha)
    rw [abs_le] at h
    refine ⟨z,hz,by linarith,?_⟩
    push_cast
    linarith
  exact_mod_cast hc

end
end Erdos142

