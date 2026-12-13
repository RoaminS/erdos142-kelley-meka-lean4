module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Sample
public import Erdos142.Fibre
public import Erdos142.Shift

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

theorem manyPairs {α β : Type} (C : Finset α) (Z : Finset β) (hz : Z.Nonempty)
    (B : β → α → Bool) (p : ℕ) (q t L : ℝ) (hq : 0 ≤ q) (ht0 : 0 ≤ t) (hl : 0 < L)
    (mass : (Z.card:ℝ)^p*L + (C.card:ℝ)^2*(q*t^p) ≤
      ∑ x ∈ C, ∑ y ∈ C, overlap Z B x y ^ p) :
    ∃ U ⊆ C, L ≤ (U.card:ℝ)^2 ∧
      q*(∑ x ∈ U, ∑ y ∈ U, if overlap Z B x y < t then (1:ℝ) else 0) < (U.card:ℝ)^2 := by
  let bad := fun x y => if overlap Z B x y < t then (1:ℝ) else 0
  have hn (x : α) (_ : x ∈ C) (y : α) (_ : y ∈ C) : 0 ≤ bad x y := by
    unfold bad
    split <;> norm_num
  apply popularFibre Z hz B p C bad hn q L hq hl
  have point (x y : α) : overlap Z B x y ^ p - q*t^p ≤
      (1-q*bad x y)*overlap Z B x y ^ p := by
    have h : 0 ≤ overlap Z B x y := by
      unfold overlap
      exact sum_nonneg fun _ _ => by split <;> norm_num
    unfold bad
    split
    next ht =>
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h ht.le p) hq
      linarith
    next _ =>
      have := mul_nonneg hq (pow_nonneg ht0 p)
      linarith
  unfold potential
  refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun y _ => point x y)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

theorem rieszMean {α β : Type} (T : Finset α) (C : Finset β) (g : α → β → ℝ)
    (hg : ∀ x ∈ T, ∀ i ∈ C, |g x i| ≤ 1)
    (h : ∀ i ∈ C, (T.card:ℝ)/2 ≤ ∑ x ∈ T, g x i) :
    (T.card:ℝ)*Real.exp (C.card/32) ≤
      ∑ x ∈ T, ∏ i ∈ C, (1+g x i/8) := by
  let L : ℝ := C.card/32
  let s := fun x => ∑ i ∈ C, (g x i/8-1/32)
  have hl : (T.card:ℝ)*L ≤ ∑ x ∈ T, s x := by
    unfold s
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ C, (T.card:ℝ)/32 := by simp [L] ; ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul]
        linarith [h i hi]
  have point (x : α) (hx : x ∈ T) :
      Real.exp L*(s x-L+1) ≤ ∏ i ∈ C, (1+g x i/8) := by
    calc
      _ ≤ Real.exp L * Real.exp (s x-L) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (s x) := by rw [← Real.exp_add,show L+(s x-L)=s x by ring]
      _ ≤ _ := by
        unfold s
        rw [Real.exp_sum]
        have factor (i : β) (hi : i ∈ C) :
            Real.exp (g x i/8-1/32) ≤ 1+g x i/8 := by
          obtain ⟨hl',hu⟩ := abs_le.mp (hg x hx i hi)
          refine le_trans (Real.exp_le_exp.mpr ?_) (betFactor (g x i/8) (by rw [abs_le] ; constructor <;> linarith))
          nlinarith
        have aux (D : Finset β) (hD : D ⊆ C) :
            ∏ i ∈ D, Real.exp (g x i/8-1/32) ≤ ∏ i ∈ D, (1+g x i/8) := by
          classical
          induction D using Finset.induction_on with
          | empty => simp
          | @insert i D hi ih =>
            rw [prod_insert hi,prod_insert hi]
            have a := factor i (hD (mem_insert_self _ _))
            exact mul_le_mul a (ih ((subset_insert _ _).trans hD))
              (prod_nonneg fun _ _ => (Real.exp_pos _).le) ((Real.exp_pos _).le.trans a)
        exact aux C (Subset.refl _)
  apply le_trans _ (sum_le_sum point)
  rw [← mul_sum,mul_comm (T.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith

theorem powerSplit (v o m δ : ℝ) (p : ℕ) (ho : 0 ≤ o) (hm : 0 ≤ m) (hd : 0 ≤ δ)
    (h : |v| ≤ o+δ*m) :
    v^p ≤ (1+δ)^p*(o^p+m^p) := by
  apply (le_abs_self (v^p)).trans
  rw [abs_pow]
  rcases le_total m o with hmo|hom
  · have hh : |v| ≤ (1+δ)*o := by nlinarith
    apply (pow_le_pow_left₀ (abs_nonneg _) hh p).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hm p)) (by positivity)
  · have hh : |v| ≤ (1+δ)*m := by linarith
    apply (pow_le_pow_left₀ (abs_nonneg _) hh p).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ho p)) (by positivity)

theorem gramToFibre {α β γ : Type} (C : Finset α) (Z : Finset β) (hz : Z.Nonempty)
    (B : β → α → Bool) (I : Finset γ) (F : α → γ → ℝ)
    (p j : ℕ) (hj : j ≤ p) (m δ q t L : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ δ) (hq : 0 ≤ q) (ht : 0 ≤ t) (hl : 0 < L)
    (edge : ∀ x ∈ C, ∀ y ∈ C, |m*((∑ i ∈ I, F x i * F y i)+1)| ≤ overlap Z B x y+δ*m)
    (high : (1+δ)^p * ((Z.card:ℝ)^p*L + (C.card:ℝ)^2*(q*t^p) + (C.card:ℝ)^2*m^p)
      ≤ m^p*((Nat.choose p j:ℝ)*gram C C I F F (fun _ => 1) (fun _ => 1) j)) :
    ∃ U ⊆ C, L ≤ (U.card:ℝ)^2 ∧
      q*(∑ x ∈ U, ∑ y ∈ U, if overlap Z B x y < t then (1:ℝ) else 0) < (U.card:ℝ)^2 := by
  apply manyPairs C Z hz B p q t L hq ht hl
  have hh := high.trans (mul_le_mul_of_nonneg_left
    (shiftMoment C I F p j hj) (pow_nonneg hm p))
  have top : m^p * (∑ x ∈ C, ∑ y ∈ C, ((∑ i ∈ I, F x i * F y i)+1)^p) ≤
      (1+δ)^p * (∑ x ∈ C, ∑ y ∈ C, (overlap Z B x y ^ p + m^p)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun y hy => ?_
    have ho : 0 ≤ overlap Z B x y := by
      unfold overlap
      exact sum_nonneg fun _ _ => by split <;> norm_num
    rw [← mul_pow]
    exact powerSplit _ _ _ _ p ho hm hd (edge x hx y hy)
  have he := le_of_mul_le_mul_left (hh.trans top) (by positivity : 0 < (1+δ)^p)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  linarith
end
end Erdos142
