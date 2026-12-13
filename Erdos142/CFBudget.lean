module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CFParseval

@[expose] public section
open Finset
open scoped ComplexConjugate
namespace Erdos142.CF
noncomputable section

variable {M : ℕ} [NeZero M]

open Real

lemma power_small {L β : ℝ} (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β) :
    2*(1/2:ℝ)^(2*steps L) ≤ β/100 := by
  have he : (1/2:ℝ)^2 ≤ exp (-1) := by
    rw [exp_neg]
    have h := Real.exp_one_lt_d9
    rw [← one_div,le_div_iff₀ (exp_pos _)]
    linarith
  have h2 : (2:ℝ)^10 ≤ exp 10 := by
    have hu : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have hh := pow_le_pow_left₀ (by norm_num) hu 10
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  have h3 : exp (-10) ≤ 1/1024 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h2 ; exact h2)
  have hk : 10*(1+L) ≤ steps L := Nat.le_ceil _
  have ht : (1/2:ℝ)^(2*steps L) ≤ exp (-10)*exp (-L) := by
    rw [pow_mul,← Real.exp_add]
    refine (pow_le_pow_left₀ (by norm_num) he (steps L)).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  linarith [mul_le_mul_of_nonneg_right h3 (exp_pos (-L)).le,exp_pos (-L)]

def scale (M : ℕ) [NeZero M] (X T : Finset (ZMod M)) (k : ℕ) :=
  (M:ℝ)*(X.card:ℝ)^2*(T.card:ℝ)^(2*k)

lemma flat_energy (A X T : Finset (ZMod M)) (b : ZMod M) (k : ℕ) (β : ℝ)
    (ht : T.Nonempty) (hb : 0 ≤ β) (hp : 2*(1/2:ℝ)^(2*k) ≤ β/100)
    (hf : ∀ a, large T a → gap a b ≤ β/100) :
    (M:ℝ)*energy A X T k 0 - (M:ℝ)*energy A X T k b ≤
      (β/50)*scale M X T k*A.card := by
  let W := fun a => ‖coeff A a‖^2*‖coeff X a‖^2*(T.card:ℝ)^(2*k)
  let t := fun a => ‖coeff T a‖/(T.card:ℝ)
  let f := fun a => (phase a b).re
  have ht0 : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have hw (a : ZMod M) : 0 ≤ W a := by unfold W ; positivity
  have hwt : (∑ a : ZMod M, W a) ≤ scale M X T k*A.card := by
    calc
      _ ≤ ∑ a : ZMod M, ‖coeff A a‖^2*(X.card:ℝ)^2*(T.card:ℝ)^(2*k) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (coeff_bound X a) 2) (sq_nonneg _)) (by positivity)
      _ = _ := by
        rw [← sum_mul,← sum_mul,parseval]
        unfold scale
        ring
  have hh (a : ZMod M) : |1-f a| ≤ gap a b := by
    simpa [f,gap] using Complex.abs_re_le_norm (1-phase a b)
  have ht1 (a : ZMod M) : 0 ≤ t a ∧ t a ≤ 1 := by
    unfold t
    exact ⟨by positivity, (div_le_one ht0).mpr (coeff_bound T a)⟩
  have hb2 (a : ZMod M) : |1-f a| ≤ 2 := by
    refine (hh a).trans ((norm_sub_le _ _).trans ?_)
    rw [phase_norm,norm_one]
    norm_num
  have hd (a : ZMod M) (h : 1/2 ≤ t a) : |1-f a| ≤ β/100 := by
    refine (hh a).trans (hf a ?_)
    unfold t at h
    unfold large
    linarith [(le_div_iff₀ ht0).mp h]
  have hs := smoothBudget univ W t f k (β/100) (by positivity)
    (fun a _ => hw a) (fun a _ => ht1 a) (fun a _ => hb2 a) (fun a _ => hd a)
  have he (a : ZMod M) : W a*t a^(2*k) = spectral A X T k a := by
    unfold W t spectral
    rw [div_pow]
    field_simp
  rw [energy_eq,energy_eq]
  simp only [phase_zero,Complex.one_re,mul_one]
  simp_rw [he] at hs
  refine (le_abs_self _).trans (hs.trans ?_)
  rw [mul_assoc (β/50)]
  exact mul_le_mul (by linarith) hwt (sum_nonneg fun a _ => hw a) (by positivity)

omit [NeZero M] in
lemma sum_corr (A B : Finset (ZMod M)) (s : ZMod M) :
    ∑ b ∈ B, corr A (s+b) = ∑ x ∈ A, ((cut A B (x+s)).card:ℝ) := by
  have hc (X : Finset (ZMod M)) (y : ZMod M) :
      ((cut A X y).card:ℝ) = ∑ z ∈ X, if z+y ∈ A then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [cut]
  simp_rw [corr,hc]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun b _ => by rw [show x+(s+b) = b+(x+s) by abel]

lemma no_increment (A X T B : Finset (ZMod M)) (k : ℕ) (γ : ℝ)
    (hB : B.Nonempty) (h : ∀ c, den A B c ≤ γ) :
    ∑ b ∈ B, (M:ℝ)*energy A X T k b ≤
      ∑ _b ∈ B, γ*scale M X T k*A.card := by
  have hB0 : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  have hi (s : ZMod M) : ∑ b ∈ B, corr A (s+b) ≤ A.card*(γ*B.card) := by
    rw [sum_corr]
    exact (sum_le_sum (s:=A) fun x _ => (div_le_iff₀ hB0).mp (h (x+s))).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  have hj (u : Cloud X T k) : ∑ b ∈ B, ∑ v : Cloud X T k, corr A (loc u-loc v+b) ≤
      ∑ _v : Cloud X T k, A.card*(γ*B.card) := by
    rw [sum_comm]
    exact sum_le_sum fun v _ => hi (loc u-loc v)
  unfold energy
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hj u) (Nat.cast_nonneg M)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,cloudCard,scale,Nat.cast_mul,Nat.cast_pow,
    mul_comm 2 k,pow_mul]
  ring

theorem smooth (A X T B : Finset (ZMod M)) (L β : ℝ)
    (ht : T.Nonempty) (hB : B.Nonempty) (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β)
    (havg : AvgHigh A X T (steps L) (β*A.card))
    (hf : ∀ b ∈ B, ∀ a, large T a → gap a b ≤ β/100) :
    ∃ c, 1.16*β < den A B c := by
  have hp := power_small hl hb
  have hb0 : 0 ≤ β := le_trans (by positivity) hb
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have he := mul_lt_mul_of_pos_left (avg_original A X T _ _ ht havg) hm
  by_contra! h
  apply not_lt.mpr (no_increment A X T B (steps L) (1.16*β) hB h)
  refine sum_lt_sum_of_nonempty hB fun b hbb => ?_
  have hi := flat_energy A X T b _ β ht hb0 hp (hf b hbb)
  unfold scale at hi ⊢
  linarith
end
end Erdos142.CF

