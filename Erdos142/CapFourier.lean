module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.ReSift
public import Erdos142.RelativeFour

@[expose] public section
open Real Finset
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2600000

open CF
open scoped ComplexConjugate

variable {M : ℕ} [NeZero M]

lemma actualParseval (A X : Finset (ZMod M)) :
    ∑ a : ZMod M, ‖coeff A a‖^2 * ‖coeff X a‖^2 =
      (M:ℝ)*(∑ x ∈ X, ∑ y ∈ X, corr A (x-y)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sum]
  simp_rw [Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum,CF.fourier]
  rw [sum_comm]
  have sw (y : ZMod M) :
      (∑ x ∈ X, ∑ a : ZMod M, (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a (x-y)) =
      ∑ a : ZMod M, ∑ x ∈ X, (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a (x-y) := sum_comm
  simp_rw [sw]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [← mul_sum,Complex.ofReal_mul]
  congr 1
  rw [sum_comm]
  simpa only [add_zero,phase_zero,mul_one,coeff] using
    (double_phase X (fun x => x) a 0).symm

lemma flatCap (A X T : Finset (ZMod M)) (b : ZMod M) (k : ℕ) (β : ℝ)
    (ht : T.Nonempty) (hb : 0 ≤ β) (hk : k = 10) (hc : Cap A X (β*A.card))
    (hf : ∀ a, large T a → gap a b ≤ 1/100000) :
    (M:ℝ)*energy A X T k 0 - (M:ℝ)*energy A X T k b ≤
      (β/50)*scale M X T k*A.card := by
  let W := fun a => ‖coeff A a‖^2*‖coeff X a‖^2*(T.card:ℝ)^(2*k)
  let t := fun a => ‖coeff T a‖/(T.card:ℝ)
  let f := fun a => (phase a b).re
  have ht0 : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have hw (a : ZMod M) : 0 ≤ W a := by unfold W ; positivity
  have hwt : (∑ a : ZMod M, W a) ≤ 1000*β*scale M X T k*A.card := by
    unfold W
    rw [← sum_mul,actualParseval]
    unfold scale
    unfold Cap at hc
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (Nat.cast_nonneg (α:=ℝ) M)) (show (0:ℝ) ≤ (T.card:ℝ)^(2*k) by positivity)
    linarith
  have hh (a : ZMod M) : |1-f a| ≤ gap a b := by
    simpa [f,gap] using Complex.abs_re_le_norm (1-phase a b)
  have ht1 (a : ZMod M) : 0 ≤ t a ∧ t a ≤ 1 := by
    unfold t
    exact ⟨by positivity, (div_le_one ht0).mpr (coeff_bound T a)⟩
  have hb2 (a : ZMod M) : |1-f a| ≤ 2 := by
    refine (hh a).trans ((norm_sub_le _ _).trans ?_)
    rw [phase_norm,norm_one]
    norm_num
  have hd (a : ZMod M) (h : 1/2 ≤ t a) : |1-f a| ≤ 1/100000 := by
    refine (hh a).trans (hf a ?_)
    unfold t at h
    unfold large
    linarith [(le_div_iff₀ ht0).mp h]
  have hs := smoothBudget univ W t f k (1/100000) (by positivity)
    (fun a _ => hw a) (fun a _ => ht1 a) (fun a _ => hb2 a) (fun a _ => hd a)
  have he (a : ZMod M) : W a*t a^(2*k) = spectral A X T k a := by
    unfold W t spectral
    rw [div_pow]
    field_simp
  rw [energy_eq,energy_eq]
  simp only [phase_zero,Complex.one_re,mul_one]
  simp_rw [he] at hs
  refine (le_abs_self _).trans (hs.trans ?_)
  refine (mul_le_mul_of_nonneg_left hwt (by positivity)).trans ?_
  rw [hk]
  linarith [show 0 ≤ β*scale M X T 10*A.card by unfold scale; positivity]

theorem smoothCap (A X T B : Finset (ZMod M)) (β : ℝ)
    (ht : T.Nonempty) (hB : B.Nonempty) (hb : 0 ≤ β) (hc : Cap A X (β*A.card))
    (havg : AvgHigh A X T 10 (β*A.card))
    (hf : ∀ b ∈ B, ∀ a, large T a → gap a b ≤ 1/100000) :
    ∃ c, 1.16*β < den A B c := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have he := mul_lt_mul_of_pos_left (avg_original A X T _ _ ht havg) hm
  by_contra! h
  apply not_lt.mpr (no_increment A X T B 10 (1.16*β) hB h)
  refine sum_lt_sum_of_nonempty hB fun b hbb => ?_
  have hi := flatCap A X T b 10 β ht hb rfl hc (hf b hbb)
  unfold scale at hi ⊢
  linarith
end
end Erdos142.Seven
