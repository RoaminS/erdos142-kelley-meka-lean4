module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Basis

@[expose] public section
open Finset
open scoped ComplexConjugate
namespace Erdos142.CF
noncomputable section

variable {M : ℕ} [NeZero M]

def phase (a x : ZMod M) : ℂ :=
  Complex.exp ((↑(a*x).val / (M:ℂ)) * (2 * Real.pi * Complex.I))

omit [NeZero M] in
lemma phase_symm (a x : ZMod M) : phase a x = phase x a := by
  simp only [phase,mul_comm a]

omit [NeZero M] in
@[simp] lemma phase_zero (a : ZMod M) : phase a 0 = 1 := by simp [phase]

omit [NeZero M] in
@[simp] lemma zero_phase (a : ZMod M) : phase 0 a = 1 := by simp [phase]

@[simp] lemma phase_norm (a x : ZMod M) : ‖phase a x‖ = 1 := by
  have h : (↑(a*x).val / (M:ℂ)) * (2 * Real.pi * Complex.I) =
      (((((a*x).val : ℝ) / M)*(2*Real.pi) : ℝ):ℂ)*Complex.I := by push_cast ; ring
  rw [phase,h,Complex.norm_exp]
  simp

lemma phase_add (a x y : ZMod M) : phase a (x+y) = phase a x * phase a y := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h : (a*(x+y)).val = ((a*x).val+(a*y).val)%M := by
    have e : (((a*x).val+(a*y).val:ℕ) : ZMod M) = a*(x+y) := by
      simp [mul_add]
    rw [← e,ZMod.val_natCast]
  let q := ((a*x).val+(a*y).val)/M
  have hq : (a*(x+y)).val + M*q = (a*x).val+(a*y).val := by
    rw [h]
    exact Nat.mod_add_div _ _
  have hq' : ((a*(x+y)).val:ℂ) + (M:ℂ)*q = (↑(a*x).val:ℂ)+(↑(a*y).val:ℂ) := by
    exact_mod_cast hq
  let c : ℂ := 2 * Real.pi * Complex.I
  have hh : (↑(a*x).val / (M:ℂ))*c+(↑(a*y).val/(M:ℂ))*c =
      (↑(a*(x+y)).val/(M:ℂ))*c + q*c := by
    rw [← add_mul,← add_div,← hq']
    field_simp
  have hper : Complex.exp (q*c) = 1 := by
    rw [Complex.exp_nat_mul]
    simp [c,Complex.exp_two_pi_mul_I]
  unfold phase
  rw [← Complex.exp_add,hh,Complex.exp_add,hper,mul_one]

lemma phase_add_left (a b x : ZMod M) : phase (a+b) x = phase a x * phase b x := by
  rw [phase_symm,phase_add,phase_symm x a,phase_symm x b]

lemma phase_neg (a x : ZMod M) : phase a (-x) = conj (phase a x) := by
  have hn : phase a x ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hn
  rw [← phase_add,add_neg_cancel,phase_zero,Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq]

lemma phase_sub (a x y : ZMod M) :
    phase a (x-y) = phase a x * conj (phase a y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma phase_sub_left (a b x : ZMod M) :
    phase (a-b) x = phase a x * conj (phase b x) := by
  rw [phase_symm,phase_sub,phase_symm x a,phase_symm x b]

lemma phase_sum {ι : Type} (a : ZMod M) (s : Finset ι) (f : ι → ZMod M) :
    phase a (∑ i ∈ s, f i) = ∏ i ∈ s, phase a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

lemma phase_one_ne {a : ZMod M} (ha : a ≠ 0) : phase a 1 ≠ 1 := by
  intro h
  rw [phase,mul_one] at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have hp : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
    have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
  have e : (a.val:ℂ)/(M:ℂ) = (k:ℂ) := mul_right_cancel₀ hp (by linear_combination hk)
  have he : (a.val:ℝ)/(M:ℝ) = k := by
    apply Complex.ofReal_injective
    push_cast
    exact e
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hlt : (a.val:ℝ) < M := by exact_mod_cast a.val_lt
  have hv : a.val ≠ 0 := by
    intro hz
    apply ha
    rw [← ZMod.natCast_zmod_val a,hz,Nat.cast_zero]
  have h1 : (0:ℝ) < k := by rw [← he] ; positivity
  have h2 : (k:ℝ) < 1 := by rw [← he,div_lt_iff₀ hm,one_mul] ; exact hlt
  have : (0:ℤ) < k := by exact_mod_cast h1
  have : k < (1:ℤ) := by exact_mod_cast h2
  omega

lemma orth (a : ZMod M) :
    ∑ x : ZMod M, phase a x = if a = 0 then (M:ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha,ZMod.card]
  rw [ite_eq_right ha]
  have h : (∑ x : ZMod M, phase a x) * phase a 1 = ∑ x : ZMod M, phase a x := by
    rw [sum_mul]
    simp_rw [← phase_add]
    exact Equiv.sum_comp (Equiv.addRight 1) (phase a)
  exact (mul_eq_zero.mp (show (∑ x : ZMod M, phase a x)*(phase a 1-1) = 0 by
    rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr (phase_one_ne ha))

def coeff (S : Finset (ZMod M)) (a : ZMod M) := ∑ x ∈ S, phase a x

lemma coeff_bound (S : Finset (ZMod M)) (a : ZMod M) : ‖coeff S a‖ ≤ S.card := by
  unfold coeff
  simpa using norm_sum_le S (phase a)

def large (S : Finset (ZMod M)) (a : ZMod M) := (S.card:ℝ)/2 ≤ ‖coeff S a‖

lemma words (S : Finset (ZMod M)) (n : ℕ) (a : ZMod M) :
    (∑ w : Fin n → ↥S, phase a (∑ i, (w i : ZMod M))) = coeff S a ^ n := by
  have h : (∏ _i : Fin n, ∑ x : ↥S, phase a (x : ZMod M)) =
      ∑ w : Fin n → ↥S, ∏ i, phase a (w i : ZMod M) := by
    exact Fintype.prod_sum (fun (_ : Fin n) (x : ↥S) => phase a (x : ZMod M))
  simp_rw [phase_sum]
  rw [← h]
  simp [coeff,sum_attach]
end
end Erdos142.CF

