module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Basis

@[expose] public section
open Finset Real
namespace Erdos142
noncomputable section
set_option maxHeartbeats 1500000

lemma junction (p : ℕ) (hp : 200 ≤ p) :
    (1.01:ℝ)^(2*p)*(2+100*1.2^(2*p)) ≤ (Nat.choose (2*p) p:ℝ)*0.8^p := by
  have hc : (4:ℝ)^p ≤ (2*(p:ℝ)+1)*(Nat.choose (2*p) p:ℝ) := by
    have hc : (4:ℕ)^p ≤ (2*p+1)*Nat.choose (2*p) p := by
      calc
        _ = 2^(2*p) := by rw [pow_mul]; norm_num
        _ = ∑ i ∈ range (2*p+1), (2*p).choose i := (Nat.sum_range_choose _).symm
        _ ≤ ∑ _i ∈ range (2*p+1), (2*p).choose p := sum_le_sum fun i _ => by
          simpa using Nat.choose_le_middle i (2*p)
        _ = _ := by simp
    exact_mod_cast hc
  have hs : 102*(2*(p:ℝ)+1) ≤ 2^p := by
    have h : 20 ≤ p := by omega
    clear hp hc
    induction p, h using Nat.le_induction with
    | base => norm_num
    | succ p h ih =>
      rw [pow_succ]
      push_cast
      have hh : (20:ℝ) ≤ p := by exact_mod_cast h
      linarith
  have h1 : (1:ℝ) ≤ 1.2^(2*p) := one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*p+1 by positivity)
  calc
    _ ≤ (2*(p:ℝ)+1)*(1.01^(2*p)*(102*1.2^(2*p))) := by gcongr; linarith
    _ = 102*(2*(p:ℝ)+1)*(1.01^2*1.2^2)^p := by rw [mul_pow,pow_mul,pow_mul]; ring
    _ ≤ 2^p*(1.01^2*1.2^2)^p := by gcongr
    _ ≤ 4^p*0.8^p := by rw [← mul_pow,← mul_pow (4:ℝ) (0.8:ℝ)]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← mul_assoc]; gcongr

lemma momentScale {L : ℝ} (hl : 0 ≤ L) :
    0.8^(2*⌈100*(1+L)⌉₊) ≤ 0.49*exp (-L)*0.9^(2*⌈100*(1+L)⌉₊) := by
  let n := 2*⌈100*(1+L)⌉₊
  have hn : 200*(1+L) ≤ (n:ℝ) := by
    unfold n
    push_cast
    linarith [Nat.le_ceil (100*(1+L))]
  have h : (0.8:ℝ) ≤ exp (-1/10)*0.9 := by linarith [add_one_le_exp (-1/10)]
  have he : exp (-2:ℝ) ≤ 0.49 := by
    rw [exp_neg]
    exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp 2])
  calc
    _ ≤ (exp (-1/10)*0.9)^n := pow_le_pow_left₀ (by norm_num) h _
    _ = exp ((n:ℝ)*(-1/10))*0.9^n := by rw [mul_pow,exp_nat_mul]
    _ ≤ exp (-2 + -L)*0.9^n := by gcongr; linarith
    _ ≤ 0.49*exp (-L)*0.9^n := by rw [exp_add]; gcongr

lemma fibreScale {L β : ℝ} (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β) :
    exp (-1000*(1+L)^2) ≤ (β^2/2)^(2*⌈100*(1+L)⌉₊) := by
  let n := 2*⌈100*(1+L)⌉₊
  have hn : (n:ℝ) ≤ 202*(1+L) := by
    unfold n
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 100*(1+L) by positivity)]
  have he : exp (-2:ℝ) ≤ 0.48 := by
    rw [exp_neg]
    exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp 2])
  have h : exp (-2 + 2*(-L)) ≤ β^2/2 := by
    rw [exp_add,two_mul,exp_add]
    have h' := pow_le_pow_left₀ (by positivity) hb 2
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (exp (-L)))]
  calc
    _ ≤ exp ((n:ℝ)*(-2 + 2*(-L))) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+L by positivity)]
    _ ≤ (β^2/2)^n := by rw [exp_nat_mul]; gcongr

end
end Erdos142

