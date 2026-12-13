module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.VerbatimDefs

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

open Real Filter Asymptotics
theorem logDecay (a : ℕ → ℕ) (K : ℝ) (hk : 0 < K)
    (bound : ∀ n : ℕ, 2 ≤ n → 0 < a n →
      log n ≤ K*(1+log (((2*n+1:ℕ):ℝ)/a n))^9) :
    (fun n : ℕ => (a n : ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)/log n) := by
  rw [isLittleO_iff]
  intro ε he
  have hlim : Tendsto (fun u : ℝ => u^9 * exp (-u)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε/(3*K*exp 1))))
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually (eventually_gt_atTop (K*B^9))]
    with n hn hbig
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0:ℝ) < n := by linarith
  have hl := log_pos hn1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc,le_div_iff₀ hl]
  by_cases ha : a n = 0
  · rw [ha,Nat.cast_zero,zero_mul]
    positivity
  have hp : (0:ℝ) < a n := by exact_mod_cast (by omega : 0 < a n)
  let M : ℝ := ↑(2*n+1:ℕ)
  have hm : 0 < M := by unfold M ; positivity
  let u := 1+log (M/a n)
  have hu : log n ≤ K*u^9 := bound n hn (by omega)
  have hBu : B ≤ u := by
    by_contra! h
    have hh := (show Odd 9 by decide).strictMono_pow h
    exact (not_lt_of_ge hu) ((mul_lt_mul_of_pos_left hh hk).trans hbig)
  have hε := (lt_div_iff₀ (by positivity : 0 < 3*K*exp 1)).mp (hB u hBu)
  have eu : (a n:ℝ) = M*exp 1*exp (-u) := by
    unfold u
    rw [exp_neg,exp_add,exp_log (by positivity)]
    field_simp
  have hm3 : M ≤ 3*n := by unfold M ; push_cast ; linarith
  have hu0 : 0 ≤ u^9 := nonneg_of_mul_nonneg_right (hl.le.trans hu) hk
  calc
    _ ≤ (a n:ℝ) * (K*u^9) := mul_le_mul_of_nonneg_left hu hp.le
    _ = M * (exp 1*exp (-u)*K*u^9) := by rw [eu] ; ring
    _ ≤ 3*n * (exp 1*exp (-u)*K*u^9) := mul_le_mul_of_nonneg_right hm3 (by positivity)
    _ = (u^9*exp (-u)*(3*K*exp 1))*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hε.le hn0.le
end
end Erdos142
