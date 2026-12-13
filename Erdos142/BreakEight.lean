module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.GrowthSeven

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section
set_option maxHeartbeats 2600000

theorem logBoundThreeBreakSeven :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → 0 < r 3 N →
      Real.log N ≤ C * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / r 3 N)) ^ 7 :=
  ⟨10^40,by positivity,Seven.explicitSeven⟩

theorem logBoundThreeBreakEight :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → 0 < r 3 N →
      Real.log N ≤ C * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / r 3 N)) ^ 8 := by
  refine ⟨10^40,by positivity,?_⟩
  intro N hn hr
  have h : r 3 N ≤ 2*N+1 := by
    let V := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (↑(3:ℕ)))}
    have non : V.Nonempty := by
      by_contra he
      have e := Set.not_nonempty_iff_eq_empty.mp he
      change 0 < sSup V at hr
      simp [e] at hr
    change sSup V ≤ _
    apply csSup_le non
    rintro a ⟨A,ha,_,rfl⟩
    have hh := card_le_card ha
    rw [Nat.card_Icc] at hh
    omega
  have hp : (0:ℝ) < r 3 N := by exact_mod_cast hr
  have hl := Real.log_nonneg ((one_le_div hp).mpr
    (by exact_mod_cast h : (r 3 N:ℝ) ≤ ((2*N+1:ℕ):ℝ)))
  exact (Seven.explicitSeven N hn hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (show 7 ≤ 8 by decide)) (by positivity))

end
end Erdos142
