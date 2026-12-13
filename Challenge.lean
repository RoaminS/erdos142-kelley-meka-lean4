module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

/-!
# Verbatim Definitions from `google-deepmind/formal-conjectures` for Erdős Problem #142

Reproduces verbatim the definitions from:
- `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`
  (`Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`,
   `Set.IsAPOfLengthFree.maxCard`)
- `FormalConjectures/ErdosProblems/142.lean` (`Erdos142.r`)

`Challenge.lean` MUST embed these exact same definitions verbatim so that any proved theorem
over `Erdos142.r` is directly compatible with `google-deepmind/formal-conjectures`.
-/

variable {α : Type*} [AddCommMonoid α]

/-- A set `s` is an arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- The predicate that a set `s` is an arithmetic progression of length `l`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- A set `s` is free of non-trivial arithmetic progressions of length `l`. -/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

/-- The largest possible size of a subset of `{1, ..., N}` free of non-trivial `k`-term APs. -/
noncomputable def Set.IsAPOfLengthFree.maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

namespace Erdos142

/-- Verbatim alias `Erdos142.r` from `FormalConjectures/ErdosProblems/142.lean`. -/
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

end Erdos142

open Filter Asymptotics
namespace Erdos142
theorem erdos_142.variants.lower_three :
    (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by sorry

theorem logBoundThree (N : ℕ) (hn : 2 ≤ N) (hr : 0 < r 3 N) :
    Real.log N ≤ 10^40*(1+Real.log (((2*N+1:ℕ):ℝ)/r 3 N))^9 := by sorry

theorem logBoundThreeBreakSeven :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → 0 < r 3 N →
      Real.log N ≤ C * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / r 3 N)) ^ 7 := by sorry

theorem logBoundThreeBreakEight :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → 0 < r 3 N →
      Real.log N ≤ C * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / r 3 N)) ^ 8 := by sorry
end Erdos142
