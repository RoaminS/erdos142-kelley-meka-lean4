module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Iterate

public import Erdos142.Decay

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

open Real Filter Asymptotics
theorem finiteCriterion (K : ℝ) (step : localStep K) (N : ℕ) (A : Finset ℕ)
    (hn : 2 ≤ N) (ha : A ⊆ Icc 1 N) (hne : A.Nonempty)
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) :
    log N ≤ K*(1+log (((2*N+1:ℕ):ℝ)/A.card))^9 := by
  let L := log (((2*N+1:ℕ):ℝ)/A.card)
  have h := initialRegion N A ha hne K
  exact heightExit (region N A K L) L _ h (fun _ _ hr => hr.1)
    (step N A hn ha hne hf L h.1)

theorem maximumCriterion (K : ℝ) (step : localStep K) (N : ℕ)
    (hn : 2 ≤ N) (hr : 0 < r 3 N) :
    log N ≤ K*(1+log (((2*N+1:ℕ):ℝ)/r 3 N))^9 := by
  let V := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree (↑(3:ℕ)))}
  have non : V.Nonempty := by
    by_contra he
    have e := Set.not_nonempty_iff_eq_empty.mp he
    change 0 < sSup V at hr
    simp [e] at hr
  have b : BddAbove V := by
    refine ⟨(Icc 1 N).card,?_⟩
    rintro _ ⟨S,hs,_,rfl⟩
    exact card_le_card hs
  obtain ⟨S,hs,hf,e⟩ := Nat.sSup_mem non b
  change S.card = r 3 N at e
  rw [← e] at hr ⊢
  exact finiteCriterion K step N S hn hs (card_pos.mp hr) (by simpa using hf)

theorem lowerThreeOfIncrement (K : ℝ) (hk : 0 < K) (step : localStep K) :
    (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N:ℝ)/Real.log N) := by
  exact logDecay (r 3) K hk (maximumCriterion K step)
end
end Erdos142
