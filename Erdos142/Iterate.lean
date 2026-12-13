module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.VerbatimDefs

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

def window (N c : ℕ) (S : Finset ℕ) (w : ℝ) : Finset ℕ :=
  (Icc 1 (2*N+1)).filter fun x =>
    ∀ a ∈ S, (min ((a*(x+2*N+1-c)) % (2*N+1))
      ((a*(c+2*N+1-x)) % (2*N+1)) : ℕ) ≤ w * ((2*N+1 : ℕ) : ℝ)

def region (N : ℕ) (A : Finset ℕ) (K L : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (c : ℕ) (S : Finset ℕ) (w : ℝ), c ≤ 2*N+1 ∧
    (S.card:ℝ) ≤ j*K*(1+L)^6 ∧ Real.exp (-(j:ℝ)*K*(1+L)) ≤ w ∧ w ≤ 1 ∧
    (window N c S w).Nonempty ∧
    ((window N c S w).card:ℝ) ≤ Real.exp t * (A ∩ window N c S w).card

def localStep (K : ℝ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Icc 1 N → A.Nonempty →
    (A : Set ℕ).IsAPOfLengthFree 3 →
    ∀ L : ℝ, 0 ≤ L → ∀ (j : ℕ) (t : ℝ), t + j / (200:ℝ) ≤ L →
      region N A K L j t →
      Real.log N ≤ K*(1+L)^9 ∨ ∃ u : ℝ, u + 1/200 ≤ t ∧ region N A K L (j+1) u

theorem heightExit (R : ℕ → ℝ → Prop) (L : ℝ) (P : Prop) (h0 : R 0 L)
    (low : ∀ j t, R j t → 0 ≤ t)
    (step : ∀ (j : ℕ) (t : ℝ), t + j / (200:ℝ) ≤ L → R j t →
      P ∨ ∃ u : ℝ, u + 1/200 ≤ t ∧ R (j+1) u) : P := by
  by_contra hp
  have reach (j : ℕ) : ∃ t : ℝ, t + j / (200:ℝ) ≤ L ∧ R j t := by
    induction j with
    | zero => exact ⟨L,by simp,h0⟩
    | succ j ih =>
      obtain ⟨t,ht,hr⟩ := ih
      obtain ⟨u,hu,hr'⟩ := (step j t ht hr).resolve_left hp
      refine ⟨u,?_,hr'⟩
      push_cast
      linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (200*L)
  obtain ⟨t,ht,hr⟩ := reach j
  linarith [low _ _ hr]

theorem initialRegion (N : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 N)
    (hne : A.Nonempty) (K : ℝ) :
    region N A K (Real.log (((2*N+1:ℕ):ℝ)/A.card)) 0
      (Real.log (((2*N+1:ℕ):ℝ)/A.card)) := by
  have hp := card_pos.mpr hne
  have hsub : A ⊆ Icc 1 (2*N+1) := ha.trans (Icc_subset_Icc le_rfl (by omega))
  have hm : A.card ≤ 2*N+1 := by simpa [Nat.card_Icc] using card_le_card hsub
  have hx : (0:ℝ) < A.card := by positivity
  have hw : window N 0 ∅ 1 = Icc 1 (2*N+1) := by simp [window]
  refine ⟨Real.log_nonneg ((one_le_div hx).mpr (by exact_mod_cast hm)),
    0,∅,1,by omega,by simp,by simp,le_rfl,?_,?_⟩
  · rw [hw]
    exact hne.mono hsub
  · rw [hw,inter_eq_left.mpr hsub,Real.exp_log (by positivity),div_mul_cancel₀ _ hx.ne']
    simp [Nat.card_Icc]
end
end Erdos142
