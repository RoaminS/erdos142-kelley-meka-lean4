module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.GainSeven

@[expose] public section
open Real Finset
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2600000

def stateSeven (N : ℕ) (A : Finset ℕ) (L : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (c : ℕ) (S : Finset ℕ) (w : ℝ), c ≤ 2*N+1 ∧
    (S.card:ℝ) ≤ j*10^23*(1+L)^4 ∧ Real.exp (-(j:ℝ)*1000*(1+L)) ≤ w ∧ w ≤ 1 ∧
    (window N c S w).Nonempty ∧
    ((window N c S w).card:ℝ) ≤ Real.exp t * (A ∩ window N c S w).card ∧
    (let ε := Real.exp (-L)/10^6
     let h := ε/(100*(S.card+1:ℝ))
     ((window N c S ((1+h)*w)).card:ℝ) ≤
       (1+ε)*(window N c S ((1-h)*w)).card)

theorem criterionSeven (step :
    ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Icc 1 N → A.Nonempty →
    (A : Set ℕ).IsAPOfLengthFree 3 →
    ∀ L : ℝ, L = Real.log (((2*N+1:ℕ):ℝ)/A.card) →
    ∀ (j : ℕ) (t : ℝ), t + j / (200:ℝ) ≤ L →
      stateSeven N A L j t →
      Real.log N ≤ 10^40*(1+L)^7 ∨
        ∃ u : ℝ, u + 1/200 ≤ t ∧ stateSeven N A L (j+1) u) (N : ℕ) (A : Finset ℕ)
    (hn : 2 ≤ N) (ha : A ⊆ Icc 1 N) (hne : A.Nonempty)
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) :
    Real.log N ≤ 10^40*(1+Real.log (((2*N+1:ℕ):ℝ)/A.card))^7 := by
  let L := Real.log (((2*N+1:ℕ):ℝ)/A.card)
  have init : stateSeven N A L 0 L := by
    have hp := card_pos.mpr hne
    have hsub : A ⊆ Icc 1 (2*N+1) := ha.trans (Icc_subset_Icc le_rfl (by omega))
    have hw (w : ℝ) : window N 0 ∅ w = Icc 1 (2*N+1) := by simp [window]
    refine ⟨(initialRegion N A ha hne 1).1,0,∅,1,by omega,by simp,by simp,le_rfl,?_,?_,?_⟩
    · rw [hw]
      exact hne.mono hsub
    · unfold L
      rw [hw,inter_eq_left.mpr hsub,Real.exp_log (by positivity),
        div_mul_cancel₀ _ (by positivity)]
      simp [Nat.card_Icc]
    · dsimp only
      rw [hw,hw]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  exact heightExit (stateSeven N A L) L _ init (fun _ _ h => h.1) (step N A hn ha hne hf L rfl)

lemma rankFive {S : Finset ℕ} {j : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ j*10^23*(1+L)^4) :
    (S.card:ℝ) ≤ 10^26*(1+L)^5 := by
  refine hs.trans ?_
  rw [pow_succ (1+L) 4,mul_comm ((1+L)^4),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem growthSeven (N : ℕ) (A : Finset ℕ) (hn : 2 ≤ N) (ha : A ⊆ Icc 1 N)
    (_hne : A.Nonempty) (hf : (A : Set ℕ).IsAPOfLengthFree 3)
    (L : ℝ) (_hL : L = log (((2*N+1:ℕ):ℝ)/A.card))
    (j : ℕ) (t : ℝ) (htj : t + j / (200:ℝ) ≤ L)
    (state : stateSeven N A L j t) :
    log N ≤ 10^40*(1+L)^7 ∨
      ∃ u : ℝ, u + 1/200 ≤ t ∧ stateSeven N A L (j+1) u := by
  rcases le_or_gt (log N) (10^40*(1+L)^7) with h|h
  · exact .inl h
  right
  obtain ⟨ht,c,S,w,hc,hs,hw,hw1,hwne,hd,hreg⟩ := state
  have hj : (j:ℝ) ≤ 200*L := by linarith
  have hl : 0 ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have htl : t ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  let F := A.image (fun i : ℕ => (i : ZMod (2*N+1)))
  let ε := exp (-L)/10^6
  have hr : Reg (2*N+1) S w ε := by
    change ((window N c S ((1+thin S ε)*w)).card:ℝ) ≤
      (1+ε)*(window N c S ((1-thin S ε)*w)).card at hreg
    rw [window_card hc,window_card hc] at hreg
    exact hreg
  have hpos := card_pos.mpr hwne
  rw [window_card hc] at hpos
  have hden : exp (-t) ≤ den F (ball (2*N+1) S w) c := by
    rw [window_card hc,window_cut hc S w ha] at hd
    unfold den
    rw [le_div_iff₀ (by positivity),exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact hd
  obtain ⟨T,z,y,hy,lo,hi,rz,inc⟩ := gainSeven F (embed ha hf) hn c S hl hj
    (rankFive hl hj hs) hw hw1 rfl hr (exp_le_exp.mpr (neg_le_neg htl)) hden h
  have hgain : exp (-(t-1/200)) ≤ den F (ball (2*N+1) T z) y := by
    rw [show -(t-1/200) = 1/200 + -t by ring,exp_add]
    exact (mul_le_mul_of_nonneg_right expStep (exp_pos _).le).trans inc
  have hu : 0 ≤ t-1/200 :=
    neg_nonpos.mp (exp_le_one_iff.mp (hgain.trans (den_le_one _ _ _)))
  have hy' := (ZMod.val_lt y).le
  have hpos' := card_pos.mpr (show (ball (2*N+1) T z).Nonempty from
    ⟨0,ball_zero T ((exp_pos _).le.trans lo)⟩)
  refine ⟨t-1/200,by linarith,hu,y.val,T,z,hy',?_,?_,hi,?_,?_,?_⟩
  · have hh : (T.card:ℝ) ≤ (S.card:ℝ) + depth4 L := by exact_mod_cast hy
    push_cast
    linarith [(rankBudget hl).2.1]
  · push_cast
    exact lo
  · rw [← card_pos,window_card hy']
    exact hpos'
  · rw [window_card hy',window_cut hy' T z ha,ZMod.natCast_zmod_val]
    unfold den at hgain
    rw [le_div_iff₀ (by positivity),exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hgain
    exact hgain
  · change ((window N y.val T ((1+thin T ε)*z)).card:ℝ) ≤
      (1+ε)*(window N y.val T ((1-thin T ε)*z)).card
    rw [window_card hy',window_card hy']
    exact rz

theorem explicitSeven (N : ℕ) (hn : 2 ≤ N) (hr : 0 < r 3 N) :
    Real.log N ≤ 10^40*(1+Real.log (((2*N+1:ℕ):ℝ)/r 3 N))^7 := by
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
  exact criterionSeven growthSeven N S hn hs (card_pos.mp hr) (by simpa using hf)

end
end Erdos142.Seven
