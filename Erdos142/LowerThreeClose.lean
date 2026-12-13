module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Gain
public import Erdos142.Window
public import Erdos142.Local

@[expose] public section
open Finset Real Filter Asymptotics
namespace Erdos142
noncomputable section
set_option maxHeartbeats 1500000

lemma expStep : exp (1/200:ℝ) ≤ 1.01 := by
  rw [← neg_neg (1/200:ℝ),exp_neg]
  exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp (-(1/200))])

lemma currentRank {S : Finset ℕ} {j : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ j*10^23*(1+L)^6) :
    (S.card:ℝ) ≤ 10^26*(1+L)^7 := by
  refine hs.trans ?_
  rw [pow_succ (1+L) 6,mul_comm ((1+L)^6),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem regularGrowth (N : ℕ) (A : Finset ℕ) (hn : 2 ≤ N) (ha : A ⊆ Icc 1 N)
    (_hne : A.Nonempty) (hf : (A : Set ℕ).IsAPOfLengthFree 3)
    (L : ℝ) (_hL : L = log (((2*N+1:ℕ):ℝ)/A.card))
    (j : ℕ) (t : ℝ) (htj : t + j / (200:ℝ) ≤ L)
    (state : regularState N A L j t) :
    log N ≤ 10^40*(1+L)^9 ∨
      ∃ u : ℝ, u + 1/200 ≤ t ∧ regularState N A L (j+1) u := by
  rcases le_or_gt (log N) (10^40*(1+L)^9) with h|h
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
  obtain ⟨T,z,y,hy,lo,hi,rz,inc⟩ := localGain F (embed ha hf) hn c S hl hj
    (currentRank hl hj hs) hw hw1 rfl hr (exp_le_exp.mpr (neg_le_neg htl)) hden h
  have hgain : exp (-(t-1/200)) ≤ den F (ball (2*N+1) T z) y := by
    rw [show -(t-1/200) = 1/200 + -t by ring,exp_add]
    exact (mul_le_mul_of_nonneg_right expStep (exp_pos _).le).trans inc
  have hu : 0 ≤ t-1/200 :=
    neg_nonpos.mp (exp_le_one_iff.mp (hgain.trans (den_le_one _ _ _)))
  have hy' := (ZMod.val_lt y).le
  have hpos' := card_pos.mpr (show (ball (2*N+1) T z).Nonempty from
    ⟨0,ball_zero T ((exp_pos _).le.trans lo)⟩)
  refine ⟨t-1/200,by linarith,hu,y.val,T,z,hy',?_,?_,hi,?_,?_,?_⟩
  · have hh : (T.card:ℝ) ≤ (S.card:ℝ) + depth L := by exact_mod_cast hy
    push_cast
    linarith [(depthBudget hl).2.1]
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

theorem erdos_142.variants.lower_three :
    (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) :=
  fromRegularGrowth regularGrowth

theorem logBoundThree (N : ℕ) (hn : 2 ≤ N) (hr : 0 < r 3 N) :
    Real.log N ≤ 10^40*(1+Real.log (((2*N+1:ℕ):ℝ)/r 3 N))^9 := by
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
  exact regularCriterion regularGrowth N S hn hs (card_pos.mp hr) (by simpa using hf)

end
end Erdos142

