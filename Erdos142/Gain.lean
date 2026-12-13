module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Regular
public import Erdos142.Handoff
public import Erdos142.DeficitBridge
public import Erdos142.Centre

@[expose] public section
open Finset Real
namespace Erdos142
noncomputable section
set_option maxHeartbeats 3200000
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v ε : ℝ} {x y : ZMod M}

lemma firstRadius {L : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L)/10^6)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7) (hu : 0 < u) :
    ∃ v, 0 < v ∧ exp (-160*(1+L))*u ≤ v ∧ v ≤ u ∧
      100*v ≤ thin S ε*u ∧ Reg M S v ε := by
  have he : 0 < ε := by rw [hep]; positivity
  have he1 : ε ≤ 1 := by rw [hep]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  have hp := thin_pos S he
  have hg := shrinkBudget hl hep hs (D:=1) (.inl rfl)
  rw [Nat.cast_one] at hg
  obtain ⟨v,hv,hv',hr⟩ := regularRadius M S (R:=thin S ε*u/100) (by positivity) he he1
  exact ⟨v,lt_of_lt_of_le (by positivity) hv,by nlinarith [mul_le_mul_of_nonneg_right hg hu.le],
    by nlinarith [thin_le S he1],by linarith,hr⟩

lemma afterShrink {L w r : ℝ} {j : ℕ} (hl : 0 ≤ L)
    (hw : exp (-(j:ℝ)*1000*(1+L)) ≤ w) (hr : exp (-960*(1+L))*w ≤ r) :
    exp (-((j:ℝ)+1)*1000*(1+L)) ≤ r := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans hr)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem localGain {N j : ℕ} (A : Finset (ZMod (2*N+1))) (hf : Free3 A)
    (hn : 2 ≤ N) (c : ZMod (2*N+1)) (S : Finset ℕ) {w L α : ℝ}
    (hl : 0 ≤ L) (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7)
    (hw : exp (-(j:ℝ)*1000*(1+L)) ≤ w) (hw1 : w ≤ 1)
    (hep : ε = exp (-L)/10^6) (hr : Reg (2*N+1) S w ε)
    (ha : exp (-L) ≤ α) (ha' : α ≤ den A (ball (2*N+1) S w) c)
    (hbig : 10^40*(1+L)^9 < log N) :
    ∃ (T : Finset ℕ) (z : ℝ) (y : ZMod (2*N+1)), T.card ≤ S.card + depth L ∧
      exp (-((j:ℝ)+1)*1000*(1+L)) ≤ z ∧ z ≤ 1 ∧ Reg (2*N+1) T z ε ∧
      1.01*α ≤ den A (ball (2*N+1) T z) y := by
  let m := 2*N+1
  have : NeZero m := ⟨by unfold m; omega⟩
  have hw0 := (exp_pos _).trans_le hw
  have he : 0 < ε := by rw [hep]; positivity
  have he1 : ε ≤ 1 := by rw [hep]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  obtain ⟨u,hu,lu,uu,su,ru⟩ := firstRadius (M:=2*N+1) hl hep hs hw0
  obtain ⟨v,hv,lv,uv,sv,rv⟩ := firstRadius (M:=2*N+1) hl hep hs hu
  obtain ⟨q,hq,lq,uq,sq,rq⟩ := firstRadius (M:=2*N+1) hl hep hs hv
  have lo : exp (-480*(1+L))*w ≤ q := by
    calc
      _ = exp (-160*(1+L))*(exp (-160*(1+L))*(exp (-160*(1+L))*w)) := by
        rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]; ring_nf
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left lu (exp_pos _).le).trans lv) (exp_pos _).le) lq
  have lo' := afterShrink hl hw (r:=q) (le_trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show -960*(1+L) ≤ -480*(1+L) by linarith))
      hw0.le) lo)
  by_contra hnex
  have caps (x : ZMod (2*N+1)) :
      den A (ball m S u) x ≤ 1.01*α ∧ den A (ball m S v) x ≤ 1.01*α := by
    constructor
    · exact le_of_not_gt fun h => hnex ⟨S,u,x,Nat.le_add_right _ _,
        lo'.trans (uq.trans uv),uu.trans hw1,ru,h.le⟩
    · exact le_of_not_gt fun h => hnex ⟨S,v,x,Nat.le_add_right _ _,
        lo'.trans uq,uv.trans (uu.trans hw1),rv,h.le⟩
  obtain ⟨x,hx,hx'⟩ := centreSelection A c S hw0 hu hv he (by
    rw [hep]; linarith [exp_pos (-L)]) hr (by linarith) (by linarith) ha' caps
  let F := cut A univ x
  let B := ball m S u
  let β := den F B 0
  have hb : 0.98*α ≤ β := by unfold β F B; rw [den_shift]; exact hx
  have hb' : 0.98*exp (-L) ≤ β := by linarith
  have hv' : 0.98*exp (-L) ≤ den F (ball m S v) 0 := by
    unfold F; rw [den_shift]; exact le_trans (by linarith) hx'
  have hm : 100 ≤ β*(cut F B 0).card := by
    have hh := massBudget hn hl hj hs (lo'.trans (uq.trans uv)) hb'
      (volume (2*N+1) S hu (uu.trans hw1)) hbig
    change 100 ≤ β*(den F B 0*B.card) at hh
    rwa [den_mul] at hh
  have hne : (cut F B 0).Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hm
    norm_num at hm
  obtain ⟨X,T,r,hX,hT,lr,ur,rr,hY,hD,hP⟩ :=
    popularExtraction F (free_cut A x hf) ⟨N,rfl⟩ S u v q ε L hu hv hq he he1 hl
      ru rv rq sv sq hb' hv' hep hm
  have ht : (T.card:ℝ) ≤ 10^26*(1+L)^7 := le_trans (by exact_mod_cast hT) hs
  obtain ⟨U,z,y,hU,lz,uz,rz,hz⟩ := handoff (cut F B 0) X T regularRadius ht hne hX
    hl hb' (den_le_one _ _ _) hep (hq.trans_le lr) (ur.trans (uv.trans (uu.trans hw1)))
    rr hY hD hP
  apply hnex
  refine ⟨U,z,y+x,hU.trans (Nat.add_le_add_right hT _),afterShrink hl hw ?_,uz,rz,?_⟩
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (lo.trans lr) (exp_pos _).le).trans lz)
    rw [← mul_assoc,← exp_add]
    ring_nf
    exact le_rfl
  · refine le_trans ?_ (den_cut A B (ball m U z) x y)
    have hp := (exp_pos _).trans_le ha
    exact le_trans (by linarith) hz.le

end
end Erdos142

