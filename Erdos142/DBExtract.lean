module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.DBGeometry
public import Erdos142.DBTransfer

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

open Real
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v w ε L : ℝ}

lemma dbChoose (A : Finset (ZMod M)) (hf : Free3 A) (ho : Odd M)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (h1 : Reg M S u ε) (h2 : Reg M S v ε)
    (h12 : 100*v ≤ thin S ε*u) (h23 : 100*w ≤ thin S ε*v)
    (hβ : 0.98*exp (-L) ≤ den A (ball M S u) 0)
    (ha : 0.98*exp (-L) ≤ den A (ball M S v) 0)
    (hep : ε = exp (-L)/10^6)
    (hm : 100 ≤ den A (ball M S u) 0 * (cut A (ball M S u) 0).card)
    (p : ℕ) (hp : Even p) (hscale : (0.8:ℝ)^p ≤ 0.49*exp (-L)*0.9^p)
    (join : (1.01:ℝ)^(2*p)*(2+100*1.2^(2*p)) ≤ (Nat.choose (2*p) p:ℝ)*0.8^p) :
    let A' := cut A (ball M S u) 0
    let m := den A (ball M S u) 0*A'.card
    let q := (den A (ball M S u) 0^2/2)^p
    DBPopular A' ((ball M S ((1+thin S ε/2)*v)).image dbDbl) m q ∨
    DBPopular A' ((ball M S w).image dbDbl) m q := by
  obtain ⟨ht,hzη⟩ := dbStats A hu he he1 h1 hβ hep hm
  have hh := thin_pos S he
  have hβ' : 0 < den A (ball M S u) 0 := lt_of_lt_of_le (by positivity) hβ
  have hwv : w ≤ v := by
    linarith only [hv,h23,mul_le_mul_of_nonneg_right (thin_le S he1) hv.le]
  have hl (r : ℝ) (hr : 0 < r) : r ≤ (1+thin S ε/2)*r := by linarith [mul_pos hh hr]
  have hc : ((ball M S ((1+thin S ε/2)*v)).image dbDbl).Nonempty :=
    ⟨dbDbl 0,mem_image_of_mem _ (ball_zero S (hv.le.trans (hl v hv)))⟩
  have he' : ((ball M S w).image dbDbl).Nonempty :=
    ⟨dbDbl 0,mem_image_of_mem _ (ball_zero S hw.le)⟩
  have hz : (ball M S ((1+thin S ε)*u)).Nonempty :=
    ⟨0,ball_zero S (by positivity)⟩
  have hd : ∀ t ∈ (cut A (ball M S v) 0).image dbDbl, ∃ d ∈ A, t=d+d := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact ⟨d,by simpa using (mem_filter.mp hd).2,rfl⟩
  have hck : (ball M S ((1+thin S ε/2)*v)).image dbDbl ⊆ ball M S (4*v) :=
    fun {x} hx => dbContain hv he he1 le_rfl x hx
  have hek : (ball M S w).image dbDbl ⊆ ball M S (4*v) := by
    intro x hx
    apply dbContain hv he he1 hwv x
    exact image_mono dbDbl (ball_mono M S (hl _ hw)) hx
  have hfrac := dbRatio A ho hv he he1 h2 ha p hscale
  exact dbTransfer A _ _ _ _ _ _ _ p _ _ ht hf hp (by positivity) hc he' hz hzη
    (dbMixed A h23 hw) hd hck hek (dbWithin h12 hv) (dbSupport h12 hv) hfrac (by
      rw [show (101/100:ℝ)=1.01 by norm_num,show (6/5:ℝ)=1.2 by norm_num,
        show (4/5:ℝ)=0.8 by norm_num]
      exact join)

lemma dbPackage (A W : Finset (ZMod M)) (ho : Odd M)
    (m q r : ℝ) (hrg : Reg M S r ε)
    (hwr : w ≤ r) (hrv : r ≤ v)
    (hl : (ball M S r).image dbDbl ⊆ W)
    (hu : W ⊆ (ball M S ((1+thin S ε/2)*r)).image dbDbl)
    (hlo : exp (-1000*(1+L)^2) ≤ q)
    (h : DBPopular A W m q) :
    ∃ (X : Finset (ZMod M)) (S' : Finset ℕ) (r : ℝ),
      X.Nonempty ∧ S'.card ≤ S.card ∧ w ≤ r ∧ r ≤ v ∧ Reg M S' r ε ∧
      (∀ x ∈ X, x ∈ ball M S' ((1+thin S' ε/2)*r)) ∧
      exp (-1000*(1+L)^2) * (ball M S' r).card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*m then (1:ℝ) else 0) < (X.card:ℝ)^2 := by
  obtain ⟨X,hx,hx',hsize,hpop⟩ := h
  obtain ⟨T,ht,ht'⟩ := dbLift ho S
  refine ⟨X,T,r,hx',ht.le,hwr,hrv,dbReg ho ht ht' hrg,?_,?_,hpop⟩
  · have hh : thin T ε = thin S ε := by simp [thin,ht]
    rw [hh]
    intro x h
    rw [ht']
    exact hu (hx h)
  · rw [ht']
    have hh : (((ball M S r).image dbDbl).card:ℝ) ≤ W.card := by
      exact_mod_cast card_le_card hl
    exact (mul_le_mul hlo hh (by positivity) ((exp_pos _).le.trans hlo)).trans hsize

end
end Erdos142

