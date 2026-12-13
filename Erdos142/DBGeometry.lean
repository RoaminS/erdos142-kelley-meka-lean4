module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.DBKernel
public import Erdos142.DBLift
public import Erdos142.Bohr

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

open Real
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v w ε L : ℝ}

lemma dbVol (hu : 0 < u) (he : 0 < ε) (hr : Reg M S u ε) :
    ((ball M S ((1+thin S ε)*u)).card:ℝ) ≤
      (1+ε)*(ball M S u).card ∧
    ((ball M S u).card:ℝ)-(ball M S ((1-thin S ε)*u)).card ≤ ε*(ball M S u).card := by
  have hh := mul_pos (thin_pos S he) hu
  have h1 : (1-thin S ε)*u ≤ u := by linarith
  have h2 : u ≤ (1+thin S ε)*u := by linarith
  have h3 : ((ball M S ((1-thin S ε)*u)).card:ℝ) ≤ (ball M S u).card := by
    exact_mod_cast card_le_card (ball_mono M S h1)
  have h4 : ((ball M S u).card:ℝ) ≤ (ball M S ((1+thin S ε)*u)).card := by
    exact_mod_cast card_le_card (ball_mono M S h2)
  unfold Reg at hr
  exact ⟨hr.trans (mul_le_mul_of_nonneg_left h3 (by positivity)),
    by linarith [mul_le_mul_of_nonneg_left h3 he.le]⟩

lemma dbStats (A : Finset (ZMod M)) (hu : 0 < u) (he : 0 < ε)
    (he1 : ε ≤ 1) (hr : Reg M S u ε)
    (hβ : 0.98*exp (-L) ≤ den A (ball M S u) 0)
    (hep : ε = exp (-L)/10^6)
    (hm : 100 ≤ den A (ball M S u) 0 * (cut A (ball M S u) 0).card) :
    DBStats (cut A (ball M S u) 0) (ball M S u) (ball M S ((1-thin S ε)*u))
      (den A (ball M S u) 0 * (cut A (ball M S u) 0).card) ∧
    (ball M S ((1+thin S ε)*u)).card*(den A (ball M S u) 0^2/2) ≤
      den A (ball M S u) 0 * (cut A (ball M S u) 0).card := by
  have hb : (0:ℝ) < (ball M S u).card := by
    exact_mod_cast card_pos.mpr (show (ball M S u).Nonempty from ⟨0,ball_zero S hu.le⟩)
  have heq : den A (ball M S u) 0 * (ball M S u).card =
      ((cut A (ball M S u) 0).card:ℝ) := div_mul_cancel₀ _ hb.ne'
  obtain ⟨hv,hl⟩ := dbVol hu he hr
  constructor
  · refine ⟨filter_subset _ _,ball_mono M S ?_,hb,hm,?_,?_⟩
    · linarith [mul_pos (thin_pos S he) hu]
    · rw [← heq]
      ring
    · rw [← heq]
      have h : 1000*ε ≤ den A (ball M S u) 0 := by linarith
      linarith only [hl,mul_le_mul_of_nonneg_right h hb.le]
  · have hh : ((ball M S ((1+thin S ε)*u)).card:ℝ) ≤ 2*(ball M S u).card := by
      linarith [mul_le_mul_of_nonneg_right he1 hb.le]
    rw [← heq]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (den A (ball M S u) 0))]

lemma dbRatio (A : Finset (ZMod M)) (ho : Odd M)
    (hv : 0 < v) (he : 0 < ε) (he1 : ε ≤ 1) (hr : Reg M S v ε)
    (ha : 0.98*exp (-L) ≤ den A (ball M S v) 0) (p : ℕ)
    (hscale : (0.8:ℝ)^p ≤ 0.49*exp (-L)*0.9^p) :
    (((ball M S ((1+thin S ε/2)*v)).image dbDbl).card:ℝ)*(4/5)^p ≤
      ((cut A (ball M S v) 0).image dbDbl).card*(9/10:ℝ)^p := by
  have hb : (0:ℝ) < (ball M S v).card := by
    exact_mod_cast card_pos.mpr (show (ball M S v).Nonempty from ⟨0,ball_zero S hv.le⟩)
  have hv' := (dbVol hv he hr).1
  have hv'' : ((ball M S ((1+thin S ε/2)*v)).card:ℝ) ≤
      (ball M S ((1+thin S ε)*v)).card := by
    exact_mod_cast card_le_card (ball_mono M S
      (show (1+thin S ε/2)*v ≤ (1+thin S ε)*v by linarith [mul_pos (thin_pos S he) hv]))
  have h : ((ball M S ((1+thin S ε/2)*v)).card:ℝ) ≤ 2*(ball M S v).card := by
    linarith only [hv',hv'',mul_le_mul_of_nonneg_right he1 hb.le]
  have h' := (le_div_iff₀ hb).mp ha
  have h'' : ((ball M S ((1+thin S ε/2)*v)).card:ℝ)*(0.49*exp (-L)) ≤
      (cut A (ball M S v) 0).card := by
    linarith only [h',mul_le_mul_of_nonneg_right h (exp_pos (-L)).le]
  rw [card_image_of_injective _ (dbInj ho),card_image_of_injective _ (dbInj ho),
    show (4/5:ℝ)=0.8 by norm_num, show (9/10:ℝ)=0.9 by norm_num]
  apply (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h'' (by positivity)

lemma dbContain (hv : 0 < v) (he : 0 < ε) (he1 : ε ≤ 1) {r : ℝ} (hr : r ≤ v)
    (x : ZMod M) (hx : x ∈ (ball M S ((1+thin S ε/2)*r)).image dbDbl) :
    x ∈ ball M S (4*v) := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  refine ball_mono M S ?_ (ball_add ht ht)
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+thin S ε/2 by
    have := thin_pos S he
    positivity)
  linarith only [hh,hv,mul_le_mul_of_nonneg_right (thin_le S he1) hv.le]

lemma dbWithin (h12 : 100*v ≤ thin S ε*u) (hv : 0 < v)
    (x : ZMod M) (hx : x ∈ ball M S (4*v))
    (y : ZMod M) (hy : y ∈ ball M S (4*v))
    (z : ZMod M) (hz : z ∈ ball M S ((1-thin S ε)*u)) :
    x-y+z ∈ ball M S u ∧ x-y-z ∈ ball M S u := by
  have h : 4*v+4*v+(1-thin S ε)*u ≤ u := by linarith
  exact ⟨ball_mono M S h (ball_add (ball_sub hx hy) hz),
    ball_mono M S h (ball_sub (ball_sub hx hy) hz)⟩

lemma dbSupport (h12 : 100*v ≤ thin S ε*u) (hv : 0 < v)
    (x : ZMod M) (hx : x ∈ ball M S (4*v))
    (z : ZMod M) (hz : z ∈ ball M S u) :
    z-x ∈ ball M S ((1+thin S ε)*u) ∧ -z-x ∈ ball M S ((1+thin S ε)*u) := by
  have h : u+4*v ≤ (1+thin S ε)*u := by linarith
  exact ⟨ball_mono M S h (ball_sub hz hx),ball_mono M S h (ball_sub (ball_neg hz) hx)⟩

lemma dbMixed (A : Finset (ZMod M)) (h23 : 100*w ≤ thin S ε*v) (hw : 0 < w)
    (x : ZMod M) (hx : x ∈ (cut A (ball M S v) 0).image dbDbl)
    (y : ZMod M) (hy : y ∈ (ball M S w).image dbDbl) :
    x+y ∈ (ball M S ((1+thin S ε/2)*v)).image dbDbl := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have h : v+w ≤ (1+thin S ε/2)*v := by linarith
  refine mem_image.mpr ⟨t+s,ball_mono M S h (ball_add (mem_filter.mp ht).1 hs),?_⟩
  unfold dbDbl
  abel

end
end Erdos142

