module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.DBExtract
public import Erdos142.Numeric

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

open Real
variable {M : ℕ} [NeZero M]

theorem popularExtraction (A : Finset (ZMod M)) (hf : Free3 A) (ho : Odd M)
    (S : Finset ℕ) (u v w ε L : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : 0 < ε) (he1 : ε ≤ 1) (hl : 0 ≤ L)
    (h1 : Reg M S u ε) (h2 : Reg M S v ε) (h3 : Reg M S w ε)
    (h12 : 100*v ≤ thin S ε*u) (h23 : 100*w ≤ thin S ε*v)
    (hβ : 0.98*exp (-L) ≤ den A (ball M S u) 0)
    (ha : 0.98*exp (-L) ≤ den A (ball M S v) 0)
    (hep : ε = exp (-L)/10^6)
    (hm : 100 ≤ den A (ball M S u) 0 * (cut A (ball M S u) 0).card) :
    ∃ (X : Finset (ZMod M)) (S' : Finset ℕ) (r : ℝ),
      X.Nonempty ∧ S'.card ≤ S.card ∧ w ≤ r ∧ r ≤ v ∧ Reg M S' r ε ∧
      (∀ x ∈ X, x ∈ ball M S' ((1+thin S' ε/2)*r)) ∧
      exp (-1000*(1+L)^2) * (ball M S' r).card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if corr (cut A (ball M S u) 0) (x-y) <
        1.2*(den A (ball M S u) 0 * (cut A (ball M S u) 0).card) then (1:ℝ) else 0) < (X.card:ℝ)^2 := by
  let p := 2*⌈100*(1+L)⌉₊
  have hp : Even p := even_two_mul _
  have hp' : 200 ≤ p := by
    have hh : (100:ℝ) ≤ (⌈100*(1+L)⌉₊:ℝ) :=
      le_trans (by linarith) (Nat.le_ceil _)
    have h : 100 ≤ ⌈100*(1+L)⌉₊ := by exact_mod_cast hh
    unfold p
    omega
  have hwv : w ≤ v := by
    linarith only [hv,h23,mul_le_mul_of_nonneg_right (thin_le S he1) hv.le]
  have hs (r : ℝ) (hr : 0 < r) :
      (ball M S r).image dbDbl ⊆ (ball M S ((1+thin S ε/2)*r)).image dbDbl :=
    image_mono dbDbl (ball_mono M S (by linarith [mul_pos (thin_pos S he) hr]))
  have h := dbChoose A hf ho hu hv hw he he1 h1 h2 h12 h23 hβ ha hep hm p hp
    (momentScale hl) (junction p hp')
  have hfib := fibreScale hl hβ
  rcases h with h | h
  · exact dbPackage _ _ ho _ _ _ h2 hwv le_rfl (hs v hv) (by rfl) hfib h
  · exact dbPackage _ _ ho _ _ _ h3 le_rfl hwv (by rfl) (hs w hw) hfib h

end
end Erdos142

