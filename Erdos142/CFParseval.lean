module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CFNu
public import Erdos142.Local

@[expose] public section
open Finset
open scoped ComplexConjugate
namespace Erdos142.CF
noncomputable section

variable {M : ℕ} [NeZero M]

lemma double_phase {ι : Type} (s : Finset ι) (f : ι → ZMod M) (a v : ZMod M) :
    (∑ x ∈ s, ∑ y ∈ s, phase a (f x-f y+v)) =
      (↑(‖∑ x ∈ s, phase a (f x)‖^2 : ℝ):ℂ)*phase a v := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum]
  simp only [phase_add,phase_sub,sum_mul,mul_sum]
  rw [sum_comm]
  
lemma fourier (A : Finset (ZMod M)) (v : ZMod M) :
    (M:ℂ) * (corr A v : ℂ) =
      ∑ a : ZMod M, (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a v := by
  have hh (a : ZMod M) :
      (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a v =
      (∑ x ∈ A, ∑ y ∈ A, phase (x-y+v) a) := by
    unfold coeff
    rw [← double_phase A (fun x => x)]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => phase_symm a (x-y+v)
  simp_rw [hh]
  rw [sum_comm]
  have hk (x : ZMod M) : (∑ a : ZMod M, ∑ y ∈ A, phase (x-y+v) a) =
      if x+v ∈ A then (M:ℂ) else 0 := by
    rw [sum_comm]
    have hi (y : ZMod M) : x-y+v = 0 ↔ x+v = y := by
      rw [show x-y+v = x+v-y by abel,sub_eq_zero]
    simp_rw [orth,hi]
    rw [sum_ite_eq]
  simp_rw [hk]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  unfold corr cut
  push_cast
  rfl

lemma parseval (A : Finset (ZMod M)) :
    ∑ a : ZMod M, ‖coeff A a‖^2 = (M:ℝ)*A.card := by
  apply Complex.ofReal_injective
  have h : cut A A 0 = A := by unfold cut ; exact filter_eq_self.mpr fun x hx => by simpa using hx
  simpa [corr,h] using (fourier A 0).symm

def energy (A X T : Finset (ZMod M)) (k : ℕ) (b : ZMod M) :=
  ∑ u : Cloud X T k, ∑ v : Cloud X T k, corr A (loc u-loc v+b)

def spectral (A X T : Finset (ZMod M)) (k : ℕ) (a : ZMod M) :=
  ‖coeff A a‖^2*‖coeff X a‖^2*‖coeff T a‖^(2*k)

lemma energy_eq (A X T : Finset (ZMod M)) (k : ℕ) (b : ZMod M) :
    (M:ℝ)*energy A X T k b =
      ∑ a : ZMod M, spectral A X T k a * (phase a b).re := by
  have h (u : Cloud X T k) :
      (∑ v : Cloud X T k, ∑ a : ZMod M,
        (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a (loc u-loc v+b)) =
      ∑ a : ZMod M, ∑ v : Cloud X T k,
        (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a (loc u-loc v+b) := sum_comm
  have hc : ((↑((M:ℝ)*energy A X T k b) : ℂ)) =
      ∑ a : ZMod M, (↑(spectral A X T k a) : ℂ) * phase a b := by
    unfold energy
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
    simp_rw [Complex.ofReal_sum,mul_sum,fourier,h]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [← mul_sum]
    rw [double_phase,cloudSum,norm_mul,norm_pow,mul_pow,← pow_mul,
      mul_comm k 2]
    unfold spectral
    push_cast
    ring
  simpa only [Complex.ofReal_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re hc

omit [NeZero M] in
lemma avg_original (A X T : Finset (ZMod M)) (k : ℕ) (m : ℝ)
    (ht : T.Nonempty) (havg : AvgHigh A X T k m) :
    1.18*m*(X.card:ℝ)^2*(T.card:ℝ)^(2*k) < energy A X T k 0 := by
  classical
  have : Nonempty ↥T := by obtain ⟨t,ht⟩ := ht ; exact ⟨⟨t,ht⟩⟩
  let f (x : ↥X) (w : Fin k → ↥T) (y : ↥X) (v : Fin k → ↥T) :=
    corr A ((x:ZMod M)-y+∑ i, ((w i : ZMod M)-v i))
  have he : energy A X T k 0 =
      ∑ w : Fin k → ↥T, ∑ v : Fin k → ↥T, ∑ x : ↥X, ∑ y : ↥X, f x w y v := by
    have hh : energy A X T k 0 =
        ∑ x : ↥X, ∑ w : Fin k → ↥T, ∑ y : ↥X, ∑ v : Fin k → ↥T, f x w y v := by
      simp only [energy,Fintype.sum_prod_type,loc,add_zero]
      refine sum_congr rfl fun x _ => sum_congr rfl fun w _ =>
        sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
      unfold f
      rw [sum_sub_distrib]
      congr 1
      abel
    rw [hh,sum_comm]
    refine sum_congr rfl fun w _ => ?_
    have hi (x : ↥X) : ∑ y : ↥X, ∑ v : Fin k → ↥T, f x w y v =
        ∑ v : Fin k → ↥T, ∑ y : ↥X, f x w y v := sum_comm
    simp_rw [hi]
    rw [sum_comm]
  have e : 1.18*m*(X.card:ℝ)^2*(T.card:ℝ)^(2*k) =
      ∑ _w : Fin k → ↥T, ∑ _v : Fin k → ↥T, 1.18*m*(X.card:ℝ)^2 := by
    simp [pow_mul,mul_comm 2 k]
    ring
  rw [he,e]
  refine sum_lt_sum_of_nonempty univ_nonempty fun w _ =>
    sum_lt_sum_of_nonempty univ_nonempty fun v _ => ?_
  have h := havg (fun i => (w i : ZMod M)) (fun i => (v i : ZMod M))
    (fun i => (w i).2) (fun i => (v i).2)
  have heq (g : ZMod M → ℝ) : ∑ x : ↥X, g x = ∑ x ∈ X, g x := by
    simpa using sum_attach X g
  let g := fun x y : ZMod M => corr A (x-y+∑ i, ((w i : ZMod M)-v i))
  refine h.trans_eq ?_
  change ∑ x ∈ X, ∑ y ∈ X, g x y = ∑ x : ↥X, ∑ y : ↥X, g x y
  rw [← heq (fun x => ∑ y ∈ X, g x y)]
  exact sum_congr rfl fun x _ => (heq (g x)).symm
end
end Erdos142.CF

