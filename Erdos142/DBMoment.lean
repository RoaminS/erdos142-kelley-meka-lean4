module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Transfer
public import Erdos142.Deficit
public import Erdos142.Moments

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

/-- The factor |C||E| comes from counting with the displaced window instead
of comparing the sizes of C and C−C. -/
lemma dbCross {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (C E D : Finset G) (F H : G → G → ℝ)
    (p : ℕ) (hp : Even p) (hc : C.Nonempty) (he : E.Nonempty)
    (hsub : ∀ t ∈ D, ∀ y ∈ E, t+y ∈ C)
    (hneg : ∀ x ∈ C, ∀ y ∈ E, x-y ∈ D → ∑ z, F x z*H y z ≤ -(9/10))
    (hfrac : (C.card:ℝ)*(4/5)^p ≤ D.card*(9/10:ℝ)^p) :
    (C.card:ℝ)^2*(4/5)^p ≤ gram C C univ F F (fun _ => 1) (fun _ => 1) p ∨
    (E.card:ℝ)^2*(4/5)^p ≤ gram E E univ H H (fun _ => 1) (fun _ => 1) p := by
  let R := fun x y => (∑ z, F x z*H y z)^p
  have mass : (E.card:ℝ)*C.card*(4/5)^p ≤ ∑ x ∈ C, ∑ y ∈ E, R x y := by
    have eq : (∑ y ∈ E, ((C.filter fun x => x-y ∈ D).card:ℝ)) = E.card*(D.card:ℝ) := by
      exact_mod_cast transferMass C D E hsub
    rw [sum_comm]
    calc
      _ ≤ (E.card:ℝ)*(D.card*(9/10:ℝ)^p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = ∑ y ∈ E, ((C.filter fun x => x-y ∈ D).card:ℝ)*(9/10)^p := by
        rw [← sum_mul,eq,mul_assoc]
      _ ≤ _ := by
        refine sum_le_sum fun y hy => ?_
        let U := C.filter fun x => x-y ∈ D
        calc
          _ = ∑ _x ∈ U, (9/10:ℝ)^p := by simp [U]
          _ ≤ ∑ x ∈ U, R x y := by
            refine sum_le_sum fun x hx => ?_
            obtain ⟨hx,hxy⟩ := mem_filter.mp hx
            have hh := hneg x hx y hy hxy
            unfold R
            rw [← hp.neg_pow (∑ z, F x z*H y z)]
            exact pow_le_pow_left₀ (by norm_num) (by linarith) p
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => hp.pow_nonneg _
  have factor (U V : Finset G) (A B : G → G → ℝ) (s t : ℝ) :
      gram U V univ A B (fun _ => s) (fun _ => t) p =
        s*t * gram U V univ A B (fun _ => 1) (fun _ => 1) p := by
    simp only [gram,one_mul,mul_sum]
  have mixed : gram C E univ F H (fun _ => 1) (fun _ => 1) p =
      ∑ x ∈ C, ∑ y ∈ E, R x y := by simp only [gram,R,one_mul]
  have t := tensorCompare C E univ F H p (fun _ => (E.card:ℝ)) (fun _ => (C.card:ℝ))
  rw [factor C E F H (E.card:ℝ) (C.card:ℝ),factor C C F F (E.card:ℝ) (E.card:ℝ),
    factor E E H H (C.card:ℝ) (C.card:ℝ),mixed] at t
  have hcp : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hc
  have hep : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr he
  by_contra! h
  have h1 := mul_lt_mul_of_pos_left h.1 (mul_pos hep hep)
  have h2 := mul_lt_mul_of_pos_left h.2 (mul_pos hcp hcp)
  have h3 := mul_le_mul_of_nonneg_left mass (mul_pos hep hcp).le
  linarith only [t,h1,h2,h3]

/-- Selection with the loss due to boundary trimming already budgeted in
the central moment. -/
lemma dbSelect {G : Type} [Fintype G]
    (W Z : Finset G) (F : G → G → ℝ) (B : G → G → Bool)
    (p : ℕ) (m η : ℝ) (hm : 0 < m) (hη : 0 < η) (hw : W.Nonempty) (hz : Z.Nonempty)
    (hzη : Z.card*η ≤ m)
    (edge : ∀ x ∈ W, ∀ y ∈ W, |m*((∑ i, F x i*F y i)+1)| ≤ overlap Z B x y+(1/100)*m)
    (high : (W.card:ℝ)^2*(4/5)^p ≤ gram W W univ F F (fun _ => 1) (fun _ => 1) p)
    (join : (101/100:ℝ)^(2*p)*(2+100*(6/5)^(2*p)) ≤
      Nat.choose (2*p) p * (4/5:ℝ)^p) :
    ∃ X ⊆ W, η^p*W.card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if overlap Z B x y < (6/5)*m then (1:ℝ) else 0)
      < (X.card:ℝ)^2 := by
  let L := (η^p*W.card)^2
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hl : 0 < L := by unfold L ; positivity
  have zcost : (Z.card:ℝ)^(2*p)*L ≤ m^(2*p)*(W.card:ℝ)^2 := by
    unfold L
    rw [mul_pow,← pow_mul,Nat.mul_comm p 2,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hzη _) (by positivity)
  have hnum :
      (1+1/100:ℝ)^(2*p) * ((Z.card:ℝ)^(2*p)*L + (W.card:ℝ)^2*(100*((6/5)*m)^(2*p))
        + (W.card:ℝ)^2*m^(2*p)) ≤
        m^(2*p)*(Nat.choose (2*p) p * gram W W univ F F (fun _ => 1) (fun _ => 1) p) := by
    calc
      _ ≤ (1+1/100:ℝ)^(2*p) * (m^(2*p)*(W.card:ℝ)^2 + (W.card:ℝ)^2*(100*((6/5)*m)^(2*p))
            + (W.card:ℝ)^2*m^(2*p)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add zcost le_rfl) le_rfl) (by positivity)
      _ = (m^(2*p)*(W.card:ℝ)^2)*((101/100:ℝ)^(2*p)*(2+100*(6/5)^(2*p))) := by
        rw [mul_pow (6/5:ℝ)]
        ring
      _ ≤ (m^(2*p)*(W.card:ℝ)^2)*(Nat.choose (2*p) p*(4/5:ℝ)^p) :=
        mul_le_mul_of_nonneg_left join (by positivity)
      _ = m^(2*p)*((Nat.choose (2*p) p:ℝ)*((W.card:ℝ)^2*(4/5)^p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left high (by positivity)) (by positivity)
  obtain ⟨X,hx,hL,hbad⟩ := gramToFibre W Z hz B univ F (2*p) p (by omega)
    m (1/100) 100 ((6/5)*m) L hm.le (by norm_num) (by norm_num) (by positivity) hl edge hnum
  unfold L at hL
  exact ⟨X,hx,by nlinarith [Nat.cast_nonneg (α:=ℝ) X.card],hbad⟩

end
end Erdos142

