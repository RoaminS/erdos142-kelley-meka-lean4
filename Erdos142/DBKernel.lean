module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Deficit
public import Erdos142.Basis

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G]

def dbI (A : Finset G) (U : G ≃ G) (z : G) : ℝ := if U z ∈ A then 1 else 0

def dbProd (A B : Finset G) (U V : G ≃ G) : ℝ :=
  ∑ z, dbI A U z*dbI B V z

lemma dbMass (A : Finset G) (U : G ≃ G) : ∑ z, dbI A U z = (A.card:ℝ) := by
  calc
    _ = ∑ z : G, (if z ∈ A then (1:ℝ) else 0) :=
      Equiv.sum_comp U (fun z => if z ∈ A then (1:ℝ) else 0)
    _ = _ := by rw [← sum_filter] ; simp

lemma dbBounds (A B R : Finset G) (U V : G ≃ G) (hs : A ⊆ B)
    (ht : R ⊆ B) (h : ∀ z, U z ∈ R → V z ∈ B) :
    A.card-((B.card:ℝ)-R.card) ≤ dbProd A B U V ∧ dbProd A B U V ≤ A.card := by
  constructor
  · rw [← dbMass A U, ← dbMass B U, ← dbMass R U, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun z _ => ?_
    by_cases hr : U z ∈ R
    · simp [dbI,hr,ht hr,h z hr]
    by_cases ha : U z ∈ A
    · simp [dbI,hr,ha,hs ha] ; split <;> norm_num
    simp [dbI,hr,ha]
    split <;> norm_num
  · rw [← dbMass A U]
    refine sum_le_sum fun z _ => ?_
    by_cases ha : U z ∈ A
    · simp [dbI,ha] ; split <;> norm_num
    simp [dbI,ha]

structure DBStats (A B R : Finset G) (m : ℝ) : Prop where
  ab : A ⊆ B
  rb : R ⊆ B
  bp : 0 < (B.card:ℝ)
  mp : 100 ≤ m
  scale : (A.card:ℝ)^2 = B.card*m
  loss : 1000*((B.card:ℝ)-R.card) ≤ A.card

def dbRow (A B : Finset G) (m : ℝ) (U : G ≃ G) (z : G) : ℝ :=
  (B.card*dbI A U z-A.card*dbI B U z)/(B.card*Real.sqrt m)

variable {A B R : Finset G} {m : ℝ}

lemma dbNorm (ht : DBStats A B R m) (U V : G ≃ G) :
    (B.card:ℝ)^2*m*(∑ z, dbRow A B m U z * dbRow A B m V z) =
      ∑ z, (B.card*dbI A U z-A.card*dbI B U z)*(B.card*dbI A V z-A.card*dbI B V z) := by
  have hm : 0 < m := by linarith [ht.mp]
  have hb := ht.bp
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold dbRow
  rw [div_mul_div_comm, ← sq, mul_pow,Real.sq_sqrt hm.le]
  exact mul_div_cancel₀ _ (by positivity)

lemma dbNegative (ht : DBStats A B R m) (U V : G ≃ G)
    (h : ∀ z, U z ∈ R → V z ∈ B) (h' : ∀ z, V z ∈ R → U z ∈ B)
    (hone : dbProd A A U V ≤ 1) :
    ∑ z, dbRow A B m U z * dbRow A B m V z ≤ -(9/10) := by
  have hm : 0 < m := by linarith [ht.mp]
  have hb := ht.bp
  have hba := (dbBounds A B R V U ht.ab ht.rb h').1
  unfold dbProd at hba
  simp_rw [mul_comm (dbI A V _) (dbI B U _)] at hba
  have hneg := rawDeficit univ (dbI A U) (dbI B U) (dbI A V) (dbI B V)
    A.card B.card (B.card-R.card) (by positivity) hb.le hone
    (dbBounds A B R U V ht.ab ht.rb h).1 hba (dbBounds B B R U V (by rfl) ht.rb h).2
  apply le_of_mul_le_mul_left _ (show 0 < (B.card:ℝ)^2*m by positivity)
  rw [dbNorm ht]
  apply hneg.trans
  have hcost := mul_le_mul_of_nonneg_left ht.loss
    (show 0 ≤ (A.card:ℝ)*B.card by positivity)
  linarith only [hcost,sq_nonneg (B.card:ℝ),congrArg (fun n : ℝ => (B.card:ℝ)*n) ht.scale,
    mul_le_mul_of_nonneg_left ht.mp (sq_nonneg (B.card:ℝ))]

lemma dbEdge (ht : DBStats A B R m) (U V : G ≃ G)
    (h : ∀ z, U z ∈ R → V z ∈ B) (h' : ∀ z, V z ∈ R → U z ∈ B) :
    |m*((∑ z, dbRow A B m U z * dbRow A B m V z)+1)| ≤ dbProd A A U V+(1/100)*m := by
  have hb := ht.bp
  have hab := dbBounds A B R U V ht.ab ht.rb h
  have hba := dbBounds A B R V U ht.ab ht.rb h'
  have hbb := dbBounds B B R U V (by rfl) ht.rb h
  have idn (z : G) :
      (B.card*dbI A U z-A.card*dbI B U z)*(B.card*dbI A V z-A.card*dbI B V z) =
      (B.card:ℝ)^2*(dbI A U z*dbI A V z) -
        A.card*(B.card:ℝ)*(dbI A U z*dbI B V z) -
        A.card*(B.card:ℝ)*(dbI A V z*dbI B U z) +
        (A.card:ℝ)^2*(dbI B U z*dbI B V z) := by ring
  have hn := dbNorm ht U V
  simp only [idn,sum_add_distrib,sum_sub_distrib,← mul_sum] at hn
  have hc : (A.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card ht.ab
  have he : 0 ≤ (B.card:ℝ)-R.card := sub_nonneg.mpr (by exact_mod_cast card_le_card ht.rb)
  have hpo : 0 ≤ dbProd A A U V := by
    refine sum_nonneg fun z _ => ?_
    unfold dbI
    split_ifs <;> norm_num
  have hh : 0 ≤ (A.card:ℝ)*B.card := by positivity
  have hcost := mul_le_mul_of_nonneg_left ht.loss hh
  have hcost' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) A.card)) he
  have hsc := congrArg (fun n : ℝ => (B.card:ℝ)*n) ht.scale
  have ab1 := mul_le_mul_of_nonneg_left hab.1 hh
  have ab2 := mul_le_mul_of_nonneg_left hab.2 hh
  have ba1 := mul_le_mul_of_nonneg_left hba.1 hh
  have ba2 := mul_le_mul_of_nonneg_left hba.2 hh
  have bb1 := mul_le_mul_of_nonneg_left hbb.1 (sq_nonneg (A.card:ℝ))
  have bb2 := mul_le_mul_of_nonneg_left hbb.2 (sq_nonneg (A.card:ℝ))
  have haa := mul_nonneg (sq_nonneg (B.card:ℝ)) hpo
  have hn' := mul_nonneg (sq_nonneg (A.card:ℝ)) hb.le
  unfold dbProd at ab1 ab2 ba1 ba2 bb1 bb2 haa ⊢
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  · linarith only [hn,ab2,ba2,bb1,hsc,hcost,hcost',haa,hn']
  · linarith only [hn,ab1,ba1,bb2,hsc,hcost,hn']

variable {M : ℕ} [NeZero M]

lemma dbOne (A B : Finset (ZMod M)) (U V : ZMod M ≃ ZMod M)
    (hf : Free3 A) {x : ZMod M} (hx : x ∈ A) (he : ∀ z, U z+V z=x+x) :
    dbProd (cut A B 0) (cut A B 0) U V ≤ 1 := by
  have ht : (({x} : Finset (ZMod M)).card:ℝ) = 1 := by simp
  rw [← ht, ← dbMass {x} U]
  refine sum_le_sum fun z _ => ?_
  by_cases hu : U z ∈ cut A B 0
  · by_cases hv : V z ∈ cut A B 0
    · have h := hf (U z) (by simpa using (mem_filter.mp hu).2)
        x hx (V z) (by simpa using (mem_filter.mp hv).2) (he z)
      have hx' : x ∈ cut A B 0 := h ▸ hu
      simp [dbI, hv,h,hx']
    simp [dbI,hv] ; split <;> norm_num
  simp [dbI,hu] ; split <;> norm_num

end
end Erdos142

