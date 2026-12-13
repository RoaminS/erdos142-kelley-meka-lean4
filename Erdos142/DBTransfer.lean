module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.DBMoment
public import Erdos142.DBKernel
public import Erdos142.DBLift

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

variable {M : ℕ} [NeZero M]

abbrev dbPlus (x : ZMod M) : ZMod M ≃ ZMod M := Equiv.addLeft x

abbrev dbMinus (x : ZMod M) : ZMod M ≃ ZMod M :=
  (Equiv.addLeft x).trans (Equiv.neg _)

lemma dbCorr (A : Finset (ZMod M)) (U V : ZMod M ≃ ZMod M) (d : ZMod M)
    (h : ∀ z, U z+d=V z) :
    dbProd A A U V = corr A d := by
  rw [corr,← dbMass _ U]
  refine sum_congr rfl fun z _ => ?_
  by_cases hu : U z ∈ A <;> simp [dbI,cut,hu,h]

lemma dbOverlap (A W Z : Finset (ZMod M)) (U : ZMod M → ZMod M ≃ ZMod M)
    (h : ∀ x ∈ W, ∀ z, U x z ∈ A → z ∈ Z) (x : ZMod M) (hx : x ∈ W) (y : ZMod M) :
    overlap Z (fun z t => decide (U t z ∈ A)) x y = dbProd A A (U x) (U y) := by
  unfold dbProd
  rw [← sum_subset (subset_univ Z) (f := fun z => dbI A (U x) z * dbI A (U y) z)
    (fun z _ hz => by simp [dbI, mt (h x hx z) hz])]
  refine sum_congr rfl fun z _ => ?_
  by_cases hu : U x z ∈ A <;> simp [dbI,hu]

def DBPopular (A W : Finset (ZMod M)) (m q : ℝ) : Prop :=
  ∃ X ⊆ W, X.Nonempty ∧ q*W.card ≤ (X.card:ℝ) ∧
    100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*m then (1:ℝ) else 0)
      < (X.card:ℝ)^2

lemma dbSelf (A B R W Z : Finset (ZMod M)) (U : ZMod M → ZMod M ≃ ZMod M)
    (p : ℕ) (m η : ℝ) (ht : DBStats A B R m) (hη : 0 < η) (hw : W.Nonempty)
    (hz : Z.Nonempty) (hzη : Z.card*η ≤ m)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z, U x z ∈ R → U y z ∈ B)
    (hs : ∀ x ∈ W, ∀ z, U x z ∈ A → z ∈ Z)
    (hc : ∀ x y, dbProd A A (U x) (U y) = corr A (x-y))
    (high : (W.card:ℝ)^2*(4/5)^p ≤ gram W W univ
      (fun x => dbRow A B m (U x)) (fun x => dbRow A B m (U x)) (fun _ => 1) (fun _ => 1) p)
    (join : (101/100:ℝ)^(2*p)*(2+100*(6/5)^(2*p)) ≤
      Nat.choose (2*p) p * (4/5:ℝ)^p) :
    DBPopular A W m (η^p) := by
  let sel := fun (z t : ZMod M) => decide (U t z ∈ A)
  have he (x : ZMod M) (hx : x ∈ W) (y : ZMod M) (hy : y ∈ W) :
      |m*((∑ z, dbRow A B m (U x) z * dbRow A B m (U y) z)+1)| ≤
        overlap Z sel x y+(1/100)*m := by
    unfold sel
    rw [dbOverlap A W Z U hs x hx y]
    exact dbEdge ht _ _ (h x hx y hy) (h y hy x hx)
  obtain ⟨X,hx,hL,hbad⟩ := dbSelect W Z (fun x => dbRow A B m (U x)) sel p m η
    (by linarith [ht.mp]) hη hw hz hzη he high join
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hx' : 0 < (X.card:ℝ) := lt_of_lt_of_le (by positivity) hL
  refine ⟨X,hx,card_pos.mp (by exact_mod_cast hx'),hL,?_⟩
  apply lt_of_eq_of_lt _ hbad
  congr 1
  refine sum_congr rfl fun x hx' => sum_congr rfl fun y _ => ?_
  unfold sel
  rw [dbOverlap A W Z U hs x (hx hx') y,hc,show (1.2:ℝ)=6/5 by norm_num]

lemma dbTransfer (A B R C E D K Z : Finset (ZMod M)) (p : ℕ) (m η : ℝ)
    (ht : DBStats (cut A B 0) B R m) (hf : Free3 A) (hp : Even p) (hη : 0 < η)
    (hc : C.Nonempty) (he : E.Nonempty) (hz : Z.Nonempty) (hzη : Z.card*η ≤ m)
    (hsub : ∀ t ∈ D, ∀ y ∈ E, t+y ∈ C)
    (hd : ∀ t ∈ D, ∃ d ∈ A, t=d+d)
    (hck : C ⊆ K) (hek : E ⊆ K)
    (ha : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ R, (x-y)+z ∈ B ∧ (x-y)-z ∈ B)
    (hs : ∀ x ∈ K, ∀ z ∈ B, z-x ∈ Z ∧ -z-x ∈ Z)
    (hfrac : (C.card:ℝ)*(4/5)^p ≤ D.card*(9/10:ℝ)^p)
    (join : (101/100:ℝ)^(2*p)*(2+100*(6/5)^(2*p)) ≤
      Nat.choose (2*p) p * (4/5:ℝ)^p) :
    DBPopular (cut A B 0) C m (η^p) ∨ DBPopular (cut A B 0) E m (η^p) := by
  let A' := cut A B 0
  let F := fun x => dbRow A' B m (dbPlus x)
  let H := fun x => dbRow A' B m (dbMinus x)
  have hneg (x : ZMod M) (hx : x ∈ C) (y : ZMod M) (hy : y ∈ E) (hd' : x-y ∈ D) :
      ∑ z, F x z*H y z ≤ -(9/10) := by
    obtain ⟨t,ht',heq⟩ := hd _ hd'
    apply dbNegative ht (dbPlus x) (dbMinus y)
    · intro z hz
      have hh := (ha x (hck hx) y (hek hy) _ hz).2
      change x-y-(x+z) ∈ B at hh
      change -(y+z) ∈ B
      rwa [show x-y-(x+z) = -(y+z) by abel] at hh
    · intro z hz
      have hh := (ha x (hck hx) y (hek hy) _ hz).2
      change x-y-(-(y+z)) ∈ B at hh
      change x+z ∈ B
      rwa [show x-y-(-(y+z)) = x+z by abel] at hh
    · refine dbOne A B _ _ hf ht' fun z => ?_
      change x+z+(-(y+z))=t+t
      rw [← heq]
      abel
  rcases dbCross C E D F H p hp hc he hsub hneg hfrac with h|h
  · left
    refine dbSelf A' B R C Z dbPlus p m η ht hη hc hz hzη ?_ ?_ ?_ h join
    · intro x hx y hy z hz
      have hh := (ha y (hck hy) x (hck hx) _ hz).1
      change y-x+(x+z) ∈ B at hh
      change y+z ∈ B
      rwa [show y-x+(x+z)=y+z by abel] at hh
    · intro x hx z hz
      have hh := (hs x (hck hx) _ (ht.ab hz)).1
      change x+z-x ∈ Z at hh
      rwa [add_sub_cancel_left] at hh
    · intro x y
      unfold dbProd
      simp_rw [mul_comm (dbI A' (dbPlus x) _) (dbI A' (dbPlus y) _)]
      refine dbCorr A' (dbPlus y) (dbPlus x) _ fun z => ?_
      change y+z+(x-y)=x+z
      abel
  · right
    refine dbSelf A' B R E Z dbMinus p m η ht hη he hz hzη ?_ ?_ ?_ h join
    · intro x hx y hy z hz
      have hh := (ha x (hek hx) y (hek hy) _ hz).1
      change x-y+(-(x+z)) ∈ B at hh
      change -(y+z) ∈ B
      rwa [show x-y+(-(x+z))= -(y+z) by abel] at hh
    · intro x hx z hz
      have hh := (hs x (hek hx) _ (ht.ab hz)).2
      change -(-(x+z))-x ∈ Z at hh
      rwa [neg_neg,add_sub_cancel_left] at hh
    · intro x y
      refine dbCorr A' (dbMinus x) (dbMinus y) _ fun z => ?_
      change -(x+z)+(x-y)= -(y+z)
      abel

end
end Erdos142

