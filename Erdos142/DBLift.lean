module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Basis

@[expose] public section
open Finset
namespace Erdos142
noncomputable section

variable {M : ℕ} [NeZero M]

def dbDbl (x : ZMod M) := x+x

omit [NeZero M] in
lemma dbInv (ho : Odd M) : ∃ t : ZMod M, t+t=1 := by
  obtain ⟨k,hk⟩ := ho
  refine ⟨k+1,?_⟩
  have hh : (2:ZMod M)*k+1=0 := by
    calc
      _ = ((2*k+1:ℕ):ZMod M) := by push_cast ; rfl
      _ = 0 := by rw [← hk,ZMod.natCast_self]
  calc
    _ = (2:ZMod M)*k+1+1 := by ring
    _ = 1 := by rw [hh,zero_add]

omit [NeZero M] in
lemma dbInj (ho : Odd M) : Function.Injective (dbDbl (M:=M)) := by
  obtain ⟨t,ht⟩ := dbInv ho
  have h (x : ZMod M) : t*dbDbl x = x := by
    unfold dbDbl
    rw [mul_add, ← add_mul,ht,one_mul]
  intro x y he
  rw [← h x,he,h]

/-- Lift the frequency list without merging different representatives.  Using
only residue representatives could enlarge the regularity tolerance. -/
lemma dbLift (ho : Odd M) (S : Finset ℕ) :
    ∃ S' : Finset ℕ, S'.card = S.card ∧
    ∀ r : ℝ, ball M S' r = (ball M S r).image dbDbl := by
  obtain ⟨t,ht⟩ := dbInv ho
  let f (a : ℕ) := ((a:ZMod M)*t).val+a*M
  have hmono (a b : ℕ) (hab : a < b) : f a < f b := by
    have h := Nat.mul_le_mul_right M hab
    change (a+1)*M ≤ b*M at h
    rw [Nat.add_mul,one_mul] at h
    have hv := ZMod.val_lt ((a:ZMod M)*t)
    unfold f
    omega
  have hinj : Function.Injective f := StrictMono.injective (fun _ _ h => hmono _ _ h)
  refine ⟨S.image f,card_image_of_injective _ hinj,?_⟩
  have he (a : ℕ) (x : ZMod M) : (f a:ZMod M)*dbDbl x = (a:ZMod M)*x := by
    have hm : (f a : ZMod M) = (a:ZMod M)*t := by
      unfold f
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero,ZMod.natCast_zmod_val]
    rw [hm,mul_assoc]
    unfold dbDbl
    rw [mul_add, ← add_mul,ht,one_mul]
  have hball (x : ZMod M) (r : ℝ) : dbDbl x ∈ ball M (S.image f) r ↔ x ∈ ball M S r := by
    simp only [ball,mem_filter,mem_univ,true_and,forall_mem_image,he]
  intro r
  ext x
  constructor
  · intro hx
    have h : dbDbl (t*x) = x := by unfold dbDbl ; rw [← add_mul, ht, one_mul]
    exact mem_image.mpr ⟨t*x,(hball _ _).mp (by rw [h] ; exact hx),h⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hball _ _).mpr hz

lemma dbReg (ho : Odd M) {S T : Finset ℕ} (ht : T.card = S.card)
    (ht' : ∀ r : ℝ, ball M T r = (ball M S r).image dbDbl)
    {r ε : ℝ} (hr : Reg M S r ε) : Reg M T r ε := by
  have e : thin T ε = thin S ε := by simp [thin,ht]
  unfold Reg at hr ⊢
  rw [e,ht',ht',card_image_of_injective _ (dbInj ho),card_image_of_injective _ (dbInj ho)]
  exact hr

end
end Erdos142

