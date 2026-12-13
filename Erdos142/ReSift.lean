module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.LowerThreeClose

@[expose] public section
open Finset Real
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2400000

variable {M : ℕ} [NeZero M]

def Cap (A X : Finset (ZMod M)) (m : ℝ) : Prop :=
  (∑ x ∈ X, ∑ y ∈ X, corr A (x-y)) ≤ 1000*m*(X.card:ℝ)^2

lemma column (A X Z : Finset (ZMod M)) (hx : X.Nonempty) (hz : Z.Nonempty)
    {m η : ℝ} (hm : 0 < m) (hη : 0 < η) (h1 : η ≤ 1) (hsize : Z.card*η ≤ m)
    (hs : ∀ x ∈ X, ∀ z, x+z ∈ A → z ∈ Z) (h : ¬Cap A X m) :
    DBPopular A X (2*m) η := by
  let B := fun z x => decide (x+z ∈ A)
  let bad := fun x y => if corr A (x-y) < 1.2*(2*m) then (1:ℝ) else 0
  have pos : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr hx
  have eq (x) (hx' : x ∈ X) (y) : overlap Z B x y = corr A (x-y) := by
    change overlap Z (fun z t => decide (dbPlus t z ∈ A)) x y = _
    rw [dbOverlap A X Z dbPlus hs x hx' y]
    unfold dbProd
    simp_rw [mul_comm (dbI A (dbPlus x) _) (dbI A (dbPlus y) _)]
    refine dbCorr A (dbPlus y) (dbPlus x) _ fun z => ?_
    change y+z+(x-y)=x+z
    abel
  have point (x) (hx' : x ∈ X) (y) :
      corr A (x-y)-240*m ≤ (1-100*bad x y)*overlap Z B x y^1 := by
    rw [pow_one,eq x hx' y]
    unfold bad
    split <;> linarith
  have hi := sum_le_sum (s:=X) fun x hx' => sum_le_sum (s:=X) fun y _ => point x hx' y
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hi
  have bound : (Z.card:ℝ)^1*(η*(X.card:ℝ))^2 ≤
      potential Z B (fun x y => 1-100*bad x y) X 1 := by
    unfold Cap at h
    unfold potential
    rw [pow_one,mul_pow,← mul_assoc]
    have he : (Z.card:ℝ)*η^2 ≤ m := by
      rw [sq,← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) h1).trans hsize
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (X.card:ℝ)),
      show 0 < m*(X.card:ℝ)^2 by positivity]
  obtain ⟨Y,hy,hy',hb⟩ := popularFibre Z hz B 1 X bad
    (by intros; unfold bad; split <;> norm_num) 100 _ (by norm_num) (by positivity) bound
  have hY : η*X.card ≤ (Y.card:ℝ) := by
    by_contra! hlt
    nlinarith [Nat.cast_nonneg (α:=ℝ) Y.card]
  have hp := lt_of_lt_of_le (by positivity : 0 < η*X.card) hY
  exact ⟨Y,hy,card_pos.mp (by exact_mod_cast hp),hY,hb⟩

omit [NeZero M] in
lemma capStop (A X : Finset (ZMod M)) {m : ℝ} (hm : (A.card:ℝ) ≤ m) :
    Cap A X m := by
  have hi (x y : ZMod M) : corr A (x-y) ≤ m :=
    le_trans (by unfold corr cut; exact_mod_cast card_le_card (filter_subset _ A)) hm
  have h := sum_le_sum (s:=X) fun x _ => sum_le_sum (s:=X) fun y _ => hi x y
  simp only [sum_const,nsmul_eq_mul] at h
  unfold Cap
  linarith [mul_nonneg ((Nat.cast_nonneg _).trans hm) (sq_nonneg (X.card:ℝ))]

lemma doublingStop {β L : ℝ} (hl : 0 ≤ L) (hb : 0.98*exp (-L) ≤ β) :
    1 ≤ (2:ℝ)^⌈4*(1+L)⌉₊*β := by
  have h2 : exp (1/2:ℝ) ≤ 2 := by
    rw [← neg_neg (1/2:ℝ),exp_neg]
    exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp (-(1/2))])
  let J := ⌈4*(1+L)⌉₊
  have hj : 4*(1+L) ≤ J := Nat.le_ceil _
  have bound : 2 ≤ exp (1/2:ℝ)^J * exp (-L) := by
    rw [← exp_nat_mul,← exp_add]
    linarith [add_one_le_exp ((J:ℝ)*(1/2)+ -L)]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le h2 J) hb
    (by positivity) (by positivity))
  linarith

theorem resift (A W Z : Finset (ZMod M)) {L β : ℝ} (hl : 0 ≤ L)
    (hb : 0.98*exp (-L) ≤ β) (hb1 : β ≤ 1) (ha : A.Nonempty)
    (hz : Z.Nonempty) (hsize : Z.card*(β^2/2) ≤ β*A.card)
    (hs : ∀ x ∈ W, ∀ z, x+z ∈ A → z ∈ Z)
    (h : DBPopular A W (β*A.card) (exp (-1000*(1+L)^2))) :
    ∃ (δ : ℝ) (X : Finset (ZMod M)), β ≤ δ ∧ X ⊆ W ∧ X.Nonempty ∧
      exp (-2000*(1+L)^2)*W.card ≤ (X.card:ℝ) ∧ Cap A X (δ*A.card) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*(δ*A.card) then (1:ℝ) else 0)
        < (X.card:ℝ)^2 := by
  let J := ⌈4*(1+L)⌉₊
  let η := β^2/2
  let d := fun j : ℕ => (2:ℝ)^j*β
  let q := exp (-1000*(1+L)^2)
  have hp := lt_of_lt_of_le (by positivity) hb
  have he : 0 < η := by unfold η; positivity
  have he1 : η ≤ 1 := by unfold η; nlinarith
  have hd (j : ℕ) : β ≤ d j := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
  have hk : J ≤ 2*⌈100*(1+L)⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith [Nat.le_ceil (100*(1+L))]
  have hq (j : ℕ) (hj : j ≤ J) : exp (-2000*(1+L)^2) ≤ η^j*q := by
    have hh : q ≤ η^j := (fibreScale hl hb).trans
      (pow_le_pow_of_le_one he.le he1 (hj.trans hk))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by unfold q; positivity))
    unfold q
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  by_contra hn
  have more (j : ℕ) (hj : j ≤ J) : DBPopular A W (d j*A.card) (η^j*q) →
      DBPopular A W (d (j+1)*A.card) (η^(j+1)*q) := by
    rintro ⟨X,hx,hx',hcard,hbad⟩
    have hcap : ¬Cap A X (d j*A.card) := fun hc => hn
      ⟨d j,X,hd j,hx,hx', (mul_le_mul_of_nonneg_right (hq j hj) (Nat.cast_nonneg _)).trans
        hcard,hc,hbad⟩
    have hp' := hp.trans_le (hd j)
    have ha' := card_pos.mpr ha
    obtain ⟨Y,hy,hy',hyc,hyb⟩ := column A X Z hx' hz (m:=d j*A.card) (by positivity) he he1
      (hsize.trans (mul_le_mul_of_nonneg_right (hd j) (Nat.cast_nonneg _)))
      (fun x h => hs x (hx h)) hcap
    have eq : d (j+1)*A.card = 2*(d j*A.card) := by unfold d; rw [pow_succ]; ring
    rw [eq]
    refine ⟨Y,hy.trans hx,hy',?_,hyb⟩
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hcard he.le]
  have reach (j : ℕ) (hj : j ≤ J+1) : DBPopular A W (d j*A.card) (η^j*q) := by
    induction j with
    | zero => simpa [d,q] using h
    | succ i ih => exact more i (by omega) (ih (by omega))
  obtain ⟨X,hx,hx',hcard,hbad⟩ := reach J (by omega)
  exact hn ⟨d J,X,hd J,hx,hx', (mul_le_mul_of_nonneg_right (hq J le_rfl) (Nat.cast_nonneg _)).trans
    hcard,capStop A X (le_mul_of_one_le_left (Nat.cast_nonneg _) (doublingStop hl hb)),hbad⟩

end
end Erdos142.Seven

