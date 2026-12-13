module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.ShortWalk

@[expose] public section
open Real Finset
namespace Erdos142.Seven
noncomputable section
set_option maxHeartbeats 2600000

lemma rankBudget {L : ℝ} (hl : 0 ≤ L) :
    0 < depth4 L ∧ (depth4 L:ℝ) ≤ 10^23*(1+L)^4 ∧ 0 < walkLen L := by
  unfold depth4 walkLen
  refine ⟨by positivity,?_,by positivity⟩
  have hu : (1:ℝ) ≤ (1+L)^4 := one_le_pow₀ (by linarith)
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (10:ℝ)^22*(1+L)^4)]

lemma thinFive {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L)/10^6)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5) :
    exp (-90*(1+L)) ≤ thin S ε := by
  have hu : (1:ℝ) ≤ (1+L)^5 := one_le_pow₀ (by linarith)
  have he : (10:ℝ)^6 * (100*(S.card+1:ℝ)) ≤ exp (-L-(-90*(1+L))) := by
    refine le_trans ?_ ((expPowerBudget hl 35 5).trans ?_)
    · linarith
    · rw [exp_le_exp]
      norm_num
      linarith
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at he
  rw [thin,hep,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith

lemma shrinkFive {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L)/10^6)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5) {D : ℕ} (hd : D = 1 ∨ D = walkLen L ∨ D = depth4 L) :
    exp (-160*(1+L)) * (200*D) ≤ thin S ε := by
  have hu : (1:ℝ) ≤ (1+L)^4 := one_le_pow₀ (by linarith)
  have hd' : (D:ℝ) ≤ 10^23*(1+L)^4 := by
    rcases hd with rfl|rfl|rfl
    · rw [Nat.cast_one] ; linarith
    · norm_num [walkLen]; linarith
    · exact (rankBudget hl).2.1
  have he : 200*(D:ℝ) ≤ exp (70*(1+L)) := by
    refine le_trans ?_ ((expPowerBudget hl 26 4).trans ?_)
    · linarith
    · rw [exp_le_exp]
      norm_num
      linarith
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_trans ?_ (thinFive hl hep hs)
  rw [exp_le_exp]
  linarith

lemma volumeSeven {j : ℕ} {L w : ℝ} {S : Finset ℕ}
    (hl : 0 ≤ L) (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5)
    (hw : exp (-((j:ℝ)+1)*1000*(1+L)) ≤ w) :
    exp (-(10:ℝ)^32*(1+L)^7) ≤ (w/2)^S.card := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hw' : exp (-((j:ℝ)+1)*1000*(1+L)-1) ≤ w/2 := by
    rw [exp_sub]
    rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
    exact mul_le_mul hw h2 (by norm_num) (lt_of_lt_of_le (exp_pos _) hw).le
  have he : ((j:ℝ)+1)*1000*(1+L)+1 ≤ 10^6*(1+L)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 1+L)]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hw' S.card)
  rw [← exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul hs he (by positivity) (by positivity)]

lemma volumeLogSeven {j : ℕ} {L w M B : ℝ} {S : Finset ℕ}
    (hl : 0 ≤ L) (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5)
    (hw : exp (-((j:ℝ)+1)*1000*(1+L)) ≤ w) (hm : 0 < M)
    (hvol : M*(w/2)^S.card ≤ B) :
    log (M/B) ≤ 10^32*(1+L)^7 := by
  have h := (mul_le_mul_of_nonneg_left (volumeSeven hl hj hs hw) hm.le).trans hvol
  have hb : 0 < B := lt_of_lt_of_le (by positivity) h
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
  rw [log_le_iff_le_exp (by positivity),div_le_iff₀ hb,mul_comm (exp _)]
  exact h

lemma massSeven {N j : ℕ} {L w β B : ℝ} {S : Finset ℕ} (hn : 2 ≤ N)
    (hl : 0 ≤ L) (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5)
    (hw : exp (-((j:ℝ)+1)*1000*(1+L)) ≤ w) (hb : 0.98*exp (-L) ≤ β)
    (hvol : (((2*N+1:ℕ):ℝ))*(w/2)^S.card ≤ B)
    (hbig : 10^40*(1+L)^7 < log N) : 100 ≤ β*(β*B) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have he : exp (-L-1) ≤ β := by
    refine le_trans ?_ hb
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left h2 (exp_pos (-L)).le,exp_pos (-L)]
  have he' : exp (log N+(-(10:ℝ)^32*(1+L)^7)) ≤ B := by
    rw [exp_add,exp_log hn']
    exact (mul_le_mul (by exact_mod_cast (show N ≤ 2*N+1 by omega))
      (volumeSeven hl hj hs hw) (exp_pos _).le (by positivity)).trans hvol
  have h9 : 1+L ≤ (1+L)^7 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 1+L by linarith) (show 1 ≤ 7 by decide)
  have hb' : 0 ≤ β := (exp_pos _).le.trans he
  calc
    _ ≤ exp (5/2)*exp (5/2) := by
      convert mul_le_mul tenExpBudget tenExpBudget (by norm_num) (exp_pos _).le using 1
      norm_num
    _ ≤ exp (-L-1)*(exp (-L-1)*exp (log N+(-(10:ℝ)^32*(1+L)^7))) := by
      simp only [← exp_add,exp_le_exp]
      linarith
    _ ≤ _ := mul_le_mul he (mul_le_mul he he' (exp_pos _).le hb') (by positivity) hb'

variable {M : ℕ} [NeZero M] {S : Finset ℕ} {r p ε L : ℝ}

omit [NeZero M] in
lemma ratioFour {D : ℕ} (hd0 : 0 < D) (hd : D = 1 ∨ D = walkLen L ∨ D = depth4 L)
    (hl : 0 ≤ L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5)
    (hep : ε = exp (-L)/10^6) (he1 : ε ≤ 1) (hr : 0 < r)
    (hlo : thin S ε*r/(200*D) ≤ p) (hhi : p ≤ thin S ε*r/(100*D)) :
    exp (-160*(1+L))*r ≤ p ∧ p ≤ r ∧ 100*D*p ≤ thin S ε*r := by
  have hh := (le_div_iff₀ (by positivity : 0 < 100*(D:ℝ))).mp hhi
  have hp : exp (-160*(1+L))*r ≤ p := by
    apply le_trans _ hlo
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (shrinkFive hl hep hs hd) hr.le]
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd0
  refine ⟨hp,?_,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right (thin_le S he1) hr.le]

lemma selectFour (M : ℕ) [NeZero M]
    (reg : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}, 0 < R → 0 < ε → ε ≤ 1 →
      ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    {D : ℕ} (hd0 : 0 < D) (hd : D = 1 ∨ D = walkLen L ∨ D = depth4 L)
    (hl : 0 ≤ L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^5)
    (hep : ε = exp (-L)/10^6) (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ exp (-160*(1+L))*r ≤ p ∧ p ≤ r ∧
      100*D*p ≤ thin S ε*r ∧ Reg M S p ε := by
  have h := thin_pos S he
  let R := thin S ε*r/(100*D)
  obtain ⟨p,hlo,hhi,hg⟩ := reg M S (by unfold R ; positivity : 0 < R) he he1
  have hh : thin S ε*r/(200*D) ≤ p := by
    refine le_trans (le_of_eq ?_) hlo
    unfold R
    ring
  obtain ⟨a,b,c⟩ := ratioFour hd0 hd hl hs hep he1 hr hh hhi
  exact ⟨p,lt_of_lt_of_le (by positivity) a,a,b,c,hg⟩

lemma frontFour (A X : Finset (ZMod M)) (m : ℝ)
    (hl : 0 ≤ L) (hx : X.Nonempty) (hm : 0 < m)
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < r) (hrg : Reg M S r ε)
    (hp : 0 < p) (hpr : 100*walkLen L*p ≤ thin S ε*r)
    (hX : ∀ x ∈ X, x ∈ ball M S ((1+thin S ε/2)*r))
    (hden : exp (-2000*(1+L)^2) * (ball M S r).card ≤ (X.card:ℝ))
    (hpop : 100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) <
        1.2*m then (1:ℝ) else 0) < (X.card:ℝ)^2) :
    ∃ T ⊆ ball M S p, T.Nonempty ∧
      exp (-(10:ℝ)^19*(1+L)^4)*((ball M S p).card:ℝ) ≤ (T.card:ℝ) ∧
      AvgHigh A X T (walkLen L) m := by
  let Y := ball M S ((1+thin S ε)*r)
  have hy : (Y.card:ℝ) ≤ 2*((ball M S r).card:ℝ) := by
    unfold Y
    exact_mod_cast handoffSize hr he he1 hrg
  have hs : (Y.card:ℝ) ≤ 2*exp (2000*(1+L)^2)*X.card := by
    rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at hden
    linarith
  refine shortExtraction A X (ball M S p) Y m L hx ⟨0,ball_zero S hp.le⟩ hm hl hpop hs ?_ ?_
  · intro x hx' t ht
    have hk : (1:ℝ) ≤ walkLen L := by exact_mod_cast (rankBudget hl).2.2
    refine ball_mono M S ?_ (ball_sub (hX x hx') ht)
    linarith [mul_le_mul_of_nonneg_right hk hp.le]
  · intro x hx' j hj a b ha hb
    have hj' : (j:ℝ) ≤ walkLen L := by exact_mod_cast hj
    have hsum : (∑ i, (a i-b i)) ∈ ball M S (j*(p+p)) :=
      handoffSum (fun i => ball_sub (ha i) (hb i))
    refine ball_mono M S ?_ (ball_add (hX x hx') hsum)
    linarith [mul_le_mul_of_nonneg_right hj' hp.le,Nat.cast_nonneg (α:=ℝ) j,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hp.le]

end
end Erdos142.Seven
