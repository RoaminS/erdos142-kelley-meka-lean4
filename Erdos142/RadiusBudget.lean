module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Basis

@[expose] public section
open Real Finset
namespace Erdos142
noncomputable section

lemma depthBudget {L : ℝ} (hl : 0 ≤ L) :
    0 < depth L ∧ (depth L:ℝ) ≤ 10^23*(1+L)^6 ∧ 0 < steps L := by
  unfold depth steps
  refine ⟨by positivity,?_,by positivity⟩
  have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (10:ℝ)^22*(1+L)^6)]

lemma tenExpBudget : (10:ℝ) ≤ exp (5/2) := by
  calc
    _ ≤ (1/10+1:ℝ)^25 := by norm_num
    _ ≤ (exp (1/10))^25 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = _ := by rw [← exp_nat_mul] ; norm_num

lemma expPowerBudget {L : ℝ} (hl : 0 ≤ L) (a b : ℕ) :
    (10:ℝ)^a * (1+L)^b ≤ exp ((a:ℝ)*(5/2) + (b:ℝ)*L) := by
  rw [exp_add,exp_nat_mul,exp_nat_mul]
  have hu : 1+L ≤ exp L := by linarith [add_one_le_exp L]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) tenExpBudget _)
    (pow_le_pow_left₀ (by positivity) hu _) (by positivity) (by positivity)

lemma thinBudget {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L)/10^6)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7) :
    exp (-90*(1+L)) ≤ thin S ε := by
  have hu : (1:ℝ) ≤ (1+L)^7 := one_le_pow₀ (by linarith)
  have he : (10:ℝ)^6 * (100*(S.card+1:ℝ)) ≤ exp (-L-(-90*(1+L))) := by
    refine le_trans ?_ ((expPowerBudget hl 35 7).trans ?_)
    · linarith
    · rw [exp_le_exp]
      norm_num
      linarith
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at he
  rw [thin,hep,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith

lemma thinLogBudget {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L)/10^6)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7) :
    log (1/thin S ε) ≤ 90*(1+L) := by
  have hh := log_le_log (exp_pos _) (thinBudget hl hep hs)
  rw [log_exp] at hh
  rw [one_div,log_inv]
  linarith

lemma shrinkBudget {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L)/10^6)
    (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7) {D : ℕ} (hd : D = 1 ∨ D = steps L ∨ D = depth L) :
    exp (-160*(1+L)) * (200*D) ≤ thin S ε := by
  have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  have hd' : (D:ℝ) ≤ 10^23*(1+L)^6 := by
    rcases hd with rfl|rfl|rfl
    · rw [Nat.cast_one] ; linarith
    · have h : 1+L ≤ (1+L)^6 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ 1+L by linarith) (show 1 ≤ 6 by decide)
      unfold steps
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*(1+L))]
    · exact (depthBudget hl).2.1
  have he : 200*(D:ℝ) ≤ exp (70*(1+L)) := by
    refine le_trans ?_ ((expPowerBudget hl 26 6).trans ?_)
    · linarith
    · rw [exp_le_exp]
      norm_num
      linarith
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_trans ?_ (thinBudget hl hep hs)
  rw [exp_le_exp]
  linarith

lemma volumeFactorBudget {j : ℕ} {L w : ℝ} {S : Finset ℕ}
    (hl : 0 ≤ L) (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7)
    (hw : exp (-((j:ℝ)+1)*1000*(1+L)) ≤ w) :
    exp (-(10:ℝ)^32*(1+L)^9) ≤ (w/2)^S.card := by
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

lemma volumeLogBudget {j : ℕ} {L w M B : ℝ} {S : Finset ℕ}
    (hl : 0 ≤ L) (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7)
    (hw : exp (-((j:ℝ)+1)*1000*(1+L)) ≤ w) (hm : 0 < M)
    (hvol : M*(w/2)^S.card ≤ B) :
    log (M/B) ≤ 10^32*(1+L)^9 := by
  have h := (mul_le_mul_of_nonneg_left (volumeFactorBudget hl hj hs hw) hm.le).trans hvol
  have hb : 0 < B := lt_of_lt_of_le (by positivity) h
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
  rw [log_le_iff_le_exp (by positivity),div_le_iff₀ hb,mul_comm (exp _)]
  exact h

lemma massBudget {N j : ℕ} {L w β B : ℝ} {S : Finset ℕ} (hn : 2 ≤ N)
    (hl : 0 ≤ L) (hj : (j:ℝ) ≤ 200*L) (hs : (S.card:ℝ) ≤ 10^26*(1+L)^7)
    (hw : exp (-((j:ℝ)+1)*1000*(1+L)) ≤ w) (hb : 0.98*exp (-L) ≤ β)
    (hvol : (((2*N+1:ℕ):ℝ))*(w/2)^S.card ≤ B)
    (hbig : 10^40*(1+L)^9 < log N) : 100 ≤ β*(β*B) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have he : exp (-L-1) ≤ β := by
    refine le_trans ?_ hb
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left h2 (exp_pos (-L)).le,exp_pos (-L)]
  have he' : exp (log N+(-(10:ℝ)^32*(1+L)^9)) ≤ B := by
    rw [exp_add,exp_log hn']
    exact (mul_le_mul (by exact_mod_cast (show N ≤ 2*N+1 by omega))
      (volumeFactorBudget hl hj hs hw) (exp_pos _).le (by positivity)).trans hvol
  have h9 : 1+L ≤ (1+L)^9 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 1+L by linarith) (show 1 ≤ 9 by decide)
  have hb' : 0 ≤ β := (exp_pos _).le.trans he
  calc
    _ ≤ exp (5/2)*exp (5/2) := by
      convert mul_le_mul tenExpBudget tenExpBudget (by norm_num) (exp_pos _).le using 1
      norm_num
    _ ≤ exp (-L-1)*(exp (-L-1)*exp (log N+(-(10:ℝ)^32*(1+L)^9))) := by
      simp only [← exp_add,exp_le_exp]
      linarith
    _ ≤ _ := mul_le_mul he (mul_le_mul he he' (exp_pos _).le hb') (by positivity) hb'

end
end Erdos142
