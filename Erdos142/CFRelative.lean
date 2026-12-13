module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.CFCharacters
public import Erdos142.Transfer

@[expose] public section
open Finset
open scoped ComplexConjugate
namespace Erdos142.CF
noncomputable section

variable {M : ℕ} [NeZero M]

def orient (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

lemma orient_norm (z : ℂ) : ‖orient z‖ ≤ 1 := by
  simp only [orient,norm_div,RCLike.norm_conj,Complex.norm_real,norm_norm]
  by_cases h : z = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h)]

lemma orient_re (z : ℂ) : (orient z * z).re = ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  have he : orient z * z = (‖z‖ : ℂ) := by
    rw [orient,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,div_eq_iff hn]
    push_cast
    ring
  rw [he,Complex.ofReal_re]

def aligned (T : Finset (ZMod M)) (x a : ZMod M) : ℝ :=
  (orient (coeff T a) * phase a x).re

lemma aligned_bound (T : Finset (ZMod M)) (x a : ZMod M) : |aligned T x a| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,phase_norm,mul_one]
  exact orient_norm _

def rf (T Λ : Finset (ZMod M)) (x : ZMod M) :=
  ∏ a ∈ Λ, (1+aligned T x a/8)

lemma rf_nonneg (T Λ : Finset (ZMod M)) (x : ZMod M) : 0 ≤ rf T Λ x := by
  exact prod_nonneg fun a _ => by linarith [(abs_le.mp (aligned_bound T x a)).1]

lemma rf_lower (T Λ : Finset (ZMod M)) (h : ∀ a ∈ Λ, large T a) :
    (T.card:ℝ)*Real.exp (Λ.card/32) ≤ ∑ x ∈ T, rf T Λ x := by
  refine rieszMean T Λ (aligned T) (fun x _ a _ => aligned_bound T x a) ?_
  intro a ha
  unfold aligned
  rw [← Complex.re_sum,← mul_sum]
  change _ ≤ (orient (coeff T a) * coeff T a).re
  rw [orient_re]
  exact h a ha

variable {Ω : Type} [Fintype Ω]

def spec (p : Ω → ZMod M) (T Λ : Finset (ZMod M)) (b : ZMod M) :=
  ∑ i, (rf T Λ (p i) : ℂ) * phase b (p i)

lemma spec_insert (p : Ω → ZMod M) (T Λ : Finset (ZMod M)) (a b : ZMod M)
    (ha : a ∉ Λ) :
    spec p T (insert a Λ) b - spec p T Λ b =
      (orient (coeff T a) * spec p T Λ (b+a) +
        conj (orient (coeff T a)) * spec p T Λ (b-a)) / 16 := by
  unfold spec
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  let z := orient (coeff T a) * phase a (p i)
  have hc : (↑(aligned T (p i) a) : ℂ) = (z+conj z)/2 := by
    change (↑z.re : ℂ) = _
    rw [Complex.add_conj]
    push_cast
    ring
  unfold rf
  rw [prod_insert ha,phase_add_left,phase_sub_left]
  push_cast
  rw [hc]
  unfold z
  rw [map_mul]
  ring

lemma spec_change (p : Ω → ZMod M) (T Λ : Finset (ZMod M)) (a b : ZMod M)
    (ha : a ∉ Λ) {E : ℝ}
    (h : ‖spec p T Λ (b+a)‖ ≤ E) (h' : ‖spec p T Λ (b-a)‖ ≤ E) :
    ‖spec p T (insert a Λ) b‖ ≤ ‖spec p T Λ b‖ + E := by
  have hi : ∀ u v : ℂ, ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by
    intro u v
    simpa [add_comm v (u-v)] using norm_add_le v (u-v)
  refine (hi _ (spec p T Λ b)).trans (add_le_add le_rfl ?_)
  rw [spec_insert p T Λ a b ha,norm_div]
  have h1 := mul_le_mul_of_nonneg_right (orient_norm (coeff T a)) (norm_nonneg (spec p T Λ (b+a)))
  have h2 := mul_le_mul_of_nonneg_right (orient_norm (coeff T a)) (norm_nonneg (spec p T Λ (b-a)))
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  norm_num
  linarith [norm_nonneg (spec p T Λ (b+a))]

def gap (b x : ZMod M) := ‖1-phase b x‖

lemma gap_neg (b x : ZMod M) : gap (-b) x = gap b x := by
  unfold gap
  rw [phase_symm (-b),phase_neg,phase_symm x b]
  simpa only [map_sub,map_one] using RCLike.norm_conj ((1:ℂ)-phase b x)

lemma gap_le (a b x : ZMod M) : gap (b+a) x ≤ gap b x + gap a x := by
  unfold gap
  rw [phase_add_left]
  have h := norm_add_le ((1:ℂ)-phase b x) (phase b x*(1-phase a x))
  rw [norm_mul,phase_norm,one_mul] at h
  convert h using 2
  ring_nf

def Bad (Q Λ : Finset (ZMod M)) (ζ η : ℝ) (b : ZMod M) :=
  ∃ x, (∀ a, large Q a → gap a x ≤ ζ) ∧ (∀ a ∈ Λ, gap a x ≤ η) ∧
    ζ + Λ.card * η < gap b x

lemma bad_more (Q Λ : Finset (ZMod M)) (ζ η : ℝ) (a b : ZMod M)
    (he : 0 ≤ η) (ha : a ∉ Λ) (h : Bad Q (insert a Λ) ζ η b) :
    Bad Q Λ ζ η b ∧ Bad Q Λ ζ η (b+a) ∧ Bad Q Λ ζ η (b-a) := by
  obtain ⟨x,hq,hl,hb⟩ := h
  have hax := hl a (mem_insert_self _ _)
  have hl' : ∀ c ∈ Λ, gap c x ≤ η := fun c hc => hl c (mem_insert_of_mem hc)
  rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one] at hb
  have hp := gap_le (-a) (b+a) x
  have hm := gap_le a (b-a) x
  rw [add_neg_cancel_right,gap_neg] at hp
  rw [sub_add_cancel] at hm
  exact ⟨⟨x,hq,hl',by linarith⟩,⟨x,hq,hl',by linarith⟩,⟨x,hq,hl',by linarith⟩⟩

def Flat (Q T Λ : Finset (ZMod M)) (ζ η : ℝ) :=
  ∀ b, large T b → ¬ Bad Q Λ ζ η b

/-- Greedy selection measured by failure to almost annihilate a spectrum.
The extra frequency forces only its two neighbours in the Fourier recurrence. -/
theorem greedy (p : Ω → ZMod M) (Q T : Finset (ZMod M)) (ζ η δ : ℝ)
    (he : 0 ≤ η) (hez : η ≤ ζ) (_hd : 0 ≤ δ)
    (h0 : ∀ b, ¬ large Q b → ‖∑ i, phase b (p i)‖ ≤ δ) (j : ℕ) :
    (∃ Λ : Finset (ZMod M), Λ.card ≤ j ∧ Flat Q T Λ ζ η) ∨
    (∃ Λ : Finset (ZMod M), Λ.card = j ∧ (∀ a ∈ Λ, large T a) ∧
      ‖spec p T Λ 0‖ ≤ Fintype.card Ω + (2^j-1)*δ ∧
      ∀ b, Bad Q Λ ζ η b → ‖spec p T Λ b‖ ≤ 2^j * δ) := by
  induction j with
  | zero =>
    right
    refine ⟨∅,rfl,by simp,by simp [spec,rf],?_⟩
    intro b hb
    obtain ⟨x,hq,_,hg⟩ := hb
    simpa [spec,rf] using h0 b (fun h => (not_lt.mpr (hq b h)) (by simpa using hg))
  | succ j ih =>
    rcases ih with ⟨Λ,hl,hf⟩|⟨Λ,hl,ht,hz,hs⟩
    · exact Or.inl ⟨Λ,by omega,hf⟩
    by_cases hf : Flat Q T Λ ζ η
    · exact Or.inl ⟨Λ,by omega,hf⟩
    unfold Flat at hf
    push Not at hf
    obtain ⟨a,hta,ha⟩ := hf
    have han : a ∉ Λ := by
      intro h
      obtain ⟨x,_,hx,hg⟩ := ha
      linarith [hx a h,show 0 ≤ (Λ.card:ℝ)*η by positivity]
    right
    refine ⟨insert a Λ,by rw [card_insert_of_notMem han,hl],?_,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hta
      · exact ht b hb
    · have hna : Bad Q Λ ζ η (-a) := by
        obtain ⟨x,hq,hx,hg⟩ := ha
        exact ⟨x,hq,hx,by rwa [gap_neg]⟩
      have hp := spec_change p T Λ a 0 han (by simpa using hs a ha : ‖spec p T Λ (0+a)‖ ≤ 2^j*δ)
        (by simpa using hs _ hna)
      rw [pow_succ]
      linarith
    · intro b hb
      obtain ⟨h,hp,hm⟩ := bad_more Q Λ ζ η a b he han hb
      have h' := spec_change p T Λ a b han (hs _ hp) (hs _ hm)
      rw [pow_succ]
      linarith [hs b h]
end
end Erdos142.CF

