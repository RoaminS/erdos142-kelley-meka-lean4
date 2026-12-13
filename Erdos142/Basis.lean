module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Erdos142.Iterate

@[expose] public section
open Finset Real
namespace Erdos142
noncomputable section

variable {M : ℕ} [NeZero M]

def ball (M : ℕ) [NeZero M] (S : Finset ℕ) (w : ℝ) : Finset (ZMod M) :=
  univ.filter fun x => ∀ a ∈ S,
    ((min ((a : ZMod M)*x).val (-((a : ZMod M)*x)).val : ℕ) : ℝ) ≤ w*M

def thin (S : Finset ℕ) (ε : ℝ) := ε/(100*(S.card+1:ℝ))

def Reg (M : ℕ) [NeZero M] (S : Finset ℕ) (w ε : ℝ) : Prop :=
  ((ball M S ((1+thin S ε)*w)).card:ℝ) ≤
    (1+ε)*(ball M S ((1-thin S ε)*w)).card

def cut (A B : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  B.filter fun x => x+c ∈ A

def den (A B : Finset (ZMod M)) (c : ZMod M) : ℝ :=
  ((cut A B c).card:ℝ)/B.card

def corr (A : Finset (ZMod M)) (v : ZMod M) : ℝ :=
  (cut A A v).card

def Free3 (A : Finset (ZMod M)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y → x=y

def steps (L : ℝ) : ℕ := ⌈10*(1+L)⌉₊
def depth (L : ℝ) : ℕ := ⌈(10:ℝ)^22*(1+L)^6⌉₊

def AvgHigh (A X T : Finset (ZMod M)) (k : ℕ) (m : ℝ) : Prop :=
  ∀ a b : Fin k → ZMod M, (∀ i, a i ∈ T) → (∀ i, b i ∈ T) →
    1.18*m*(X.card:ℝ)^2 <
      ∑ x ∈ X, ∑ y ∈ X, corr A (x-y+∑ i, (a i-b i))

end
end Erdos142
