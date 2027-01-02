-- corrects: mo-59638
import Mathlib

/-!
MathOverflow 59638 asks for a rubric of rarity. We use effective Baire category
within the countable language of programs for real numbers. The proposed
shortest-description statistic in the question is one possible alternative.

A name computes arbitrarily small rational intervals containing the real.
A proof checker on finite proof codes returns the program whose totality,
correctness as a real name and transcendence it certifies, or rejects.
Soundness is semantic. We count a real if *any* name for it has a proof.
A theorem about a whole family counts for individual names when instantiated.

An effectively meagre set is covered by countably many sets with a uniform
computable procedure for finding a subinterval missing the indicated set.
We express the cover implicitly: layer i consists of points missed by every
output at i. The closed cells below form a basis of tests in the sense that
every nonempty open interval contains a cell with nonempty interior.
The comparison class escapes every such cover, even locally.
-/

namespace OMA.S_mo_59638_c2

open Nat.Partrec

abbrev Cell := (ℕ × ℕ) × ℕ

def unpack (k : ℕ) : Cell := (Nat.unpair k.unpair.1, k.unpair.2)

noncomputable def left (u : Cell) : ℝ := ((u.1.1 : ℝ) - u.1.2) / u.2

def interval (u : Cell) : Set ℝ := Set.Icc (left u) (left u + 1 / (u.2 : ℝ))

def Names (c : Code) (x : ℝ) : Prop :=
  ∀ n : ℕ, ∃ k ∈ c.eval n, n + 2 ≤ (unpack k).2 ∧ x ∈ interval (unpack k)

def computableTranscendentals : Set ℝ :=
  {x | Transcendental ℤ x ∧ ∃ c, Names c x}

def Sound (check : ℕ → Option Code) : Prop :=
  ∀ p c, check p = some c → ∃ x, Names c x ∧ Transcendental ℤ x

def provable (check : ℕ → Option Code) : Set ℝ :=
  {x | ∃ p c, check p = some c ∧ Names c x}

def EffectivelyMeagre (S : Set ℝ) : Prop :=
  ∃ h : ℕ → Cell → Cell, Computable₂ h ∧
    (∀ i u, 2 ≤ u.2 → 2 ≤ (h i u).2 ∧ interval (h i u) ⊆ interval u) ∧
    ∀ x ∈ S, ∃ i, ∀ u : Cell, 2 ≤ u.2 → x ∉ interval (h i u)

theorem main :
    (∀ check : ℕ → Option Code, Computable check → Sound check →
      provable check ⊆ computableTranscendentals ∧ EffectivelyMeagre (provable check)) ∧
    (∀ S : Set ℝ, EffectivelyMeagre S → ∀ u : Cell, 2 ≤ u.2 →
      ∃ x ∈ interval u, x ∈ computableTranscendentals ∧ Liouville x ∧ x ∉ S) := by
  sorry

end OMA.S_mo_59638_c2
