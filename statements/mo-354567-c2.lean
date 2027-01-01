-- corrects: mo-354567
import Mathlib

open Filter Cardinal

namespace OMA.S_mo_354567_c2

def Dominating (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, g ≤ᶠ[atTop] f

def Unbounded (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, ¬ f ≤ᶠ[atTop] g

noncomputable def b : Cardinal :=
  sInf {c : Cardinal | ∃ F : Set (ℕ → ℕ), Unbounded F ∧ c = #F}

noncomputable def d : Cardinal :=
  sInf {c : Cardinal | ∃ F : Set (ℕ → ℕ), Dominating F ∧ c = #F}

/-- On ℕ these are precisely the nonprincipal ultrafilters. -/
def Free (U : Ultrafilter ℕ) : Prop := (U : Filter ℕ) ≤ atTop

abbrev Star (U : Ultrafilter ℕ) := Germ (U : Filter ℕ) ℝ

def Infinitesimal (U : Ultrafilter ℕ) (x : Star U) : Prop :=
  0 < x ∧ ∀ r : ℝ, 0 < r → x < Germ.const r

/-- The internal open intervals (0, a) have a common point. -/
def MeetAt (U : Ultrafilter ℕ) (A : Set (Star U)) : Prop :=
  ∃ x : Star U, 0 < x ∧ ∀ a ∈ A, x < a

/-- A single sequence represents a common point in every free ultrapower. -/
def UniformMeet (A : Set (ℕ → ℝ)) : Prop :=
  ∃ x : ℕ → ℝ, ∀ U : Ultrafilter ℕ, Free U →
    0 < (x : Star U) ∧ ∀ a ∈ A, (x : Star U) < (a : Star U)

/-- Small b obstructs a uniform choice of a positive infinitesimal below
a subcontinuum family. Small d gives failure of the interval intersection
property inside each individual ultrapower, even for infinitesimal endpoints.
In both cases families of size strictly below b still have a common point. -/
theorem main :
    (b < 𝔠 →
      (∀ A : Set (ℕ → ℝ), #A < b →
        (∀ a ∈ A, ∀ U, Free U → Infinitesimal U a) → UniformMeet A) ∧
      ∃ A : Set (ℕ → ℝ), #A = b ∧ #A < 𝔠 ∧
        (∀ a ∈ A, ∀ U, Free U → Infinitesimal U a) ∧ ¬ UniformMeet A) ∧
    (d < 𝔠 → ∀ U, Free U →
      (∀ A : Set (Star U), #A < b → (∀ a ∈ A, 0 < a) → MeetAt U A) ∧
      ∃ A : Set (Star U), #A ≤ d ∧ #A < 𝔠 ∧
        (∀ a ∈ A, Infinitesimal U a) ∧
        (∀ B : Set (Star U), B ⊆ A → B.Finite → MeetAt U B) ∧
        ¬ MeetAt U A) := by sorry

end OMA.S_mo_354567_c2
