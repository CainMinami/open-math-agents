-- corrects: mo-417847
import Mathlib

/-!
MathOverflow 417847. Can a numerical procedure always terminate with the
correct finite dimension? Indices start at zero. We use ordinary convergence
of partial sums, with no growth restriction on the unknown coefficients.

An evaluation oracle supplies rational complex approximations at any requested
precision. A terminating adaptive computation has a finite set of queries
whose answers force its output on every valid input with the same answers.
This necessary condition even allows unlimited computation between queries.
The alternative oracle used in the proof only reindexes queries or returns
zero, so it preserves effective evaluability whenever the given oracle has it.
The result rules out guaranteed exact determination, including by adaptive
truncation or singular values. It makes no comparison of heuristic accuracy.
-/

open Filter Topology

namespace OMA.S_mo_417847_c2

abbrev Family := ℕ → ℂ → ℂ

def solutions (Ω : Set ℂ) (F : Family) : Submodule ℂ (ℕ → ℂ) where
  carrier := {d | ∀ z ∈ Ω, Tendsto (fun k : ℕ =>
    ∑ n ∈ Finset.range k, d n * F n z) atTop (𝓝 0)}
  zero_mem' := by
    intro z _
    simp
  add_mem' := by
    intro a b ha hb z hz
    simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using
      (ha z hz).add (hb z hz)
  smul_mem' := by
    intro c a ha z hz
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_zero] using
      (ha z hz).const_mul c

abbrev Query := ℕ × ℂ × ℕ
abbrev Oracle := Query → ℚ × ℚ

def Evaluates (Ω : Set ℂ) (F : Family) (a : Oracle) : Prop :=
  ∀ n z p, z ∈ Ω →
    ‖((a (n,z,p)).1 : ℂ) + ((a (n,z,p)).2 : ℂ) * Complex.I - F n z‖ ≤
      (1 / 2 : ℝ) ^ p

def Admissible (Ω : Set ℂ) (F : Family) (a : Oracle) : Prop :=
  (∀ n, DifferentiableOn ℂ (F n) Ω) ∧
  (∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ n z, z ∈ Ω → ‖F n z‖ ≤ C * r ^ n) ∧
  Evaluates Ω F a ∧ FiniteDimensional ℂ (solutions Ω F)

def FiniteAccess (Ω : Set ℂ) (output : Oracle → ℕ) : Prop :=
  ∀ F a, Admissible Ω F a → ∃ queries : Finset Query,
    ∀ G b, Admissible Ω G b → (∀ q ∈ queries, a q = b q) → output a = output b

/-- On every open domain admitting an instance, no finite-query procedure
determines the dimension for all instances. Even an entire exact initial
segment leaves room for an extra dimension, at every admissible input. -/
theorem main : ∀ Ω : Set ℂ, IsOpen Ω → Ω.Nonempty →
    ∀ F a, Admissible Ω F a →
    (∀ N : ℕ, ∃ G b, Admissible Ω G b ∧
      (∀ n < N, G n = F n ∧ ∀ z p, b (n,z,p) = a (n,z,p)) ∧
      Module.finrank ℂ (solutions Ω G) = Module.finrank ℂ (solutions Ω F) + 1) ∧
    ¬ ∃ output : Oracle → ℕ, FiniteAccess Ω output ∧
      ∀ G b, Admissible Ω G b → output b = Module.finrank ℂ (solutions Ω G) := by
  sorry

end OMA.S_mo_417847_c2
