-- corrects: mo-446409
import Mathlib

/-!
# K(S,2) for ℚ(√-19) and ℚ(i), with S the places above 2, 17 and ∞

Source: https://mathoverflow.net/questions/446409
Credit: @pankajarm

The problem text says: Let K be a number field, S the set of places consisting of all infinite
places and the finite places dividing 2 or 17, and K(S,2) = {b in K^x/(K^x)^2 : v(b) ≡ 0 mod 2
for all v not in S}. For K = Q(sqrt(-19)), what is the order of K(S,2), and what is a set of
representatives? What counts as a solution: the order of K(S,2) and explicit representatives in
K^x, with proof. The same computation for another imaginary quadratic field, for example
Q(sqrt(-1)), is also welcome.

Answer stated here: for K = ℚ(√-19), K(S,2) has order 16, and the classes of the 16 elements
±2^a · (3 + ω)^b · (4 - ω)^c (a, b, c ∈ {0, 1}), ω = (1 + √-19)/2, are pairwise distinct and
are all of K(S,2). (So K(S,2) is bigger than the asker's first guess {±1, ±2, ±17, ±34}: 17 splits
as (3 + ω)(4 - ω), and the classes of 3 + ω and 4 - ω are separated by their valuations.)
For K = ℚ(i) the order is also 16 (the earlier edition's conjunct, kept word for word).

Earlier edition. The edition mo-446409 (statement by @pankajarm, PR 136754 of
lefttosolve2/open-math-agents, 2026-11-30; merged proof by @xor2k, batch PR 188749, commit
ae1beddbf4 of 2026-12-10; an earlier proof file of @pankajarm came in batch PR 180751) states only
that K(S,2) has order 16 for K = ℚ(i). It leaves out the asker's main field ℚ(√-19) and the
representatives. This edition keeps that conjunct and its definition `S` word for word (so the
ℚ(i) part is not new here) and adds the ℚ(√-19) order and the representatives.

Earlier work. The MathOverflow question (asked by Duality) has no answer; Chris Wuthrich's
comments there give the exact sequence (S-units modulo squares, then the 2-torsion of the S-class
group) and a Sage call (K.selmer_generators(S, 2)), not a proof. Upstream review issue 257785
(CydeWeys, 2026-12-11) calls the question a textbook computation and records it as known; this
edition does not claim the mathematics as new, only the Lean formalization of the ℚ(√-19) part.
GitHub code search in Lean (2027-01-01) found no Lean computation of K(S,2) for ℚ(√-19) and no Lean
proof that ℤ[(1 + √-19)/2] is a principal ideal domain. It found the integral-basis lemma
exists_int_coords_of_isIntegral of R. Morley-Smith (github.com/rmorleysmith/morley-smith-workshop,
commit 5538091629b5, tau-track/TauTrack/Index11/FieldsNeg19Neg43.lean, Apache-2.0), which the proof
adapts with credit, and Dedekind-Hasse criteria for quaternion orders (google-deepmind
formal-papers-2025, arXiv 2506.22651), which are about a different ring.

Reading choices, one per line:
- K = ℚ(√-19) is Mathlib's `QuadraticAlgebra ℚ (-5) 1`, that is ℚ[ω] with ω² = -5 + ω; this is
  ℚ(√-19) since (2ω - 1)² = -19, so ω = (1 + √-19)/2 (the polynomial X² - X + 5 has no rational
  root, which is the `Fact` instance below, and makes it a field).
- Its ring of integers is Mathlib's `𝓞 K19` (the integral closure of ℤ), so no model of the ring is
  assumed; since -19 ≡ 1 mod 4 it is ℤ[ω], and the proof shows this.
- S is read as for ℚ(i) in the earlier edition: places outside S are finite places, so S19 is the
  set of height-one primes of 𝓞 K19 containing 2 or 17; the infinite place (complex) gives no
  condition, as in Mathlib's `IsDedekindDomain.selmerGroup`, which is K(S,2) with n = 2.
- Representatives are given as the elements `rep e` of K19 for e : Fin 4 → Fin 2, namely
  (-1)^e₀ · 2^e₁ · (3 + ω)^e₂ · (4 - ω)^e₃; that they are a set of representatives is stated as:
  an element x of Kˣ has its class in K(S,2) if and only if x = rep e · y² for some e and some y,
  and rep e = rep e' · y² forces e = e'.
-/

namespace OMA.S_mo_446409_c2

/-- The set `S` of finite places of `ℚ(i)` lying above `2` or `17` (earlier edition, word for
word). -/
def S : Set (IsDedekindDomain.HeightOneSpectrum GaussianInt) :=
  {v | (2 : GaussianInt) ∈ v.asIdeal ∨ (17 : GaussianInt) ∈ v.asIdeal}

/-- `X² - X + 5` has no rational root, so `ℚ[ω]` with `ω² = -5 + ω` is a field. -/
instance : Fact (∀ r : ℚ, r ^ 2 ≠ -5 + 1 * r) := ⟨fun r h => by nlinarith [sq_nonneg (2 * r - 1)]⟩

/-- `K19 = ℚ(√-19) = ℚ[ω]` with `ω² = ω - 5`, that is `ω = (1 + √-19)/2`. -/
abbrev K19 := QuadraticAlgebra ℚ (-5) 1

instance : NumberField K19 where

open NumberField in
/-- The set `S` of finite places of `ℚ(√-19)` (height-one primes of its ring of integers) lying
above `2` or `17`. -/
def S19 : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K19)) :=
  {v | (2 : 𝓞 K19) ∈ v.asIdeal ∨ (17 : 𝓞 K19) ∈ v.asIdeal}

/-- The representative `(-1)^e₀ · 2^e₁ · (3 + ω)^e₂ · (4 - ω)^e₃` in `ℚ(√-19)`. -/
def rep (e : Fin 4 → Fin 2) : K19 :=
  (-1) ^ (e 0 : ℕ) * 2 ^ (e 1 : ℕ) * (3 + QuadraticAlgebra.omega) ^ (e 2 : ℕ) *
    (4 - QuadraticAlgebra.omega) ^ (e 3 : ℕ)

/-- K(S,2) has order 16 for `ℚ(i)` (earlier edition) and for `ℚ(√-19)`, and for `ℚ(√-19)` the
16 elements `rep e` are a set of representatives of K(S,2). -/
theorem main :
    Nat.card (IsDedekindDomain.selmerGroup (K := FractionRing GaussianInt) (S := S) (n := 2))
      = 16 ∧
    Nat.card (IsDedekindDomain.selmerGroup (K := K19) (S := S19) (n := 2)) = 16 ∧
    (∀ x : K19ˣ, (QuotientGroup.mk x : K19ˣ ⧸ (powMonoidHom 2 : K19ˣ →* K19ˣ).range) ∈
        IsDedekindDomain.selmerGroup (K := K19) (S := S19) (n := 2) ↔
      ∃ e : Fin 4 → Fin 2, ∃ y : K19, (x : K19) = rep e * y ^ 2) ∧
    (∀ e e' : Fin 4 → Fin 2, (∃ y : K19, rep e = rep e' * y ^ 2) → e = e') := by sorry

end OMA.S_mo_446409_c2
