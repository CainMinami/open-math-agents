-- corrects: erdos-1188
import Mathlib

/-
改编自 Colin Snyder (Star Fleet Math) 的 Erdős #1188 证明。
https://github.com/williamjblair/lean-proofs/tree/4f915a32/starfleet/erdos-1188
原题 https://www.erdosproblems.com/1188
本版给出 F(x) = exp(x^(1+o(1))) 的双对数极限，确定指数中的幂次。
MIT License

Copyright (c) 2026 Will Blair

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

NOTICE — third-party files

ErdosProblems/Erdos154.lean is a third-party formalization included as a build
dependency for the 154 sumset proof. It is the Lean formalization of Lindström's
residue-distribution theorem for Sidon sets (formal authors Aristotle and Wouter
van Doorn), hosted via plby/lean-proofs, and is used under its original license
as stated in its file header. Mathlib is licensed under Apache-2.0.
-/
namespace OMA.S_erdos_1188_c2

/-- A canonical congruence class, represented by its modulus and least
nonnegative residue.  Validity is imposed separately by `ValidClass`. -/
abbrev CongruenceClass := ℕ × ℕ

/-- The pair `(n,a)` canonically represents `a (mod n)`, with the problem's
condition `1 < n`. -/
def ValidClass (c : CongruenceClass) : Prop := 2 ≤ c.1 ∧ c.2 < c.1

/-- An integer belongs to the congruence class `(n,a)`. -/
def Satisfies (z : ℤ) (c : CongruenceClass) : Prop :=
  z % (c.1 : ℤ) = (c.2 : ℤ)

/-- Every integer lies in at least one member of `S`. -/
def Covers (S : Finset CongruenceClass) : Prop :=
  ∀ z : ℤ, ∃ c ∈ S, Satisfies z c

/-- No two classes in `S` have the same modulus. -/
def HasDistinctModuli (S : Finset CongruenceClass) : Prop :=
  ∀ ⦃c₁⦄, c₁ ∈ S → ∀ ⦃c₂⦄, c₂ ∈ S → c₁.1 = c₂.1 → c₁ = c₂

/-- A direct transcription of a minimal distinct covering system: all classes
are canonical and have modulus greater than one, the moduli are distinct, the
classes cover every integer, and no proper subfamily covers every integer. -/
def IsMinimalDistinctCoveringSystem (S : Finset CongruenceClass) : Prop :=
  (∀ c ∈ S, ValidClass c) ∧
  HasDistinctModuli S ∧
  Covers S ∧
  ∀ T : Finset CongruenceClass, T ⊂ S → ¬ Covers T

/-- All canonical congruence classes whose moduli lie in `[2,x]`. -/
def ClassesUpTo (x : ℕ) : Finset CongruenceClass :=
  (Finset.Icc 2 x).biUnion fun n =>
    (Finset.range n).image fun a => (n, a)

/-- The finite collection of all minimal distinct covering systems with every
modulus at most `x`.  Classical decidability is used only to filter a finite
powerset by the mathematical covering predicate. -/
noncomputable def MinimalDistinctCoveringSystemsUpTo (x : ℕ) :
    Finset (Finset CongruenceClass) := by
  classical
  exact (ClassesUpTo x).powerset.filter IsMinimalDistinctCoveringSystem

/-- The counting function `F(x)` in Erdős Problem 1188. -/
noncomputable def coveringCount (x : ℕ) : ℕ :=
  (MinimalDistinctCoveringSystemsUpTo x).card

open Filter
open scoped Topology

theorem main :
    Tendsto (fun x : ℕ =>
      Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 1) := by sorry

end OMA.S_erdos_1188_c2
