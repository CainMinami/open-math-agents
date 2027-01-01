-- corrects: mo-437117
import Mathlib

/-!
MathOverflow 437117. We expand Kripke–Joyal semantics on Johnstone's
two-object site (On a topological topos, §3 and Prop. 4.4).
The Dedekind reals are the usual real space. Sections of the exponential
at U are continuous maps U × I → ℝ by full faithfulness and the ordinary
product topology here (both factors are metrizable). These maps are
internally continuous too: compactness of U × I gives a uniform modulus
for each constant positive tolerance, and a positive continuous tolerance
on either test object has positive minimum. Thus the delta can be constant
after each base change. Weak inequalities and equality are pointwise.

The sieve of arrows admitting a witness must cover. We test every point
and, after every sequence probe, every subsequence must have a further
subsequence admitting a continuous witness including its limit. This is
Prop. 3.4 applied to pullbacks. The identity probe suffices on ℕ⁺ by
stability, and on the point a witness pulls back constantly.
-/
namespace OMA.S_mo_437117_c2

open OnePoint

abbrev SeqStage := OnePoint ℕ

def ForcesExists {U : Type} [TopologicalSpace U] (P : U → unitInterval → Prop) : Prop :=
  (∀ u, ∃ t, P u t) ∧
  ∀ (p : C(SeqStage, U)) (a : ℕ → ℕ), StrictMono a →
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∃ t : C(SeqStage, unitInterval),
      P (p ∞) (t ∞) ∧ ∀ n : ℕ, P (p ↑(a (b n))) (t ↑n)

def ForcesIVT (U : Type) [TopologicalSpace U] : Prop :=
  ∀ f : C(U × unitInterval, ℝ),
    (∀ u, f (u, 0) ≤ 0 ∧ 0 ≤ f (u, 1)) →
    ForcesExists (fun u t => f (u, t) = 0)

theorem main : ForcesIVT Unit ∧ ForcesIVT SeqStage := by sorry

end OMA.S_mo_437117_c2
