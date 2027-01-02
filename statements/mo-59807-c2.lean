-- corrects: mo-59807
import Mathlib

/-!
# Three group elements with a rank-one combination in an irreducible representation of dimension `n ≫ log |G|`

Source: https://mathoverflow.net/questions/59807  (Klim Efremenko, "Small sum of group elements acting as rank 1
matrix.", 2011-03-28; no answers on the page)
Credit: @pankajarm
Earlier work: the question is Klim Efremenko's; it has no answer and no comment on MathOverflow. The asker himself
answered it in print a few months later, with far better parameters than the family used here: K. Efremenko, "From
irreducible representations to locally decodable codes", ECCC report TR11-154 (1 Nov 2011), STOC 2012. There
(Section 4, Theorem 4.1 and Lemma 4.4, and Section 5) a semidirect product G = A ⋊ H of an abelian group with a
symmetric group is given an irreducible representation of dimension k on which a combination of a constant number
of group elements has rank one, with |G| subexponential in k (log |G| = k^{o(1)}), and such an element is turned
into a locally decodable code. So the existence stated here is a known result; what is given with it is a Lean
proof by a simpler family of our own (n = k^2, |G| = 9^k k^2), which is much weaker than Efremenko's in how small
|G| is. We found no Lean proof of it and no corrected statement in the upstream repository. The asker states
(from the post "Irreducible representation flipping two elements") that with two elements one always has `|G| ≥
2^n`, and gives `S_n` with `id - (1,2)` on the `(n-1)`-dimensional representation as an example where `|G| >
2^n`. The parent statement `mo-59807` only checked that `x ↦ x - (1 2)·x` has image `K·(1,-1,0)` on the sum-zero
plane of `K^3`, i.e. the rank-one property of the asker's `S_3` example; it has no group, no irreducibility, no
general dimension and no comparison of `n` with `log |G|` (review 201927, confirmed by jswiergo 2026-12-06 and
mradon1337 2026-12-07), so it does not state the question.

## The claim, in the source's words
> I am interested in constructing small (as possible) group $G$ with large dimensional irreducible representation
> $\rho,V$ such that exist three elements of $g_1,g_2,g_3\in G$ such that for some $c_1,c_2,c_3\in C$ the matrix
> $c_1\rho(g_1)+c_2\rho(g_2)+c_3\rho(g_3)$ has rank one. [...] In fact I know that if there is only two elements
> then $|G|\geq 2^{n}$, where $n=dim V$. [...] My question is how to construct such irreducible representation of
> dimension $n>>log|G|$?

## What is stated
`main` says that such representations exist, with exactly three group elements: for every real `C` and every
natural `N` there are a finite group `G` and a finite-dimensional complex representation `ρ` of `G` on a space `V`
such that
* `ρ` is irreducible (Mathlib's `Representation.IsIrreducible`: `V` is nonzero and has no invariant subspace other
  than `0` and `V`);
* there are `g₁ g₂ g₃ : G` and `c₁ c₂ c₃ : ℂ` for which the operator `c₁ ρ(g₁) + c₂ ρ(g₂) + c₃ ρ(g₃)` has rank
  one (its range has dimension `1`);
* `n = dim V` satisfies `N ≤ n` and `C · log |G| < n` (natural logarithm, `|G| = Nat.card G`).
So `n / log |G|` is unbounded along representations of unbounded dimension, which is how `n ≫ log |G|` is read
here; in particular no bound `|G| ≥ c^n` with `c > 1` holds for three elements, in contrast to the two-element
case. The bound `N ≤ n` is part of the statement because for the trivial group and `n = 1` the other conditions
hold for a silly reason (`log 1 = 0`). The three elements are not required to be distinct nor the coefficients to be
nonzero, as in the post; for `n ≥ 2` one element cannot give rank one (a multiple of an invertible map), and by the
asker's two-element bound `|G| ≥ 2^n` two elements cannot give `C · log |G| < n` once `C` is large.
Not covered: how small `|G|` can be for a given `n` ("small as possible"); the statement asserts existence only
(the family used in the proof has `n = k^2` and `|G| = 9^k k^2`, and nothing is claimed about optimality).
-/

namespace OMA.S_mo_59807_c2

theorem main : ∀ (C : ℝ) (N : ℕ),
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V),
      ρ.IsIrreducible ∧
      (∃ (g₁ g₂ g₃ : G) (c₁ c₂ c₃ : ℂ),
        Module.finrank ℂ (LinearMap.range (c₁ • ρ g₁ + c₂ • ρ g₂ + c₃ • ρ g₃)) = 1) ∧
      N ≤ Module.finrank ℂ V ∧
      C * Real.log (Nat.card G) < Module.finrank ℂ V := by sorry

end OMA.S_mo_59807_c2
