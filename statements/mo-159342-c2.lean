-- corrects: mo-159342
import Mathlib

/-!
# Edge counts, cut bounds, and reflection-orbit formula for cubic lattice 2-colorings

Source: https://mathoverflow.net/questions/159342
Credit: @jaredwilder, @yhay81

The parent statement only restated Mathlib's general Burnside lemma without computing any
edge count, cut bound, or explicit orbit count for the `A x B x C` cubic lattice graph.
This corrected edition states three concrete results for 2-colorings of the `A x B x C`
cubic lattice graph `gridGraph A B C` (`A, B, C >= 1`):

1. Exact total edge count: for every 2-coloring `c`, the number `s1` of monochromatic edges
   and the number `s2` of bichromatic edges satisfy
   `s1 + s2 = (A - 1) * B * C + A * (B - 1) * C + A * B * (C - 1)`.
2. Cut-size upper bound: if `k1` vertices have color `true` and `k2 = A * B * C - k1` have
   color `false`, then `s2 <= 6 * min k1 k2` (since every vertex has degree at most `6`).
3. Exact reflection-orbit count for the `A x 1 x 1` lattice: for all `A >= 1` and `k <= A`,
   the number of `k`-element subsets of `Fin A` fixed by reversal `Fin.rev` plus `A.choose k`
   gives twice the number of reflection orbits:
   `(Finset.univ.filter (fun S : Finset (Fin A) => S.card = k /\ S.image Fin.rev = S)).card`
   equals `if Even A then (if Even k then (A / 2).choose (k / 2) else 0) else (A / 2).choose (k / 2)`.

Not covered: the full set of achievable `(s1, s2)` pairs and closed-form 3D orbit counts
for arbitrary `(A, B, C)`.
-/

namespace OMA.S_mo_159342_c2

/-- The `A x B x C` cubic lattice graph on `Fin A x Fin B x Fin C`. -/
def gridGraph (A B C : ℕ) : SimpleGraph (Fin A × Fin B × Fin C) where
  Adj u v :=
    ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ (u.2.1.val + 1 = v.2.1.val ∨ v.2.1.val + 1 = u.2.1.val) ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.val + 1 = v.2.2.val ∨ v.2.2.val + 1 = u.2.2.val))
  symm := ⟨by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)⟩
  loopless := ⟨by
    rintro ⟨a, b, c⟩ h
    rcases h with ⟨h1 | h1, _, _⟩ | ⟨_, h2 | h2, _⟩ | ⟨_, _, h3 | h3⟩ <;> omega⟩

instance (A B C : ℕ) : DecidableRel (gridGraph A B C).Adj := by
  intro u v
  unfold gridGraph
  infer_instance

/-- Number of monochromatic edges (`s1`) of a 2-coloring `c` of `gridGraph A B C`. -/
def sameColorEdges {A B C : ℕ} (c : Fin A × Fin B × Fin C → Bool) : ℕ :=
  ((gridGraph A B C).edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => c u == c v, fun u v => by simp [eq_comm]⟩ e)).card

/-- Number of bichromatic edges (`s2`) of a 2-coloring `c` of `gridGraph A B C`. -/
def diffColorEdges {A B C : ℕ} (c : Fin A × Fin B × Fin C → Bool) : ℕ :=
  ((gridGraph A B C).edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => c u != c v, fun u v => by simp [bne_comm]⟩ e)).card

theorem main :
    (∀ (A B C : ℕ), 1 ≤ A → 1 ≤ B → 1 ≤ C →
      ∀ c : Fin A × Fin B × Fin C → Bool,
        sameColorEdges c + diffColorEdges c =
          (A - 1) * B * C + A * (B - 1) * C + A * B * (C - 1)) ∧
    (∀ (A B C : ℕ), 1 ≤ A → 1 ≤ B → 1 ≤ C →
      ∀ c : Fin A × Fin B × Fin C → Bool,
        let k1 := (Finset.univ.filter (fun v => c v = true)).card
        let k2 := (Finset.univ.filter (fun v => c v = false)).card
        diffColorEdges c ≤ 6 * min k1 k2) ∧
    (∀ (A k : ℕ), 1 ≤ A → k ≤ A →
      (Finset.univ.filter (fun S : Finset (Fin A) => S.card = k ∧ S.image Fin.rev = S)).card =
        if Even A then (if Even k then (A / 2).choose (k / 2) else 0)
        else (A / 2).choose (k / 2)) := by
  sorry

end OMA.S_mo_159342_c2
