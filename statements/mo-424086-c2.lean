-- corrects: mo-424086
import Mathlib

/-!
# Hamiltonian cycles in the Cayley graph of `A_n` on the 3-cycles through `1`

Source: https://mathoverflow.net/questions/424086
(unanswered question, score 3, 0 answers, 5 comments)

Let `S_n` be the set of all 3-cycles in `A_n` moving point `1` (0-indexed here as `0 : Fin n`,
so `S_n = {cyc3n n 0 a b | a, b ∈ Fin n, a ≠ 0, b ≠ 0, a ≠ b}`). This corrects `mo-424086`
(which formalized only the explicit `n = 4` Hamiltonian cycle given in the question) by also
stating the general structural results and the `n = 4` edge-disjoint decomposition:

1. **Parent `mo-424086` verbatim:** the question's explicit 12-cycle in `Cay(A_4, S_4)`
   (all multipliers are 3-cycles through `0`, the 12 partial products are pairwise distinct even
   permutations exhausting `A_4`, and the full product is `1`).
2. **General Hamiltonian cycle for all `n ≥ 3`:** for every `n ≥ 3`, `Cay(A_n, S_n)` has a
   Hamiltonian cycle — a cyclic bijection `f : Fin (n! / 2) → Equiv.Perm (Fin n)` onto
   `alternatingGroup (Fin n)` such that every consecutive step multiplies on the right by an
   element of `S_n` (`f (i + 1) = f i * cyc3n n 0 a b` with `a ≠ 0`, `b ≠ 0`, `a ≠ b`).
   (Note: `n! / 2` is positive and `n! / 2 ≥ 3` for all `n ≥ 3`.)
3. **Generating-set properties for all `n ≥ 3`:** `S_n ⊆ alternatingGroup (Fin n)`, `1 ∉ S_n`,
   `S_n` is symmetric (`s ∈ S_n → s⁻¹ ∈ S_n`), and `S_n.card = (n - 1) * (n - 2)` (hence
   `Cay(A_n, S_n)` is a simple undirected `(n - 1)(n - 2)`-regular graph on `n! / 2` vertices,
   connected for all `n ≥ 3` by clause 2).
4. **Complete edge-disjoint Hamiltonian decomposition for `n = 4`:** `Cay(A_4, S_4)` has
   `36` undirected edges and admits `3` explicit edge-disjoint undirected Hamiltonian cycles
   (each visiting all `12` vertices of `A_4` once and using `12` undirected edges, partitioning
   all `36` undirected edges of `Cay(A_4, S_4)`).

Not covered: edge-disjoint Hamiltonian cycle decomposition of `Cay(A_n, S_n)` for `n ≥ 5`, and
the literature reference Su–Chen–Kao (2011) on mutually independent Hamiltonian cycles in the
smaller-degree alternating group graph `AG_n`.

Conventions: `cyc3`, `pairs`, `mults`, and `partial_` match `mo-424086` verbatim, and `cyc3n`
generalizes `cyc3` to arbitrary `n`. An undirected edge is modeled as an unordered pair
`s(u, v) : Sym2 (Equiv.Perm (Fin 4))`.
Parent formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
Credit: @yhay81
-/

namespace OMA.S_mo_424086_c2

/-- The 3-cycle a -> b -> c -> a as a permutation of four points. -/
def cyc3 (a b c : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap a c * Equiv.swap a b

/-- The twelve multipliers, given as pairs (b, c) meaning the 3-cycle (point 1, b, c). -/
def pairs : List (Fin 4 × Fin 4) :=
  [(1, 2), (1, 2), (1, 3), (1, 3), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 2), (1, 3)]

/-- The multipliers as permutations. -/
def mults : List (Equiv.Perm (Fin 4)) := pairs.map (fun q => cyc3 0 q.1 q.2)

/-- Partial products e, g1, g1 g2, ... (right multiplication). -/
def partial_ (k : ℕ) : Equiv.Perm (Fin 4) := (mults.take k).prod

/-- The 3-cycle `a → b → c → a` on `Fin n`. -/
def cyc3n (n : ℕ) (a b c : Fin n) : Equiv.Perm (Fin n) := Equiv.swap a c * Equiv.swap a b

/-- Generating set `S_n` of all 3-cycles on `Fin n` moving `0`. -/
def genSet (n : ℕ) (hn : 3 ≤ n) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ ⟨0, by omega⟩ ∧ p.2 ≠ ⟨0, by omega⟩ ∧ p.1 ≠ p.2)).image
      (fun p => cyc3n n ⟨0, by omega⟩ p.1 p.2)

/-- Cyclic Hamiltonian cycle in `Cay(A_n, S_n)` given as a bijection `Fin (n!/2) → A_n`
whose consecutive steps multiply on the right by elements of `S_n`. -/
def HasHamCycle (n : ℕ) (hn : 3 ≤ n) : Prop :=
  ∃ f : Fin (n.factorial / 2) → Equiv.Perm (Fin n),
    Function.Injective f ∧
    (∀ i, f i ∈ alternatingGroup (Fin n)) ∧
    (∀ g, g ∈ alternatingGroup (Fin n) → ∃ i, f i = g) ∧
    (∀ i : Fin (n.factorial / 2),
      f ⟨(i.val + 1) % (n.factorial / 2), Nat.mod_lt _ (by
        have h6 : 6 ≤ n.factorial := by
          calc 6 = Nat.factorial 3 := by decide
            _ ≤ Nat.factorial n := Nat.factorial_le hn
        omega)⟩ ∈
        (genSet n hn).image (fun s => f i * s))

/-- The three explicit multiplier lists decomposing `Cay(A_4, S_4)` into 3 edge-disjoint
undirected Hamiltonian cycles. -/
def decompPairs : Fin 3 → List (Fin 4 × Fin 4)
  | 0 => [(2, 3), (2, 1), (3, 2), (3, 1), (1, 2), (1, 2), (1, 3), (1, 3), (3, 2), (1, 3), (2, 3), (1, 2)]
  | 1 => [(3, 2), (3, 2), (3, 1), (1, 2), (1, 2), (3, 2), (3, 2), (1, 3), (2, 3), (1, 2), (2, 3), (2, 1)]
  | 2 => [(3, 1), (1, 2), (3, 2), (1, 2), (3, 1), (3, 1), (3, 2), (1, 3), (1, 2), (3, 1), (1, 2), (3, 1)]

/-- Partial product along the `c`-th cycle of `decompPairs`. -/
def dpart (c : Fin 3) (k : ℕ) : Equiv.Perm (Fin 4) :=
  (((decompPairs c).map (fun q => cyc3 0 q.1 q.2)).take k).prod

/-- Undirected edge set of the `c`-th cycle of `decompPairs`. -/
def cycleEdges (c : Fin 3) : Finset (Sym2 (Equiv.Perm (Fin 4))) :=
  Finset.univ.image (fun i : Fin 12 => s(dpart c i.val, dpart c (i.val + 1)))

/-- Full undirected edge set of `Cay(A_4, S_4)`. -/
def cayEdges4 : Finset (Sym2 (Equiv.Perm (Fin 4))) :=
  ((Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => Equiv.Perm.sign g = 1)) ×ˢ
    genSet 4 (by omega)).image (fun p => s(p.1, p.1 * p.2))

theorem main :
    ((∀ q ∈ pairs, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2) ∧
     (∀ i j : Fin 12, partial_ i = partial_ j → i = j) ∧
     (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ∃ k : Fin 12, partial_ k = g) ∧
     (∀ k : Fin 12, Equiv.Perm.sign (partial_ k) = 1) ∧
     partial_ 12 = 1) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n), HasHamCycle n hn) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n),
      (∀ s ∈ genSet n hn, s ∈ alternatingGroup (Fin n)) ∧
      (1 : Equiv.Perm (Fin n)) ∉ genSet n hn ∧
      (∀ s ∈ genSet n hn, s⁻¹ ∈ genSet n hn) ∧
      (genSet n hn).card = (n - 1) * (n - 2)) ∧
    ((∀ c : Fin 3,
        (∀ q ∈ decompPairs c, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2) ∧
        (∀ i j : Fin 12, dpart c i = dpart c j → i = j) ∧
        (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ∃ k : Fin 12, dpart c k = g) ∧
        (∀ k : Fin 12, Equiv.Perm.sign (dpart c k) = 1) ∧
        dpart c 12 = 1 ∧
        (cycleEdges c).card = 12) ∧
     cayEdges4.card = 36 ∧
     (∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → Disjoint (cycleEdges c₁) (cycleEdges c₂)) ∧
     cycleEdges 0 ∪ cycleEdges 1 ∪ cycleEdges 2 = cayEdges4) := by
  sorry

end OMA.S_mo_424086_c2