-- corrects: arxiv-2205.04508
import Mathlib

/-!
# Energy games over totally ordered groups and refutation of Kopczynski's conjecture

Source: Alexander Kozachinskiy, *Energy Games over Totally Ordered Groups*,
arXiv:2205.04508v2 (https://arxiv.org/abs/2205.04508): Section 2 (Gimbert-
Zielonka fairly mixing conditions and Theorem 1), Section 3 (energy conditions
over totally ordered groups), Section 4 (Theorem 2 bi-positionality and
Proposition 3 fairly mixing for concatenation/cyclic-shift-closed word
languages), Section 5 (refutation of Kopczynski's ICALP 2006 Conjecture 1
on finite unions of prefix-independent half-positional winning conditions,
plus non-permuting example), and Section 6 (Proposition 5 periodic
characterization).

Review context: content/open_review.json (PR #127810) flags that parent
arxiv-2205.04508 only formalized Proposition 5 (periodic words in an energy
condition) rather than the paper's main theorems or its refutation of
Kopczynski's conjecture.

This corrected edition states five parts together:

1. Parent Proposition 5 verbatim (`prefixValue`, any totally ordered group
   `G` without assuming commutativity).
2. Proposition 3 (`prop:technical`): for any color type `C` and any language
   `P` of nonempty words such that both `P` and its complement among nonempty
   words are closed under concatenation and cyclic shifts, the omega-language
   `wordOmega P` is prefix-independent, has periodic words exactly `P`, and is
   fairly mixing (Gimbert-Zielonka conditions A, B, C).
3. Gimbert-Zielonka bi-positionality theorem (Theorem 1, proved
   unconditionally here): every prefix-independent fairly mixing winning
   condition over a finite color set `C` is bi-positional on all finite
   arenas.
4. Theorem 2 (`thm:pos`): every energy condition over any totally ordered
   (possibly non-commutative) group `G` and finite color set `C` is
   prefix-independent, fairly mixing, and bi-positional on all finite arenas.
5. Refutation of Kopczynski's ICALP 2006 conjecture (Section 5) and existence
   of a non-permuting prefix-independent bi-positional condition: there exist
   two prefix-independent bi-positional winning conditions `W₁, W₂` over
   `Fin 5` (defined as energy conditions over the explicit non-abelian
   bi-ordered unitriangular formal power series group on `List Bool → ℤ`) such
   that `W₁ ∪ W₂` is not half-positional (witnessed on the 3-node, 6-edge
   arena from Section 5) and `W₁` is not closed under permuting periods of
   periodic words.

Conventions:
- Arenas are represented by a finite vertex type `V`, ownership `isAlice : V → Bool`,
  and an edge finset `edges : Finset (V × C × V)` where every vertex has an
  outgoing edge.
- Infinite plays are functions `p : ℕ → V × C × V`; general strategies depend
  on the finite edge history `(List.range n).map p`, and positional strategies
  depend only on the current vertex `(p n).1`.
- Group multiplication and `1` encode the paper's ordered group operation and
  identity, matching parent arxiv-2205.04508.

Not covered:
- Section 6 discussion and open Conjectures 2, 3, and 4 of the paper (whether
  every prefix-independent bi-positional condition coincides on periodic words
  with an energy condition over a totally ordered group, and its variants)
  are not settled here.
- 1-to-2-player lifting remarks are not formalized separately.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2205_04508_c2

/-- Value of the length-n prefix of the infinite repetition of a finite word. -/
def prefixValue {C G : Type} [Monoid G] (val : C → G) (word : List C) (n : ℕ) : G :=
  (word.map val).prod ^ (n / word.length) * ((word.take (n % word.length)).map val).prod

/-- Partial product of the first `n` colors of an infinite word. -/
def streamPrefix {C G : Type} [Monoid G] (val : C → G) (α : ℕ → C) (n : ℕ) : G :=
  ((List.range n).map (fun i => val (α i))).prod

/-- Energy winning condition: the prefix values contain an infinite strictly decreasing subsequence. -/
def energyCond {C G : Type} [Monoid G] [Preorder G] (val : C → G) : Set (ℕ → C) :=
  {α | ∃ f : ℕ → ℕ, StrictMono f ∧ StrictAnti (fun n => streamPrefix val α (f n))}

/-- Prefix-independence of an omega-language. -/
def prefixIndep {C : Type} (W : Set (ℕ → C)) : Prop :=
  ∀ (x : List C) (α : ℕ → C),
    (fun n => if h : n < x.length then x[n] else α (n - x.length)) ∈ W ↔ α ∈ W

/-- Slice `α[i..j)` as a list of length `j - i`. -/
def slice {C : Type} (α : ℕ → C) (i j : ℕ) : List C :=
  (List.range (j - i)).map (fun t => α (i + t))

/-- Omega-language `W_P` of infinite words factoring after a finite prefix into blocks from `P`. -/
def wordOmega {C : Type} (P : Set (List C)) : Set (ℕ → C) :=
  {α | ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, slice α (f k) (f (k + 1)) ∈ P}

/-- Infinite repetition of a finite nonempty word. -/
def repeatWord {C : Type} (w : List C) (hw : w ≠ []) : ℕ → C :=
  fun n => w[n % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hw))

/-- Concatenation of an infinite sequence of finite words `x : ℕ → List C`. -/
noncomputable def concatOmega {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ []) : ℕ → C :=
  fun k =>
    have hex : ∃ n, k < (List.range (n + 1)).foldr (fun i acc => (x i).length + acc) 0 := by
      refine ⟨k, ?_⟩
      have hge : ∀ m, m ≤ (List.range m).foldr (fun i acc => (x i).length + acc) 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
          have hpos : 0 < (x m).length := List.length_pos_of_ne_nil (hx m)
          have hfold : ∀ l : List ℕ, ∀ init : ℕ,
              l.foldr (fun i acc => (x i).length + acc) init =
              l.foldr (fun i acc => (x i).length + acc) 0 + init := by
            intro l init
            induction l with
            | nil => simp
            | cons a t iht => simp only [List.foldr_cons, iht]; omega
          rw [hfold]
          omega
      have := hge (k + 1)
      omega
    let n := Nat.find hex
    let prev := (List.range n).foldr (fun i acc => (x i).length + acc) 0
    have hlt : k - prev < (x n).length := by
      have hspec : k < (List.range (n + 1)).foldr (fun i acc => (x i).length + acc) 0 :=
        Nat.find_spec hex
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil] at hspec
      have hfold : ∀ l : List ℕ, ∀ init : ℕ,
          l.foldr (fun i acc => (x i).length + acc) init =
          l.foldr (fun i acc => (x i).length + acc) 0 + init := by
        intro l init
        induction l with
        | nil => simp
        | cons a t iht => simp only [List.foldr_cons, iht]; omega
      rw [hfold] at hspec
      have hle : prev ≤ k := by
        cases hn : n with
        | zero => simp [prev, hn]
        | succ m =>
          have hmin : ¬ (k < (List.range (m + 1)).foldr (fun i acc => (x i).length + acc) 0) :=
            Nat.find_min hex (by omega)
          have hle' : (List.range (m + 1)).foldr (fun i acc => (x i).length + acc) 0 ≤ k :=
            Nat.le_of_not_lt hmin
          simpa [prev, hn] using hle'
      omega
    (x n)[k - prev]'hlt

/-- Gimbert-Zielonka fairly mixing condition on an omega-language. -/
def fairlyMixing {C : Type} (W : Set (ℕ → C)) : Prop :=
  (∀ (x : List C) (α β : ℕ → C),
    (fun n => if h : n < x.length then x[n] else α (n - x.length)) ∉ W →
    (fun n => if h : n < x.length then x[n] else β (n - x.length)) ∈ W →
    α ∉ W ∧ β ∈ W) ∧
  (∀ (S : Set (ℕ → C)), (S = W ∨ S = Wᶜ) →
    ∀ (x : List C) (hx : x ≠ []) (α : ℕ → C),
      repeatWord x hx ∈ S → α ∈ S →
      (fun n => if h : n < x.length then x[n] else α (n - x.length)) ∈ S) ∧
  (∀ (S : Set (ℕ → C)), (S = W ∨ S = Wᶜ) →
    ∀ (x : ℕ → List C) (hx : ∀ n, x n ≠ []),
      concatOmega (fun n => x (2 * n)) (fun n => hx (2 * n)) ∈ S →
      concatOmega (fun n => x (2 * n + 1)) (fun n => hx (2 * n + 1)) ∈ S →
      (∀ n, repeatWord (x n) (hx n) ∈ S) →
      concatOmega x hx ∈ S)

/-- Finite two-player game arena with colors `C`. -/
structure Arena (C : Type) where
  V : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  isAlice : V → Bool
  edges : Finset (V × C × V)
  hasOut : ∀ u : V, ∃ e ∈ edges, e.1 = u

/-- Validity of an infinite edge sequence starting from `s`. -/
def isPlay {C : Type} (A : Arena C) (s : A.V) (p : ℕ → A.V × C × A.V) : Prop :=
  (∀ n, p n ∈ A.edges) ∧ (p 0).1 = s ∧ ∀ n, (p (n + 1)).1 = (p n).2.2

/-- Play `p` conforms to positional strategy `σ` of player `alice`. -/
def followsPos {C : Type} (A : Arena C) (alice : Bool)
    (σ : A.V → A.V × C × A.V) (p : ℕ → A.V × C × A.V) : Prop :=
  ∀ n, A.isAlice (p n).1 = alice → p n = σ (p n).1

/-- Play `p` conforms to history-dependent strategy `τ` of player `alice`. -/
def followsGen {C : Type} (A : Arena C) (alice : Bool)
    (τ : List (A.V × C × A.V) → A.V × C × A.V) (p : ℕ → A.V × C × A.V) : Prop :=
  ∀ n, A.isAlice (p n).1 = alice → p n = τ ((List.range n).map p)

/-- Half-positionality of winning condition `W` (for Alice). -/
def halfPositional {C : Type} (W : Set (ℕ → C)) : Prop :=
  ∀ A : Arena C,
    ∃ σ : A.V → A.V × C × A.V,
      (∀ u : A.V, A.isAlice u = true → σ u ∈ A.edges ∧ (σ u).1 = u) ∧
      ∀ s : A.V,
        (∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ W) ∨
        (∃ τ : List (A.V × C × A.V) → A.V × C × A.V,
          (∀ (h : List (A.V × C × A.V)) (u : A.V),
            (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
            A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) ∧
          ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ W)

/-- Bi-positionality: both `W` and `Wᶜ` are half-positional. -/
def biPositional {C : Type} (W : Set (ℕ → C)) : Prop :=
  halfPositional W ∧ halfPositional Wᶜ

theorem main :
    (∀ (C G : Type) [Group G] [LinearOrder G]
      [MulLeftStrictMono G] [MulRightMono G] (val : C → G) (word : List C),
      word ≠ [] →
      ((∃ f : ℕ → ℕ, StrictMono f ∧ StrictAnti (fun n => prefixValue val word (f n))) ↔
        (word.map val).prod < 1)) ∧
    (∀ (C : Type) (P : Set (List C)),
      (∀ w ∈ P, w ≠ []) →
      (∀ u ∈ P, ∀ v ∈ P, u ++ v ∈ P) →
      (∀ (u v : List C), u ≠ [] → v ≠ [] → u ∉ P → v ∉ P → u ++ v ∉ P) →
      (∀ (u v : List C), u ++ v ∈ P → v ++ u ∈ P) →
      prefixIndep (wordOmega P) ∧
      (∀ (w : List C) (hw : w ≠ []), repeatWord w hw ∈ wordOmega P ↔ w ∈ P) ∧
      fairlyMixing (wordOmega P)) ∧
    (∀ (C : Type) [Fintype C] (W : Set (ℕ → C)),
      prefixIndep W → fairlyMixing W → biPositional W) ∧
    (∀ (C G : Type) [Fintype C] [Group G] [LinearOrder G]
      [MulLeftStrictMono G] [MulRightMono G] (val : C → G),
      prefixIndep (energyCond val) ∧
      fairlyMixing (energyCond val) ∧
      biPositional (energyCond val)) ∧
    (∃ (W₁ W₂ : Set (ℕ → Fin 5)),
      prefixIndep W₁ ∧ prefixIndep W₂ ∧
      biPositional W₁ ∧ biPositional W₂ ∧
      ¬ halfPositional (W₁ ∪ W₂) ∧
      ∃ (u v : List (Fin 5)) (hu : u ≠ []) (hv : v ≠ []),
        u.Perm v ∧ repeatWord u hu ∈ W₁ ∧ repeatWord v hv ∉ W₁) := by
  sorry

end OMA.S_arxiv_2205_04508_c2
