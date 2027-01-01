-- corrects: arxiv-2611.20784
import Mathlib

/-!
# Homogeneous hypertournaments, pair-cancellation, even potentials, and EPPA

Source: https://arxiv.org/abs/2611.20784

Jan Konecny, *On homogeneous hypertournaments* (arXiv:2611.20784v1).

The parent formalization `arxiv-2611.20784` (flagged 2026-12-13,
PR #145647) mis-encodes Definition 3.1 (`def:pair-cancelling`): its
comparisons `s i < s j` are written under `letI := order`, yet still
resolve to the standard order on `Fin A.1`, so the quantified linear
order is never used. The parent disproof exploits that weaker
natural-order-only notion via the non-even 6-vertex 5-hypertournament
`T_{5,2}`.

This corrected edition preserves all parent definitions (keeping the
buggy natural-order version as `ParentPairCancelling` for comparison),
fixes Definition 3.1 in `PairCancelling` (using `order.lt`) and
`ForbiddingAge`, and states the paper's self-contained theorems from
Sections 2, 3, 4, and 5 together with the `T_{5,2}` bug separation:

- (0a) `PairCancelling` implies `ParentPairCancelling` for all arities.
- (0b) Explicit witness `t52` on 6 vertices (`t = (0, 0, 1, 1, 0, 0)`,
  `d = 2`) that satisfies `ParentPairCancelling`, fails the corrected
  `PairCancelling`, and is not even.
- (0c) Under the corrected `PairCancelling`, no even 5-hypertournament
  with `EvenAge M` satisfies `ForbiddingAge M` (so the overlap claimed
  by the parent disproof vanishes).
- (1) Lemma 2.1 (`lem:local-type-isomorphism`): for `n ≥ 2`, two
  `(n+1)`-vertex `n`-hypertournaments are isomorphic iff they have the
  same invariant `d(X)`.
- (2) Lemma 3.2 (`lem:local-types`): for `n ≥ 3` (arity `m + 3`), an
  `(n+1)`-vertex `n`-hypertournament is pair-cancelling iff
  `d(X) + 2 ≤ (n + 1) / 2`.
- (3) Proposition 3.3 (`prop:link-completion`): completion of a finite
  partial alternating orientation whose ordered irreducible substructures
  belong to `Forb(F)^<`, when every member of `F` is pair-cancelling.
- (4) Proposition 3.4 (`prop:link-SAP`): for `n ≥ 3` and any family `F`
  of finite pair-cancelling `n`-hypertournaments, both `Forb(F)^<` and
  `Forb(F)` have the strong amalgamation property.
- (5) Lemma 4.1 (`lem:alternating-sums`) and coboundary properties:
  for odd `n = 2m + 3 ≥ 3`, `δ^2 = 0`, `δφ` is alternating and even for
  alternating `φ`, every finite even `n`-hypertournament has a
  potential `φ` with `ω = δφ`, and two potentials of the same `ω`
  differ by `δs` for a symmetric `s` on `(n-2)`-tuples.
- (6) Proposition 4.2 (`prop:potential-SAP`): for odd `n = 2m + 3 ≥ 3`,
  both the ordered class `E_n^*` and the unordered class `E_n` of
  finite even `n`-hypertournaments have the strong amalgamation property.
- (7a) Proposition 5.4 (`prop:even-eppa-transfer`): for odd
  `n = 2m + 3 ≥ 3`, if either `E_n` or all finite `n`-hypertournaments
  have EPPA, then all finite `(n - 1)`-hypertournaments have EPPA.
- (7b) Section 5 (unnumbered paragraph after Corollary 5.5): the
  3-vertex cyclic order has no EPPA-witness in the class of finite
  cyclic orders.

Conventions: all finite structures use vertex sets `Fin k`, matching
the parent file. `PairCancelling` quantifies over all
`order : LinearOrder (Fin A.1)` and compares values via `order.lt`
(while `i < j` compares indices in `Fin (n + 3)`). `PartialExt` encodes
an ordered partial structure whose `ord`-cliques are ordered and carry
an alternating orientation avoiding `F`.

Not covered: Conjecture 1.4 (`conj:all-homogeneous`, open in the source
and NOT claimed here), Theorems 1.1 and 1.2 (Ramsey expansion results
relying on the Hubicka-Nesetril theorem), Theorem 1.3 / Proposition 5.1
/ Lemma 5.2 / Theorem 5.3 / Corollary 5.5 (coprime-action non-EPPA
theorem relying on Kurzweil-Stellmacher 8.3.4(b)), Conjecture 5.6,
Theorem 6.2 (`thm:affine-labelled`), and Theorem 6.3 (external
computer-assisted classification supplement).

Credit: @AkiRA-COM-FP, @yhay81
-/

namespace OMA.S_arxiv_2611_20784_c2

open scoped BigOperators

/-- Sign written additively in the field of two elements. -/
def parity {n : ℕ} (p : Equiv.Perm (Fin n)) : ZMod 2 :=
  if Equiv.Perm.sign p = 1 then 0 else 1

structure Hypertournament (n : ℕ) (V : Type) where
  orient : (Fin n ↪ V) → ZMod 2
  alternate : ∀ t (p : Equiv.Perm (Fin n)),
    orient (p.toEmbedding.trans t) = orient t + parity p

def Preserves {n : ℕ} {V W : Type} (A : Hypertournament n V) (B : Hypertournament n W)
    (f : V ↪ W) : Prop :=
  ∀ t, B.orient (t.trans f) = A.orient t

def IsHomogeneous {n : ℕ} (M : Hypertournament n ℕ) : Prop :=
  ∀ (k : ℕ) (a b : Fin k ↪ ℕ),
    (∀ t : Fin n ↪ Fin k, M.orient (t.trans a) = M.orient (t.trans b)) →
    ∃ g : Equiv.Perm ℕ, Preserves M M g.toEmbedding ∧ ∀ i, g (a i) = b i

abbrev FiniteHypertournament (n : ℕ) := Σ k : ℕ, Hypertournament n (Fin k)

def Embeds {n : ℕ} (A : FiniteHypertournament n) {V : Type} (B : Hypertournament n V) : Prop :=
  ∃ f : Fin A.1 ↪ V, Preserves A.2 B f

/-- Buggy parent version of Definition 3.1 (retains the `letI := order` bug
so comparisons resolve to the standard `Fin` order), kept only to state
the separation witness `t52`. -/
def ParentPairCancelling {n : ℕ} (A : FiniteHypertournament (n + 3)) : Prop :=
  n + 4 ≤ A.1 ∧ ∀ u v : Fin A.1, u ≠ v → ∀ order : LinearOrder (Fin A.1),
    letI := order
    ∃ s t : Fin (n + 3) ↪ Fin A.1,
      s 0 = u ∧ s 1 = v ∧ t 0 = u ∧ t 1 = v ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → s i < s j) ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → t i < t j) ∧
      A.2.orient s ≠ A.2.orient t

/-- Corrected Definition 3.1: each ordered pair has a nonconstant link in
every linear order `order` on the vertex set (explicitly using `order.lt`). -/
def PairCancelling {n : ℕ} (A : FiniteHypertournament (n + 3)) : Prop :=
  n + 4 ≤ A.1 ∧ ∀ u v : Fin A.1, u ≠ v → ∀ order : LinearOrder (Fin A.1),
    ∃ s t : Fin (n + 3) ↪ Fin A.1,
      s 0 = u ∧ s 1 = v ∧ t 0 = u ∧ t 1 = v ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → order.lt (s i) (s j)) ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → order.lt (t i) (t j)) ∧
      A.2.orient s ≠ A.2.orient t

/-- Corrected `ForbiddingAge` using the corrected `PairCancelling`. -/
def ForbiddingAge {n : ℕ} (M : Hypertournament (n + 3) ℕ) : Prop :=
  ∃ F : Set (FiniteHypertournament (n + 3)),
    (∀ A ∈ F, PairCancelling A) ∧
    ∀ A : FiniteHypertournament (n + 3), Embeds A M ↔ ∀ B ∈ F, ¬ Embeds B A.2

def IsEven {n : ℕ} {V : Type} (A : Hypertournament n V) : Prop :=
  ∀ t : Fin (n + 1) ↪ V, ∑ i : Fin (n + 1), A.orient (i.succAboveEmb.trans t) = 0

def EvenAge {n : ℕ} (M : Hypertournament n ℕ) : Prop :=
  Odd n ∧ ∀ A : FiniteHypertournament n, Embeds A M ↔ IsEven A.2

/-- The rational line endowed with its induced strict cyclic order. -/
def Cyclic (a b c : ℚ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

def IsCyclicOrder {n : ℕ} (M : Hypertournament (n + 3) ℕ) : Prop :=
  n = 0 ∧ ∃ e : ℕ ≃ ℚ,
    ∀ t : Fin (n + 3) ↪ ℕ, M.orient t = 0 ↔ Cyclic (e (t 0)) (e (t 1)) (e (t 2))

def IsFiniteCyclicOrder {k : ℕ} (A : Hypertournament 3 (Fin k)) : Prop :=
  ∃ e : Fin k ↪ ℚ,
    ∀ t : Fin 3 ↪ Fin k, A.orient t = 0 ↔ Cyclic (e (t 0)) (e (t 1)) (e (t 2))

/-- The type invariant vector `t_i = s_i + i` for an `(n+1)`-vertex `n`-hypertournament. -/
def localT {n : ℕ} (A : Hypertournament n (Fin (n + 1))) (i : Fin (n + 1)) : ZMod 2 :=
  A.orient i.succAboveEmb + (i.val : ZMod 2)

/-- The isomorphism invariant `d(X) = min(|{i | t_i = 0}|, |{i | t_i = 1}|)`. -/
def localD {n : ℕ} (A : Hypertournament n (Fin (n + 1))) : ℕ :=
  min (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 0).card
      (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 1).card

/-- Explicit `T_{5,2}` witness on `Fin 6` built from `t = (0, 0, 1, 1, 0, 0)`. -/
def t52Vec : Fin 6 → ZMod 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0

noncomputable def t52Missing (t : Fin 5 ↪ Fin 6) : Fin 6 :=
  Classical.choose (show ∃ x : Fin 6, x ∉ Set.range t by
    by_contra h
    push Not at h
    have hsurj : Function.Surjective t := h
    have hcard : Fintype.card (Fin 6) ≤ Fintype.card (Fin 5) :=
      Fintype.card_le_of_surjective t hsurj
    simp at hcard)

noncomputable def t52Perm (t : Fin 5 ↪ Fin 6) : Equiv.Perm (Fin 5) :=
  let m := t52Missing t
  Equiv.ofBijective
    (fun i => Classical.choose (show ∃ j : Fin 5, m.succAbove j = t i by
      have hm : t i ≠ m := fun h =>
        (Classical.choose_spec (show ∃ x : Fin 6, x ∉ Set.range t by
          by_contra hh
          push Not at hh
          have hcard : Fintype.card (Fin 6) ≤ Fintype.card (Fin 5) :=
            Fintype.card_le_of_surjective t hh
          simp at hcard)) ⟨i, h⟩
      exact Fin.exists_succAbove_eq hm))
    (by
      have hinj : Function.Injective (fun i : Fin 5 =>
          Classical.choose (show ∃ j : Fin 5, m.succAbove j = t i by
            have hm : t i ≠ m := fun h =>
              (Classical.choose_spec (show ∃ x : Fin 6, x ∉ Set.range t by
                by_contra hh
                push Not at hh
                have hcard : Fintype.card (Fin 6) ≤ Fintype.card (Fin 5) :=
                  Fintype.card_le_of_surjective t hh
                simp at hcard)) ⟨i, h⟩
            exact Fin.exists_succAbove_eq hm)) := by
        intro a b hab
        have ha := Classical.choose_spec (show ∃ j : Fin 5, m.succAbove j = t a by
          have hm : t a ≠ m := fun h =>
            (Classical.choose_spec (show ∃ x : Fin 6, x ∉ Set.range t by
              by_contra hh
              push Not at hh
              have hcard : Fintype.card (Fin 6) ≤ Fintype.card (Fin 5) :=
                Fintype.card_le_of_surjective t hh
              simp at hcard)) ⟨a, h⟩
          exact Fin.exists_succAbove_eq hm)
        have hb := Classical.choose_spec (show ∃ j : Fin 5, m.succAbove j = t b by
          have hm : t b ≠ m := fun h =>
            (Classical.choose_spec (show ∃ x : Fin 6, x ∉ Set.range t by
              by_contra hh
              push Not at hh
              have hcard : Fintype.card (Fin 6) ≤ Fintype.card (Fin 5) :=
                Fintype.card_le_of_surjective t hh
              simp at hcard)) ⟨b, h⟩
          exact Fin.exists_succAbove_eq hm)
        exact t.injective (ha.symm.trans ((congrArg m.succAbove hab).trans hb))
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

noncomputable def t52Orient (t : Fin 5 ↪ Fin 6) : ZMod 2 :=
  let m := t52Missing t
  t52Vec m + (m.val : ZMod 2) + parity (t52Perm t)

/-- Coboundary operator `δ` on functions of injective `k`-tuples with values in `ZMod 2`. -/
def coboundary {k : ℕ} {V : Type} (f : (Fin k ↪ V) → ZMod 2) :
    (Fin (k + 1) ↪ V) → ZMod 2 :=
  fun t => ∑ i : Fin (k + 1), f (i.succAboveEmb.trans t)

def IsAlternating {k : ℕ} {V : Type} (f : (Fin k ↪ V) → ZMod 2) : Prop :=
  ∀ (t : Fin k ↪ V) (p : Equiv.Perm (Fin k)), f (p.toEmbedding.trans t) = f t + parity p

def IsSymmetric {k : ℕ} {V : Type} (f : (Fin k ↪ V) → ZMod 2) : Prop :=
  ∀ (t : Fin k ↪ V) (p : Equiv.Perm (Fin k)), f (p.toEmbedding.trans t) = f t

def Avoids {n : ℕ} (F : Set (FiniteHypertournament n)) {V : Type}
    (A : Hypertournament n V) : Prop :=
  ∀ B ∈ F, ¬ Embeds B A

/-- An EPPA-witness for `A` inside a class `C` of finite `n`-hypertournaments. -/
def HasEPPAWitness {n k : ℕ} (A : Hypertournament n (Fin k))
    (C : Set (FiniteHypertournament n)) : Prop :=
  ∃ B : FiniteHypertournament n, B ∈ C ∧
    ∃ emb : Fin k ↪ Fin B.1, Preserves A B.2 emb ∧
      ∀ (S₁ S₂ : Finset (Fin k)) (p : S₁ ≃ S₂),
        (∀ t : Fin n ↪ S₁,
          A.orient (t.trans (p.toEmbedding.trans (Function.Embedding.subtype _))) =
          A.orient (t.trans (Function.Embedding.subtype _))) →
        ∃ g : Equiv.Perm (Fin B.1), Preserves B.2 B.2 g.toEmbedding ∧
          ∀ x : S₁, g (emb x.1) = emb (p x).1

def ClassHasEPPA {n : ℕ} (C : Set (FiniteHypertournament n)) : Prop :=
  ∀ A : FiniteHypertournament n, A ∈ C → HasEPPAWitness A.2 C

theorem main :
    (∀ (n : ℕ) (A : FiniteHypertournament (n + 3)),
      PairCancelling A → ParentPairCancelling A) ∧
    (∃ T52 : Hypertournament 5 (Fin 6),
      (∀ t : Fin 5 ↪ Fin 6, T52.orient t = t52Orient t) ∧
      ParentPairCancelling ⟨6, T52⟩ ∧
      ¬ PairCancelling ⟨6, T52⟩ ∧
      ¬ IsEven T52) ∧
    (∀ M : Hypertournament 5 ℕ, EvenAge M → ¬ ForbiddingAge M) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (A B : Hypertournament n (Fin (n + 1))),
      localD A = localD B ↔ ∃ e : Fin (n + 1) ≃ Fin (n + 1), Preserves A B e.toEmbedding) ∧
    (∀ (n : ℕ) (A : Hypertournament (n + 3) (Fin (n + 4))),
      PairCancelling ⟨n + 4, A⟩ ↔ localD A + 2 ≤ (n + 4) / 2) ∧
    (∀ (n k : ℕ) (F : Set (FiniteHypertournament (n + 3))),
      (∀ B ∈ F, PairCancelling B) →
      ∀ (lt : Fin k → Fin k → Prop) (ord : Fin k → Fin k → Prop)
        (order : LinearOrder (Fin k)),
        (∀ x y, lt x y → order.lt x y) →
        (∀ x y, ord x y ↔ x ≠ y ∧ (lt x y ∨ lt y x)) →
        ∀ (ω : (t : Fin (n + 3) ↪ Fin k) → (∀ i j, i ≠ j → ord (t i) (t j)) → ZMod 2),
          (∀ t ht (p : Equiv.Perm (Fin (n + 3))),
            ω (p.toEmbedding.trans t) (fun i j hij => ht (p i) (p j) (fun h => hij (p.injective h))) =
              ω t ht + parity p) →
          (∀ B ∈ F, ∀ (f : Fin B.1 ↪ Fin k) (hford : ∀ a b, a ≠ b → ord (f a) (f b)),
            ∃ t : Fin (n + 3) ↪ Fin B.1,
              ω (t.trans f) (fun i j hij => hford (t i) (t j) (fun h => hij (t.injective h))) ≠
              B.2.orient t) →
          ∃ D : Hypertournament (n + 3) (Fin k),
            Avoids F D ∧
            ∀ (t : Fin (n + 3) ↪ Fin k) (ht : ∀ i j, i ≠ j → ord (t i) (t j)),
              D.orient t = ω t ht) ∧
    (∀ (n : ℕ) (F : Set (FiniteHypertournament (n + 3))),
      (∀ B ∈ F, PairCancelling B) →
      ∀ (a b₁ b₂ : ℕ)
        (A : Hypertournament (n + 3) (Fin a))
        (B₁ : Hypertournament (n + 3) (Fin b₁))
        (B₂ : Hypertournament (n + 3) (Fin b₂))
        (f₁ : Fin a ↪ Fin b₁) (f₂ : Fin a ↪ Fin b₂),
        Preserves A B₁ f₁ → Preserves A B₂ f₂ →
        Avoids F B₁ → Avoids F B₂ →
        (∀ (oA : LinearOrder (Fin a)) (o₁ : LinearOrder (Fin b₁)) (o₂ : LinearOrder (Fin b₂)),
          (∀ x y, oA.lt x y → o₁.lt (f₁ x) (f₁ y)) →
          (∀ x y, oA.lt x y → o₂.lt (f₂ x) (f₂ y)) →
          ∃ (c : ℕ) (D : Hypertournament (n + 3) (Fin c)) (oD : LinearOrder (Fin c))
            (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
            Avoids F D ∧ Preserves B₁ D g₁ ∧ Preserves B₂ D g₂ ∧
            (∀ x y, o₁.lt x y → oD.lt (g₁ x) (g₁ y)) ∧
            (∀ x y, o₂.lt x y → oD.lt (g₂ x) (g₂ y)) ∧
            (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
            (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y)) ∧
        (∃ (c : ℕ) (D : Hypertournament (n + 3) (Fin c))
          (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
          Avoids F D ∧ Preserves B₁ D g₁ ∧ Preserves B₂ D g₂ ∧
          (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
          (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y))) ∧
    (∀ (m k : ℕ),
      (∀ (r : ℕ) (f : (Fin r ↪ Fin k) → ZMod 2), coboundary (coboundary f) = 0) ∧
      (∀ φ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2,
        IsAlternating φ →
        IsAlternating (coboundary φ) ∧ coboundary (coboundary φ) = 0) ∧
      (∀ A : Hypertournament (2 * m + 3) (Fin k), IsEven A →
        ∃ φ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2,
          IsAlternating φ ∧ coboundary φ = A.orient) ∧
      (∀ φ ψ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2,
        IsAlternating φ → IsAlternating ψ → coboundary φ = coboundary ψ →
        ∃ s : (Fin (2 * m + 1) ↪ Fin k) → ZMod 2,
          IsSymmetric s ∧ ∀ t, ψ t = φ t + coboundary s t)) ∧
    (∀ (m a b₁ b₂ : ℕ)
      (A : Hypertournament (2 * m + 3) (Fin a))
      (B₁ : Hypertournament (2 * m + 3) (Fin b₁))
      (B₂ : Hypertournament (2 * m + 3) (Fin b₂))
      (f₁ : Fin a ↪ Fin b₁) (f₂ : Fin a ↪ Fin b₂),
      IsEven A → IsEven B₁ → IsEven B₂ →
      Preserves A B₁ f₁ → Preserves A B₂ f₂ →
      (∀ (φ₁ : (Fin (2 * m + 2) ↪ Fin b₁) → ZMod 2)
         (φ₂ : (Fin (2 * m + 2) ↪ Fin b₂) → ZMod 2)
         (oA : LinearOrder (Fin a)) (o₁ : LinearOrder (Fin b₁)) (o₂ : LinearOrder (Fin b₂)),
        IsAlternating φ₁ → IsAlternating φ₂ →
        coboundary φ₁ = B₁.orient → coboundary φ₂ = B₂.orient →
        (∀ t : Fin (2 * m + 2) ↪ Fin a, φ₁ (t.trans f₁) = φ₂ (t.trans f₂)) →
        (∀ x y, oA.lt x y → o₁.lt (f₁ x) (f₁ y)) →
        (∀ x y, oA.lt x y → o₂.lt (f₂ x) (f₂ y)) →
        ∃ (c : ℕ) (φ : (Fin (2 * m + 2) ↪ Fin c) → ZMod 2)
          (oD : LinearOrder (Fin c))
          (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
          IsAlternating φ ∧
          (∀ t : Fin (2 * m + 2) ↪ Fin b₁, φ (t.trans g₁) = φ₁ t) ∧
          (∀ t : Fin (2 * m + 2) ↪ Fin b₂, φ (t.trans g₂) = φ₂ t) ∧
          (∀ x y, o₁.lt x y → oD.lt (g₁ x) (g₁ y)) ∧
          (∀ x y, o₂.lt x y → oD.lt (g₂ x) (g₂ y)) ∧
          (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
          (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y)) ∧
      (∃ (c : ℕ) (D : Hypertournament (2 * m + 3) (Fin c))
        (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
        IsEven D ∧ Preserves B₁ D g₁ ∧ Preserves B₂ D g₂ ∧
        (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
        (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y))) ∧
    (∀ m : ℕ,
      (ClassHasEPPA {A : FiniteHypertournament (2 * m + 3) | IsEven A.2} ∨
       ClassHasEPPA (Set.univ : Set (FiniteHypertournament (2 * m + 3)))) →
      ClassHasEPPA (Set.univ : Set (FiniteHypertournament (2 * m + 2)))) ∧
    (∃ C3 : Hypertournament 3 (Fin 3),
      IsFiniteCyclicOrder C3 ∧
      ¬ HasEPPAWitness C3 {B : FiniteHypertournament 3 | IsFiniteCyclicOrder B.2}) := by
  sorry

end OMA.S_arxiv_2611_20784_c2
