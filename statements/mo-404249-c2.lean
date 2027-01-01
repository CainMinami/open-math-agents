-- corrects: mo-404249
import Mathlib

/-!
# Commuting pairs in finite groups, monoids, matrix algebras, and nilpotent semigroups

Source: https://mathoverflow.net/questions/404249 (question by Alexander Chervov, CC BY-SA;
0 answers, 16 comments on the question).
Parent formalization: `statements/mo-404249.lean` (`PR #101128`, flagged on 2026-12-13 in
`content/open_review.json`). Credit: @anthoctz, @yhay81.

Why `mo-404249` was flagged: it only checked by `decide` that `|M|` does not divide the number
of ordered commuting pairs for `M₂(𝔽₂)` (`16` and `88`), `End(Fin 2)` (`4` and `10`), and
`End(Fin 3)` (`27` and `141`), omitting the general group identity, Qiaochu Yuan's
`Hom(π × ℤ, G)` claim (MathOverflow 275769), the mixed monoid-group identity (MathOverflow
143058 and the idempotent-corner remark in the comments), the exact matrix-algebra formulas
for `M₂(𝔽_q)` and `M₃(𝔽_q)`, and Benjamin Steinberg's nilpotent-semigroup construction from
the comments.

This corrected edition states all of the following together:
1. The parent finite checks for `M₂(𝔽₂)`, `End(Fin 2)`, and `End(Fin 3)` verbatim.
2. For every finite group `G`, `commutingPairs G = |G| * |ConjClasses G|`.
3. Qiaochu Yuan's claim (MathOverflow 275769): for every finitely generated group `π` and every
   finite group `G`, `|Hom(π × ℤ, G)| = |G| * |Hom(π, G) / G|` under conjugation.
4. The mixed monoid-group identity (MathOverflow 143058): for every finite monoid `M`, the
   number of commuting pairs in `M × Mˣ` equals `|Mˣ| * |M / Mˣ|` under conjugation by units.
5. The idempotent-corner version (from the comments on MO 404249): for every finite semigroup
   `S` and every idempotent `e ∈ S`, the local monoid `eSe` satisfies the same mixed identity
   with its maximal subgroup `(eSe)ˣ`.
6. For every finite field `K` of cardinality `q`, `M₂(K)` has `q^4` elements,
   `q^2 * (q^4 + q^3 - q)` commuting pairs (not divisible by `q^4`), `|GL₂(K)| = (q^2 - 1)(q^2 - q)`,
   and `q^2 + q` similarity classes under `GL₂(K)`, so the commuting-pair count equals neither
   `q^4 * (q^2 + q)` nor `(q^2 - 1)(q^2 - q)(q^2 + q)`.
7. For every finite field `K` of cardinality `q`, `M₃(K)` has `q^9` elements and
   `q^12 + q^11 + 2 q^10 - 2 q^8 - 2 q^7 + q^5` commuting pairs (not divisible by `q^9`).
8. Steinberg's nilpotent semigroup construction from the comments: for any `n` and any `0/1`
   matrix `R : Fin n → Fin n → Bool`, the `3`-nilpotent semigroup `S` on `Option (Option (Fin n))`
   has `|S| = n + 2` and `(n + 2)^2 - #{(i, j) | R i j ≠ R j i}` commuting pairs; hence every
   parity-compatible value `(n + 2)^2 - 2 k` (`k ≤ n (n - 1) / 2`) occurs, and for every
   `m ≥ 4` there is a `3`-nilpotent semigroup of size `m` whose size does not divide its
   commuting-pair count.

Not covered:
- Whether any alternative generalized identity (such as a filtration-based sum over subgroups
  and classes, Feit-Fine-type formulas for `M_n(𝔽_q)` with `n ≥ 4`, or a closed formula for
  `End(Fin n)` for general `n ≥ 4`) exists; that open-ended design question is not formalized.
- The four notions of semigroup conjugacy in Araujo-Kinyon-Konieczny-Malheiro
  (arXiv:1503.00915v2), the monoid orbit-counting remark, and Fitting-decomposition conjugacy
  for `M_n(𝔽_q)` mentioned in the comments.
-/

namespace OMA.S_mo_404249_c2

/-- The number of ordered pairs `(a, b)` of elements of a finite monoid with `a * b = b * a`. -/
def commutingPairs (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] : ℕ :=
  (Finset.univ.filter fun p : M × M => p.1 * p.2 = p.2 * p.1).card

/-- The number of ordered commuting pairs in a finite semigroup. -/
def semigroupCommutingPairs (S : Type*) [Semigroup S] [Fintype S] [DecidableEq S] : ℕ :=
  (Finset.univ.filter fun p : S × S => p.1 * p.2 = p.2 * p.1).card

/-- The number of ordered commuting pairs `(m, u)` with `m ∈ M` and `u ∈ Mˣ`. -/
def mixedCommutingPairs (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] : ℕ :=
  (Finset.univ.filter fun p : M × Mˣ => p.1 * (p.2 : M) = (p.2 : M) * p.1).card

/-- Conjugation action of `G` on homomorphisms `π →* G`. -/
abbrev conjHomAction (π G : Type*) [Group π] [Group G] : MulAction G (π →* G) where
  smul g φ :=
    { toFun := fun x => g * φ x * g⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_assoc] }
  one_smul φ := by
    ext x
    change (1 : G) * φ x * (1 : G)⁻¹ = φ x
    simp
  mul_smul g h φ := by
    ext x
    change (g * h) * φ x * (g * h)⁻¹ = g * (h * φ x * h⁻¹) * g⁻¹
    simp [mul_assoc]

/-- Conjugation action of the unit group `Mˣ` on a monoid `M`. -/
abbrev unitConjAction (M : Type*) [Monoid M] : MulAction Mˣ M where
  smul u m := (u : M) * m * (↑u⁻¹ : M)
  one_smul m := by
    change ((1 : Mˣ) : M) * m * (↑(1 : Mˣ)⁻¹ : M) = m
    simp
  mul_smul u v m := by
    change ((u * v : Mˣ) : M) * m * (↑(u * v)⁻¹ : M) =
      (u : M) * ((v : M) * m * (↑v⁻¹ : M)) * (↑u⁻¹ : M)
    simp [mul_assoc]

/-- The local corner `eSe = {x ∈ S | e * x = x ∧ x * e = x}` of a semigroup at `e`. -/
def Corner (S : Type*) [Semigroup S] (e : S) : Type _ :=
  {x : S // e * x = x ∧ x * e = x}

/-- The monoid structure on `eSe` with identity `e` when `e` is idempotent. -/
abbrev cornerMonoid {S : Type*} [Semigroup S] (e : S) (he : e * e = e) : Monoid (Corner S e) where
  mul x y := ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one := ⟨e, he, he⟩
  one_mul x := Subtype.ext x.2.1
  mul_one x := Subtype.ext x.2.2

/-- Underlying type `{0, 0'} ⊔ Fin n` of Steinberg's nilpotent semigroup construction:
`none` represents `0`, `some none` represents `0'`, and `some (some i)` represents `i`. -/
def SteinbergS (n : ℕ) : Type := Option (Option (Fin n))

/-- The absorbing zero element `0` of `SteinbergS n`. -/
def steinbergZero (n : ℕ) : SteinbergS n := none

/-- Multiplication on `SteinbergS n` determined by a `0/1` matrix `R`. -/
def steinbergMul (n : ℕ) (R : Fin n → Fin n → Bool) :
    SteinbergS n → SteinbergS n → SteinbergS n
  | some (some i), some (some j) => if R i j then some none else none
  | _, _ => none

/-- The `3`-nilpotent semigroup determined by a `0/1` matrix `R : Fin n → Fin n → Bool`. -/
abbrev steinbergSemigroup (n : ℕ) (R : Fin n → Fin n → Bool) : Semigroup (SteinbergS n) where
  mul := steinbergMul n R
  mul_assoc a b c := by
    have hL : ∀ x y : SteinbergS n,
        steinbergMul n R x y = none ∨ steinbergMul n R x y = some none := by
      intro x y
      cases x with
      | none => exact Or.inl rfl
      | some x' =>
        cases x' with
        | none => exact Or.inl rfl
        | some i =>
          cases y with
          | none => exact Or.inl rfl
          | some y' =>
            cases y' with
            | none => exact Or.inl rfl
            | some j =>
              change (if R i j then some none else none) = none ∨
                (if R i j then some none else none) = some none
              cases R i j
              · exact Or.inl rfl
              · exact Or.inr rfl
    have hR0 : ∀ x : SteinbergS n, steinbergMul n R x none = none := by
      intro x
      cases x with
      | none => rfl
      | some x' => cases x' <;> rfl
    have hR1 : ∀ x : SteinbergS n, steinbergMul n R x (some none) = none := by
      intro x
      cases x with
      | none => rfl
      | some x' => cases x' <;> rfl
    have h1 := hL a b
    have h2 := hL b c
    change steinbergMul n R (steinbergMul n R a b) c =
      steinbergMul n R a (steinbergMul n R b c)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2, hR0]; rfl
    · rw [h1, h2, hR1]; rfl
    · rw [h1, h2, hR0]; rfl
    · rw [h1, h2, hR1]; rfl

instance (n : ℕ) : Fintype (Function.End (Fin n)) := inferInstanceAs (Fintype (Fin n → Fin n))

instance (n : ℕ) : DecidableEq (Function.End (Fin n)) :=
  inferInstanceAs (DecidableEq (Fin n → Fin n))

instance (n : ℕ) : Fintype (SteinbergS n) := inferInstanceAs (Fintype (Option (Option (Fin n))))

instance (n : ℕ) : DecidableEq (SteinbergS n) :=
  inferInstanceAs (DecidableEq (Option (Option (Fin n))))

theorem main :
    /- 1. Parent checks for M_2(F_2), End(Fin 2), and End(Fin 3) -/
    (Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 ∧
      commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 88 ∧
      ¬ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∣
        commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      Fintype.card (Function.End (Fin 2)) = 4 ∧ commutingPairs (Function.End (Fin 2)) = 10 ∧
      ¬ Fintype.card (Function.End (Fin 2)) ∣ commutingPairs (Function.End (Fin 2)) ∧
      Fintype.card (Function.End (Fin 3)) = 27 ∧ commutingPairs (Function.End (Fin 3)) = 141 ∧
      ¬ Fintype.card (Function.End (Fin 3)) ∣ commutingPairs (Function.End (Fin 3))) ∧
    /- 2. Finite group commuting pairs identity -/
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      commutingPairs G = Fintype.card G * Fintype.card (ConjClasses G)) ∧
    /- 3. Qiaochu Yuan's Hom(pi x Z, G) identity (MO 275769) -/
    (∀ (π G : Type) [Group π] [Group.FG π] [Group G] [Fintype G],
      letI := conjHomAction π G
      Nat.card ((π × Multiplicative ℤ) →* G) =
        Fintype.card G * Nat.card (MulAction.orbitRel.Quotient G (π →* G))) ∧
    /- 4. Mixed monoid-group identity (MO 143058) -/
    (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M],
      letI := unitConjAction M
      mixedCommutingPairs M =
        Fintype.card Mˣ * Nat.card (MulAction.orbitRel.Quotient Mˣ M)) ∧
    /- 5. Idempotent corner eSe mixed identity -/
    (∀ (S : Type) [Semigroup S] [Fintype S] [DecidableEq S] (e : S) (he : e * e = e),
      letI := cornerMonoid e he
      letI : Fintype (Corner S e) := Subtype.fintype _
      letI : DecidableEq (Corner S e) := Subtype.instDecidableEq
      letI := unitConjAction (Corner S e)
      mixedCommutingPairs (Corner S e) =
        Fintype.card (Corner S e)ˣ *
          Nat.card (MulAction.orbitRel.Quotient (Corner S e)ˣ (Corner S e))) ∧
    /- 6. Exact formulas and non-product inequalities for M_2(K) over every finite field K -/
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      let q := Fintype.card K
      letI := unitConjAction (Matrix (Fin 2) (Fin 2) K)
      Fintype.card (Matrix (Fin 2) (Fin 2) K) = q ^ 4 ∧
      commutingPairs (Matrix (Fin 2) (Fin 2) K) = q ^ 2 * (q ^ 4 + q ^ 3 - q) ∧
      ¬ Fintype.card (Matrix (Fin 2) (Fin 2) K) ∣ commutingPairs (Matrix (Fin 2) (Fin 2) K) ∧
      Fintype.card (Matrix (Fin 2) (Fin 2) K)ˣ = (q ^ 2 - 1) * (q ^ 2 - q) ∧
      Nat.card (MulAction.orbitRel.Quotient (Matrix (Fin 2) (Fin 2) K)ˣ
        (Matrix (Fin 2) (Fin 2) K)) = q ^ 2 + q ∧
      commutingPairs (Matrix (Fin 2) (Fin 2) K) ≠ q ^ 4 * (q ^ 2 + q) ∧
      commutingPairs (Matrix (Fin 2) (Fin 2) K) ≠
        (q ^ 2 - 1) * (q ^ 2 - q) * (q ^ 2 + q)) ∧
    /- 7. Exact formula and non-divisibility for M_3(K) over every finite field K -/
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      let q := Fintype.card K
      Fintype.card (Matrix (Fin 3) (Fin 3) K) = q ^ 9 ∧
      commutingPairs (Matrix (Fin 3) (Fin 3) K) =
        q ^ 12 + q ^ 11 + 2 * q ^ 10 - 2 * q ^ 8 - 2 * q ^ 7 + q ^ 5 ∧
      ¬ Fintype.card (Matrix (Fin 3) (Fin 3) K) ∣ commutingPairs (Matrix (Fin 3) (Fin 3) K)) ∧
    /- 8. Steinberg's 3-nilpotent semigroup family -/
    ((∀ (n : ℕ) (R : Fin n → Fin n → Bool),
        letI := steinbergSemigroup n R
        (∀ x : SteinbergS n, x * steinbergZero n = steinbergZero n ∧ steinbergZero n * x = steinbergZero n) ∧
        (∀ x y z : SteinbergS n, x * y * z = steinbergZero n) ∧
        Fintype.card (SteinbergS n) = n + 2 ∧
        semigroupCommutingPairs (SteinbergS n) =
          (n + 2) ^ 2 -
            (Finset.univ.filter fun p : Fin n × Fin n => R p.1 p.2 ≠ R p.2 p.1).card) ∧
      (∀ (n k : ℕ), k ≤ n * (n - 1) / 2 →
        ∃ R : Fin n → Fin n → Bool,
          letI := steinbergSemigroup n R
          semigroupCommutingPairs (SteinbergS n) = (n + 2) ^ 2 - 2 * k) ∧
      (∀ n : ℕ, 2 ≤ n →
        ∃ R : Fin n → Fin n → Bool,
          letI := steinbergSemigroup n R
          ¬ Fintype.card (SteinbergS n) ∣ semigroupCommutingPairs (SteinbergS n))) := by
  sorry

end OMA.S_mo_404249_c2
