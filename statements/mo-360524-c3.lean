-- corrects: mo-360524-c2
import Mathlib

/-!
# Conway's Compromise for Constructing the Real Numbers from Dedekind Sections of `ℚ`

Source: https://mathoverflow.net/questions/360524
(cross-posted at https://math.stackexchange.com/questions/3652852)

In *On Numbers and Games*, Conway remarks that if one constructs `ℚ` classically and then
defines `ℝ` as Dedekind sections of `ℚ` equipped with Conway's surreal addition and
multiplication formulas, all formal field laws follow without sign case-splitting. The
MathOverflow question asks how this compromise works in detail: in particular, how to define
rational-real scaling `q · x` (required inside Conway's product options
`x^L y + x y^L - x^L y^L`, etc.) without splitting on the sign of `q` or relying circularly
on real multiplication, and whether multiplication also admits a direct pure-rational cut
formula analogous to `x + y = {x^L + y^L | x^R + y^R}`.

This edition retains the two-sided open tight Dedekind section structure `Cut` and the
section-characterization approach from `mo-360524-c2`, while supplying the mathematics that
was missing in `mo-360524-c2`:
1. Removes all reliance on Cauchy sequences (`CauSeq ℚ abs`) and pre-existing `ℝ` from the
   specification of cut operations; every operation is defined purely in terms of rational
   sections of `ℚ`.
2. Gives an explicit sign-case-free rational scaling formula (`ScaleL` / `ScaleR`):
   `q ∈ (c · x)^L ↔ ∃ a ∈ x^L, b ∈ x^R, q < c * a ∧ q < c * b` (and dually for `R`), valid
   uniformly for `c > 0`, `c < 0`, and `c = 0`.
3. Gives explicit sign-case-free formulas for rational embedding (`EmbedL` / `EmbedR`),
   Dedekind cut addition (`AddL` / `AddR`) and Conway's option addition
   (`ConwayAddL` / `ConwayAddR`), negation (`NegL` / `NegR`), Conway's option multiplication
   (`ConwayMulL` / `ConwayMulR`), and the direct pure-rational four-corner cut multiplication
   (`DirectMulL` / `DirectMulR`), and asserts that all formulas define valid cuts and that
   Conway's option multiplication and direct pure-rational multiplication uniquely characterize
   the same product operation.
4. States all complete ordered field axioms explicitly: abelian group laws for addition,
   field laws for multiplication (commutativity, associativity, identity, distributivity,
   `0 ≠ 1`, multiplicative inverses), linear order compatibility, order-preserving field
   embedding of `ℚ`, and Dedekind completeness.
-/

namespace OMA.S_mo_360524_c3

/-- A two-sided open Dedekind section of `ℚ` (reused from `mo-360524-c2`).
The tightness condition guarantees that both sections are nonempty and that at most one
rational number is omitted between `L` and `R`. -/
structure Cut where
  L : ℚ → Prop
  R : ℚ → Prop
  sep : ∀ a b, L a → R b → a < b
  left : ∀ a, L a ↔ ∃ b, a < b ∧ L b
  right : ∀ b, R b ↔ ∃ a, a < b ∧ R a
  tight : ∀ ε : ℚ, 0 < ε → ∃ a b, L a ∧ R b ∧ b - a < ε

/-- A cut `z` has rational sections given by predicates `L` and `R`. -/
def HasSections (z : Cut) (L R : ℚ → Prop) : Prop :=
  (∀ q, z.L q ↔ L q) ∧ (∀ q, z.R q ↔ R q)

/-- Non-strict order on Dedekind cuts: `x ≤ y` iff `x^L ⊆ y^L`. -/
def le (x y : Cut) : Prop :=
  ∀ q, x.L q → y.L q

/-- Strict order on Dedekind cuts: `x < y` iff a rational separates `x` and `y`. -/
def lt (x y : Cut) : Prop :=
  ∃ q, x.R q ∧ y.L q

/-- Left and right rational sections of the embedded rational `a : ℚ`. -/
def EmbedL (a q : ℚ) : Prop := q < a
def EmbedR (a q : ℚ) : Prop := a < q

/-- Pure-rational Dedekind addition sections `{x^L + y^L | x^R + y^R}`. -/
def AddL (x y : Cut) (q : ℚ) : Prop :=
  ∃ a b : ℚ, x.L a ∧ y.L b ∧ q = a + b

def AddR (x y : Cut) (q : ℚ) : Prop :=
  ∃ a b : ℚ, x.R a ∧ y.R b ∧ q = a + b

/-- Conway's surreal addition sections `{x^L + y, x + y^L | x^R + y, x + y^R}`. -/
def ConwayAddL (embed : ℚ → Cut) (add : Cut → Cut → Cut) (x y : Cut) (q : ℚ) : Prop :=
  (∃ a : ℚ, x.L a ∧ (add (embed a) y).L q) ∨ (∃ b : ℚ, y.L b ∧ (add x (embed b)).L q)

def ConwayAddR (embed : ℚ → Cut) (add : Cut → Cut → Cut) (x y : Cut) (q : ℚ) : Prop :=
  (∃ a : ℚ, x.R a ∧ (add (embed a) y).R q) ∨ (∃ b : ℚ, y.R b ∧ (add x (embed b)).R q)

/-- Negation sections `{-x^R | -x^L}`. -/
def NegL (x : Cut) (q : ℚ) : Prop := x.R (-q)
def NegR (x : Cut) (q : ℚ) : Prop := x.L (-q)

/-- Sign-case-free rational scaling sections for `c · x`: `q` lies strictly below both
`c * a` and `c * b` (for `L`), or strictly above both (for `R`), for some `a ∈ x^L` and
`b ∈ x^R`. This single formula works uniformly for `c > 0`, `c < 0`, and `c = 0`. -/
def ScaleL (c : ℚ) (x : Cut) (q : ℚ) : Prop :=
  ∃ a b : ℚ, x.L a ∧ x.R b ∧ q < c * a ∧ q < c * b

def ScaleR (c : ℚ) (x : Cut) (q : ℚ) : Prop :=
  ∃ a b : ℚ, x.L a ∧ x.R b ∧ c * a < q ∧ c * b < q

/-- Conway's multiplication option `a · y + b · x - a · b`. -/
def ConwayOpt (embed : ℚ → Cut) (add : Cut → Cut → Cut) (neg : Cut → Cut)
    (scale : ℚ → Cut → Cut) (x y : Cut) (a b : ℚ) : Cut :=
  add (add (scale a y) (scale b x)) (neg (embed (a * b)))

/-- Left and right rational sections given by Conway's multiplication option formula
`{x^L y + x y^L - x^L y^L, x^R y + x y^R - x^R y^R | x^L y + x y^R - x^L y^R, x^R y + x y^L - x^R y^L}`. -/
def ConwayMulL (embed : ℚ → Cut) (add : Cut → Cut → Cut) (neg : Cut → Cut)
    (scale : ℚ → Cut → Cut) (x y : Cut) (q : ℚ) : Prop :=
  ∃ a b : ℚ, ((x.L a ∧ y.L b) ∨ (x.R a ∧ y.R b)) ∧
    (ConwayOpt embed add neg scale x y a b).L q

def ConwayMulR (embed : ℚ → Cut) (add : Cut → Cut → Cut) (neg : Cut → Cut)
    (scale : ℚ → Cut → Cut) (x y : Cut) (q : ℚ) : Prop :=
  ∃ a b : ℚ, ((x.L a ∧ y.R b) ∨ (x.R a ∧ y.L b)) ∧
    (ConwayOpt embed add neg scale x y a b).R q

/-- Direct pure-rational sign-case-free multiplication sections for `x · y`, using all four
corner products of rational brackets `(a, b)` around `x` and `(c, d)` around `y`. -/
def DirectMulL (x y : Cut) (q : ℚ) : Prop :=
  ∃ a b c d : ℚ, x.L a ∧ x.R b ∧ y.L c ∧ y.R d ∧
    q < a * c ∧ q < a * d ∧ q < b * c ∧ q < b * d

def DirectMulR (x y : Cut) (q : ℚ) : Prop :=
  ∃ a b c d : ℚ, x.L a ∧ x.R b ∧ y.L c ∧ y.R d ∧
    a * c < q ∧ a * d < q ∧ b * c < q ∧ b * d < q

/-- Conway's compromise works in full detail on Dedekind sections of `ℚ`:
the explicit sign-case-free formulas for rational embedding, addition (both Dedekind and
Conway option forms), negation, rational scaling, Conway option multiplication, and direct
four-corner cut multiplication all define unique valid `Cut` operations; Conway's option
multiplication and direct pure-rational multiplication coincide and agree with rational
scaling; and `(Cut, embed 0, embed 1, add, neg, mul, le, lt)` is a Dedekind-complete
ordered field extending `ℚ`. -/
theorem main :
    ∃ (embed : ℚ → Cut) (add : Cut → Cut → Cut) (neg : Cut → Cut)
      (scale : ℚ → Cut → Cut) (mul : Cut → Cut → Cut),
      (∀ a z, HasSections z (EmbedL a) (EmbedR a) ↔ z = embed a) ∧
      (∀ x y z, HasSections z (AddL x y) (AddR x y) ↔ z = add x y) ∧
      (∀ x y z, HasSections z (ConwayAddL embed add x y) (ConwayAddR embed add x y) ↔
        z = add x y) ∧
      (∀ x z, HasSections z (NegL x) (NegR x) ↔ z = neg x) ∧
      (∀ c x z, HasSections z (ScaleL c x) (ScaleR c x) ↔ z = scale c x) ∧
      (∀ x y z, HasSections z (ConwayMulL embed add neg scale x y)
        (ConwayMulR embed add neg scale x y) ↔ z = mul x y) ∧
      (∀ x y z, HasSections z (DirectMulL x y) (DirectMulR x y) ↔ z = mul x y) ∧
      (∀ c x, mul (embed c) x = scale c x) ∧
      (∀ x y, add x y = add y x) ∧
      (∀ x y z, add (add x y) z = add x (add y z)) ∧
      (∀ x, add (embed 0) x = x) ∧
      (∀ x, add x (neg x) = embed 0) ∧
      (∀ x y, mul x y = mul y x) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x, mul (embed 1) x = x) ∧
      (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) ∧
      embed 0 ≠ embed 1 ∧
      (∀ x, x ≠ embed 0 → ∃ y, mul x y = embed 1) ∧
      (∀ x, le x x) ∧
      (∀ x y z, le x y → le y z → le x z) ∧
      (∀ x y, le x y → le y x → x = y) ∧
      (∀ x y, le x y ∨ le y x) ∧
      (∀ x y, lt x y ↔ le x y ∧ ¬ le y x) ∧
      (∀ x y z, le x y → le (add x z) (add y z)) ∧
      (∀ x y, le (embed 0) x → le (embed 0) y → le (embed 0) (mul x y)) ∧
      (∀ a b, embed (a + b) = add (embed a) (embed b)) ∧
      (∀ a b, embed (a * b) = mul (embed a) (embed b)) ∧
      (∀ a b, lt (embed a) (embed b) ↔ a < b) ∧
      (∀ S : Set Cut, S.Nonempty → (∃ u, ∀ x ∈ S, le x u) →
        ∃ s, (∀ x ∈ S, le x s) ∧ (∀ u, (∀ x ∈ S, le x u) → le s u)) := by
  sorry

end OMA.S_mo_360524_c3
