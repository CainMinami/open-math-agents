-- corrects: mo-388726-c2
import Mathlib

/-!
Decidable equality for computable functions `ℕ → ℕ`.

Original source: https://mathoverflow.net/questions/388726

The previous edition `mo-388726-c2` established an abstract single-witness equivalence for
uniformly computable families and one primitive recursive family with undecidable zero-equality,
without identifying concrete natural classes of computable functions or programs on which equality
is decidable, nor pinpointing the exact structural boundaries where decidability fails.

This corrected edition extends `mo-388726-c2` (reusing its single-witness equivalence and
primitive recursive halting reduction) to give a comprehensive positive and negative
classification:
1. For any uniformly computable indexed family `(F, G : ι → ℕ → ℕ)`, decidability of `F i = G i`
   is equivalent both to the existence of a computable finite-prefix test bound `B : ι → ℕ` and
   to the existence of a computable single witness `t : ι → ℕ`.
2. Given arbitrary program source codes `c₁, c₂ : Nat.Partrec.Code` computing total functions
   `f, g : ℕ → ℕ`, equality `f = g` is algorithmically decidable (via a uniform partial computable
   decider halting on all valid inputs) on three wide natural classes:
   - eventually linear-recurrent (C-finite) functions over `ℚ` with a priori preperiod and order
     bounds (which subsumes polynomials over `ℚ` of known degree, eventually periodic functions,
     exponential polynomials, and quasi-polynomials);
   - polynomial functions with nonnegative integer coefficients (`Polynomial ℕ`) of arbitrary
     unknown degree (requiring no degree bound at all);
   - `k`-automatic functions (`k ≥ 2`) computed by deterministic finite automata with output
     having a priori state-count bounds.
3. Conversely, equality to the zero function is undecidable as soon as these structural bounds
   are dropped or arbitrary primitive recursive syntax is allowed:
   - there is a `Primrec₂` family of monotone, `{0, 1}`-valued, eventually constant functions
     (hence eventually periodic, eventually linear-recurrent, and `k`-automatic without a priori
     preperiod or state-count bounds) whose zero-equality is undecidable;
   - there is a `Primrec₂` family of integer polynomial functions (`Polynomial ℤ`) of unknown
     degree whose zero-equality is undecidable;
   - primitive recursive source codes (`IsPrimCode`, i.e. `Nat.Partrec.Code` without `rfind'`)
     compute precisely the primitive recursive functions `Nat.Primrec`, yet no partial computable
     algorithm decides zero-equality on `IsPrimCode`.
-/

namespace OMA.S_mo_388726_c3

/-- A `Nat.Partrec.Code` computes a total function `f : ℕ → ℕ`. -/
def Computes (c : Nat.Partrec.Code) (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, c.eval n = Part.some (f n)

/-- There is a partial computable algorithm that, given arbitrary program codes `c₁, c₂`
computing total functions `f, g : ℕ → ℕ` and a parameter `p` satisfying `R p f g`, halts
and returns `true` if and only if `f = g`. -/
def DecidesOn {P : Type} [Primcodable P]
    (R : P → (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∃ dec : Nat.Partrec.Code × Nat.Partrec.Code × P →. Bool,
    Partrec dec ∧
    ∀ (c₁ c₂ : Nat.Partrec.Code) (p : P) (f g : ℕ → ℕ),
      Computes c₁ f → Computes c₂ g → R p f g →
      ∃ b : Bool, dec (c₁, c₂, p) = Part.some b ∧ (b = true ↔ f = g)

/-- `f : ℕ → ℕ` satisfies a homogeneous linear recurrence of order `d` over `ℚ`
from index `N` onward. -/
def IsEventuallyLinearRecurrent (N d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ coeff : Fin d → ℚ,
    ∀ n : ℕ, N ≤ n → (f (n + d) : ℚ) = ∑ j : Fin d, coeff j * (f (n + j) : ℚ)

/-- `f : ℕ → ℕ` is given by a polynomial with natural-number coefficients
(of arbitrary unknown degree). -/
def IsNatPolynomial (f : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n : ℕ, f n = p.eval n

/-- Evaluation of a base-`k` deterministic finite automaton with output (DFAO)
having `S` states, starting at `q₀` and reading the base-`k` digits of `n`
most-significant-digit first. -/
def evalDFAO {k S : ℕ} (q₀ : Fin S) (δ : Fin S → Fin k → Fin S)
    (τ : Fin S → ℕ) (n : ℕ) : ℕ :=
  τ (((Nat.digits k n).reverse).foldl
    (fun q d => if h : d < k then δ q ⟨d, h⟩ else q) q₀)

/-- `f : ℕ → ℕ` is `k`-automatic with `S` states. -/
def IsKAutomatic (k S : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (q₀ : Fin S) (δ : Fin S → Fin k → Fin S) (τ : Fin S → ℕ),
    ∀ n : ℕ, f n = evalDFAO q₀ δ τ n

/-- A `Nat.Partrec.Code` is syntactically primitive recursive if it contains no `rfind'`. -/
def IsPrimCode : Nat.Partrec.Code → Prop
  | .zero => True
  | .succ => True
  | .left => True
  | .right => True
  | .pair cf cg => IsPrimCode cf ∧ IsPrimCode cg
  | .comp cf cg => IsPrimCode cf ∧ IsPrimCode cg
  | .prec cf cg => IsPrimCode cf ∧ IsPrimCode cg
  | .rfind' _ => False

theorem main :
    (∀ (ι : Type) [Primcodable ι] (F G : ι → ℕ → ℕ),
      Computable₂ F → Computable₂ G →
      (ComputablePred (fun i => F i = G i) ↔
        ∃ B : ι → ℕ, Computable B ∧
          ∀ i, (∀ n < B i, F i n = G i n) → F i = G i) ∧
      (ComputablePred (fun i => F i = G i) ↔
        ∃ t : ι → ℕ, Computable t ∧
          ∀ i, F i (t i) = G i (t i) → F i = G i)) ∧
    DecidesOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) => fun f g =>
      IsEventuallyLinearRecurrent p.1.1 p.1.2 f ∧
      IsEventuallyLinearRecurrent p.2.1 p.2.2 g) ∧
    DecidesOn (fun (_ : Unit) f g =>
      IsNatPolynomial f ∧ IsNatPolynomial g) ∧
    DecidesOn (fun p : ℕ × ℕ × ℕ => fun f g =>
      2 ≤ p.1 ∧ IsKAutomatic p.1 p.2.1 f ∧ IsKAutomatic p.1 p.2.2 g) ∧
    (∃ F : Nat.Partrec.Code → ℕ → ℕ, Primrec₂ F ∧
      (∀ c, Monotone (F c) ∧ (∀ n, F c n ≤ 1) ∧ ∃ N, ∀ n, N ≤ n → F c n = F c N) ∧
      ¬ ComputablePred (fun c => F c = fun _ => 0)) ∧
    (∃ P : Nat.Partrec.Code → ℕ → ℕ, Primrec₂ P ∧
      (∀ c, ∃ p : Polynomial ℤ, ∀ n : ℕ, (P c n : ℤ) = p.eval (n : ℤ)) ∧
      ¬ ComputablePred (fun c => P c = fun _ => 0)) ∧
    ((∀ f : ℕ → ℕ, Nat.Primrec f ↔ ∃ c : Nat.Partrec.Code, IsPrimCode c ∧ Computes c f) ∧
      ¬ ∃ dec : Nat.Partrec.Code →. Bool, Partrec dec ∧
        ∀ (c : Nat.Partrec.Code) (f : ℕ → ℕ),
          IsPrimCode c → Computes c f →
          ∃ b : Bool, dec c = Part.some b ∧ (b = true ↔ f = fun _ => 0)) := by
  sorry

end OMA.S_mo_388726_c3
