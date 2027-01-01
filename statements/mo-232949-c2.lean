-- corrects: mo-232949
import Mathlib

/-!
# Irreducibility of the zero ideal, Artinian Gorenstein characterization, and classifications

MathOverflow 232949 (score 2, 1 answer of score 1, 1 question comment) recalls that in an
integral domain `D`, any two nonzero principal ideals satisfy `⟨a⟩ ∩ ⟨b⟩ ≠ 0`, and asks for
general conditions on a commutative ring `R` with `1` having no nontrivial idempotents (other
than "`0` is an irreducible ideal") under which `⟨a⟩ ∩ ⟨b⟩ ≠ 0` for all nonzero `a, b ∈ R`.
The score-1 answer notes that this principal-ideal condition is equivalent to `I ∩ J ≠ 0` for
all nonzero ideals `I, J`, and states that for Artinian local rings it is equivalent to being
Gorenstein (citing Bruns and Herzog, Exercise 3.2.15).

The parent formalization `mo-232949` (held for review on 2026-11-30) states only the two
background facts from the question: (1) domains satisfy `⟨a⟩ ∩ ⟨b⟩ ≠ 0`, and (2) for nontrivial
commutative rings, this holds iff `InfIrred (⊥ : Ideal R)`. This corrected edition preserves
that statement verbatim and adds:

1. **Parent statement verbatim (`mo-232949`).**
2. **Equivalence with nonzero ideal intersections (answer):** for every nontrivial commutative
   ring `R`, `ZeroIrred R` holds iff `I ⊓ J ≠ ⊥` for all nonzero ideals `I, J` (and iff
   `InfIrred (⊥ : Ideal R)`).
3. **General structural consequences (every nontrivial commutative ring `R`):**
   - `ZeroIrred R` implies `R` has no nontrivial idempotents;
   - `ZeroIrred R` implies the set of zero-divisors `{x | ∃ c ≠ 0, c * x = 0}` is a prime ideal;
   - if `IsReduced R`, then `ZeroIrred R ↔ IsDomain R`.
4. **Artinian local ring characterization (answer, Bruns-Herzog Exercise 3.2.15):** defining
   `socle R := (⊥ : Ideal R).colon (IsLocalRing.maximalIdeal R : Set R)`, for every commutative
   Artinian local ring `R`, `ZeroIrred R` is equivalent to:
   - having a nonzero principal socle `∃ s ≠ 0, socle R = Ideal.span {s}` (with any two nonzero
     elements of `socle R` being unit multiples of each other, i.e. 1-dimensional over `R ⧸ 𝔪`),
   - having a unique minimal nonzero ideal contained in every nonzero ideal (monolith),
   and for every finite-dimensional commutative local `k`-algebra `R` (over a field `k`),
   `ZeroIrred R` is also equivalent to:
   - the double-annihilator (0-dimensional Gorenstein / self-injective) property
     `∀ I : Ideal R, I.annihilator.annihilator = I`, and
   - the Frobenius property `∃ φ : R →ₗ[k] k, ∀ r ≠ 0, ∃ x, φ (r * x) ≠ 0`.
5. **Complete classification for `ZMod n` and `k[X] ⧸ ⟨f⟩`:**
   - for all `n : ℕ`, `ZeroIrred (ZMod n) ↔ n = 0 ∨ n = 1 ∨ IsPrimePow n`;
   - for every field `k` and `f : Polynomial k`,
     `ZeroIrred (Polynomial k ⧸ Ideal.span {f}) ↔ f = 0 ∨ IsUnit f ∨ ∃ p m, Irreducible p ∧ 1 ≤ m ∧ Associated (p ^ m) f`.
6. **Separating examples over every field `k`:**
   - `LocalCE k` (`k[x, y] / ⟨x², x y, y²⟩`): a local Artinian commutative ring with no
     nontrivial idempotents in which `¬ ZeroIrred (LocalCE k)` (showing connectedness does not
     suffice);
   - `LocalGor k` (`k[x, y] / ⟨x², y²⟩`): a local Artinian commutative ring satisfying
     `ZeroIrred (LocalGor k)` that is neither a domain nor uniserial (two incomparable
     principal ideals meet in `⟨x y⟩ ≠ 0`).

Note: this file states the theorem (`theorem main : ... := by sorry`).

Not covered: the full equivalence of `ZeroIrred R` with self-injectivity / `ann(ann(I)) = I`
for arbitrary non-equicharacteristic Artinian local rings (such as rings not containing a
coefficient field beyond the `ZMod n` case), or higher-dimensional generalizations of
irreducibility of `⊥`.

Source: https://mathoverflow.net/questions/232949
Parent formalization: `mo-232949`, AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_232949_c2

/-- Every two nonzero principal ideals of `R` have nonzero intersection. -/
def ZeroIrred (R : Type) [CommRing R] : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal R)

/-- The socle of a local ring: elements annihilated by the maximal ideal. -/
def socle (R : Type) [CommRing R] [IsLocalRing R] : Ideal R :=
  (⊥ : Ideal R).colon (IsLocalRing.maximalIdeal R : Set R)

/-- Explicit model of `k[x, y] / ⟨x², x y, y²⟩`: multiplication is
`(c₁, x₁, y₁) * (c₂, x₂, y₂) = (c₁ c₂, c₁ x₂ + x₁ c₂, c₁ y₂ + y₁ c₂)`. -/
structure LocalCE (k : Type) where
  c : k
  x : k
  y : k

instance {k : Type} [CommRing k] : Zero (LocalCE k) := ⟨⟨0, 0, 0⟩⟩
instance {k : Type} [CommRing k] : One (LocalCE k) := ⟨⟨1, 0, 0⟩⟩
instance {k : Type} [CommRing k] : Add (LocalCE k) :=
  ⟨fun a b => ⟨a.c + b.c, a.x + b.x, a.y + b.y⟩⟩
instance {k : Type} [CommRing k] : Neg (LocalCE k) := ⟨fun a => ⟨-a.c, -a.x, -a.y⟩⟩
instance {k : Type} [CommRing k] : Sub (LocalCE k) :=
  ⟨fun a b => ⟨a.c - b.c, a.x - b.x, a.y - b.y⟩⟩
instance {k : Type} [CommRing k] : Mul (LocalCE k) :=
  ⟨fun a b => ⟨a.c * b.c, a.c * b.x + a.x * b.c, a.c * b.y + a.y * b.c⟩⟩

instance {k : Type} [CommRing k] : CommRing (LocalCE k) where
  add_assoc := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by
    show (LocalCE.mk (a1 + b1 + c1) (a2 + b2 + c2) (a3 + b3 + c3)) =
      LocalCE.mk (a1 + (b1 + c1)) (a2 + (b2 + c2)) (a3 + (b3 + c3))
    rw [add_assoc, add_assoc, add_assoc]
  zero_add := fun ⟨a1, a2, a3⟩ => by
    show LocalCE.mk (0 + a1) (0 + a2) (0 + a3) = LocalCE.mk a1 a2 a3
    rw [zero_add, zero_add, zero_add]
  add_zero := fun ⟨a1, a2, a3⟩ => by
    show LocalCE.mk (a1 + 0) (a2 + 0) (a3 + 0) = LocalCE.mk a1 a2 a3
    rw [add_zero, add_zero, add_zero]
  add_comm := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
    show LocalCE.mk (a1 + b1) (a2 + b2) (a3 + b3) = LocalCE.mk (b1 + a1) (b2 + a2) (b3 + a3)
    rw [add_comm a1 b1, add_comm a2 b2, add_comm a3 b3]
  neg_add_cancel := fun ⟨a1, a2, a3⟩ => by
    show LocalCE.mk (-a1 + a1) (-a2 + a2) (-a3 + a3) = LocalCE.mk 0 0 0
    rw [neg_add_cancel, neg_add_cancel, neg_add_cancel]
  sub_eq_add_neg := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
    show LocalCE.mk (a1 - b1) (a2 - b2) (a3 - b3) = LocalCE.mk (a1 + -b1) (a2 + -b2) (a3 + -b3)
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by
    show LocalCE.mk (a1 * (b1 + c1)) (a1 * (b2 + c2) + a2 * (b1 + c1)) (a1 * (b3 + c3) + a3 * (b1 + c1)) =
      LocalCE.mk (a1 * b1 + a1 * c1) ((a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1)) ((a1 * b3 + a3 * b1) + (a1 * c3 + a3 * c1))
    congr 1 <;> ring
  right_distrib := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by
    show LocalCE.mk ((a1 + b1) * c1) ((a1 + b1) * c2 + (a2 + b2) * c1) ((a1 + b1) * c3 + (a3 + b3) * c1) =
      LocalCE.mk (a1 * c1 + b1 * c1) ((a1 * c2 + a2 * c1) + (b1 * c2 + b2 * c1)) ((a1 * c3 + a3 * c1) + (b1 * c3 + b3 * c1))
    congr 1 <;> ring
  zero_mul := fun ⟨a1, a2, a3⟩ => by
    show LocalCE.mk (0 * a1) (0 * a2 + 0 * a1) (0 * a3 + 0 * a1) = LocalCE.mk 0 0 0
    congr 1 <;> ring
  mul_zero := fun ⟨a1, a2, a3⟩ => by
    show LocalCE.mk (a1 * 0) (a1 * 0 + a2 * 0) (a1 * 0 + a3 * 0) = LocalCE.mk 0 0 0
    congr 1 <;> ring
  mul_assoc := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by
    show LocalCE.mk ((a1 * b1) * c1) ((a1 * b1) * c2 + (a1 * b2 + a2 * b1) * c1) ((a1 * b1) * c3 + (a1 * b3 + a3 * b1) * c1) =
      LocalCE.mk (a1 * (b1 * c1)) (a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1)) (a1 * (b1 * c3 + b3 * c1) + a3 * (b1 * c1))
    congr 1 <;> ring
  one_mul := fun ⟨a1, a2, a3⟩ => by
    show LocalCE.mk (1 * a1) (1 * a2 + 0 * a1) (1 * a3 + 0 * a1) = LocalCE.mk a1 a2 a3
    congr 1 <;> ring
  mul_one := fun ⟨a1, a2, a3⟩ => by
    show LocalCE.mk (a1 * 1) (a1 * 0 + a2 * 1) (a1 * 0 + a3 * 1) = LocalCE.mk a1 a2 a3
    congr 1 <;> ring
  mul_comm := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
    show LocalCE.mk (a1 * b1) (a1 * b2 + a2 * b1) (a1 * b3 + a3 * b1) =
      LocalCE.mk (b1 * a1) (b1 * a2 + b2 * a1) (b1 * a3 + b3 * a1)
    congr 1 <;> ring

/-- Explicit model of `k[x, y] / ⟨x², y²⟩` with basis `1, x, y, xy`. -/
structure LocalGor (k : Type) where
  c : k
  x : k
  y : k
  xy : k

instance {k : Type} [CommRing k] : Zero (LocalGor k) := ⟨⟨0, 0, 0, 0⟩⟩
instance {k : Type} [CommRing k] : One (LocalGor k) := ⟨⟨1, 0, 0, 0⟩⟩
instance {k : Type} [CommRing k] : Add (LocalGor k) :=
  ⟨fun a b => ⟨a.c + b.c, a.x + b.x, a.y + b.y, a.xy + b.xy⟩⟩
instance {k : Type} [CommRing k] : Neg (LocalGor k) := ⟨fun a => ⟨-a.c, -a.x, -a.y, -a.xy⟩⟩
instance {k : Type} [CommRing k] : Sub (LocalGor k) :=
  ⟨fun a b => ⟨a.c - b.c, a.x - b.x, a.y - b.y, a.xy - b.xy⟩⟩
instance {k : Type} [CommRing k] : Mul (LocalGor k) :=
  ⟨fun a b => ⟨a.c * b.c, a.c * b.x + a.x * b.c, a.c * b.y + a.y * b.c,
    a.c * b.xy + a.x * b.y + a.y * b.x + a.xy * b.c⟩⟩

instance {k : Type} [CommRing k] : CommRing (LocalGor k) where
  add_assoc := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩ => by
    show LocalGor.mk (a1 + b1 + c1) (a2 + b2 + c2) (a3 + b3 + c3) (a4 + b4 + c4) =
      LocalGor.mk (a1 + (b1 + c1)) (a2 + (b2 + c2)) (a3 + (b3 + c3)) (a4 + (b4 + c4))
    rw [add_assoc, add_assoc, add_assoc, add_assoc]
  zero_add := fun ⟨a1, a2, a3, a4⟩ => by
    show LocalGor.mk (0 + a1) (0 + a2) (0 + a3) (0 + a4) = LocalGor.mk a1 a2 a3 a4
    rw [zero_add, zero_add, zero_add, zero_add]
  add_zero := fun ⟨a1, a2, a3, a4⟩ => by
    show LocalGor.mk (a1 + 0) (a2 + 0) (a3 + 0) (a4 + 0) = LocalGor.mk a1 a2 a3 a4
    rw [add_zero, add_zero, add_zero, add_zero]
  add_comm := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => by
    show LocalGor.mk (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) =
      LocalGor.mk (b1 + a1) (b2 + a2) (b3 + a3) (b4 + a4)
    rw [add_comm a1 b1, add_comm a2 b2, add_comm a3 b3, add_comm a4 b4]
  neg_add_cancel := fun ⟨a1, a2, a3, a4⟩ => by
    show LocalGor.mk (-a1 + a1) (-a2 + a2) (-a3 + a3) (-a4 + a4) = LocalGor.mk 0 0 0 0
    rw [neg_add_cancel, neg_add_cancel, neg_add_cancel, neg_add_cancel]
  sub_eq_add_neg := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => by
    show LocalGor.mk (a1 - b1) (a2 - b2) (a3 - b3) (a4 - b4) =
      LocalGor.mk (a1 + -b1) (a2 + -b2) (a3 + -b3) (a4 + -b4)
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩ => by
    show LocalGor.mk (a1 * (b1 + c1))
      (a1 * (b2 + c2) + a2 * (b1 + c1))
      (a1 * (b3 + c3) + a3 * (b1 + c1))
      (a1 * (b4 + c4) + a2 * (b3 + c3) + a3 * (b2 + c2) + a4 * (b1 + c1)) =
      LocalGor.mk (a1 * b1 + a1 * c1)
      ((a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1))
      ((a1 * b3 + a3 * b1) + (a1 * c3 + a3 * c1))
      ((a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) + (a1 * c4 + a2 * c3 + a3 * c2 + a4 * c1))
    congr 1 <;> ring
  right_distrib := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩ => by
    show LocalGor.mk ((a1 + b1) * c1)
      ((a1 + b1) * c2 + (a2 + b2) * c1)
      ((a1 + b1) * c3 + (a3 + b3) * c1)
      ((a1 + b1) * c4 + (a2 + b2) * c3 + (a3 + b3) * c2 + (a4 + b4) * c1) =
      LocalGor.mk (a1 * c1 + b1 * c1)
      ((a1 * c2 + a2 * c1) + (b1 * c2 + b2 * c1))
      ((a1 * c3 + a3 * c1) + (b1 * c3 + b3 * c1))
      ((a1 * c4 + a2 * c3 + a3 * c2 + a4 * c1) + (b1 * c4 + b2 * c3 + b3 * c2 + b4 * c1))
    congr 1 <;> ring
  zero_mul := fun ⟨a1, a2, a3, a4⟩ => by
    show LocalGor.mk (0 * a1) (0 * a2 + 0 * a1) (0 * a3 + 0 * a1)
      (0 * a4 + 0 * a3 + 0 * a2 + 0 * a1) = LocalGor.mk 0 0 0 0
    congr 1 <;> ring
  mul_zero := fun ⟨a1, a2, a3, a4⟩ => by
    show LocalGor.mk (a1 * 0) (a1 * 0 + a2 * 0) (a1 * 0 + a3 * 0)
      (a1 * 0 + a2 * 0 + a3 * 0 + a4 * 0) = LocalGor.mk 0 0 0 0
    congr 1 <;> ring
  mul_assoc := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩ => by
    show LocalGor.mk ((a1 * b1) * c1)
      ((a1 * b1) * c2 + (a1 * b2 + a2 * b1) * c1)
      ((a1 * b1) * c3 + (a1 * b3 + a3 * b1) * c1)
      ((a1 * b1) * c4 + (a1 * b2 + a2 * b1) * c3 + (a1 * b3 + a3 * b1) * c2 +
        (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) * c1) =
      LocalGor.mk (a1 * (b1 * c1))
      (a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1))
      (a1 * (b1 * c3 + b3 * c1) + a3 * (b1 * c1))
      (a1 * (b1 * c4 + b2 * c3 + b3 * c2 + b4 * c1) + a2 * (b1 * c3 + b3 * c1) +
        a3 * (b1 * c2 + b2 * c1) + a4 * (b1 * c1))
    congr 1 <;> ring
  one_mul := fun ⟨a1, a2, a3, a4⟩ => by
    show LocalGor.mk (1 * a1) (1 * a2 + 0 * a1) (1 * a3 + 0 * a1)
      (1 * a4 + 0 * a3 + 0 * a2 + 0 * a1) = LocalGor.mk a1 a2 a3 a4
    congr 1 <;> ring
  mul_one := fun ⟨a1, a2, a3, a4⟩ => by
    show LocalGor.mk (a1 * 1) (a1 * 0 + a2 * 1) (a1 * 0 + a3 * 1)
      (a1 * 0 + a2 * 0 + a3 * 0 + a4 * 1) = LocalGor.mk a1 a2 a3 a4
    congr 1 <;> ring
  mul_comm := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => by
    show LocalGor.mk (a1 * b1) (a1 * b2 + a2 * b1) (a1 * b3 + a3 * b1)
      (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) =
      LocalGor.mk (b1 * a1) (b1 * a2 + b2 * a1) (b1 * a3 + b3 * a1)
      (b1 * a4 + b2 * a3 + b3 * a2 + b4 * a1)
    congr 1 <;> ring

theorem main :
    -- (1) Parent statement verbatim (mo-232949)
    (∀ (D : Type) [CommRing D] [IsDomain D] (a b : D), a ≠ 0 → b ≠ 0 →
      Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal D)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (∀ a b : R, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal R)) ↔
        InfIrred (⊥ : Ideal R)) ∧
    -- (2) Answer equivalence with all pairs of nonzero ideals
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      ZeroIrred R ↔ ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥) ∧
    -- (3) Structural consequences (no nontrivial idempotents, prime zero-divisor ideal, reduced iff domain)
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (ZeroIrred R → ∀ e : R, e * e = e → e = 0 ∨ e = 1) ∧
      (ZeroIrred R → ∃ P : Ideal R, P.IsPrime ∧ ∀ x : R, x ∈ P ↔ ∃ c : R, c ≠ 0 ∧ c * x = 0) ∧
      (IsReduced R → (ZeroIrred R ↔ IsDomain R))) ∧
    -- (4) Artinian local rings (Bruns-Herzog Ex. 3.2.15), principal 1-dim socle & monolith
    (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R],
      (ZeroIrred R ↔ ∃ s : R, s ≠ 0 ∧ socle R = Ideal.span {s}) ∧
      (ZeroIrred R ↔ ∃ S : Ideal R, S ≠ ⊥ ∧ ∀ I : Ideal R, I ≠ ⊥ → S ≤ I) ∧
      (ZeroIrred R → ∀ x ∈ socle R, ∀ y ∈ socle R, x ≠ 0 → y ≠ 0 →
        ∃ u : Rˣ, x = (u : R) * y)) ∧
    -- (4b) Finite-dimensional local k-algebras, double-annihilator (Gorenstein) & Frobenius equivalences
    (∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [FiniteDimensional k R],
      (ZeroIrred R ↔ ∀ I : Ideal R, I.annihilator.annihilator = I) ∧
      (ZeroIrred R ↔ ∃ φ : R →ₗ[k] k, ∀ r : R, r ≠ 0 → ∃ x : R, φ (r * x) ≠ 0)) ∧
    -- (5) Classifications for ZMod n and k[X] / ⟨f⟩
    (∀ n : ℕ, ZeroIrred (ZMod n) ↔ n = 0 ∨ n = 1 ∨ IsPrimePow n) ∧
    (∀ (k : Type) [Field k] (f : Polynomial k),
      ZeroIrred (Polynomial k ⧸ Ideal.span {f}) ↔
        f = 0 ∨ IsUnit f ∨ ∃ (p : Polynomial k) (m : ℕ),
          Irreducible p ∧ 1 ≤ m ∧ Associated (p ^ m) f) ∧
    -- (6) Separating examples over every field k
    (∀ (k : Type) [Field k],
      IsLocalRing (LocalCE k) ∧ IsArtinianRing (LocalCE k) ∧
      (∀ e : LocalCE k, e * e = e → e = 0 ∨ e = 1) ∧ ¬ ZeroIrred (LocalCE k)) ∧
    (∀ (k : Type) [Field k],
      IsLocalRing (LocalGor k) ∧ IsArtinianRing (LocalGor k) ∧ ZeroIrred (LocalGor k) ∧
      ¬ IsDomain (LocalGor k) ∧
      ¬ (Ideal.span ({⟨0, 1, 0, 0⟩} : Set (LocalGor k)) ≤ Ideal.span {⟨0, 0, 1, 0⟩} ∨
         Ideal.span ({⟨0, 0, 1, 0⟩} : Set (LocalGor k)) ≤ Ideal.span {⟨0, 1, 0, 0⟩})) := by
  sorry

end OMA.S_mo_232949_c2
