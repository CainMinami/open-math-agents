-- corrects: mo-248638
import Mathlib

/-!
MathOverflow 248638. Penon, De l'infinitésimal au local, pp. 40–44,
no. 4 (2, 5) and no. 5 (1, 2d).

We work in generalized elements. In a cartesian closed category a map
X × J ⟶ M is exactly an X-point of M^J. Testing at every X expresses
the pullback universal property without choosing exponential objects.
Only finite products and the indicated infinitesimals are needed.
-/

namespace OMA.S_mo_248638_c2

open CategoryTheory CategoryTheory.Limits

variable {C : Type 1} [Category.{0} C] [HasFiniteProducts C]

/-- A ring object given by its functor of points, and chosen representing
objects for the loci dᵢ dⱼ = 0. The origin and axes are specified by coordinates. -/
structure Infinitesimals (C : Type 1) [Category.{0} C] [HasFiniteProducts C] where
  R : C
  rings : ∀ X : C, CommRing (X ⟶ R)
  reindex : ∀ {X Y : C} (u : X ⟶ Y),
    letI := rings X
    letI := rings Y
    ∃ h : (Y ⟶ R) →+* (X ⟶ R), ∀ a, h a = u ≫ a
  D : ℕ → C
  coord : ∀ n, Fin n → (D n ⟶ R)
  represents : ∀ (X : C) (n : ℕ) (d : Fin n → (X ⟶ R)),
    letI := rings X
    (∀ i j, d i * d j = 0) ↔ ∃! a : X ⟶ D n, ∀ i, a ≫ coord n i = d i
  squareZero : ∀ (X : C) (n : ℕ) (a : X ⟶ D n),
    letI := rings X
    ∀ i j, (a ≫ coord n i) * (a ≫ coord n j) = 0
  zero : ∀ n, ⊤_ C ⟶ D n
  zero_coord : ∀ n i, letI := rings (⊤_ C)
                      zero n ≫ coord n i = 0
  axis : ∀ n, Fin n → (D 1 ⟶ D n)
  axis_coord : ∀ n i j, letI := rings (D 1)
                        axis n i ≫ coord n j = if j = i then coord 1 0 else 0
  zero_axis : ∀ n i, zero 1 ≫ axis n i = zero n

variable (I : Infinitesimals C)

noncomputable def origin (X : C) (n : ℕ) : X ⟶ X ⨯ I.D n :=
  prod.lift (𝟙 X) (terminal.from X ≫ I.zero n)

noncomputable def along (X : C) (n : ℕ) (i : Fin n) : X ⨯ I.D 1 ⟶ X ⨯ I.D n :=
  prod.map (𝟙 X) (I.axis n i)

/-- Penon's microlinearity. Every family of tangent vectors at the same
generalized point glues uniquely along the coordinate axes of D^(n). -/
noncomputable def Microlinear (M : C) : Prop :=
  ∀ (X : C) (n : ℕ) (p : X ⟶ M) (v : Fin n → (X ⨯ I.D 1 ⟶ M)),
    (∀ i, origin I X 1 ≫ v i = p) →
    ∃! t : X ⨯ I.D n ⟶ M, origin I X n ≫ t = p ∧ ∀ i, along I X n i ≫ t = v i

noncomputable def Tangent {X M : C} (p : X ⟶ M) :=
  {t : X ⨯ I.D 1 ⟶ M // origin I X 1 ≫ t = p}

noncomputable def differential {X M N : C} (f : M ⟶ N) (p : X ⟶ M) :
    Tangent I p → Tangent I (p ≫ f) :=
  fun t => ⟨t.val ≫ f, by rw [← Category.assoc, t.property]⟩

/-- X times the product of the indicated infinitesimals, in list order. -/
noncomputable def thick (X : C) : List ℕ → C
  | [] => X
  | n :: ns => thick (X ⨯ I.D n) ns

noncomputable def atZero (X : C) : (ns : List ℕ) → (X ⟶ thick I X ns)
  | [] => 𝟙 X
  | n :: ns => origin I X n ≫ atZero (X ⨯ I.D n) ns

/-- Unique filling against a restriction, i.e. the generalized-element
pullback condition for the exponential square. -/
noncomputable def Lifts {M N A B : C} (f : M ⟶ N) (u : A ⟶ B) : Prop :=
  ∀ (p : A ⟶ M) (q : B ⟶ N), u ≫ q = p ≫ f →
    ∃! t : B ⟶ M, u ≫ t = p ∧ t ≫ f = q

noncomputable def TangentPullback {M N : C} (f : M ⟶ N) : Prop :=
  ∀ X : C, Lifts f (origin I X 1)

noncomputable def OneEtale {M N : C} (f : M ⟶ N) : Prop :=
  ∀ (X : C) (ns : List ℕ), Lifts f (atZero I X ns)

/-- Also compare two distinct products by any origin-preserving
substitution, allowing parameters in the test context. -/
noncomputable def PointedSquares {M N : C} (f : M ⟶ N) : Prop :=
  ∀ (X : C) (js ks : List ℕ) (u : thick I X js ⟶ thick I X ks),
    atZero I X js ≫ u = atZero I X ks → Lifts f u

theorem main : ∀ {C : Type 1} [Category.{0} C] [HasFiniteProducts C]
    (I : Infinitesimals C) {M N : C} (f : M ⟶ N),
    Microlinear I M → Microlinear I N →
    (TangentPullback I f ↔ ∀ (X : C) (p : X ⟶ M), Function.Bijective (differential I f p)) ∧
    (TangentPullback I f ↔ OneEtale I f) ∧
    (OneEtale I f ↔ PointedSquares I f) := by sorry

end OMA.S_mo_248638_c2
