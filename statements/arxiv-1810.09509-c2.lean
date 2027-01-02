-- corrects: arxiv-1810.09509
import Mathlib

/-!
Plane curves which are quantum homogeneous spaces, https://arxiv.org/abs/1810.09509
(K. A. Brown and A. A. Tabiri).
Credit: @Harry-Jing

What the source asks. For a decomposable plane curve `g(x) = f(y)` over an algebraically closed
field `k`, with `g = r_1 x + ... + r_n x^n`, `f = s_1 y + ... + s_m y^m`, `n, m ≥ 2` and `r_n`,
`s_m` nonzero, the authors construct a Hopf algebra `A(g, f)` and conjecture that it contains the
coordinate ring `O(C) = k[x, y] / (g(x) - f(y))` as a quantum homogeneous space: a right (or left)
coideal subalgebra over which `A(g, f)` is faithfully flat on the left and on the right.
They prove it under their hypothesis (H): each of `g`, `f` has degree at most 5 or is a power of
the variable (Theorem 0.1, which is Theorem 5.2 (i), of the source).

What this edition states. The question itself, with the answer yes, for all `g` and `f`, with no
restriction on the degrees and without hypothesis (H). The Hopf algebra is the one of the source,
not merely some Hopf algebra. For degrees at most 5 and for powers of the variable this is
the theorem of Brown and Tabiri; the general case is the conjecture of their abstract. We found no
published proof of the general case; the argument given in the proof file is our own.

What the earlier statement got wrong. It stated only Lemma 1.4 of the source, the rescaling
`x ↦ λ x` of the algebras `A0(x, a, g)`, which does not mention the curve at all.

What is not covered. The further structure of `A(g, f)` studied in the source (pointedness, which
the source proves for every `g`; PBW bases; Gelfand-Kirillov dimension; homological properties).

Conventions.
* As in Section 5 of the source, `g` and `f` have constant term `0` (a curve `g(x) = f(y)` with other
  constant terms is brought to this form by a translation of `y` and subtracting a constant); the
  degrees are `n = g.natDegree` and `m = f.natDegree`. The characteristic is not restricted (the source works
  in characteristic `0`).
* `A(x, a, g)` is `Half g`: generators `x, a, a⁻¹`, relations `a a⁻¹ = a⁻¹ a = 1` and
  `∑_{i=j}^n r_i P(j, i - j) = r_j a^n` for `1 ≤ j ≤ n - 1`, where `P(j, i)` is the sum of all words
  with `j` letters `a` and `i` letters `x`. `A(y, b, f)` is `Half f`.
* `A(g, f)` is `AA g f`, the quotient of `A(x, a, g) ⊗ A(y, b, f)` by `a^n = b^m` and `g(x) = f(y)`.
* The Hopf structure on `A(g, f)` is presented as a Hopf algebra `H` with an algebra isomorphism
  `e` from `A(g, f)` onto it, for which `Δ(x) = 1 ⊗ x + x ⊗ a`, `Δ(a) = a ⊗ a`, `ε(x) = 0`, `ε(a) = 1`,
  `S(x) = - x a⁻¹`, `S(a) = a⁻¹`, and likewise for `y`, `b`. These formulas determine the structure.
* A right module over the commutative ring `O(C)` is a module over it, with `c` acting on `h` as
  `h * c`.
-/

namespace OMA.S_arxiv_1810_09509_c2

open Polynomial TensorProduct

universe u

/-- `P(j, i)`: the sum of all words in `x` and `a` with exactly `j` letters `a` and `i` letters
`x`. A word of length `j + i` is a function `w` to `Bool`, with `true` for the letter `a` and
`false` for the letter `x`. -/
def P {A : Type*} [Semiring A] (x a : A) (j i : ℕ) : A :=
  ∑ w ∈ (Finset.univ : Finset (Fin (j + i) → Bool)).filter
      (fun w => (List.ofFn w).count true = j),
    ((List.ofFn w).map (fun b => if b then a else x)).prod

/-- The three generators `x`, `a`, `a⁻¹`. -/
inductive Gen : Type
  | x
  | a
  | ainv

/-- The defining relations of `A(x, a, g)`: `a a⁻¹ = 1`, `a⁻¹ a = 1`, and
`∑_{i=j}^n r_i P(j, i - j) = r_j a^n` for `1 ≤ j ≤ n - 1`, where `n` is the degree of `g` and `r_i`
its coefficients. -/
inductive HalfRel {k : Type u} [Field k] (g : k[X]) :
    FreeAlgebra k Gen → FreeAlgebra k Gen → Prop
  | mul_inv : HalfRel g (FreeAlgebra.ι k Gen.a * FreeAlgebra.ι k Gen.ainv) 1
  | inv_mul : HalfRel g (FreeAlgebra.ι k Gen.ainv * FreeAlgebra.ι k Gen.a) 1
  | sigma (j : ℕ) (h1 : 1 ≤ j) (h2 : j + 1 ≤ g.natDegree) :
      HalfRel g
        (∑ i ∈ Finset.Icc j g.natDegree,
          g.coeff i • P (FreeAlgebra.ι k Gen.x) (FreeAlgebra.ι k Gen.a) j (i - j))
        (g.coeff j • FreeAlgebra.ι k Gen.a ^ g.natDegree)

/-- The algebra `A(x, a, g)` of the source. -/
abbrev Half {k : Type u} [Field k] (g : k[X]) : Type u := RingQuot (HalfRel g)

/-- The image of a generator in `A(x, a, g)`. -/
noncomputable def Half.gen {k : Type u} [Field k] (g : k[X]) (s : Gen) : Half g :=
  RingQuot.mkAlgHom k (HalfRel g) (FreeAlgebra.ι k s)

/-- The two relations `a^n = b^m` and `g(x) = f(y)` imposed on `A(x, a, g) ⊗ A(y, b, f)`. -/
inductive GlueRel {k : Type u} [Field k] (g f : k[X]) :
    Half g ⊗[k] Half f → Half g ⊗[k] Half f → Prop
  | group : GlueRel g f
      ((Half.gen g Gen.a ^ g.natDegree) ⊗ₜ[k] (1 : Half f))
      ((1 : Half g) ⊗ₜ[k] (Half.gen f Gen.a ^ f.natDegree))
  | curve : GlueRel g f
      ((aeval (Half.gen g Gen.x) g) ⊗ₜ[k] (1 : Half f))
      ((1 : Half g) ⊗ₜ[k] (aeval (Half.gen f Gen.x) f))

/-- The algebra `A(g, f) = A(x, a, g) ⊗ A(y, b, f) / (a^n - b^m, g(x) - f(y))` of the source. -/
abbrev AA {k : Type u} [Field k] (g f : k[X]) : Type u := RingQuot (GlueRel g f)

/-- The images of `x`, `a`, `a⁻¹` in `A(g, f)`. -/
noncomputable def AA.left {k : Type u} [Field k] (g f : k[X]) (s : Gen) : AA g f :=
  RingQuot.mkAlgHom k (GlueRel g f) (Half.gen g s ⊗ₜ[k] (1 : Half f))

/-- The images of `y`, `b`, `b⁻¹` in `A(g, f)`. -/
noncomputable def AA.right {k : Type u} [Field k] (g f : k[X]) (s : Gen) : AA g f :=
  RingQuot.mkAlgHom k (GlueRel g f) ((1 : Half g) ⊗ₜ[k] Half.gen f s)

/-- The coordinate ring `O(C) = k[x, y] / (g(x) - f(y))` of the plane curve `g(x) = f(y)`; the
variable `x` is `X 0` and `y` is `X 1`. -/
abbrev Coord {k : Type u} [Field k] (g f : k[X]) : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span {aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) g -
      aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) f}

/-- The element `x` (for `i = 0`) or `y` (for `i = 1`) of the coordinate ring. -/
noncomputable def Coord.gen {k : Type u} [Field k] (g f : k[X]) (i : Fin 2) : Coord g f :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The commutative algebra `C` is, through the algebra map `i : C → H`, a quantum homogeneous
space of the Hopf algebra `H`: `i` is injective, its image is a right coideal
(`Δ(i c)` lies in the image of `C ⊗ H`), and `H` is faithfully flat as a left `C`-module
(`c` acts as `h ↦ i c * h`) and as a right `C`-module (`c` acts as `h ↦ h * i c`). -/
def IsQuantumHomogeneousSpace {k C H : Type u} [Field k] [CommRing C] [Algebra k C] [Ring H]
    [HopfAlgebra k H] (i : C →ₐ[k] H) : Prop :=
  Function.Injective i ∧
    (∀ c : C, Coalgebra.comul (R := k) (i c) ∈
      LinearMap.range (TensorProduct.map i.toLinearMap (LinearMap.id : H →ₗ[k] H))) ∧
    @Module.FaithfullyFlat C H _ _ (Module.compHom H (i : C →+* H)) ∧
    @Module.FaithfullyFlat C H _ _
      (Module.compHom H ((i : C →+* H).toOpposite fun c d =>
        (Commute.all c d).map (i : C →+* H)))

/-- The conjecture of Brown and Tabiri, for all decomposable plane curves: `A(g, f)` is a Hopf
algebra with the structure of the source, and `O(C)` is a quantum homogeneous space of it, by the
embedding with `x ↦ x` and `y ↦ y`. -/
theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k] (g f : k[X]),
    2 ≤ g.natDegree → 2 ≤ f.natDegree → g.coeff 0 = 0 → f.coeff 0 = 0 →
    ∃ (H : Type u) (_ : Ring H) (_ : HopfAlgebra k H) (e : AA g f ≃ₐ[k] H),
      (∀ s : Gen → AA g f, s = AA.left g f ∨ s = AA.right g f →
        Coalgebra.comul (R := k) (e (s Gen.x)) =
            1 ⊗ₜ[k] e (s Gen.x) + e (s Gen.x) ⊗ₜ[k] e (s Gen.a) ∧
          Coalgebra.comul (R := k) (e (s Gen.a)) = e (s Gen.a) ⊗ₜ[k] e (s Gen.a) ∧
          Coalgebra.counit (R := k) (e (s Gen.x)) = 0 ∧
          Coalgebra.counit (R := k) (e (s Gen.a)) = 1 ∧
          HopfAlgebra.antipode k (e (s Gen.x)) = -(e (s Gen.x) * e (s Gen.ainv)) ∧
          HopfAlgebra.antipode k (e (s Gen.a)) = e (s Gen.ainv)) ∧
      ∃ i : Coord g f →ₐ[k] H,
        i (Coord.gen g f 0) = e (AA.left g f Gen.x) ∧
        i (Coord.gen g f 1) = e (AA.right g f Gen.x) ∧
        IsQuantumHomogeneousSpace i := by sorry

end OMA.S_arxiv_1810_09509_c2
