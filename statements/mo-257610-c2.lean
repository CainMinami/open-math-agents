-- corrects: mo-257610
import Mathlib

/-!
MathOverflow 257610, Atiyah–Bott, The moment map and equivariant cohomology.

We use the complex Cartan model of equivariant cohomology of a point.
As in the question the computation of Borel cohomology is background, not a goal.
For a point the forms are just scalars in degree zero, so both d and contraction
vanish. Thus the cohomology is the invariant polynomial functions on the
complexified Lie algebra, with linear forms in degree two. We define this
algebra independently of the presentation by generators, using all linear forms.
The complex torus is the unit group of the diagonal algebra, whose open
embedding identifies its tangent at 1 with that algebra (commutator bracket).
We normalize Chern–Weil variables by the differential of a character,
absorbing the conventional common factor into the choice of generators.
-/
namespace OMA.S_mo_257610_c2
open MvPolynomial
noncomputable section

abbrev LieT (l : ℕ) := Fin l → ℂ
abbrev Torus (l : ℕ) := Fin l → ℂˣ
abbrev R (l : ℕ) := MvPolynomial (Fin l) ℂ
variable {l : ℕ}

def expLine (v : LieT l) (z : ℂ) : Torus l :=
  fun i => Units.mk0 _ (Complex.exp_ne_zero (z * v i))

def character (a : Fin l → ℤ) : Torus l →* ℂˣ where
  toFun g := ∏ i, g i ^ a i
  map_one' := by simp
  map_mul' g h := by simp [mul_zpow, Finset.prod_mul_distrib]

def adjoint (g : Torus l) (v : LieT l) : LieT l :=
  fun i => (g i : ℂ) * v i * (↑((g i)⁻¹) : ℂ)

def cartan (l : ℕ) : Subalgebra ℂ (LieT l → ℂ) where
  carrier := {f | f ∈ Algebra.adjoin ℂ
    (Set.range (fun L : LieT l →ₗ[ℂ] ℂ => (L : LieT l → ℂ))) ∧
    ∀ g v, f (adjoint g v) = f v}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun g v => congrArg₂ (· + ·) (hf.2 g v) (hg.2 g v)⟩
  mul_mem' hf hg := ⟨mul_mem hf.1 hg.1, fun g v => congrArg₂ (· * ·) (hf.2 g v) (hg.2 g v)⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, fun _ _ => rfl⟩

def weight (a : Fin l → ℤ) : R l := ∑ i, C (a i : ℂ) * X i

def point (v : LieT l) : PrimeSpectrum (R l) :=
  ⟨RingHom.ker (aeval v).toRingHom, RingHom.ker_isPrime _⟩

theorem main : ∀ (l : ℕ) (_ : 0 < l),
    (∀ v w : LieT l, ⁅v, w⁆ = 0) ∧
    (∃ e : R l ≃ₐ[ℂ] cartan l,
      (∀ p v, (e p).val v = aeval v p) ∧
      (∀ i v, (e (X i)).val v = v i) ∧
      (∀ (i : Fin l) (v : LieT l),
        HasDerivAt (fun z => (expLine v z i : ℂ)) ((e (X i)).val v) 0) ∧
      (∀ (a : Fin l → ℤ) (v : LieT l),
        HasDerivAt (fun z => (character a (expLine v z) : ℂ))
          ((e (weight a)).val v) 0)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module (R l) M], Set.BijOn (@point l)
      {v | Nontrivial (LocalizedModule (point v).asIdeal.primeCompl M)}
      {p | p ∈ Module.support (R l) M ∧ IsClosed ({p} : Set (PrimeSpectrum (R l)))}) ∧
    (∃ p ∈ Module.support (R l) (R l), ∀ v : LieT l, p ≠ point v) := by sorry
end
end OMA.S_mo_257610_c2
