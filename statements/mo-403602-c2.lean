-- corrects: mo-403602
import Mathlib

/-!
MathOverflow 403602. Real algebraic duality gives a contravariant adjunction.
In dimension n+1 write an n-form as the contraction of the standard volume
form with f. Its coefficients in the omitted-coordinate basis are (-1)^i fᵢ.
Thus d has coefficient div f, and a face has the orientation obtained by
contracting with the positive coordinate normal. The boundary uses upper
minus lower faces. The last square identifies the adjuncts of integration
as a map from forms to cochains. Its analytic input is box Stokes.
-/
namespace OMA.S_mo_403602_c2
open CategoryTheory Opposite MeasureTheory Set
noncomputable section

abbrev V := ModuleCat.{0} ℝ
abbrev dual : Vᵒᵖ ⥤ V where
  obj X := ModuleCat.of ℝ (Module.Dual ℝ X.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Space (k : ℕ) := Fin k → ℝ
structure Cell (k : ℕ) where
  lo : Space k
  hi : Space k
  le : lo ≤ hi

variable {n : ℕ}
structure Face (n : ℕ) where
  i : Fin (n+1)
  t : ℝ
  base : Cell n

def side (b : Cell (n+1)) (i : Fin (n+1)) (t : ℝ) : Face n :=
  ⟨i, t, ⟨b.lo ∘ i.succAbove, b.hi ∘ i.succAbove, fun j => b.le (i.succAbove j)⟩⟩

abbrev Chains (α : Type) := α →₀ ℝ

def boundary (n : ℕ) : Chains (Cell (n+1)) →ₗ[ℝ] Chains (Face n) :=
  Finsupp.linearCombination ℝ fun b =>
    ∑ i : Fin (n+1), (Finsupp.single (side b i (b.hi i)) 1 -
      Finsupp.single (side b i (b.lo i)) 1)

def forms (n : ℕ) : Submodule ℝ (Space (n+1) → Space (n+1)) where
  carrier := {f | ContDiff ℝ 1 f}
  zero_mem' := by exact (show ContDiff ℝ 1 (fun _ : Space (n+1) => (0 : Space (n+1))) from contDiff_const)
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ 1 f from hf).add (show ContDiff ℝ 1 g from hg)
  smul_mem' := by
    intro c f hf
    exact (contDiff_const (c := c)).smul (show ContDiff ℝ 1 f from hf)

abbrev TopForm (n : ℕ) := C(Space (n+1), ℝ)

def exterior (n : ℕ) : forms n →ₗ[ℝ] TopForm n where
  toFun f := ⟨fun x => ∑ i, fderiv ℝ f.val x (Pi.single i 1) i,
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp
      (((show ContDiff ℝ 1 f.val from f.property).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)⟩
  map_add' f g := by
    have hf : ContDiff ℝ 1 f.val := f.property
    have hg : ContDiff ℝ 1 g.val := g.property
    ext x
    simp [fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x),
      Finset.sum_add_distrib]
  map_smul' c f := by
    have hf : ContDiff ℝ 1 f.val := f.property
    ext x
    simp [fderiv_const_smul (hf.differentiable one_ne_zero x), Finset.mul_sum]

def integrate {k : ℕ} (b : Cell k) : Module.Dual ℝ C(Space k, ℝ) where
  toFun f := ∫ x in Icc b.lo b.hi, f x
  map_add' f g := integral_add (f.continuous.integrableOn_Icc) (g.continuous.integrableOn_Icc)
  map_smul' c f := integral_smul c f

def traceForm (s : Face n) : forms n →ₗ[ℝ] C(Space n, ℝ) where
  toFun f := ⟨fun x => f.val (s.i.insertNth s.t x) s.i,
    (continuous_apply s.i).comp ((show ContDiff ℝ 1 f.val from f.property).continuous.comp
      (continuous_const.finInsertNth s.i continuous_id))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def facePair (n : ℕ) : Chains (Face n) →ₗ[ℝ] Module.Dual ℝ (forms n) :=
  Finsupp.linearCombination ℝ fun s => (integrate s.base).comp (traceForm s)

def cellPair (n : ℕ) : Chains (Cell (n+1)) →ₗ[ℝ] Module.Dual ℝ (TopForm n) :=
  Finsupp.linearCombination ℝ integrate

def adjunct (A : dual.rightOp ⊣ dual) {X Y : V}
    (p : X ⟶ dual.obj (op Y)) : Y ⟶ dual.obj (op X) :=
  ((A.homEquiv X (op Y)).symm p).unop

theorem main : ∃ A : dual.rightOp ⊣ dual,
    (∀ (X Y : V) (p : X ⟶ dual.obj (op Y)) (x : X) (y : Y),
      (adjunct A (X := X) (Y := Y) p).hom y x = p.hom x y) ∧
    ∀ n : ℕ,
      ModuleCat.ofHom (exterior n) ≫
        adjunct A (Y := ModuleCat.of ℝ (TopForm n)) (ModuleCat.ofHom (cellPair n)) =
      adjunct A (Y := ModuleCat.of ℝ (forms n)) (ModuleCat.ofHom (facePair n)) ≫
        dual.map (ModuleCat.ofHom (boundary n)).op := by sorry

end
end OMA.S_mo_403602_c2
