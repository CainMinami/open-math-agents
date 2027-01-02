import OMAStatements.S_mo_423730_c2
open OMA.S_mo_423730_c2

namespace Jacobi
variable {A V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]
  (C : Calculus A V)

private noncomputable def c (A : Type) [CommRing A] [Algebra ℝ A] : A :=
  algebraMap ℝ A (-(1 / 2))

private theorem invc : (-2 : A) * c A = 1 := by
  unfold c
  have e := congrArg (algebraMap ℝ A) (show (-2 : ℝ) * -(1 / 2) = 1 by norm_num)
  simpa only [map_mul, map_neg, map_ofNat, map_one] using e

private theorem cancelC {x y : A} (e : c A * x = c A * y) : x = y := by
  simpa only [← mul_assoc, invc, one_mul] using congrArg (fun z : A => -2 * z) e

private theorem pair (f : A) (X : V) : C.S (ham C f) X = c A * C.D X f := by
  unfold ham
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem anti (f g : A) : C.D (ham C f) g = -C.D (ham C g) f := by
  apply cancelC
  rw [mul_neg, ← pair, ← pair, C.skew]

private theorem scale (X : V) (x : A) : C.D X (c A * x) = c A * C.D X x := by
  unfold c
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

private theorem cycleE (X Y Z : V) : exterior C X Y Z = exterior C Y Z X := by
  unfold exterior
  ring

private theorem extend (gen : Submodule.span A (Set.range (differential C)) = ⊤)
    (Y Z : V) (h : ∀ f, exterior C (ham C f) Y Z = 0) (X : V) :
    exterior C X Y Z = 0 := by
  have add (U W : V) : exterior C (U + W) Y Z = exterior C U Y Z + exterior C W Y Z := by
    simp only [exterior, C.add_left, C.add_right, map_add, LinearMap.add_apply]
    ring
  have sm (a : A) (U : V) : exterior C (a • U) Y Z = a * exterior C U Y Z := by
    simp only [exterior, C.mul_left, C.mul_right, map_smul, map_add, map_sub,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul, C.product]
    rw [C.skew Z U]
    ring
  have aux (w : Module.Dual A V) (hw : w ∈ Submodule.span A (Set.range (differential C))) :
      exterior C (C.S.symm w) Y Z = 0 := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f, rfl⟩ := hw
      apply cancelC
      rw [mul_zero, ← sm, ← map_smul]
      exact h f
    | zero =>
      simpa using sm 0 (0 : V)
    | add u v _ _ hu hv => rw [map_add, add, hu, hv, add_zero]
    | smul a u _ hu => rw [map_smul, sm, hu, mul_zero]
  simpa using aux (C.S X) (by rw [gen]; trivial)

private theorem formula (f g h : A) :
    exterior C (ham C f) (ham C g) (ham C h) =
      c A * (bracket C f (bracket C g h) + bracket C g (bracket C h f) +
        bracket C h (bracket C f g)) := by
  unfold exterior bracket
  rw [C.skew (C.B _ _) _, C.skew (C.B _ _) _, C.skew (C.B _ _) _]
  simp only [pair, scale, C.comm]
  rw [anti C h g, anti C f h, anti C g f]
  simp only [map_neg]
  ring

end Jacobi

open Jacobi

theorem OMA.solution : type_of% @OMA.S_mo_423730_c2.main := by
  intro A V _ _ _ _ C gen
  constructor
  · intro closed f g h
    apply cancelC
    rw [← formula, closed, mul_zero]
  · intro jac X Y Z
    apply extend C gen
    intro f
    rw [cycleE]
    apply extend C gen
    intro g
    rw [cycleE]
    apply extend C gen
    intro h
    rw [formula, jac, mul_zero]
