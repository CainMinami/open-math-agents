import OMAStatements.S_mo_89101_c2

open OMA.S_mo_89101_c2
open scoped TensorProduct

namespace BarProof
variable {k R : Type} [Field k] [Ring R] [Algebra k R]

lemma onTensor (T : Stage k R) (r : R) (x : T.V) :
    barMap T (r ⊗ₜ[k] x) = r • T.p x := rfl

lemma onUnit (T : Stage k R) (x : T.V) :
    barMap T (insertOne T x) = T.p x := by
  change barMap T ((1 : R) ⊗ₜ[k] x) = _
  rw [onTensor, one_smul]

lemma project (T : Stage k R) (x : R ⊗[k] T.V) :
    (step T).p x = x - insertOne T (barMap T x) := rfl

lemma kills (T : Stage k R) (h : ∀ (r : R) x, T.p (r • T.p x) = r • T.p x)
    (x : R ⊗[k] T.V) : barMap T ((step T).p x) = 0 := by
  rw [project, map_sub, onUnit, sub_eq_zero]
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
  | tmul r y => rw [onTensor, h]

lemma fixed (T : Stage k R) (x : R ⊗[k] T.V) (hx : barMap T x = 0) :
    (step T).p x = x := by
  rw [project, hx, map_zero, sub_zero]

lemma stable (k : Type) [Field k] [Algebra k R] (I : Submodule R R) (n : ℕ) :
    ∀ (r : R) x, (stage k I n).p (r • (stage k I n).p x) = r • (stage k I n).p x := by
  induction n with
  | zero => intro r x; rfl
  | succ n ih =>
    rw [stage]
    intro r x
    apply fixed
    rw [map_smul, kills _ ih, smul_zero]

lemma exactBar (T : Stage k R) (h : ∀ (r : R) x, T.p (r • T.p x) = r • T.p x) :
    (barMap (step T)).range = (barMap T).ker := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change barMap T (barMap (step T) x) = 0
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul r y => rw [onTensor, map_smul, kills T h, smul_zero]
  · intro x hx
    exact ⟨insertOne (step T) x, (onUnit (step T) x).trans (fixed T x hx)⟩

end BarProof

theorem OMA.solution : type_of% @OMA.S_mo_89101_c2.main := by
  intro K A _ _ _ _ G _ _ _ J
  refine ⟨fun n => ?_, fun x => ?_, fun n => BarProof.exactBar _ (BarProof.stable K J n)⟩
  · infer_instance
  · exact ⟨insertOne (stage K J 0) x, (BarProof.onUnit _ x).trans (by rfl)⟩
