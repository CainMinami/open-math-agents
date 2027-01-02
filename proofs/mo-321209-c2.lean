import OMAStatements.S_mo_321209_c2

noncomputable section
open scoped TensorProduct
open Module
namespace AffineExample

abbrev I := Fin 4
def L := I → ℂ
instance : AddCommGroup L := inferInstanceAs (AddCommGroup (I → ℂ))
instance : Module ℂ L := inferInstanceAs (Module ℂ (I → ℂ))
def b : Basis I ℂ L := Pi.basisFun ℂ I
def br (x y : I → ℂ) : I → ℂ :=
  fun i => if i = 1 then x 0 * y 1 - x 1 * y 0 else 0

instance : LieRing L where
  bracket := br
  add_lie x y z := by
    unfold L at x y z
    change br (x + y : I → ℂ) z = (br x z + br y z)
    funext i
    simp [br]; split <;> ring
  lie_add x y z := by
    unfold L at x y z
    change br x (y + z : I → ℂ) = (br x y + br x z)
    funext i
    simp [br]; split <;> ring
  lie_self x := by
    change br x x = (0 : I → ℂ)
    funext i
    simp [br, mul_comm]
  leibniz_lie x y z := by
    change br x (br y z) = br (br x y) z + br y (br x z)
    funext i
    simp [br]; split <;> ring

instance : LieAlgebra ℂ L where
  lie_smul t x y := by
    unfold L at x y
    change br x (t • y : I → ℂ) = t • br x y
    funext i
    simp [br]; split <;> ring

abbrev T := L ⊗[ℂ] (L ⊗[ℂ] L)
abbrev J := I × I × I
def B : Basis J ℂ T := b.tensorProduct (b.tensorProduct b)
def c (i j k : I) := B.coord (i,j,k)
def val (x : L) : I → ℂ := x
lemma coord (i j k : I) (x y z : L) :
    c i j k (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
      val x i * (val y j * val z k) := by
  simp only [c, B, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
  change (Pi.basisFun ℂ I).repr (val z) k * (Pi.basisFun ℂ I).repr (val y) j *
    (Pi.basisFun ℂ I).repr (val x) i = _
  simp; ring

def d (i : I) : ℂ := if i = 1 then 1 else 0

lemma act (a : L) (r : I) (s : ℂ)
    (ha : ∀ (x : L) (i : I), val ⁅a,x⁆ i = s * d i * val x r)
    (i j k : I) (t : T) :
    c i j k ⁅a,t⁆ = s * (d i * c r j k t + d j * c i r k t + d k * c i j r t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [lie_add, map_add, hu, hv]; ring
  | tmul x u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [TensorProduct.tmul_add, lie_add, map_add, hu, hv]; ring
    | tmul y z =>
      simp only [TensorProduct.LieModule.lie_tmul_right, TensorProduct.tmul_add,
        map_add, coord, ha]
      ring

lemma bv (i j : I) : (b i : I → ℂ) j = if i = j then 1 else 0 := by
  change Pi.basisFun ℂ I i j = _
  simp [Pi.single_apply, eq_comm]

lemma hAct (x : L) (i : I) : val ⁅b 0,x⁆ i = 1 * d i * val x 1 := by
  change br (b 0) x i = _
  simp [br, bv, d, val, ite_mul]

lemma eAct (x : L) (i : I) : val ⁅b 1,x⁆ i = (-1 : ℂ) * d i * val x 0 := by
  change br (b 1) x i = _
  simp [br, bv, d, val, ite_mul, mul_ite]

instance : Module.Finite ℂ L := Module.Finite.of_basis b

lemma notNil : ¬ LieRing.IsNilpotent L := by
  intro h
  obtain ⟨n, hn⟩ := (LieAlgebra.isNilpotent_iff_forall (R := ℂ) (L := L)).mp h (b 0)
  have he : LieAlgebra.ad ℂ L (b 0) (b 1) = b 1 := by
    change br (b 0) (b 1) = (b 1 : I → ℂ)
    funext i
    simp [br, bv, eq_comm]
  have hp (m : ℕ) : (LieAlgebra.ad ℂ L (b 0) ^ m) (b 1) = b 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, he, ih]
  have hh := hp n
  rw [hn] at hh
  exact b.ne_zero 1 hh.symm

def central (i : I) : Prop := i ≠ 1 ∧ i ≠ 0
instance (i : I) : Decidable (central i) := by unfold central; infer_instance

lemma commute (i : I) (hi : central i) (x : L) : ⁅x,b i⁆ = 0 := by
  change br x (b i) = (0 : I → ℂ)
  funext j
  simp [br, bv, hi.1, hi.2]

lemma notSemi : ¬ LieAlgebra.IsSemisimple ℂ L := by
  intro hs
  have hm : b 2 ∈ LieAlgebra.center ℂ L :=
    (LieModule.mem_maxTrivSubmodule ℂ L L _).mpr (commute 2 (by decide))
  rw [LieAlgebra.center_eq_bot ℂ L] at hm
  exact b.ne_zero 2 hm

abbrev inv := LieModule.maxTrivSubmodule ℂ L T

lemma support (t : T) (ht : t ∈ inv) (i j k : I) (hc : c i j k t ≠ 0) :
    central i ∧ central j ∧ central k := by
  have fixed := (LieModule.mem_maxTrivSubmodule ℂ L T t).mp ht
  have h := act (b 0) 1 1 hAct i j k t
  rw [fixed, map_zero] at h
  have hn : i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1 := by
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> by_cases hk : k = 1
    all_goals simp [d, hi, hj, hk] at h hc ⊢
    all_goals exfalso; apply hc; first | linear_combination -h | linear_combination -h / 2 | linear_combination -h / 3
  obtain ⟨hi,hj,hk⟩ := hn
  have e (p q r : I) := act (b 1) 0 (-1) eAct p q r t
  refine ⟨⟨hi, ?_⟩, ⟨hj, ?_⟩, ⟨hk, ?_⟩⟩
  · rintro rfl
    exact hc (by simpa [fixed, d, hj, hk, eq_comm] using e 1 j k)
  · rintro rfl
    exact hc (by simpa [fixed, d, hi, hk, eq_comm] using e i 1 k)
  · rintro rfl
    exact hc (by simpa [fixed, d, hi, hj, eq_comm] using e i j 1)

abbrev Z := {i : I // central i}
def idx (u : Z × Z × Z) : J := (u.1, u.2.1.val, u.2.2.val)

lemma dim : finrank ℂ inv = 8 := by
  have hi : Function.Injective idx := by
    rintro ⟨a,b',c'⟩ ⟨d',e,f⟩
    simp [idx, Subtype.val_inj]
  have eq : inv.toSubmodule = Submodule.span ℂ (Set.range (B ∘ idx)) := by
    apply le_antisymm
    · intro t ht
      rw [← B.sum_repr t]
      apply Submodule.sum_mem
      rintro ⟨i,j,k⟩ _
      by_cases h : B.repr t (i,j,k) = 0
      · rw [h, zero_smul]
        exact Submodule.zero_mem _
      obtain ⟨hi',hj,hk⟩ := support t ht i j k h
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨(⟨i,hi'⟩,⟨j,hj⟩,⟨k,hk⟩), rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j,k⟩,rfl⟩
      apply (LieModule.mem_maxTrivSubmodule ℂ L T _).mpr
      intro x
      simp [B, idx, TensorProduct.LieModule.lie_tmul_right,
        commute i i.property, commute j j.property, commute k k.property]
  change finrank ℂ inv.toSubmodule = 8
  rw [eq, finrank_span_eq_card (B.linearIndependent.comp idx hi)]
  have hz : Fintype.card Z = 2 := by decide
  simp [hz]

end AffineExample

open AffineExample in
theorem OMA.solution : type_of% @OMA.S_mo_321209_c2.main :=
  ⟨L, inferInstance, inferInstance, inferInstance, notSemi, notNil, dim⟩
