import OMAStatements.S_mo_455764_c2

open scoped TensorProduct
open MulOpposite

namespace KernelStructure
variable {K A ι : Type} [Field K] [Ring A] [Algebra K A]

private theorem proportional (e : Module.Basis ι K A) {p q : A} (hp : p ≠ 0)
    (h : p ⊗ₜ[K] op q = q ⊗ₜ[K] op p) : ∃ c : K, q = c • p := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, e.repr p i ≠ 0 := by
    by_contra! hn
    apply hp
    apply e.repr.injective
    ext j
    simp [hn]
  have he := congrArg (fun t => (TensorProduct.lid K Aᵐᵒᵖ)
    (TensorProduct.map (e.coord i) (LinearMap.id : Aᵐᵒᵖ →ₗ[K] Aᵐᵒᵖ) t)) h
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply,
    Module.Basis.coord_apply] at he
  have he' : e.repr p i • q = e.repr q i • p := by
    simpa using congrArg (opLinearEquiv K (M := A)).symm he
  refine ⟨(e.repr p i)⁻¹ * e.repr q i, ?_⟩
  rw [mul_smul, ← he', inv_smul_smul₀ hi]

private theorem eliminate [NoZeroDivisors A] (e : Module.Basis ι K A)
    (rigid : ∀ p q : A, (∀ x : A, p * x * q = q * x * p) →
      p ⊗ₜ[K] op q = q ⊗ₜ[K] op p)
    (s : Finset ι) (b : ι → A)
    (h : ∀ x : A, ∑ j ∈ s, e j * x * b j = 0) :
    ∀ j ∈ s, b j = 0 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hp : b i = 0
    · have ht := ih b (by intro x; simpa [Finset.sum_insert hi, hp] using h x)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp
      · exact ht j hj
    -- Eliminate the pivot by subtracting two translates of the relation.
    have comm : ∀ j ∈ insert i s, ∀ x : A, b i * x * b j = b j * x * b i := by
      intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rfl
      apply sub_eq_zero.mp
      refine ih (fun k => b i * x * b k - b k * x * b i) ?_ j hj
      intro y
      have hz : ∑ k ∈ insert i s, e k * y * (b i * x * b k - b k * x * b i) = 0 := by
        calc
          _ = (∑ k ∈ insert i s, e k * (y * b i * x) * b k) -
              (∑ k ∈ insert i s, e k * y * b k) * x * b i := by
                simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]
          _ = 0 := by rw [h, h]; simp
      simpa [Finset.sum_insert hi] using hz
    have hc : ∀ j, ∃ c : K, j ∈ insert i s → b j = c • b i := by
      intro j
      by_cases hj : j ∈ insert i s
      · obtain ⟨c, hc⟩ := proportional e hp (rigid _ _ (comm j hj))
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun hh => (hj hh).elim⟩
    choose c hc using hc
    have hz : (∑ j ∈ insert i s, c j • e j) * b i = 0 := by
      rw [Finset.sum_mul, ← h 1] -- replace the zero by the original relation
      apply Finset.sum_congr rfl
      intro j hj
      rw [hc j hj, mul_one, smul_mul_assoc, mul_smul_comm]
    have hc0 := linearIndependent_iff'.mp e.linearIndependent _ c
      ((mul_eq_zero.mp hz).resolve_right hp)
    intro j hj
    rw [hc j hj, hc0 j hj, zero_smul]

end KernelStructure

open KernelStructure

theorem OMA.solution : type_of% @OMA.S_mo_455764_c2.main := by
  classical
  intro K A _ _ _ φ act
  have eval (ι : Type) (s : Finset ι) (a b : ι → A) (x : A) :
      φ (∑ i ∈ s, a i ⊗ₜ[K] op (b i)) x = ∑ i ∈ s, a i * x * b i := by
    rw [map_sum, LinearMap.sum_apply]
    simp only [act]
  constructor
  · intro S hS n a b
    rw [RingHom.mem_ker]
    change φ _ = 0 ↔ _
    constructor
    · intro h
      let M : Submodule K (Fin n → A) :=
        { carrier := {v | ∀ x : A, ∑ i, a i * x * v i = 0}
          zero_mem' := by intro x; simp
          add_mem' := by
            intro u v hu hv x
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu x, hv x, add_zero]
          smul_mem' := by
            intro r v hv x
            have hvx : ∑ i, a i * x * v i = 0 := hv x
            simpa only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum, smul_zero]
              using congrArg (r • ·) hvx }
      refine ⟨M, ?_, ?_, ?_⟩
      · intro x
        rw [← eval, h]; rfl
      · intro v hv r _
        constructor
        · intro x
          simpa only [mul_assoc] using hv (x * r)
        intro x
        have he : ∑ i, a i * x * v i = 0 := hv x
        simpa only [Finset.sum_mul, mul_assoc, zero_mul] using congrArg (· * r) he
      · intro v hv
        simpa using hv 1
    · rintro ⟨M, hb, stable, orth⟩
      have closed (x : A) (hx : x ∈ Algebra.adjoin K S) :
          ∀ v ∈ M, (fun i => x * v i) ∈ M := by
        induction hx using Algebra.adjoin_induction with
        | mem r hr => exact fun v hv => (stable v hv r hr).1
        | algebraMap k =>
          intro v hv
          simpa only [← Algebra.smul_def] using
            (show (fun i => k • v i) ∈ M from M.smul_mem k hv)
        | add r s _ _ hr hs =>
          intro v hv
          simp only [add_mul]
          exact M.add_mem (hr v hv) (hs v hv)
        | mul r s _ _ hr hs =>
          intro v hv
          simp only [mul_assoc]
          exact hr _ (hs v hv)
      ext x
      rw [eval, LinearMap.zero_apply]
      simpa only [mul_assoc] using orth _ (closed x (by rw [hS]; trivial) b hb)
  · intro nd
    constructor
    · intro hn
      by_contra no
      have rigid : ∀ p q : A, (∀ x : A, p * x * q = q * x * p) →
          p ⊗ₜ[K] op q = q ⊗ₜ[K] op p := by
        intro p q h
        by_contra hh
        exact no ⟨p, q, sub_ne_zero.mpr hh, h⟩
      apply hn
      intro u v huv
      let e := Module.Basis.ofVectorSpace K A
      let E := TensorProduct.equivFinsuppOfBasisLeft (N := Aᵐᵒᵖ) e
      let d := E (u - v)
      have hex : u - v = ∑ i ∈ d.support, e i ⊗ₜ[K] op (d i).unop := by
        exact (E.symm_apply_apply (u - v)).symm.trans
          (TensorProduct.equivFinsuppOfBasisLeft_symm_apply e d)
      have hz : φ (u - v) = 0 := by rw [map_sub, huv, sub_self]
      rw [hex] at hz
      have hb := eliminate e rigid d.support (fun i => (d i).unop) (by
        intro x
        rw [← eval, hz]; rfl)
      apply sub_eq_zero.mp
      rw [hex]
      exact Finset.sum_eq_zero fun i hi => by rw [hb i hi]; simp
    · rintro ⟨p, q, hne, h⟩ inj
      apply hne
      apply inj
      rw [map_sub, map_zero, sub_eq_zero]
      ext x
      rw [act, act, h]

