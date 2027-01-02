import OMAStatements.S_mo_417176_c2

open OMA.S_mo_417176_c2
namespace Classification
variable {N : ℕ}

private theorem extend (p : E N → Prop)
    (hb : ∀ i, p (vec N i)) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (r : ℝ) x, p x → p (r • x)) (x : E N) : p x := by
  have hx : x ∈ Submodule.span ℝ (Set.range (vec N)) := by
    rw [(vec N).span_eq]
    trivial
  refine Submodule.span_induction (p := fun y _ => p y) ?_ hz
    (fun a b _ _ => ha a b) (fun r a _ => hs r a) hx
  rintro _ ⟨i, rfl⟩
  exact hb i

private theorem sound (P : Module.End ℝ (E N)) (h : equations P) :
    subalg (recover P) := by
  let F := (coords N).toLinearMap.comp P
  have hu : ∀ x, su (F x) := by
    refine extend (fun x => su (F x)) h.2.2.1 (by simp [su]) ?_ ?_
    · rintro x y ⟨hx, tx⟩ ⟨hy, ty⟩
      simp [su, Matrix.conjTranspose_add, hx, hy, tx, ty, add_comm]
    · rintro r x ⟨hx, tx⟩
      simp [su, Matrix.conjTranspose_smul, hx, tx]
  have hb : ∀ i j, F (vec N i) * F (vec N j) - F (vec N j) * F (vec N i) ∈ recover P := by
    intro i j
    let z := (coords N).symm (F (vec N i) * F (vec N j) - F (vec N j) * F (vec N i))
    have hz : P z = z := h.2.2.2 i j
    refine ⟨z, ?_⟩
    change coords N (P z) = _
    rw [hz]
    exact (coords N).apply_symm_apply _
  constructor
  · rintro _ ⟨x, rfl⟩
    exact hu x
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  refine extend (fun a => F a * F y - F y * F a ∈ recover P) ?_ (by simp) ?_ ?_ x
  · intro i
    refine extend (fun b => F (vec N i) * F b - F b * F (vec N i) ∈ recover P)
      (hb i) (by simp) ?_ ?_ y
    · intro a b ha hb'
      rw [map_add, mul_add, add_mul, add_sub_add_comm]
      exact (recover P).add_mem ha hb'
    · intro r a ha
      rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact (recover P).smul_mem r ha
  · intro a b ha hb'
    rw [map_add, add_mul, mul_add, add_sub_add_comm]
    exact (recover P).add_mem ha hb'
  · intro r a ha
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact (recover P).smul_mem r ha

private noncomputable def proj (S : Submodule ℝ (Mat N)) : Module.End ℝ (E N) :=
  (S.comap (coords N).toLinearMap).starProjection.toLinearMap

private theorem unique (P : Module.End ℝ (E N)) (h : equations P) :
    proj (recover P) = P := by
  apply (vec N).ext
  intro i
  let K := (recover P).comap (coords N).toLinearMap
  change K.starProjection _ = _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨vec N i, rfl⟩ ?_
  rintro w ⟨y, hy⟩
  have e : P y = w := (coords N).injective hy
  rw [← e]
  refine extend (fun a => inner ℝ (vec N i - P (vec N i)) (P a) = 0)
    (h.2.1 i) (by simp) ?_ ?_ y
  · intro a b ha hb
    rw [map_add, inner_add_right, ha, hb, add_zero]
  · intro r a ha
    rw [map_smul, real_inner_smul_right, ha, mul_zero]

private theorem complete (S : Submodule ℝ (Mat N)) (h : subalg S) :
    equations (proj S) ∧ recover (proj S) = S := by
  let K := S.comap (coords N).toLinearMap
  have hm (x : E N) : coords N (proj S x) ∈ S := K.starProjection_apply_mem x
  have fix (x : E N) (hx : coords N x ∈ S) : proj S x = x := by
    change K.starProjection x = x
    exact Submodule.starProjection_eq_self_iff.mpr hx
  refine ⟨⟨fun i => fix _ (hm _), ?_, fun i => h.1 _ (hm _), ?_⟩, ?_⟩
  · intro i j
    exact Submodule.starProjection_inner_eq_zero _ _ (K.starProjection_apply_mem (vec N j))
  · intro i j
    apply fix
    rw [LinearEquiv.apply_symm_apply]
    exact h.2 _ (hm _) _ (hm _)
  · ext A
    constructor
    · rintro ⟨x, rfl⟩
      exact hm x
    · intro ha
      refine ⟨(coords N).symm A, ?_⟩
      change coords N (proj S ((coords N).symm A)) = A
      rw [fix _ (by simpa using ha), LinearEquiv.apply_symm_apply]

end Classification

theorem OMA.solution : type_of% @OMA.S_mo_417176_c2.main := by
  intro N
  refine ⟨fun P h => Classification.sound P h, ?_, ?_⟩
  · intro P hp Q hq e
    exact (Classification.unique P hp).symm.trans
      ((congrArg Classification.proj e).trans (Classification.unique Q hq))
  · intro S hs
    exact ⟨Classification.proj S, Classification.complete S hs⟩
