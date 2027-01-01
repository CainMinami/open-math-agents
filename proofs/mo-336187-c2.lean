import OMAStatements.S_mo_336187_c2

open OMA.S_mo_336187_c2
open scoped TensorProduct

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

private lemma vanishes {B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ}
    (h : invariantSymmetric L B) {t : L ⊗[ℂ] L} (ht : t ∈ relations L) :
    TensorProduct.lift B t = 0 := by
  suffices relations L ≤ LinearMap.ker (TensorProduct.lift B) from this ht
  apply Submodule.span_le.mpr
  rintro _ (⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      sub_eq_zero]
    exact h.1 x y
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      sub_eq_zero]
    exact h.2 x y z

private lemma separate {t : L ⊗[ℂ] L} (ht : t ∉ relations L) :
    ∃ f : (L ⊗[ℂ] L) →ₗ[ℂ] ℂ, f t ≠ 0 ∧
      invariantSymmetric L ((TensorProduct.mk ℂ L L).compr₂ f) := by
  let R := relations L
  let b := Module.Free.chooseBasis ℂ ((L ⊗[ℂ] L) ⧸ R)
  obtain ⟨i, hi⟩ : ∃ i, b.coord i (R.mkQ t) ≠ 0 := by
    by_contra! h
    apply ht
    apply (Submodule.Quotient.mk_eq_zero R).mp
    change R.mkQ t = 0
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact h i
  let f := (b.coord i).comp R.mkQ
  have eq : ∀ u v, u - v ∈ R → f u = f v := by
    intro u v huv
    apply sub_eq_zero.mp
    rw [← map_sub]
    change b.coord i (R.mkQ (u - v)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr huv, map_zero]
  refine ⟨f, hi, ?_, ?_⟩
  · intro x y
    exact eq _ _ (Submodule.subset_span (Or.inl ⟨x, y, rfl⟩))
  · intro x y z
    exact eq _ _ (Submodule.subset_span (Or.inr ⟨x, y, z, rfl⟩))

private lemma values {B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ} (h : invariantSymmetric L B)
    {x y a : L} {c : ℂ} (ht : x ⊗ₜ[ℂ] y - c • (a ⊗ₜ[ℂ] a) ∈ relations L) :
    B x y = c * B a a := by
  simpa only [map_sub, map_smul, TensorProduct.lift.tmul, smul_eq_mul, sub_eq_zero]
    using vanishes h ht

theorem OMA.solution : type_of% @OMA.S_mo_336187_c2.main := by
  intro A _ _
  constructor
  · rintro ⟨B, hn, hB, unique⟩
    obtain ⟨a, ha⟩ : ∃ a, B a a ≠ 0 := by
      by_contra! h
      apply hn
      ext x y
      have e := h (x + y)
      rw [map_add B, LinearMap.add_apply, map_add, map_add, h x, h y, hB.1 y x,
        zero_add, add_zero, ← two_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (by norm_num)
    refine ⟨a, fun h => ha (vanishes hB h), ?_⟩
    intro x y
    refine ⟨B x y / B a a, ?_⟩
    by_contra ht
    obtain ⟨f, hf, hC⟩ := separate ht
    obtain ⟨d, hd⟩ := unique _ hC
    have e (u v : A) : f (u ⊗ₜ[ℂ] v) = d * B u v := by
      exact congrArg (fun C : A →ₗ[ℂ] A →ₗ[ℂ] ℂ => C u v) hd
    apply hf
    rw [map_sub, map_smul, smul_eq_mul, e, e, mul_left_comm, div_mul_cancel₀ _ ha, sub_self]
  · rintro ⟨a, ha, span⟩
    obtain ⟨f, hf, hB⟩ := separate ha
    let B := (TensorProduct.mk ℂ A A).compr₂ f
    have hb : B a a ≠ 0 := hf
    refine ⟨B, fun h => hb (by rw [h]; rfl), hB, ?_⟩
    intro C hC
    refine ⟨C a a / B a a, ?_⟩
    ext x y
    obtain ⟨c, hc⟩ := span x y
    change C x y = _ * B x y
    rw [values hC hc, values (B := B) hB hc, mul_left_comm, div_mul_cancel₀ _ hb]
