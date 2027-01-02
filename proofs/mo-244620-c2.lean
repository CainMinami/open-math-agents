import OMAStatements.S_mo_244620_c2

section
open TensorProduct OMA.S_mo_244620_c2

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem tz {W : Type} [AddCommGroup W] [Module K W] (x : V) (y : W) :
    x ⊗ₜ[K] y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hx => ?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  simpa [hf] using congrArg (TensorProduct.lid K W ∘ f.rTensor W) h

theorem sm (P F G : Module.End K V) (h : map F G = map P P) (hp : P ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ F = c • P ∧ c • G = P := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hp
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  have hg (y : V) : f (F x) • G y = P y := by
    simpa [hf] using congrArg (TensorProduct.lid K V ∘ f.rTensor V) (DFunLike.congr_fun h (x ⊗ₜ y))
  have he (y : V) : f (G x) • F y = P y := by
    simpa [hf] using congrArg (TensorProduct.rid K V ∘ f.lTensor V) (DFunLike.congr_fun h (y ⊗ₜ x))
  have hk : f (F x) * f (G x) = 1 := by simpa [hf] using congrArg f (hg x)
  refine ⟨_, left_ne_zero_of_mul_eq_one hk, LinearMap.ext fun y => ?_, LinearMap.ext hg⟩
  rw [LinearMap.smul_apply, ← he, smul_smul, hk, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_244620_c2.main := by
  refine ⟨?H, fun K _ c hc => ?_⟩
  · refine fun K V _ _ _ A B => ⟨?_, fun h => ?_⟩
    · refine Iff.trans (b := ∀ x y z : V, (A^2) z ⊗ₜ[K] ((A*B) y - (B*A) y) ⊗ₜ[K] (B^2) x = 0) ?_ ?_
      · simp only [tmul_sub, sub_tmul, sub_eq_zero]
        refine ⟨fun h x y z => ?_, fun h => ext_threefold fun x y z => ?_⟩
        · simpa [twist, T, pow_two] using (DFunLike.congr_fun h (x ⊗ₜ y ⊗ₜ z)).symm
        · simpa [twist, T, pow_two] using (h x y z).symm
      · simp [tz, sub_eq_zero, or_assoc, forall_or_left, forall_or_right, LinearMap.ext_iff]
        exact or_left_comm
    · have ht (j : ℕ) : twist A B ^ (2*j+1) = T * twist A B ^ (2*j) ↔
          map ((A*B)^j * A) ((A*B)^j * B) = map ((A*B)^j) ((A*B)^j) := by
        have h2 : twist A B ^ 2 = map (A*B) (B*A) := ext' fun x y => by simp [pow_two, twist, T]
        rw [pow_succ, pow_mul, h2, ← h, TensorProduct.map_pow, twist, ← mul_assoc, ← TensorProduct.map_mul,
          show T * map ((A*B)^j) ((A*B)^j) = map ((A*B)^j) ((A*B)^j) * T from ext' fun _ _ => rfl]
        exact LinearMap.cancel_right (TensorProduct.comm K V V).surjective
      refine ⟨fun ⟨n, hn⟩ => ?_, fun ⟨j, c, hc, ha, hb⟩ =>
        ⟨2*j, fun m => (pow_add _ _ _).trans (SemiconjBy.pow_right ?_ m)⟩⟩
      · have he := (ht n).1 (by rw [two_mul, add_assoc, hn (n+1), hn n, pow_succ', mul_assoc])
        by_cases hp : (A*B)^n = 0
        · exact ⟨n, 1, one_ne_zero, by simp [hp]⟩
        · exact ⟨n, sm _ _ _ he hp⟩
      · exact (pow_succ _ _).symm.trans ((ht j).2 (by rw [ha, map_smul_left, ← map_smul_right, hb]))
  let M (d : K) : Module.End K (K × K × K) :=
    .prod (d • LinearMap.fst K K _) (.prod 0 (.fst K K K ∘ₗ .snd K K _))
  have ha (d x y z : K) : M d (x,y,z) = (d*x,0,y) := rfl
  have hcomm : M c * M c⁻¹ = M c⁻¹ * M c := LinearMap.ext fun ⟨x,y,z⟩ => by simp [ha, hc]
  let e : K × K × K := (1,0,0)
  have h1 (d : K) : M d e = d • e := by simp [e, ha]
  have H := ?H K _ (M c) (M c⁻¹)
  refine ⟨_, _, ha c, ha c⁻¹, H.1.2 (.inl hcomm), (H.2 hcomm).2 ⟨1, c, hc, ?_, ?_⟩,
    fun n hn => ?_, fun hi => ?_, fun he => ?_⟩
  iterate 2 exact LinearMap.ext fun ⟨x,y,z⟩ => by simp [ha, hc]
  · have := Function.iterate_fixed (show twist (M c) (M c⁻¹) (e ⊗ₜ e) = e ⊗ₜ e by
      simp [twist, T, h1, ← smul_tmul', hc]) n
    simpa [← Module.End.pow_apply, hn, e, tz] using this.symm
  · simpa [twist, T, ha, tz] using @hi ((0,0,1) ⊗ₜ (0,0,1)) 0
  · simpa [e, pow_two, twist, T, ha, Prod.mk_zero_zero, tz, hc] using DFunLike.congr_fun he.symm ((0,1,0) ⊗ₜ e)
end
