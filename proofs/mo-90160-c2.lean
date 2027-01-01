import OMAStatements.S_mo_90160_c2
open OMA.S_mo_90160_c2
namespace Answer
variable {n : ℕ}

lemma first (i : Fin n) (f : Fn n) (hf : Differentiable ℝ f) :
    partialD i (f ∘ torus) = euler i f ∘ torus := by
  funext t
  let L : V n →L[ℝ] V n := ContinuousLinearMap.pi fun j =>
    Real.exp (t j) • (ContinuousLinearMap.proj j : V n →L[ℝ] ℝ)
  have ht : HasFDerivAt torus L t :=
    hasFDerivAt_pi.mpr fun j => (hasFDerivAt_apply j t).exp
  have hL : L (Pi.single i 1) = torus t i • (Pi.single i 1 : V n) := by
    ext j
    by_cases h : j = i <;> simp [L, torus, h]
  unfold partialD
  rw [((hf _).hasFDerivAt.comp t ht).fderiv, ContinuousLinearMap.comp_apply, hL, map_smul]
  rfl

lemma transport {I : Type} [Fintype I] (a : I → V n) (k : I → ℝ)
    (c : ℝ) (f : Fn n) (hf : ContDiff ℝ 2 f) (t : V n) :
    radial a k c (f ∘ torus) t = multiplicative a k c f (torus t) := by
  have hd := hf.differentiable (by norm_num)
  have he (i : Fin n) : Differentiable ℝ (euler i f) := by
    have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    exact (differentiable_apply i).mul ((h.clm_apply contDiff_const).differentiable (by norm_num))
  have ht : Real.log ∘ torus t = t := by ext j; simp [torus]
  simp only [radial, multiplicative, ht, first _ f hd, first _ _ (he _), Function.comp_apply]

lemma dotA (p : P n) (x : V n) :
    dot (rootA p) x = x p.val.1 - x p.val.2 := by
  simp [dot, rootA, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

lemma roots (n : ℕ) : RootData (@rootA n) (fun _ => 1/2) := by
  refine ⟨?_, ⟨fun i => -(i.val : ℝ), ?_⟩, ?_⟩
  · intro p q h
    apply Subtype.ext
    apply Prod.ext
    · have e := congrFun h p.val.1
      by_contra hn
      simp [rootA, Pi.single_apply, p.property.ne, hn] at e
      split at e <;> norm_num at e
    · have e := congrFun h p.val.2
      by_contra hn
      simp [rootA, Pi.single_apply, p.property.ne', hn] at e
      split at e <;> norm_num at e
  · intro p
    rw [dotA, sub_pos, neg_lt_neg_iff]
    exact_mod_cast (show p.val.1.val < p.val.2.val from p.property)
  · intro r s
    let σ := Equiv.swap r.val.1 r.val.2
    have hi (j : Fin n) : ∃ z : ℤ, (z : ℝ) = rootA s j := by
      refine ⟨(if j = s.val.1 then 1 else 0) - (if j = s.val.2 then 1 else 0), ?_⟩
      simp only [rootA, Pi.sub_apply, Pi.single_apply, Int.cast_sub]
      split_ifs <;> norm_num
    obtain ⟨u, hu⟩ := hi r.val.1
    obtain ⟨v, hv⟩ := hi r.val.2
    refine ⟨u - v, ?_, ?_⟩
    · rw [dotA, dotA, Int.cast_sub, hu, hv]
      simp only [rootA, Pi.sub_apply, Pi.single_apply, ite_true,
        if_neg r.property.ne, if_neg r.property.ne']
      ring
    · have hr : rootA s - ((↑(u - v : ℤ)) : ℝ) • rootA r =
          (Pi.single (σ s.val.1) 1 - Pi.single (σ s.val.2) 1 : V n) := by
        ext j
        have hs (b : Fin n) : (Pi.single (σ b) 1 : V n) j = (Pi.single b 1 : V n) (σ j) := by
          simp only [Pi.single_apply, show j = σ b ↔ σ j = b from
            ⟨fun h => by rw [h]; simp [σ], fun h => by rw [← h]; simp [σ]⟩]
        simp only [Pi.sub_apply, hs]
        change _ = rootA s (σ j)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_sub, hu, hv]
        by_cases h : j = r.val.1
        · subst j
          simp [σ, rootA, Pi.single_apply, r.property.ne]
        by_cases g : j = r.val.2
        · subst j
          simp [σ, rootA, Pi.single_apply, r.property.ne']
        simp [σ, Equiv.swap_apply_def, h, g, rootA, Pi.single_apply]
      rw [hr]
      rcases lt_or_gt_of_ne (σ.injective.ne s.property.ne) with h | h
      · exact ⟨⟨(_, _), h⟩, rfl, Or.inl rfl⟩
      · refine ⟨⟨(_, _), h⟩, rfl, Or.inr ?_⟩
        simp [rootA]

lemma reverseRoot (a t g : V n) (k : ℝ) :
    k * ((Real.exp (dot (-a) t) + 1) / (Real.exp (dot (-a) t) - 1)) * dot (-a) g =
    k * ((Real.exp (dot a t) + 1) / (Real.exp (dot a t) - 1)) * dot a g := by
  have hn (x : V n) : dot (-a) x = -dot a x := by simp [dot, Finset.sum_neg_distrib]
  rw [hn, hn, Real.exp_neg]
  have he := Real.exp_ne_zero (dot a t)
  by_cases h : Real.exp (dot a t) = 1
  · simp [h]
  have h' := sub_ne_zero.mpr h
  have hi : (Real.exp (dot a t))⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using h)
  field_simp
  ring

lemma specialize (α : ℝ) (f : Fn n) (hf : ContDiff ℝ 2 f) (t : V n)
    (ht : Function.Injective t) :
    radial rootA (fun _ => 1/2) (α/2) (f ∘ torus) t +
      (∑ p : P n, (euler p.val.1 f (torus t) + euler p.val.2 f (torus t))/2) =
    jack α f (torus t) := by
  rw [transport _ _ _ _ hf, multiplicative, jack, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have h : Real.exp (t p.val.1) ≠ Real.exp (t p.val.2) :=
    Real.exp_injective.ne (ht.ne p.property.ne)
  have hy := Real.exp_ne_zero (t p.val.2)
  have hd := sub_ne_zero.mpr h
  have he : Real.exp (t p.val.1) / Real.exp (t p.val.2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (div_eq_one_iff_eq hy).mp h)
  have hl : Real.log ∘ torus t = t := by ext j; simp [torus]
  rw [hl, dotA, dotA, Real.exp_sub]
  simp only [euler, torus]
  field_simp
  ring
end Answer

theorem OMA.solution : type_of% @OMA.S_mo_90160_c2.main := by
  refine ⟨?_, Answer.roots, fun _ => Answer.specialize⟩
  intro d J inst a k ha
  obtain ⟨t, ht⟩ := ha.2.1
  refine ⟨⟨t, fun r => Real.one_lt_exp_iff.mpr (ht r)⟩, ?_, Answer.transport a k⟩
  intro b hb c f x
  unfold radial
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rcases hb r with h | h
  · rw [h]
  · rw [h]
    exact Answer.reverseRoot _ _ _ _
