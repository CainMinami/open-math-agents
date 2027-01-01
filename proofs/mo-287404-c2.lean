import OMAStatements.S_mo_287404_c2

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_287404_c2.main := by
  intro E F H K M N _ _ _ _ _ _ _ _ I J _ _ _ _ V c B A hc hB B0 Badd Bfst Bc hA A0 Aadd hV hu
  have orbit (p : M × N) : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ (fun s : ℝ => A (s,p)) :=
    hA.comp (contMDiff_id.prodMk contMDiff_const)
  have Ac (t : ℝ) (p : M × N) : c (A (t,p)) = c p + t := by
    let f : ℝ → ℝ := c ∘ (fun s => A (s,p))
    have hf : Differentiable ℝ f :=
      mdifferentiable_iff_differentiable.mp ((hc.comp (orbit p)).mdifferentiable (by simp))
    have df (s : ℝ) : deriv f s = 1 := by
      have chain := mfderiv_comp_apply s (hc.mdifferentiable (by simp) (A (s,p)))
        ((orbit p).mdifferentiable (by simp) s) (1 : ℝ)
      rw [hV, hu] at chain
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact chain
    have he := is_const_of_deriv_eq_zero (hf.sub differentiable_id)
      (fun s => by rw [deriv_sub (hf s) (differentiable_id s), df, deriv_id, sub_self]) t 0
    change c (A (t,p)) - t = c (A (0,p)) - 0 at he
    rw [A0, sub_zero] at he
    exact sub_eq_iff_eq_add.mp he
  let g := fun p : M × N => B (c p,A (-c p,p))
  let k := fun p : M × N => A (c p,B (-c p,p))
  have hn : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (fun p => -c p) := hc.neg
  have hg : ContMDiff (I.prod J) (I.prod J) ∞ g :=
    hB.comp (hc.prodMk (hA.comp (hn.prodMk contMDiff_id)))
  have hk : ContMDiff (I.prod J) (I.prod J) ∞ k :=
    hA.comp (hc.prodMk (hB.comp (hn.prodMk contMDiff_id)))
  let e : (M × N) ≃ (M × N) := {
    toFun := g
    invFun := k
    left_inv := by
      intro p
      simp only [k, g, Bc, Ac, add_neg_cancel, zero_add, Badd, neg_add_cancel, B0, Aadd, A0]
    right_inv := by
      intro p
      simp only [k, g, Bc, Ac, add_neg_cancel, zero_add, Aadd, neg_add_cancel, A0, Badd, B0] }
  let π : M × N → M := Prod.fst ∘ g
  have hp : ContMDiff (I.prod J) I ∞ π := contMDiff_fst.comp hg
  refine ⟨π, e, hp, hg, hk, fun _ => rfl, ?_⟩
  intro p
  have inv : π ∘ (fun s : ℝ => A (s,p)) = fun _ => π p := by
    funext s
    simp only [π, Function.comp_apply, g, Bfst, Ac, Aadd]
    rw [show -(c p + s) + s = -c p by abel]
  have hz := mfderiv_comp_apply (0 : ℝ) (hp.mdifferentiable (by simp) (A (0,p)))
    ((orbit p).mdifferentiable (by simp) 0) (1 : ℝ)
  rw [inv, mfderiv_const, hV, A0] at hz
  exact hz.symm
