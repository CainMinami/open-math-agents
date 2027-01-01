import OMAStatements.S_mo_71771_c2
open OMA.S_mo_71771_c2
noncomputable section
variable {n : ℕ}

private lemma coord (i j : Fin n) : entry i j ∈ regular n :=
  Algebra.subset_adjoin (Or.inl ⟨(i,j), rfl⟩)

private lemma invCoord (i j : Fin n) : (fun x : G n => entry i j x⁻¹) ∈ regular n :=
  Algebra.subset_adjoin (Or.inr ⟨(i,j), rfl⟩)

private lemma rightTranslate (a : G n) (f : G n → ℂ) (hf : f ∈ regular n) :
    (fun x => f (x * a)) ∈ regular n := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩
    · have e : (fun x : G n => entry i j (x * a)) =
          ∑ k, entry i k * algebraMap ℂ (G n → ℂ) (entry k j a) := by
        funext x
        rw [Finset.sum_apply]
        rfl
      rw [e]
      exact Subalgebra.sum_mem _ fun k _ => mul_mem (coord i k) ((regular n).algebraMap_mem _)
    · have e : (fun x : G n => entry i j (x * a)⁻¹) =
          ∑ k, algebraMap ℂ (G n → ℂ) (entry i k a⁻¹) * (fun x => entry k j x⁻¹) := by
        funext x
        rw [mul_inv_rev, Finset.sum_apply]
        rfl
      rw [e]
      exact Subalgebra.sum_mem _ fun k _ => mul_mem ((regular n).algebraMap_mem _) (invCoord k j)
  | algebraMap r => exact (regular n).algebraMap_mem r
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

private def action (H : Subgroup (G n)) : MulSemiringAction H (regular n) where
  smul h f := ⟨_, rightTranslate h.val f.val f.property⟩
  one_smul f := Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  mul_smul g h f := Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g.val h.val).symm)
  smul_zero _ := rfl
  smul_one _ := rfl
  smul_add _ _ _ := rfl
  smul_mul _ _ _ := rfl

private lemma separate (H : Subgroup (G n)) [Finite H] (x y : G n)
    (he : ∀ f : invariants H, f.val.val x = f.val.val y) :
    ∃ h : H, y = x * h.val := by
  classical
  let := Fintype.ofFinite H
  by_contra hn
  have diff (h : H) : ∃ i j, entry i j (x * h.val) ≠ entry i j y := by
    by_contra! hall
    exact hn ⟨h, Units.ext (Matrix.ext fun i j => (hall i j).symm)⟩
  choose i j hij using diff
  let f : G n → ℂ := ∏ h : H, (entry (i h) (j h) -
    algebraMap ℂ (G n → ℂ) (entry (i h) (j h) (x * h.val)))
  have hf : f ∈ regular n :=
    Subalgebra.prod_mem _ fun h _ => sub_mem (coord _ _) ((regular n).algebraMap_mem _)
  have fx (k : H) : f (x * k.val) = 0 := by
    unfold f
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact sub_self _
  have fy : f y ≠ 0 := by
    unfold f
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun h _ => sub_ne_zero.mpr (hij h).symm
  let F : G n → ℂ := ∏ k : H, (fun z => 1 - f (z * k.val) / f y)
  have hF : F ∈ regular n := by
    apply Subalgebra.prod_mem
    intro k _
    simp only [div_eq_mul_inv]
    exact sub_mem (one_mem _) (mul_mem (rightTranslate k.val f hf)
      ((regular n).algebraMap_mem (f y)⁻¹))
  have fixed : (⟨F,hF⟩ : regular n) ∈ invariants H := by
    intro z h
    change F (z * h.val) = F z
    unfold F
    rw [Finset.prod_apply, Finset.prod_apply]
    simp only [mul_assoc]
    exact Equiv.prod_comp (Equiv.mulLeft h) (fun k : H => 1 - f (z * k.val) / f y)
  have eq : F x = F y := he ⟨⟨F,hF⟩,fixed⟩
  have hx : F x = 1 := by simp [F, Finset.prod_apply, fx]
  have hy : F y = 0 := by
    unfold F
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : H))
    simp [fy]
  exact one_ne_zero (hx.symm.trans (eq.trans hy))

private lemma finiteQuotient {B : Type} [CommRing B] [Algebra ℂ B]
    (A : Subalgebra ℂ B) [Algebra.FiniteType ℂ B] [Algebra.IsIntegral A B] :
    Algebra.FiniteType ℂ A ∧ Module.Finite A B ∧
    Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) := by
  have : Algebra.FiniteType A B :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B
  have fin := Algebra.IsIntegral.finite (R := A) (A := B)
  have inj : Function.Injective (algebraMap A B) := Subtype.val_injective
  have faithful : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr inj
  refine ⟨?_, fin, Algebra.IsIntegral.comap_surjective A B⟩
  have ft : Algebra.FiniteType ℂ B := inferInstance
  exact ⟨fg_of_fg_of_fg ℂ A B ft.out fin.1 inj⟩

theorem OMA.solution : type_of% @OMA.S_mo_71771_c2.main := by
  intro n H hH
  let := action H
  let : Algebra.IsInvariant (invariants H) (regular n) H :=
    ⟨fun f hf => ⟨⟨f, fun x h => congrArg (fun u : regular n => u.val x) (hf h)⟩, rfl⟩⟩
  have := Algebra.IsInvariant.isIntegral (invariants H) (regular n) H
  have : Algebra.FiniteType ℂ (regular n) :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _))
  obtain ⟨ft,fin,surj⟩ := finiteQuotient (invariants H)
  refine ⟨ft, fin, surj, fun x y => ⟨separate H x y, ?_⟩⟩
  rintro ⟨h, rfl⟩ f
  exact (f.property x h).symm
end
