import OMAStatements.S_arxiv_1812_10258_c2
import Mathlib

namespace P1812
open OMA.S_arxiv_1812_10258_c2
open scoped TensorProduct

section
variable {R : Type} [CommRing R] (u v : R) (D : PositiveDiagram)

/-- the coefficient of the product of all X -/
noncomputable def top : Chains u v D →ₗ[R] R :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R D.Circle R).compLinearMap
    fun _ => QuadraticAlgebra.imₗ (-(u * v)) (u + v))

lemma top_tprod (f : D.Circle → Frob u v) :
    top u v D (PiTensorProduct.tprod R f) = ∏ i, (f i).im := by
  unfold top
  rw [PiTensorProduct.lift.tprod]
  rfl

lemma top_lee : top u v D (lee u v D) = 1 := by
  unfold lee
  rw [top_tprod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [frobX]

lemma factor0 : (frobX u v - algebraMap R (Frob u v) u) * (frobX u v - algebraMap R (Frob u v) v) = 0 := by
  ext <;> simp [frobX] <;> ring

lemma lee_cocycle : lee u v D ∈ cocycles u v D := by
  unfold cocycles
  rw [Submodule.mem_iInf]
  intro e
  rw [LinearMap.mem_ker]
  change merge u v D e (lee u v D) = 0
  set g : D.Circle → R := fun i => if D.colour i then u else v with hg
  have hab : D.fst e ≠ D.snd e := fun h => D.colour_ne e (by rw [h])
  have h1 : lee u v D = ∏ i, (Xat u v D i - algebraMap R _ (g i)) := by
    have : ∀ i, Xat u v D i - algebraMap R _ (g i) =
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : D.Circle => Frob u v) i
          (frobX u v - algebraMap R (Frob u v) (g i)) := by
      intro i; rw [map_sub, AlgHom.commutes]; rfl
    simp only [this]
    simp only [PiTensorProduct.singleAlgHom_apply]
    rw [← PiTensorProduct.tprod_prod]
    unfold lee
    congr 1
    funext i
    rw [Finset.prod_apply]
    rw [Finset.prod_eq_single i]
    · simp [hg]
    · intro b _ hb; exact Pi.mulSingle_eq_of_ne (Ne.symm hb) _
    · simp
  have hq : (Xat u v D (D.fst e) - algebraMap R _ u) * (Xat u v D (D.fst e) - algebraMap R _ v) = 0 := by
    have := congrArg (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : D.Circle => Frob u v)
      (D.fst e)) (factor0 u v)
    rw [map_mul, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero] at this
    exact this
  have hmem : Xat u v D (D.fst e) - Xat u v D (D.snd e) ∈
      Ideal.span {Xat u v D (D.fst e) - Xat u v D (D.snd e)} := Ideal.subset_span rfl
  have h0 : ∀ a b : R, (a = u ∧ b = v) ∨ (a = v ∧ b = u) →
      (Xat u v D (D.fst e) - algebraMap R _ a) * (Xat u v D (D.snd e) - algebraMap R _ b) ∈
        Ideal.span {Xat u v D (D.fst e) - Xat u v D (D.snd e)} := by
    intro a b hab'
    have hq2 : (Xat u v D (D.fst e) - algebraMap R _ a) * (Xat u v D (D.fst e) - algebraMap R _ b) = 0 := by
      rcases hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hq
      · rw [h1, h2, mul_comm]; exact hq
    have e1 : (Xat u v D (D.fst e) - algebraMap R _ a) * (Xat u v D (D.snd e) - algebraMap R _ b) =
        -(Xat u v D (D.fst e) - algebraMap R _ a) * (Xat u v D (D.fst e) - Xat u v D (D.snd e)) := by
      linear_combination hq2
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (D.fst e)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ (D.snd e)⟩), ← mul_assoc]
  refine Ideal.mul_mem_right _ _ (h0 _ _ ?_)
  have := D.colour_ne e
  simp only [hg]
  cases h : D.colour (D.fst e) <;> cases h' : D.colour (D.snd e) <;> simp_all

lemma div_iff [IsDomain R] (hu : ¬ IsUnit (v - u)) (k : ℕ) : IsDivisibility u v D k ↔ k = 0 := by
  have h0 : IsDivisibility u v D 0 := by
    refine ⟨⟨_, lee_cocycle u v D, by simp⟩, ?_⟩
    rintro k ⟨z, -, hz⟩
    by_contra hk
    have := congrArg (top u v D) hz
    rw [map_smul, top_lee, smul_eq_mul] at this
    have h2 : IsUnit ((v - u) ^ k) := IsUnit.of_mul_eq_one _ this
    exact hu ((isUnit_pow_iff (by simpa using hk)).1 h2)
  exact ⟨fun h => h.unique h0, fun h => h ▸ h0⟩

lemma filt_iff [Nontrivial R] (j : ℤ) : IsFiltrationDegree u v D j ↔ j = D.w - D.r := by
  have h0 : IsFiltrationDegree u v D (D.w - D.r) := by
    constructor
    · change lee u v D ∈ level u v D (D.w - D.r)
      have : lee u v D = PiTensorProduct.tprod R (fun i : D.Circle =>
          (fun _ => frobX u v) i + (fun i => (-(if D.colour i then u else v)) • (1 : Frob u v)) i) := by
        unfold lee
        congr 1
        funext i
        change _ = frobX u v + (-(if D.colour i then u else v)) • (1 : Frob u v)
        rw [neg_smul, ← sub_eq_add_neg, Algebra.algebraMap_eq_smul_one]
      rw [this]
      have h2 := MultilinearMap.map_add_univ (PiTensorProduct.tprod R (s := fun _ : D.Circle => Frob u v))
        (fun _ => frobX u v) (fun i => (-(if D.colour i then u else v)) • (1 : Frob u v))
      refine Eq.subst (motive := fun z => z ∈ level u v D (D.w - D.r)) h2.symm ?_
      refine Submodule.sum_mem _ fun S _ => ?_
      have h3 : (S.piecewise (fun _ => frobX u v) (fun i => (-(if D.colour i then u else v)) • (1 : Frob u v))) =
          fun i => (if i ∈ S then 1 else -(if D.colour i then u else v)) •
            (if i ∈ S then frobX u v else 1) := by
        funext i
        by_cases hi : i ∈ S <;> simp [hi]
      rw [h3, MultilinearMap.map_smul_univ]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, ?_, rfl⟩)
      have : (S.card : ℤ) ≤ D.r := by
        unfold PositiveDiagram.r; exact_mod_cast Finset.card_le_univ S
      linarith
    · intro j hj
      by_contra hlt
      push Not at hlt
      have : level u v D j ≤ LinearMap.ker (top u v D) := by
        refine Submodule.span_le.2 ?_
        rintro z ⟨S, hS, rfl⟩
        change top u v D _ = 0
        rw [top_tprod]
        have hne : S ≠ Finset.univ := by
          rintro rfl
          rw [Finset.card_univ] at hS
          change j ≤ D.r - 2 * D.r + D.w at hS
          linarith
        obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
          by_contra h; push Not at h; exact hne (Finset.eq_univ_iff_forall.2 h)
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [if_neg hi]; rfl
      have h1 : top u v D (lee u v D) = 0 := this hj
      rw [top_lee] at h1
      exact one_ne_zero h1
  exact ⟨fun h => h.unique h0, fun h => h ▸ h0⟩

end

end P1812

open OMA.S_arxiv_1812_10258_c2 P1812

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258_c2.main := by
  intro D
  refine ⟨fun R _ _ u v _ hu => ⟨lee_cocycle u v D, div_iff u v D hu⟩, filt_iff _ _ D, ?_⟩
  intro R _ _ u v _ hu k j hk hj
  rw [(div_iff u v D hu k).1 hk, (filt_iff _ _ D j).1 hj]
  simp
