import OMAStatements.S_mo_333323_c2

namespace OMA.S_mo_333323_c2

open MvPolynomial RingTheory.Sequence

variable {n : ℕ} {R : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}

private noncomputable def row (R : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (w : Weights n) : R →ₗ[ℂ] ℂ :=
  ((basisMonomials (Fin n) ℂ).constr ℂ w).comp R.val.toLinearMap

private lemma row_apply (w : Weights n) (r : R) : row R w r = jet w (↑r) := by
  rw [row, LinearMap.comp_apply, Module.Basis.constr_apply]
  rfl

private lemma represent (f : R →ₗ[ℂ] ℂ) : ∃ w : Weights n, row R w = f := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := R.toSubmodule) f
  let e := (basisMonomials (Fin n) ℂ).constr (M' := ℂ) ℂ
  refine ⟨e.symm g, ?_⟩
  change (e (e.symm g)).comp R.val.toLinearMap = f
  rw [e.apply_symm_apply]
  exact hg

private lemma vanish (s : List R) (w : Weights n) :
    compatible s w ↔ ∀ x ∈ Ideal.ofList s, row R w x = 0 := by
  constructor
  · intro h x hx
    suffices ∀ r : R, row R w (x * r) = 0 by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem a ha => intro r; rw [row_apply]; exact h a ha r
    | zero => simp
    | add a b _ _ ha hb => intro r; rw [add_mul, map_add, ha, hb, add_zero]
    | smul a b _ hb => intro r; rw [smul_eq_mul, mul_comm a b, mul_assoc]; exact hb _
  · intro h a ha r
    rw [← row_apply]
    exact h _ (Ideal.mul_mem_right r _ (Ideal.subset_span ha))

private lemma detect (s : List R) (x : R) :
    x ∉ Ideal.ofList s ↔ ∃ w : Weights n, compatible s w ∧ jet w (↑x) ≠ 0 := by
  constructor
  · intro hx
    obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem
      (p := (Ideal.ofList s).restrictScalars ℂ) (v := x) hx
    obtain ⟨w, rfl⟩ := represent f
    exact ⟨w, (vanish s w).mpr (fun _ h => hk h), by rwa [← row_apply]⟩
  · rintro ⟨w, hw, h⟩ hx
    exact h ((row_apply w x).symm.trans ((vanish s w).mp hw x hx))

private lemma idealTop {A : Type} [CommRing A] (I : Ideal A) :
    I • (⊤ : Submodule A A) = I := (Ideal.smul_eq_mul I ⊤).trans (Ideal.mul_top I)

private lemma regularQuot {A : Type} [CommRing A] (I : Ideal A) (a : A) :
    IsSMulRegular (A ⧸ (I • (⊤ : Submodule A A))) a ↔
      ∀ x : A, a * x ∈ I → x ∈ I := by
  rw [idealTop, isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h x hx
    exact (Submodule.Quotient.mk_eq_zero I).mp
      (h (Submodule.Quotient.mk x) ((Submodule.Quotient.mk_eq_zero I).mpr hx))
  · intro h y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I y
    exact (Submodule.Quotient.mk_eq_zero I).mpr
      (h x ((Submodule.Quotient.mk_eq_zero I).mp hy))

private lemma stepTest (s : List R) (a : R) :
    (∀ x : R, a * x ∈ Ideal.ofList s → x ∈ Ideal.ofList s) ↔
      ∀ w : Weights n, compatible s w →
        ∃ v : Weights n, compatible s v ∧ ∀ r : R, jet v (↑(a * r)) = jet w (↑r) := by
  let I := Ideal.ofList s
  let q := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have qzero (x : R) : q x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro h w hw
    let T := q.comp (LinearMap.mul ℂ R a)
    have hr : row R w ∈ T.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro x hx
      exact (vanish s w).mp hw x (h x ((qzero (a * x)).mp hx))
    obtain ⟨g, hg⟩ := hr
    obtain ⟨v, hv⟩ := represent (g.comp q)
    refine ⟨v, (vanish s v).mpr ?_, ?_⟩
    · intro x hx
      rw [hv, LinearMap.comp_apply, (qzero x).mpr hx, map_zero]
    · intro r
      rw [← row_apply, ← row_apply, hv]
      exact DFunLike.congr_fun hg r
  · intro h x hy
    by_contra hx
    obtain ⟨w, hw, hn⟩ := (detect s x).mp hx
    obtain ⟨v, hv, he⟩ := h w hw
    apply hn
    rw [← he x, ← row_apply]
    exact (vanish s v).mp hv _ hy

end OMA.S_mo_333323_c2

open OMA.S_mo_333323_c2 RingTheory.Sequence in
theorem OMA.solution : type_of% @OMA.S_mo_333323_c2.main := by
  intro n R s
  rw [isRegular_iff, isWeaklyRegular_iff, idealTop, ne_comm, Ideal.ne_top_iff_one,
    detect, and_comm]
  apply and_congr Iff.rfl
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  exact (regularQuot (Ideal.ofList (s.take i)) s[i]).trans (stepTest _ _)
