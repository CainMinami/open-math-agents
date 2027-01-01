import OMAStatements.S_mo_46462_c2

open MvPolynomial OMA.S_mo_46462_c2

namespace PLProof
variable {k : Type} [Field k] {n : ℕ}


private lemma compatible (U V : Submodule k (MvPolynomial (Fin n) k)) :
    ∃ P : (MvPolynomial (Fin n) k) →ₗ[k] (MvPolynomial (Fin n) k), (∀ x, P x ∈ U) ∧ (∀ x ∈ U, P x = x) ∧
      (∀ x ∈ V, P x ∈ V) := by
  obtain ⟨W, hd, he⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : U ⊓ V ≤ V)
  have hw : W ≤ V := he ▸ (le_sup_right : W ≤ (U ⊓ V) ⊔ W)
  have hu : Disjoint U W := by
    exact Submodule.disjoint_def.mpr fun x hx hy =>
      Submodule.disjoint_def.mp hd x ⟨hx, hw hy⟩ hy
  obtain ⟨D, hc⟩ := (U ⊔ W).exists_isCompl
  have h := hu.isCompl_sup_right_of_isCompl_sup_left hc
  let P := U.projection (W ⊔ D) h
  have fix : ∀ x ∈ U, P x = x := fun x hx => Submodule.projection_apply_left h ⟨x, hx⟩
  refine ⟨P, Submodule.projection_apply_mem h, fix, ?_⟩
  intro x hx
  rw [← he] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have hz' : P z = 0 := Submodule.projection_apply_right h
    ⟨z, (le_sup_left : W ≤ W ⊔ D) hz⟩
  rw [map_add, fix y hy.1, hz', add_zero]
  exact hy.2

private lemma substitute (P : (MvPolynomial (Fin n) k) →ₗ[k] (MvPolynomial (Fin n) k)) (x : (MvPolynomial (Fin n) k)) (hx : x ∈ linearForms k n) :
    aeval (fun i : Fin n => X i - P (X i)) x = x - P x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact aeval_X _ _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]; abel
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_sub]

private lemma generate (U V : Submodule k (MvPolynomial (Fin n) k))
    (hu : U ≤ linearForms k n) (hv : V ≤ linearForms k n)
    (K : Ideal (MvPolynomial (Fin n) k)) (common : ∀ x ∈ U, x ∈ V → x ∈ K)
    (mixed : Ideal.span (U : Set (MvPolynomial (Fin n) k)) * Ideal.span (V : Set (MvPolynomial (Fin n) k)) ≤ K) :
    Ideal.span (U : Set (MvPolynomial (Fin n) k)) ⊓ Ideal.span (V : Set (MvPolynomial (Fin n) k)) ≤ K := by
  obtain ⟨P, hp, fix, keep⟩ := compatible U V
  let F : (MvPolynomial (Fin n) k) →ₐ[k] (MvPolynomial (Fin n) k) := aeval (fun i : Fin n => X i - P (X i))
  let I := Ideal.span (U : Set (MvPolynomial (Fin n) k))
  let J := Ideal.span (V : Set (MvPolynomial (Fin n) k))
  have kill : I ≤ RingHom.ker F.toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    change F x = 0
    exact (substitute P x (hu hx)).trans (sub_eq_zero.mpr (fix x hx).symm)
  have diff (a : (MvPolynomial (Fin n) k)) : a - F a ∈ I := by
    apply Ideal.Quotient.eq.mp
    let q := Ideal.Quotient.mkₐ k I
    have hq : q = q.comp F := by
      apply MvPolynomial.algHom_ext
      intro i
      change q (X i) = q (aeval (fun j : Fin n => X j - P (X j)) (X i))
      rw [aeval_X]
      apply Ideal.Quotient.eq.mpr
      rw [sub_sub_cancel]
      exact Ideal.subset_span (hp _)
    exact DFunLike.congr_fun hq a
  have step (x : (MvPolynomial (Fin n) k)) (hx : x ∈ J) : x - F x ∈ K := by
    change x ∈ Submodule.span (MvPolynomial (Fin n) k) (V : Set (MvPolynomial (Fin n) k)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      have e : F x = x - P x := substitute P x (hv hx)
      rw [e, sub_sub_cancel]
      exact common _ (hp x) (keep x hx)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_sub_add_comm]
      exact K.add_mem hx hy
    | smul a x hx ih =>
      rw [smul_eq_mul, map_mul, show a * x - F a * F x =
        (a - F a) * x + F a * (x - F x) by ring]
      exact K.add_mem (mixed (Ideal.mul_mem_mul (diff a) (show x ∈ J from hx)))
        (K.mul_mem_left _ ih)
  intro x hx
  have e : F x = 0 := kill hx.1
  simpa only [e, sub_zero] using step x hx.2

end PLProof

theorem OMA.solution : type_of% @OMA.S_mo_46462_c2.main := by
  intro k _ n U V hu hv
  unfold plGenerated
  refine le_antisymm (PLProof.generate U V hu hv _ ?_ ?_) (Ideal.span_le.mpr fun _ h => h.1)
  · intro x hx hy
    apply Ideal.subset_span
    refine ⟨⟨Ideal.subset_span hx, Ideal.subset_span hy⟩, 1, fun _ => x, fun _ => hu hx, ?_⟩
    simp
  · rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    apply Ideal.subset_span
    refine ⟨⟨Ideal.mul_mem_right _ _ (Ideal.subset_span hx),
      Ideal.mul_mem_left _ _ (Ideal.subset_span hy)⟩, 2, ![x, y], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hu hx
      · exact hv hy
    · rw [Fin.prod_univ_two]
      rfl
