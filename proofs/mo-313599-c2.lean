import OMAStatements.S_mo_313599_c2

open OMA.S_mo_313599_c2 Representation
open scoped MonoidAlgebra

namespace ModularSurface

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
private lemma brauer_one {k : Type} [Field k] {m : ℕ} (L : k →*₀ ℂ)
    (σ : Representation k G (Fin m → k)) : brauer L σ 1 = m := by
  have hr : (Polynomial.X - 1 : Polynomial k).roots = {1} := by
    simpa using Polynomial.roots_X_sub_C (1 : k)
  simp [brauer, LinearMap.charpoly_one, Polynomial.roots_pow, hr,
    Multiset.nsmul_singleton, Multiset.sum_replicate]

section Schur

variable {a b : ℕ} (ρ : Representation ℂ G (Fin a → ℂ)) [ρ.IsIrreducible]

omit [Fintype G] in
include ρ in
private lemma degree_ne : (a : ℂ) ≠ 0 := by
  have : Nontrivial (Fin a → ℂ) := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have h := Module.finrank_pos (R := ℂ) (M := Fin a → ℂ)
  simpa using (Nat.cast_ne_zero (R := ℂ)).mpr h.ne'

omit [Fintype G] in
private lemma schur (T : Module.End ℂ (Fin a → ℂ)) (h : ∀ u, T * ρ u = ρ u * T) :
    T = (LinearMap.trace ℂ _ T / (a : ℂ)) • (1 : Module.End ℂ (Fin a → ℂ)) := by
  let F : ρ.IntertwiningMap ρ := ⟨T, h⟩
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).surjective F
  have ht : c • (1 : Module.End ℂ (Fin a → ℂ)) = T := by
    exact congrArg (fun f : ρ.IntertwiningMap ρ => f.toLinearMap) hc
  rw [← ht, map_smul, LinearMap.trace_one]
  simp [smul_eq_mul, mul_div_cancel_right₀ _ (degree_ne ρ)]

private lemma conjugates (y : G) :
    ∑ x : G, ρ (x * y * x⁻¹) =
      ((Fintype.card G : ℂ) * ρ.character y / a) • (1 : Module.End ℂ (Fin a → ℂ)) := by
  rw [schur ρ (∑ x : G, ρ (x * y * x⁻¹)) (by
    intro u
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Fintype.sum_equiv (_root_.Equiv.mulLeft u⁻¹)
    intro x
    rw [← map_mul, ← map_mul]
    congr 1
    change x * y * x⁻¹ * u = u * (u⁻¹ * x * y * (u⁻¹ * x)⁻¹)
    group)]
  have ht := ρ.char_conj y
  unfold Representation.character at ht ⊢
  simp only [map_sum, ht,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
private lemma projector (τ : Representation ℂ G (Fin b → ℂ)) [τ.IsIrreducible] :
    ∑ y : G, τ.character y • ρ y⁻¹ =
      (if Nonempty (ρ.Equiv τ) then (Fintype.card G : ℂ) / a else 0) •
        (1 : Module.End ℂ (Fin a → ℂ)) := by
  rw [schur ρ (∑ y : G, τ.character y • ρ y⁻¹) (by
    intro u
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Fintype.sum_equiv (MulAut.conj u⁻¹).toEquiv
    intro y
    change (τ.character y • ρ y⁻¹) * ρ u =
      ρ u * (τ.character (u⁻¹ * y * (u⁻¹)⁻¹) • ρ (u⁻¹ * y * (u⁻¹)⁻¹)⁻¹)
    rw [τ.char_conj, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
    congr 2
    group)]
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ := invertibleOfNonzero hcard
  have ho := τ.char_orthonormal ρ
  rw [inv_mul_eq_iff_eq_mul₀ hcard] at ho
  unfold Representation.character at ho ⊢
  simp only [map_sum, map_smul, smul_eq_mul, ho,
    Nat.card_eq_fintype_card]
  split <;> simp

private lemma handle :
    ∑ u : G × G, ρ (u.1 * u.2 * u.1⁻¹ * u.2⁻¹) =
      ((Fintype.card G : ℂ) / a) ^ 2 • (1 : Module.End ℂ (Fin a → ℂ)) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hp := projector ρ ρ
  rw [if_pos (Nonempty.intro (Representation.Equiv.refl ρ))] at hp
  calc
    _ = ((Fintype.card G : ℂ) / a) • ∑ y : G, ρ.character y • ρ y⁻¹ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [map_mul ρ (_ * _ * _) y⁻¹, ← Finset.sum_mul, conjugates,
        smul_mul_assoc, one_mul, smul_smul]
      congr 1
      ring
    _ = _ := by rw [hp, smul_smul, sq]

end Schur

section Complete

variable {I : Type} {n : I → ℕ} (ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ))

omit [Fintype G] in
private lemma kills (hρ : IsFullList ρ) (r : ℂ[G])
    (hr : ∀ i, (ρ i).asAlgebraHom r = 0) (M : Type) [AddCommGroup M] [Module ℂ[G] M]
    (hM : IsSimpleModule ℂ[G] M) : r ∈ Module.annihilator ℂ[G] M := by
  let _ : Module ℂ M := Module.restrictScalars ℂ ℂ[G] M
  let τ : Representation ℂ G M := Representation.ofModule (k := ℂ) (G := G) M
  have hs : τ.IsIrreducible :=
    (isSimpleModule_iff_irreducible_ofModule (k := ℂ) (G := G) M).mp hM
  obtain ⟨i, ⟨e⟩, _⟩ := hρ.2 _ τ hs
  let f := IntertwiningMap.equivLinearMapAsModule τ (ρ i) e.toIntertwiningMap
  have hf : Function.Injective f := e.toLinearEquiv.injective
  rw [Module.mem_annihilator]
  intro m
  let v := τ.asModuleEquiv.symm m
  have hv : r • v = 0 := by
    apply hf
    rw [map_smul, map_zero]
    apply (ρ i).asModuleEquiv.injective
    rw [asModuleEquiv_map_smul, hr, map_zero]
    rfl
  have he := Representation.smul_ofModule_asModule (k := ℂ) (G := G) M r v
  exact he.symm.trans hv

/-- Maschke 定理保证普通不可约表示能分辨群代数中的元素。 -/
private lemma separate (hρ : IsFullList ρ) (r : ℂ[G])
    (hr : ∀ i, (ρ i).asAlgebraHom r = 0) : r = 0 := by
  have ha : r ∈ (⊤ : Submodule ℂ[G] ℂ[G]).annihilator := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top, sSup_eq_iSup', Submodule.annihilator_iSup]
    apply Ideal.mem_iInf.mpr
    rintro ⟨M, hM⟩
    exact kills ρ hρ r hr M hM
  simpa using (Submodule.mem_annihilator.mp ha 1 (Submodule.mem_top))

variable [Fintype I]

open Classical in
private lemma delta (hρ : IsFullList ρ) (z : G) :
    (if z = 1 then (Fintype.card G : ℂ) else 0) =
      ∑ i, (n i : ℂ) * (ρ i).character z := by
  have hirr : ∀ i, (ρ i).IsIrreducible := hρ.1
  have he : ∑ i, (n i : ℂ) • ∑ y : G, (ρ i).character y • MonoidAlgebra.of ℂ G y⁻¹ =
      (Fintype.card G : ℂ) • (1 : ℂ[G]) := by
    apply sub_eq_zero.mp
    apply separate ρ hρ
    intro j
    simp only [map_sub, map_sum, map_smul, asAlgebraHom_of, map_one, projector]
    rw [Finset.sum_eq_single j, if_pos ⟨Representation.Equiv.refl _⟩, smul_smul,
      mul_div_cancel₀ _ (degree_ne (ρ j)), sub_self]
    · intro i _ hij
      have hi : ¬ Nonempty ((ρ j).Equiv (ρ i)) := by
        intro e
        exact hij ((hρ.2 _ (ρ j) (hirr j)).unique e ⟨Representation.Equiv.refl _⟩)
      rw [if_neg hi, zero_smul, smul_zero]
    · simp
  have h := congrArg (fun t : ℂ[G] => t.coeff z⁻¹) he.symm
  simp [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm] at h
  exact h

end Complete

private lemma surface {a : ℕ} (ρ : Representation ℂ G (Fin a → ℂ)) [ρ.IsIrreducible]
    (g : ℕ) : ∑ t : Fin g → G × G, ρ (word t) =
      (((Fintype.card G : ℂ) / a) ^ 2) ^ g • (1 : Module.End ℂ (Fin a → ℂ)) := by
  induction g with
  | zero => simp [word]
  | succ g ih =>
    let e := Fin.consEquiv (n := g) (fun _ => G × G)
    have hw (u : G × G) (t : Fin g → G × G) :
        word (e (u,t)) = u.1 * u.2 * u.1⁻¹ * u.2⁻¹ * word t := by
      change word (Fin.cons u t) = _
      simp [word, List.ofFn_succ]
    rw [← e.sum_comp (fun t => ρ (word t)), Fintype.sum_prod_type]
    simp only [hw, map_mul ρ _ (word _), ← Finset.mul_sum, ← Finset.sum_mul, ih, handle,
      smul_mul_assoc, one_mul, smul_smul, pow_succ']

private lemma ordinary {I : Type} [Fintype I] {n : I → ℕ}
    (ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)) (hρ : IsFullList ρ)
    (g : ℕ) (z : G) :
    (Fintype.card G : ℂ) * solutions g z =
      ∑ i, (n i : ℂ) * ((((Fintype.card G : ℂ) / n i) ^ 2) ^ g * (ρ i).character z) := by
  classical
  have hirr : ∀ i, (ρ i).IsIrreducible := hρ.1
  unfold solutions
  rw [← Finset.sum_boole, Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, delta ρ hρ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  unfold Representation.character
  simp only [map_mul, ← map_sum, ← Finset.sum_mul, surface, smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul]

end ModularSurface

open ModularSurface

theorem OMA.solution : type_of% @OMA.S_mo_313599_c2.main := by
  intro G _ _ p _ k _ _ _ L _ I J _ _ n x ρ σ D hρ _ hD g
  have hd (i : I) : (n i : ℂ) = degree D x i := by
    have hi := hD i 1 (by simp)
    simpa [degree, brauer_one] using hi
  constructor
  · rw [ordinary ρ hρ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Representation.char_one, Module.finrank_pi, Fintype.card_fin, hd]
    ring
  · intro z hz
    rw [ordinary ρ hρ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD i z hz, hd]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
