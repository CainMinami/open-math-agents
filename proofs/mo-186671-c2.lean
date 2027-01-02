import OMAStatements.S_mo_186671_c2
import Mathlib

namespace W186671

open OMA.S_mo_186671_c2 Polynomial

theorem compat {S : Type*} [CommRing S] (φ : ℚ[X] →+* S) {n : ℕ} (v : Fin (n + 1) → S)
    (G : MvPolynomial (Fin (n + 1)) ℚ[X]) :
    Polynomial.eval₂ (MvPolynomial.eval₂Hom φ (fun i : Fin n => v i.succ)) (v 0)
      (MvPolynomial.finSuccEquiv ℚ[X] n G) = MvPolynomial.eval₂Hom φ v G := by
  have h : (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom φ (fun i : Fin n => v i.succ)) (v 0)).comp
      (↑(MvPolynomial.finSuccEquiv ℚ[X] n) :
        MvPolynomial (Fin (n + 1)) ℚ[X] →+* Polynomial (MvPolynomial (Fin n) ℚ[X])) =
      MvPolynomial.eval₂Hom φ v := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h G

theorem eqC (G : MvPolynomial (Fin 0) ℚ[X]) :
    G = MvPolynomial.C (MvPolynomial.isEmptyAlgEquiv ℚ[X] (Fin 0) G) := by
  apply (MvPolynomial.isEmptyAlgEquiv ℚ[X] (Fin 0)).injective
  have h : MvPolynomial.C (MvPolynomial.isEmptyAlgEquiv ℚ[X] (Fin 0) G) =
      algebraMap ℚ[X] (MvPolynomial (Fin 0) ℚ[X]) (MvPolynomial.isEmptyAlgEquiv ℚ[X] (Fin 0) G) :=
    rfl
  rw [h, AlgEquiv.commutes]
  rfl

theorem injCC (n : ℕ) :
    Function.Injective (MvPolynomial.C.comp Polynomial.C : ℚ →+* MvPolynomial (Fin n) ℚ[X]) :=
  (MvPolynomial.C_injective (Fin n) ℚ[X]).comp Polynomial.C_injective

theorem van (z : ℂ) : ∀ (n : ℕ) (f : Fin n → ℚ[X]) (v : Fin n → ℂ)
    (G : MvPolynomial (Fin n) ℚ[X]),
    (∀ i, f i ≠ 0) → (∀ i, Polynomial.aeval (v i) (f i) = 0) →
    MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) v G = 0 →
    Polynomial.eval₂ (algebraMap ℚ ℂ) z (elim n f G) = 0 := by
  intro n
  induction n with
  | zero =>
    intro f v G _ _ hG
    rw [eqC G] at hG
    simpa [elim] using hG
  | succ n ih =>
    intro f v G hf hv hG
    rw [elim]
    apply ih _ (fun i : Fin n => v i.succ) _ (fun i => hf _) (fun i => hv _)
    have hdeg : ((f 0).map (MvPolynomial.C.comp Polynomial.C :
        ℚ →+* MvPolynomial (Fin n) ℚ[X])).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective (injCC n)]
      intro h0
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
      have h1 := hv 0
      rw [← hc] at h1
      simp at h1
      exact hf 0 (by rw [← hc, h1]; simp)
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      ((f 0).map (MvPolynomial.C.comp Polynomial.C : ℚ →+* MvPolynomial (Fin n) ℚ[X]))
      (MvPolynomial.finSuccEquiv ℚ[X] n G) le_rfl le_rfl (Or.inl hdeg)
    have e' := congrArg (Polynomial.eval₂ (MvPolynomial.eval₂Hom
      (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) (fun i : Fin n => v i.succ)) (v 0)) e
    have hh : ((MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z)
        (fun i : Fin n => v i.succ)).comp (MvPolynomial.C.comp Polynomial.C)) = algebraMap ℚ ℂ :=
      Subsingleton.elim _ _
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      compat, hG, Polynomial.eval₂_map, hh, ← Polynomial.aeval_def, hv 0] at e'
    simpa using e'.symm

theorem nz : ∀ (n : ℕ) (f : Fin n → ℚ[X]) (G : MvPolynomial (Fin n) ℚ[X]),
    (∀ i, f i ≠ 0) →
    (∀ μ : Fin n → ℂ, (∀ i, Polynomial.aeval (μ i) (f i) = 0) →
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
        (fun i => Polynomial.C (μ i)) G ≠ 0) →
    elim n f G ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro f G _ h h0
    refine h (fun i => i.elim0) (fun i => i.elim0) ?_
    rw [eqC G]
    rw [elim] at h0
    rw [h0]
    simp
  | succ n ih =>
    intro f G hf h
    rw [elim]
    apply ih _ _ (fun i => hf _)
    intro μ' hμ'
    rw [← Polynomial.resultant_map_map]
    have hf0 : (f 0).map (algebraMap ℚ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr (hf 0)
    have hFmap : ((f 0).map (MvPolynomial.C.comp Polynomial.C :
        ℚ →+* MvPolynomial (Fin n) ℚ[X])).map
        (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
          (fun i => Polynomial.C (μ' i))) =
        ((f 0).map (algebraMap ℚ ℂ)).map Polynomial.C := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    have hdeg : ((f 0).map (MvPolynomial.C.comp Polynomial.C :
        ℚ →+* MvPolynomial (Fin n) ℚ[X])).natDegree =
        (((f 0).map (algebraMap ℚ ℂ)).map (Polynomial.C : ℂ →+* ℂ[X])).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (injCC n),
        Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    rw [hFmap, hdeg, Polynomial.resultant_eq_prod_eval _ _ _ Polynomial.natDegree_map_le
      ((IsAlgClosed.splits _).map _)]
    apply mul_ne_zero
    · apply pow_ne_zero
      rw [Polynomial.leadingCoeff_ne_zero]
      exact (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hf0
    · rw [(IsAlgClosed.splits _).roots_map]
      apply Multiset.prod_ne_zero
      intro hz
      rw [Multiset.mem_map] at hz
      obtain ⟨r, hr, hr0⟩ := hz
      rw [Multiset.mem_map] at hr
      obtain ⟨μ0, hμ0, rfl⟩ := hr
      have hroot : Polynomial.aeval μ0 (f 0) = 0 := by
        have := (Polynomial.mem_roots hf0).mp hμ0
        rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at this
      have hc := compat (Polynomial.mapRingHom (algebraMap ℚ ℂ))
        (fun i => Polynomial.C ((Fin.cons μ0 μ' : Fin (n + 1) → ℂ) i)) G
      simp only [Fin.cons_succ, Fin.cons_zero] at hc
      rw [Polynomial.eval_map, hc] at hr0
      refine h (Fin.cons μ0 μ') ?_ hr0
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hroot
      · simpa using hμ' j

end W186671

theorem OMA.solution : type_of% @OMA.S_mo_186671_c2.main := by
  intro n f lam hf hlam hlast
  refine ⟨?_, ?_⟩
  · apply W186671.nz (n + 1) f _ hf
    intro μ hμ h0
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff n) h0
    simp only [OMA.S_mo_186671_c2.generic, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single (Fin.last n)] at h1
    · simp only [Fin.val_last, if_true, mul_one] at h1
      have h2 := hμ (Fin.last n)
      rw [h1, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at h2
      exact hlast ((algebraMap ℚ ℂ).injective (by simpa using h2))
    · intro i _ hi
      have : n ≠ (i : ℕ) := fun h => hi (Fin.ext (by simp [← h]))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z hz
    rw [Polynomial.aeval_def]
    apply W186671.van z (n + 1) f lam _ hf hlam
    simpa [OMA.S_mo_186671_c2.generic] using hz
