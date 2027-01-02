import OMAStatements.S_mo_333515_c2

namespace Orbit333515

open OMA.S_mo_333515_c2

private theorem criterion {R : Type} [CommRing R] (D : R → R)
    (hd : ∀ a b, D (a * b) = a * D b + b * D a) (x : R)
    (P : R → Prop) (hp : ∀ y, Irreducible y ↔ P y) :
    (∀ n : ℕ, Irreducible (D^[n] x)) ↔ orbitTest D x P := by
  let f := fun n : ℕ => D^[n] x
  constructor
  · intro h n _
    by_cases he : ∃ i < n, Associated (f i) (f n)
    · exact Or.inl he
    refine Or.inr ⟨fun i hi => (h i).isRelPrime_iff_not_dvd.mpr fun hdiv =>
      he ⟨i, hi, (h i).associated_of_dvd (h n) hdiv⟩, (hp _).mp (h n)⟩
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases fresh : ∀ i j : ℕ, i < j → j < n → ∀ u : Rˣ, D (u : R) = 0 →
        f i * (u : R) ≠ f j
    · rcases h n fresh with ⟨i, hi, ha⟩ | ⟨_, ht⟩
      · exact ha.irreducible (ih i hi)
      · exact (hp _).mpr ht
    push Not at fresh
    obtain ⟨i, j, hij, hj, u, hu, he⟩ := fresh
    have rep (t : ℕ) : f (i + t) * (u : R) = f (j + t) := by
      induction t with
      | zero => exact he
      | succ t ht =>
        simp only [f, Nat.add_succ, Function.iterate_succ_apply'] at ht ⊢
        rw [← ht, hd, hu, mul_zero, zero_add, mul_comm]
    have ha : Associated (f (i + (n - j))) (f n) :=
      ⟨u, by simpa [Nat.add_sub_of_le hj.le] using rep (n - j)⟩
    exact ha.irreducible (ih _ (by omega))

open Polynomial in
private theorem root_iff {K : Type} [Field K] (p : Polynomial K) :
    Irreducible p ↔ rootTest p := by
  constructor
  · intro h
    have hd : 0 < p.natDegree := by
      by_contra! ht
      exact not_irreducible_C _ ((eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ht)) ▸ h)
    refine ⟨hd, fun z hz => ?_⟩
    have hm : IsIntegral K z := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
    have ha := (minpoly.irreducible hm).associated_of_dvd h (minpoly.dvd K z hz)
    have hle := natDegree_le_of_dvd ha.symm.dvd (minpoly.ne_zero hm)
    omega
  · rintro ⟨hd, ht⟩
    have hn : p ≠ 0 := by rintro rfl; simp at hd
    have hu : ¬ IsUnit p := fun h => hd.ne' (natDegree_eq_zero_of_isUnit h)
    apply (irreducible_iff_lt_natDegree_lt hn hu).mpr
    intro q hq hdeg hdiv
    obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hdeg
    have hq0 : q.degree ≠ 0 := by
      intro he
      have hc := congrArg natDegree (eq_C_of_degree_eq_zero he)
      simp at hc
      omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) q hq0
    have he : aeval z p = 0 := by
      obtain ⟨r, rfl⟩ := hdiv
      rw [map_mul, hz, zero_mul]
    exact (ht z he).not_ge ((natDegree_le_of_dvd (minpoly.dvd K z hz) hq.ne_zero).trans hle)

open MvPolynomial

noncomputable section

variable {σ k : Type} [Field k]

private def path (σ k : Type) [Field k] : MvPolynomial σ k →+* Polynomial (Parameters σ k) :=
  eval₂Hom (Polynomial.C.comp C) (fun i =>
    Polynomial.X * Polynomial.C (X (Sum.inl i)) - Polynomial.C (X (Sum.inr i)))

private def shear (σ k : Type) [Field k] :
    Polynomial (Parameters σ k) →+* Polynomial (Parameters σ k) :=
  Polynomial.eval₂RingHom
    (eval₂Hom (Polynomial.C.comp C) (Sum.elim (fun i => Polynomial.C (X (Sum.inl i)))
      (fun i => Polynomial.X * Polynomial.C (X (Sum.inl i)) - Polynomial.C (X (Sum.inr i)))))
    Polynomial.X

@[simp] private lemma shear_t : shear σ k Polynomial.X = Polynomial.X := by
  simp [shear]

@[simp] private lemma shear_c (a : k) : shear σ k (Polynomial.C (C a)) = Polynomial.C (C a) := by
  simp [shear]

@[simp] private lemma shear_l (i : σ) :
    shear σ k (Polynomial.C (X (Sum.inl i))) = Polynomial.C (X (Sum.inl i)) := by
  simp [shear]

@[simp] private lemma shear_r (i : σ) :
    shear σ k (Polynomial.C (X (Sum.inr i))) =
      Polynomial.X * Polynomial.C (X (Sum.inl i)) - Polynomial.C (X (Sum.inr i)) := by
  simp [shear]

private lemma prime_path {f : MvPolynomial σ k} (hf : Irreducible f) :
    Irreducible (path σ k f) := by
  have inv : (shear σ k).comp (shear σ k) = RingHom.id _ := by
    ext a
    · simp
    · cases a <;> simp
    · simp
  have invol : Function.Involutive (shear σ k) := fun a => DFunLike.congr_fun inv a
  let e : Polynomial (Parameters σ k) ≃+* Polynomial (Parameters σ k) :=
    RingEquiv.ofBijective (shear σ k) invol.bijective
  have he : path σ k = (shear σ k).comp (Polynomial.C.comp
      (rename (R := k) (Sum.inr : σ → σ ⊕ σ)).toRingHom) := by
    ext a <;> simp [path]
  rw [he]
  change Irreducible (e (Polynomial.C (rename Sum.inr f)))
  rw [MulEquiv.irreducible_iff, irreducible_iff_prime, Polynomial.prime_C_iff,
    ← MulEquiv.prime_iff (sumAlgEquiv k σ σ)]
  have h := DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr k σ σ) f
  change sumAlgEquiv k σ σ (rename Sum.inr f) = C f at h
  rw [h, MvPolynomial.prime_C_iff]
  exact irreducible_iff_prime.mp hf

/- After setting the intercepts to zero, the evaluations at 1 and 0
recover the input and its constant term. -/
private lemma path_constant {f : MvPolynomial σ k} (h : (path σ k f).natDegree = 0) :
    f = C (constantCoeff f) := by
  let proj : Parameters σ k →+* MvPolynomial σ k :=
    eval₂Hom C (Sum.elim X (fun _ => 0))
  let atT (t : MvPolynomial σ k) := (Polynomial.eval₂RingHom proj t).comp (path σ k)
  have h1 : atT 1 = RingHom.id _ := by
    ext a <;> simp [atT, path, proj]
  have h0 : atT 0 = C.comp constantCoeff := by
    ext a <;> simp [atT, path, proj]
  have hh : atT 1 f = atT 0 f := by
    simp only [atT, RingHom.comp_apply]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h]
    simp
  rw [h1, h0] at hh
  exact hh

private def lineHom (σ k : Type) [Field k] :
    MvPolynomial σ k →+* Polynomial (FractionRing (Parameters σ k)) :=
  (Polynomial.mapRingHom (algebraMap (Parameters σ k) (FractionRing (Parameters σ k)))).comp
    (path σ k)

private lemma unit_reflect {f : MvPolynomial σ k} (hu : IsUnit (lineHom σ k f)) :
    IsUnit f := by
  have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
  change ((path σ k f).map (algebraMap (Parameters σ k) (FractionRing (Parameters σ k)))).natDegree
    = 0 at hd
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _)] at hd
  have he := path_constant hd
  have hn : constantCoeff f ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hu.ne_zero (by rw [he, map_zero])
  exact he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C (σ := σ))

private lemma generic_line (f : MvPolynomial σ k) :
    Irreducible f ↔ rootTest (line f) := by
  rw [← root_iff]
  constructor
  · intro hf
    have hp := prime_path hf
    have hd : (path σ k f).natDegree ≠ 0 := by
      intro he
      have heq := path_constant he
      have hn : constantCoeff f ≠ 0 := by
        intro hz
        rw [hz, map_zero] at heq
        exact hf.ne_zero heq
      exact hf.not_isUnit (heq.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C (σ := σ)))
    exact ((hp.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Parameters σ k))).mp hp
  · change Irreducible (lineHom σ k f) → _
    intro h
    refine ⟨fun hu => h.not_isUnit (hu.map _), ?_⟩
    rintro a b rfl
    exact (h.isUnit_or_isUnit (map_mul (lineHom σ k) a b)).imp unit_reflect unit_reflect

end

private abbrev Plane := MvPolynomial (Fin 2) ℚ

private noncomputable def quad (a b c : ℚ) : Plane :=
  (X 0 + C a) * X 1 + X 0 * (C b * X 0 + C c)

private lemma quad_degree (a b c : ℚ) : (quad a b c).totalDegree ≤ 2 := by
  unfold quad
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    exact (Nat.add_le_add_right (totalDegree_add _ _) _).trans (by simp)
  · apply (totalDegree_mul _ _).trans
    apply (Nat.add_le_add_left (totalDegree_add _ _) _).trans
    have hh := totalDegree_mul (C b : Plane) (X 0)
    simp at hh ⊢
    omega

private lemma quad_iff (a b c : ℚ) (ha : a ≠ 0) :
    Irreducible (quad a b c) ↔ c ≠ b * a := by
  constructor
  · intro hir he
    have hfac : quad a b c = (X 0 + C a) * (X 1 + C b * X 0) := by
      rw [he, quad, map_mul]
      ring
    rcases hir.isUnit_or_isUnit hfac with h | h
    · have hn := (h.map (eval (fun _ => -a))).ne_zero
      simp at hn
    · have hn := (h.map constantCoeff).ne_zero
      simp at hn
  intro he
  have hfirst : IsCoprime (X 0 + C a : Plane) (X 0) := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp ((isUnit_iff_ne_zero.mpr ha).map
      (C : ℚ →+* Plane))
    exact ⟨v, -v, by linear_combination hv⟩
  have hsecond : IsCoprime (X 0 + C a : Plane) (C b * X 0 + C c) := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map
      (C : ℚ →+* Plane))
    rw [map_sub, map_mul] at hv
    exact ⟨-(v * C b), v, by linear_combination hv⟩
  apply irreducible_mul_X_add _ _ _ _ _ _ (hfirst.mul_right hsecond).isRelPrime
  · intro hz
    have h := congrArg (constantCoeff : Plane →+* ℚ) hz
    simp [ha] at h
  · intro h
    have hh := vars_add_subset _ _ h
    simp at hh
  · intro h
    have h1 := vars_mul _ _ h
    simp only [Finset.mem_union, vars_X, Finset.mem_singleton, one_ne_zero, false_or] at h1
    have h2 := vars_add_subset _ _ h1
    simp only [Finset.mem_union, vars_C, Finset.notMem_empty, or_false] at h2
    have h3 := vars_mul _ _ h2
    simp at h3

private lemma prescribed (D : Derivation ℚ Plane Plane) (hx : D (X 0) = 2 * X 0)
    (hy : D (X 1) = -X 1) (N : ℕ) :
    ∃ x : Plane, x.totalDegree ≤ 2 ∧ ∀ n : ℕ, Irreducible ((fun y => D y)^[n] x) ↔ n ≠ N := by
  refine ⟨quad 1 1 ((-2)^N), quad_degree .., ?_⟩
  have step (a b c : ℚ) : D (quad a b c) = quad (-a) (4 * b) (2 * c) := by
    simp only [quad, map_add, Derivation.leibniz, smul_eq_mul, derivation_C, hx, hy,
      map_neg, map_mul, map_ofNat]
    ring
  have formula (n : ℕ) : (fun y => D y)^[n] (quad 1 1 ((-2)^N)) =
      quad ((-1)^n) (4^n) (2^n * (-2)^N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, step]
      simp only [pow_succ]
      congr 1 <;> ring
  intro n
  rw [formula, quad_iff _ _ _ (by positivity)]
  have hpow : (4 : ℚ)^n * (-1)^n = 2^n * (-2)^n := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [hpow, ne_eq, mul_right_inj' (by positivity : (2 : ℚ)^n ≠ 0)]
  constructor
  · rintro h rfl
    exact h rfl
  · intro hn he
    have h := congrArg (fun x : ℚ => |x|) he
    simp only [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at h
    exact hn ((pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)) h).symm

end Orbit333515

open Orbit333515 OMA.S_mo_333515_c2 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_333515_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ φ x
    refine ⟨fun h => h 0, fun h n => ?_⟩
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (MulEquiv.irreducible_iff φ).mpr ih
  · intro R _ _ D hd x
    exact criterion D hd x Irreducible (fun _ => Iff.rfl)
  · intro k _ m D x
    exact criterion D (fun a b => D.leibniz a b) x _ generic_line
  · let D : Derivation ℚ Plane Plane :=
      mkDerivation ℚ (fun i => if i = 0 then 2 * X 0 else -X 1)
    have hx : D (X 0) = 2 * X 0 := by simp [D]
    have hy : D (X 1) = -X 1 := by simp [D]
    exact ⟨D, hx, hy, prescribed D hx hy⟩
