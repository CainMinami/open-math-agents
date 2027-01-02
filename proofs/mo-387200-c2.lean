import OMAStatements.S_mo_387200_c2
import Mathlib

open LieAlgebra Module

namespace P387200

open OMA.S_mo_387200_c2

section Linear

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma mem_spec {A : End ℂ V} {v : V} {m : ℂ} (hv : v ≠ 0) (h : A v = m • v) :
    m ∈ spectrum ℂ A := by
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩

lemma spec_fin (A : End ℂ V) : (spectrum ℂ A).Finite := Module.End.finite_spectrum A

/-- Functional calculus: a polynomial in `A` taking prescribed values on eigenvectors. -/
lemma calc_exists (A : End ℂ V) (g : ℂ → ℂ) :
    ∃ P : End ℂ V, ∀ (m : ℂ) (v : V), A v = m • v → P v = g m • v := by
  classical
  refine ⟨Polynomial.aeval A (Lagrange.interpolate (spec_fin A).toFinset id g), ?_⟩
  intro m v hv
  by_cases h0 : v = 0
  · simp [h0]
  · have hm : m ∈ (spec_fin A).toFinset := by
      rw [Set.Finite.mem_toFinset]; exact mem_spec h0 hv
    rw [Module.End.aeval_apply_of_hasEigenvector (μ := m)
      ⟨Module.End.mem_eigenspace_iff.mpr hv, h0⟩]
    have := Lagrange.eval_interpolate_at_node (v := (id : ℂ → ℂ)) g
      (Set.injOn_id _) hm
    rw [id] at this
    rw [this]

/-- An endomorphism whose eigenvectors span is semisimple. -/
lemma semisimple_of_span (D : End ℂ V) (J : Set V) (hJ : Submodule.span ℂ J = ⊤)
    (h : ∀ v ∈ J, ∃ l : ℂ, D v = l • v) : D.IsSemisimple := by
  classical
  have hsq : Squarefree (∏ m ∈ (spec_fin D).toFinset, (Polynomial.X - Polynomial.C m)) :=
    (Polynomial.separable_prod_X_sub_C_iff' (f := fun m : ℂ => m)).mpr
      (fun x _ y _ hxy => hxy) |>.squarefree
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq ?_
  apply LinearMap.ext_on hJ
  intro v hv
  obtain ⟨l, hl⟩ := h v hv
  by_cases h0 : v = 0
  · simp [h0]
  · have hm : l ∈ (spec_fin D).toFinset := by
      rw [Set.Finite.mem_toFinset]; exact mem_spec h0 hl
    rw [Module.End.aeval_apply_of_hasEigenvector (μ := l)
      ⟨Module.End.mem_eigenspace_iff.mpr hl, h0⟩, Polynomial.eval_prod,
      Finset.prod_eq_zero hm (by simp)]
    simp

lemma ker_of_pow (D : End ℂ V) (hD : D.IsSemisimple) (n : ℕ) (v : V) (h : (D ^ n) v = 0) :
    D v = 0 := by
  have h4 : v ∈ D.maxGenEigenspace 0 := by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨n, by simpa using h⟩
  rw [hD.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff,
    zero_smul] at h4
  exact h4

lemma ker_add (D E : End ℂ V) (hD : D.IsSemisimple) (hE : IsNilpotent E) (hc : Commute D E) :
    LinearMap.ker (D + E) = LinearMap.ker D ⊓ LinearMap.ker E := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, LinearMap.add_apply] at hv
    have h1 : D v = (-E) v := by
      rw [LinearMap.neg_apply]; exact eq_neg_of_add_eq_zero_left hv
    have h2 : ∀ n : ℕ, (D ^ n) v = ((-E) ^ n) v := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ, Module.End.mul_apply, ih, Module.End.mul_apply, ← h1]
        exact LinearMap.congr_fun ((hc.neg_right.pow_right n).eq) v
    obtain ⟨n, hn⟩ := hE
    have h3 : (D ^ n) v = 0 := by rw [h2, neg_pow, hn]; simp
    have h4 := ker_of_pow D hD n v h3
    refine ⟨h4, ?_⟩
    rw [h4, zero_add] at hv
    exact hv
  · rintro v ⟨h1, h2⟩
    have h1' : D v = 0 := h1
    have h2' : E v = 0 := h2
    rw [LinearMap.mem_ker, LinearMap.add_apply, h1', h2', add_zero]

/-- For generic `t` the kernel of `E + t D` is the common kernel. -/
lemma generic (D E : End ℂ V) (hD : D.IsSemisimple) (hc : Commute D E) :
    ∃ t : ℂ, LinearMap.ker (E + t • D) ≤ LinearMap.ker D ⊓ LinearMap.ker E := by
  obtain ⟨t, ht⟩ := (Set.Finite.image2 (fun m l : ℂ => -(m / l)) (spec_fin E)
    (spec_fin D)).exists_notMem
  refine ⟨t, fun v hv => ?_⟩
  have hcc : ∀ x, D (E x) = E (D x) := fun x => LinearMap.congr_fun hc.eq x
  have hK : ∀ u, u ∈ LinearMap.ker (E + t • D) → D u ∈ LinearMap.ker (E + t • D) := by
    intro u hu
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply] at hu ⊢
    rw [← hcc, ← map_smul, ← map_add, hu, map_zero]
  have hDv : D v = 0 := by
    by_contra hne
    let R : Submodule ℂ V := (LinearMap.ker (E + t • D)).map D
    have hR : ∀ x ∈ R, D x ∈ R := by
      rintro x ⟨u, hu, rfl⟩
      exact ⟨D u, hK u hu, rfl⟩
    have hmem : D v ∈ R := ⟨v, hv, rfl⟩
    haveI : Nontrivial R := ⟨⟨⟨D v, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
    obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (D.restrict hR)
    obtain ⟨w, hw⟩ := hl.exists_hasEigenvector
    have hw1 : D (w : V) = l • (w : V) := congrArg Subtype.val hw.apply_eq_smul
    have hw0 : (w : V) ≠ 0 := fun h => hw.2 (Subtype.ext h)
    obtain ⟨u, hu, huw⟩ := w.2
    have hl0 : l ≠ 0 := by
      rintro rfl
      apply hw0
      rw [← huw]
      apply ker_of_pow D hD 2
      rw [pow_two, Module.End.mul_apply, huw, hw1, zero_smul]
    have hwK : (w : V) ∈ LinearMap.ker (E + t • D) := by rw [← huw]; exact hK u hu
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, hw1, smul_smul] at hwK
    have hE : E (w : V) = (-(t * l)) • (w : V) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hwK
    apply ht
    refine ⟨-(t * l), mem_spec hw0 hE, l, mem_spec hw0 hw1, ?_⟩
    change -(-(t * l) / l) = t
    field_simp
  refine ⟨hDv, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, hDv, smul_zero,
    add_zero] at hv
  exact hv

/-- Semicontinuity of the kernel dimension. -/
lemma semicont (T D : End ℂ V) :
    ∃ c : ℂ, finrank ℂ (LinearMap.ker (T + Complex.exp c • D)) ≤ finrank ℂ (LinearMap.ker T) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hinj : LinearMap.ker (T ∘ₗ K.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h1 : (v : V) ∈ LinearMap.ker T ⊓ K := ⟨hv, v.2⟩
    rw [hK.inf_eq_bot] at h1
    exact Subtype.ext h1
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  obtain ⟨t, ht⟩ := (((spec_fin (S ∘ₗ D ∘ₗ K.subtype)).image (fun m => -(1 / m))).union
    (Set.finite_singleton (0 : ℂ))).exists_notMem
  have ht0 : t ≠ 0 := fun h => ht (Or.inr h)
  refine ⟨Complex.log t, ?_⟩
  rw [Complex.exp_log ht0]
  have hdis : Disjoint (LinearMap.ker (T + t • D)) K := by
    rw [Submodule.disjoint_def]
    intro v hv hvK
    by_contra hne
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply] at hv
    have h1 : S (T v) = ⟨v, hvK⟩ := LinearMap.congr_fun hS ⟨v, hvK⟩
    have h2 : (⟨v, hvK⟩ : K) + t • S (D v) = 0 := by
      rw [← h1, ← map_smul, ← map_add, hv, map_zero]
    have h3 : (S ∘ₗ D ∘ₗ K.subtype) ⟨v, hvK⟩ = (-(1 / t)) • (⟨v, hvK⟩ : K) := by
      change S (D v) = _
      have h4 : t • S (D v) = -(⟨v, hvK⟩ : K) := eq_neg_of_add_eq_zero_right h2
      rw [neg_smul, ← smul_neg, ← h4, smul_smul, one_div, inv_mul_cancel₀ ht0, one_smul]
    apply ht
    left
    refine ⟨-(1 / t), mem_spec (fun h => hne (congrArg Subtype.val h)) h3, ?_⟩
    change -(1 / (-(1 / t))) = t
    field_simp
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdis
  have h2 := Submodule.finrank_add_eq_of_isCompl hK
  omega

/-- Scaling: if `A` has a spanning set of eigenvectors, `[A, T] = T` and `[A, D] = 0` then
`T + D` and `T + e^c D` have comparable kernels. -/
lemma scaling (A T D : End ℂ V) (J : Set V) (hJ : Submodule.span ℂ J = ⊤)
    (hA : ∀ v ∈ J, ∃ m : ℂ, A v = m • v)
    (hT : ∀ v, A (T v) = T v + T (A v)) (hD : ∀ v, A (D v) = D (A v)) (c : ℂ) :
    finrank ℂ (LinearMap.ker (T + D)) ≤ finrank ℂ (LinearMap.ker (T + Complex.exp c • D)) := by
  obtain ⟨P, hP⟩ := calc_exists A (fun m => Complex.exp (-(c * m)))
  obtain ⟨Q, hQ⟩ := calc_exists A (fun m => Complex.exp (c * m))
  have hQP : Q ∘ₗ P = LinearMap.id := by
    apply LinearMap.ext_on hJ
    intro v hv
    obtain ⟨m, hm⟩ := hA v hv
    rw [LinearMap.comp_apply, hP m v hm, map_smul, hQ m v hm, smul_smul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_smul, LinearMap.id_apply]
  have hinj : Function.Injective P := by
    intro x y hxy
    have h1 := LinearMap.congr_fun hQP x
    have h2 := LinearMap.congr_fun hQP y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hxy]
  have hPD : P ∘ₗ D = D ∘ₗ P := by
    apply LinearMap.ext_on hJ
    intro v hv
    obtain ⟨m, hm⟩ := hA v hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hP m v hm, map_smul, hP m (D v)]
    rw [hD, hm, map_smul]
  have hPT : T ∘ₗ P = Complex.exp c • (P ∘ₗ T) := by
    apply LinearMap.ext_on hJ
    intro v hv
    obtain ⟨m, hm⟩ := hA v hv
    have h1 : A (T v) = (1 + m) • T v := by rw [hT, hm, map_smul, add_smul, one_smul]
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hP m v hm, map_smul,
      hP _ _ h1, smul_smul, ← Complex.exp_add]
    congr 2
    ring
  rw [(Submodule.equivMapOfInjective P hinj (LinearMap.ker (T + D))).finrank_eq]
  apply Submodule.finrank_mono
  rintro _ ⟨v, hv, rfl⟩
  have hv' : T v + D v = 0 := hv
  have h1 : T (P v) = Complex.exp c • P (T v) := LinearMap.congr_fun hPT v
  have h2 : P (D v) = D (P v) := LinearMap.congr_fun hPD v
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, h1, ← h2, ← smul_add,
    ← map_add, hv', map_zero, smul_zero]

end Linear

section Lie

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

/-- Joint eigenvectors of `ad X` and `ad h`. -/
def J (X h : L) : Set L := {v | ∃ l m : ℂ, ⁅X, v⁆ = l • v ∧ ⁅h, v⁆ = m • v}

/-- Joint eigenvectors of degree at least `r`. -/
def S (X h : L) (r : ℝ) : Set L :=
  {v | ∃ l m : ℂ, ⁅X, v⁆ = l • v ∧ ⁅h, v⁆ = m • v ∧ r ≤ m.re}

/-- The filtration by degree. -/
def F (X h : L) (r : ℝ) : Submodule ℂ L := Submodule.span ℂ (S X h r)

lemma F_mono {X h : L} {r s : ℝ} (hrs : r ≤ s) : F X h s ≤ F X h r :=
  Submodule.span_mono (fun _ ⟨l, m, h1, h2, h3⟩ => ⟨l, m, h1, h2, hrs.trans h3⟩)

lemma S_lie {X h u v : L} {r s : ℝ} (hu : u ∈ S X h r) (hv : v ∈ S X h s) :
    ⁅u, v⁆ ∈ S X h (r + s) := by
  obtain ⟨l, m, h1, h2, h3⟩ := hu
  obtain ⟨l', m', h1', h2', h3'⟩ := hv
  refine ⟨l + l', m + m', ?_, ?_, ?_⟩
  · rw [leibniz_lie, h1, h1', smul_lie, lie_smul, add_smul]
  · rw [leibniz_lie, h2, h2', smul_lie, lie_smul, add_smul]
  · rw [Complex.add_re]; linarith

lemma F_lie {X h u v : L} {r s : ℝ} (hu : u ∈ F X h r) (hv : v ∈ F X h s) :
    ⁅u, v⁆ ∈ F X h (r + s) := by
  unfold F at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    unfold F at hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact Submodule.subset_span (S_lie hu hv)
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ c ha

lemma bound [FiniteDimensional ℂ L] (X h : L) (htop : Submodule.span ℂ (J X h) = ⊤) :
    ∃ M : ℝ, F X h (-M) = ⊤ ∧ ∀ r, M < r → F X h r = ⊥ := by
  obtain ⟨M, hM⟩ := ((spec_fin (ad ℂ L h)).image (fun m : ℂ => |m.re|)).bddAbove
  have key : ∀ v : L, v ≠ 0 → ∀ m : ℂ, ⁅h, v⁆ = m • v → |m.re| ≤ M := by
    intro v hv m hm
    exact hM ⟨m, mem_spec hv hm, rfl⟩
  refine ⟨M, ?_, ?_⟩
  · rw [eq_top_iff, ← htop, Submodule.span_le]
    rintro v ⟨l, m, h1, h2⟩
    by_cases hv : v = 0
    · rw [hv]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨l, m, h1, h2, (abs_le.mp (key v hv m h2)).1⟩
  · intro r hr
    rw [F, Submodule.span_eq_bot]
    rintro v ⟨l, m, h1, h2, h3⟩
    by_contra hv
    have := (abs_le.mp (key v hv m h2)).2
    linarith

lemma pow_mem {X h z : L} (hz : z ∈ F X h 1) {v : L} {r : ℝ} (hv : v ∈ F X h r) (n : ℕ) :
    ((ad ℂ L z) ^ n) v ∈ F X h (r + n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    have e : r + ((n + 1 : ℕ) : ℝ) = 1 + (r + n) := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, ad_apply, e]
    exact F_lie hz ih

lemma nilp [FiniteDimensional ℂ L] {X h z : L} (htop : Submodule.span ℂ (J X h) = ⊤)
    (hz : z ∈ F X h 1) : IsNilpotent (ad ℂ L z) := by
  obtain ⟨M, hM1, hM2⟩ := bound X h htop
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  refine ⟨n, LinearMap.ext fun v => ?_⟩
  have h1 : v ∈ F X h (-M) := by rw [hM1]; trivial
  have h2 := pow_mem hz h1 n
  rw [hM2 _ (by linarith)] at h2
  exact h2

/-- Splitting off the part commuting with `X`. -/
lemma decomp {X h R : L} {r : ℝ} (hR : R ∈ F X h r) :
    ∃ R0 z : L, R0 ∈ F X h r ∧ ⁅X, R0⁆ = 0 ∧ z ∈ F X h r ∧ R = R0 + ⁅X, z⁆ := by
  unfold F at hR
  induction hR using Submodule.span_induction with
  | mem v hv =>
    have hv' := hv
    obtain ⟨l, m, h1, h2, h3⟩ := hv
    by_cases hl : l = 0
    · refine ⟨v, 0, Submodule.subset_span hv', ?_, Submodule.zero_mem _, ?_⟩
      · rw [h1, hl, zero_smul]
      · rw [lie_zero, add_zero]
    · refine ⟨0, l⁻¹ • v, Submodule.zero_mem _, lie_zero _,
        Submodule.smul_mem _ _ (Submodule.subset_span hv'), ?_⟩
      rw [lie_smul, h1, smul_smul, inv_mul_cancel₀ hl, one_smul, zero_add]
  | zero => exact ⟨0, 0, Submodule.zero_mem _, lie_zero _, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a0, z, h1, h2, h3, h4⟩ := ha
    obtain ⟨b0, w, h1', h2', h3', h4'⟩ := hb
    refine ⟨a0 + b0, z + w, Submodule.add_mem _ h1 h1', ?_, Submodule.add_mem _ h3 h3', ?_⟩
    · rw [lie_add, h2, h2', add_zero]
    · rw [lie_add]; nth_rewrite 1 [h4, h4']; abel
  | smul c a _ ha =>
    obtain ⟨a0, z, h1, h2, h3, h4⟩ := ha
    refine ⟨c • a0, c • z, Submodule.smul_mem _ _ h1, ?_, Submodule.smul_mem _ _ h3, ?_⟩
    · rw [lie_smul, h2, smul_zero]
    · rw [lie_smul, ← smul_add, ← h4]

lemma step_of {z : L} {n : ℕ} (hz : (ad ℂ L z) ^ n = 0) (u : L) :
    innerStep u (∑ i ∈ Finset.range n, ((i.factorial : ℂ)⁻¹) • ((ad ℂ L z) ^ i) u) := by
  unfold innerStep
  letI : Module ℚ L := Module.compHom L (algebraMap ℚ ℂ)
  refine ⟨z, ⟨n, hz⟩, ?_⟩
  rw [IsNilpotent.exp_eq_sum hz, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply]
  change (algebraMap ℚ ℂ ((i.factorial : ℚ)⁻¹)) • ((ad ℂ L z) ^ i) u = _
  rw [map_inv₀, map_natCast]

lemma step_equiv {u v : L} (h : innerStep u v) : ∃ e : L ≃ₗ⁅ℂ⁆ L, e u = v := by
  unfold innerStep at h
  obtain ⟨z, hz, hv⟩ := h
  letI : LieAlgebra ℚ L :=
    { Module.compHom L (algebraMap ℚ ℂ) with
      lie_smul := fun t x y => lie_smul (algebraMap ℚ ℂ t) x y }
  let D : LieDerivation ℂ L L :=
    { toLinearMap := ad ℂ L z
      leibniz' := fun a b => by
        simp only [ad_apply]
        rw [leibniz_lie z a b, ← lie_skew b ⁅z, a⁆]
        abel }
  exact ⟨LieDerivation.exp D hz, hv⟩

lemma finrank_ker_equiv (e : L ≃ₗ⁅ℂ⁆ L) (u : L) :
    finrank ℂ (ad ℂ L (e u)).ker = finrank ℂ (ad ℂ L u).ker := by
  have : (ad ℂ L (e u)).ker = (ad ℂ L u).ker.map (e.toLinearEquiv : L →ₗ[ℂ] L) := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_map, ad_apply]
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply e.injective
      change e ⁅u, e.symm w⁆ = e 0
      rw [LieEquiv.map_lie, e.apply_symm_apply, hw]
      exact (map_zero e.toLinearEquiv).symm
    · rintro ⟨x, hx, rfl⟩
      change ⁅e u, e x⁆ = 0
      rw [← LieEquiv.map_lie, hx]
      exact map_zero e.toLinearEquiv
  rw [this]
  exact LinearEquiv.finrank_map_eq e.toLinearEquiv _

lemma finrank_ker_trans {u v : L} (h : Relation.ReflTransGen innerStep u v) :
    finrank ℂ (ad ℂ L v).ker = finrank ℂ (ad ℂ L u).ker := by
  induction h with
  | refl => rfl
  | tail _ h2 ih =>
    obtain ⟨e, rfl⟩ := step_equiv h2
    rw [finrank_ker_equiv, ih]

/-- One step of the reduction. -/
lemma reduce [FiniteDimensional ℂ L] {X h Y R : L} (htop : Submodule.span ℂ (J X h) = ⊤)
    {k : ℝ} (hk : 1 ≤ k) (hY : Y ∈ F X h 1) (hXY : ⁅X, Y⁆ = 0) (hR : R ∈ F X h k) :
    ∃ Y' R' : L, Y' ∈ F X h 1 ∧ ⁅X, Y'⁆ = 0 ∧ R' ∈ F X h (k + 1) ∧
      innerStep (X + Y + R) (X + Y' + R') := by
  obtain ⟨R0, z, h1, h2, h3, h4⟩ := decomp hR
  have hz1 : z ∈ F X h 1 := F_mono hk h3
  obtain ⟨n, hn⟩ := nilp htop hz1
  have hn2 : (ad ℂ L z) ^ (n + 2) = 0 := by rw [pow_add, hn, zero_mul]
  have hst := step_of hn2 (X + Y + R)
  have hYR : ⁅z, Y + R⁆ ∈ F X h (k + 1) :=
    F_lie h3 (Submodule.add_mem _ hY (F_mono hk hR))
  have hzX : ⁅z, X⁆ = R0 - R := by rw [h4, ← lie_skew]; abel
  have hzw : ⁅z, X + Y + R⁆ = (R0 - R) + ⁅z, Y + R⁆ := by
    rw [add_assoc, lie_add, hzX]
  have hzw1 : ⁅z, X + Y + R⁆ ∈ F X h k := by
    rw [hzw]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h1 hR) (F_mono (by linarith) hYR)
  have hzw2 : ⁅z, ⁅z, X + Y + R⁆⁆ ∈ F X h (k + 1) :=
    F_mono (by linarith) (F_lie h3 hzw1)
  refine ⟨Y + R0, ⁅z, Y + R⁆ + ∑ i ∈ Finset.range n,
    (((i + 2).factorial : ℂ)⁻¹) • ((ad ℂ L z) ^ (i + 2)) (X + Y + R),
    Submodule.add_mem _ hY (F_mono hk h1), by rw [lie_add, hXY, h2, add_zero],
    Submodule.add_mem _ hYR (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_), ?_⟩
  · rw [pow_add, Module.End.mul_apply, pow_two, Module.End.mul_apply, ad_apply, ad_apply]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact F_mono (by linarith) (pow_mem hz1 hzw2 i)
  · rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hst
    have e : X + (Y + R0) + (⁅z, Y + R⁆ + ∑ i ∈ Finset.range n,
        (((i + 2).factorial : ℂ)⁻¹) • ((ad ℂ L z) ^ (i + 2)) (X + Y + R)) =
        (∑ i ∈ Finset.range n,
          (((i + 1 + 1).factorial : ℂ)⁻¹) • ((ad ℂ L z) ^ (i + 1 + 1)) (X + Y + R)) +
        (((0 + 1).factorial : ℂ)⁻¹) • ((ad ℂ L z) ^ (0 + 1)) (X + Y + R) +
        ((Nat.factorial 0 : ℂ)⁻¹) • ((ad ℂ L z) ^ 0) (X + Y + R) := by
      have a1 : (((0 + 1).factorial : ℂ)⁻¹) • ((ad ℂ L z) ^ (0 + 1)) (X + Y + R) =
          (R0 - R) + ⁅z, Y + R⁆ := by
        rw [← hzw]; simp
      have a2 : ((Nat.factorial 0 : ℂ)⁻¹) • ((ad ℂ L z) ^ 0) (X + Y + R) = X + Y + R := by
        simp
      rw [a1, a2]
      abel
    rw [e]
    exact hst

lemma comm_ad {X Z : L} (h : ⁅X, Z⁆ = 0) : Commute (ad ℂ L X) (ad ℂ L Z) := by
  refine LinearMap.ext fun w => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply]
  simp only [ad_apply]
  rw [leibniz_lie, h, zero_lie, zero_add]

lemma core [FiniteDimensional ℂ L] (X h N : L) (htop : Submodule.span ℂ (J X h) = ⊤)
    (hhX : ⁅h, X⁆ = 0) (hhN : ⁅h, N⁆ = N) (hN : N ∈ F X h 1)
    (hreg : ∀ u : L, finrank ℂ (ad ℂ L N).ker ≤ finrank ℂ (ad ℂ L u).ker) :
    ∃ Y : L, Relation.ReflTransGen innerStep (N + X) (X + Y) ∧
      (ad ℂ L X).IsSemisimple ∧ ⁅X, Y⁆ = 0 ∧ IsNilpotent (ad ℂ L Y) ∧
      finrank ℂ ((ad ℂ L X).ker ⊓ (ad ℂ L Y).ker : Submodule ℂ L) =
        finrank ℂ (ad ℂ L N).ker ∧
      ∀ Z : L, ⁅X, Z⁆ = 0 →
        finrank ℂ ((ad ℂ L X).ker ⊓ (ad ℂ L Y).ker : Submodule ℂ L) ≤
        finrank ℂ ((ad ℂ L X).ker ⊓ (ad ℂ L Z).ker : Submodule ℂ L) := by
  have iter : ∀ k : ℕ, ∃ Y R : L, Y ∈ F X h 1 ∧ ⁅X, Y⁆ = 0 ∧ R ∈ F X h ((k : ℝ) + 1) ∧
      Relation.ReflTransGen innerStep (N + X) (X + Y + R) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, N, Submodule.zero_mem _, lie_zero _, by simpa using hN, ?_⟩
      rw [add_zero, add_comm]
    | succ k ih =>
      obtain ⟨Y, R, h1, h2, h3, h4⟩ := ih
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      obtain ⟨Y', R', h1', h2', h3', h4'⟩ := reduce htop hk h1 h2 h3
      refine ⟨Y', R', h1', h2', ?_, h4.tail h4'⟩
      push_cast
      exact h3'
  obtain ⟨M, -, hM2⟩ := bound X h htop
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨Y, R, h1, h2, h3, h4⟩ := iter n
  rw [hM2 _ (by linarith)] at h3
  have hR : R = 0 := h3
  rw [hR, add_zero] at h4
  have hss : (ad ℂ L X).IsSemisimple :=
    semisimple_of_span _ (J X h) htop (fun v ⟨l, _, hl, _⟩ => ⟨l, hl⟩)
  have hnil := nilp htop h1
  have hker : finrank ℂ ((ad ℂ L X).ker ⊓ (ad ℂ L Y).ker : Submodule ℂ L) =
      finrank ℂ (ad ℂ L (N + X)).ker := by
    rw [← finrank_ker_trans h4, map_add, ker_add _ _ hss hnil (comm_ad h2)]
  have heq : finrank ℂ ((ad ℂ L X).ker ⊓ (ad ℂ L Y).ker : Submodule ℂ L) =
        finrank ℂ (ad ℂ L N).ker := by
    rw [hker]
    apply le_antisymm _ (hreg _)
    obtain ⟨c, hc⟩ := semicont (ad ℂ L N) (ad ℂ L X)
    refine le_trans ?_ hc
    rw [map_add]
    refine scaling (ad ℂ L h) _ _ (J X h) htop (fun v ⟨_, m, _, hm⟩ => ⟨m, hm⟩) ?_ ?_ c
    · intro v
      simp only [ad_apply]
      rw [leibniz_lie, hhN]
    · intro v
      simp only [ad_apply]
      rw [leibniz_lie, hhX, zero_lie, zero_add]
  refine ⟨Y, h4, hss, h2, hnil, heq, ?_⟩
  intro Z hZ
  rw [heq]
  obtain ⟨t, ht⟩ := generic (ad ℂ L X) (ad ℂ L Z) hss (comm_ad hZ)
  refine (hreg (Z + t • X)).trans ?_
  rw [map_add, map_smul]
  exact Submodule.finrank_mono ht

lemma J_top (X h : L) (G : Set L) (hG : LieSubalgebra.lieSpan ℂ L G = ⊤)
    (hGJ : ∀ v ∈ G, v ∈ J X h) : Submodule.span ℂ (J X h) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ LieSubalgebra.lieSpan ℂ L G := by rw [hG]; trivial
  have hlie : ∀ u ∈ Submodule.span ℂ (J X h), ∀ v ∈ Submodule.span ℂ (J X h),
      ⁅u, v⁆ ∈ Submodule.span ℂ (J X h) := by
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨l, m, h1, h2⟩ := hu
        obtain ⟨l', m', h1', h2'⟩ := hv
        refine Submodule.subset_span ⟨l + l', m + m', ?_, ?_⟩
        · rw [leibniz_lie, h1, h1', smul_lie, lie_smul, add_smul]
        · rw [leibniz_lie, h2, h2', smul_lie, lie_smul, add_smul]
      | zero => rw [lie_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ c ha
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem u hu => exact Submodule.subset_span (hGJ u hu)
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ (hu trivial) (hv trivial)
  | smul t u _ hu => exact Submodule.smul_mem _ t (hu trivial)
  | lie u v _ _ hu hv => exact hlie _ (hu trivial) _ (hv trivial)

end Lie

end P387200

open P387200 in
theorem OMA.solution : type_of% @OMA.S_mo_387200_c2.main := by
  classical
  intro L _ _ _ _ H ι _ b X N hreg
  have hXs : (X : L) ∈ Submodule.span ℂ (Set.range b.h) := by
    have h1 : (X : L) ∈ H.toSubmodule := X.2
    rwa [b.coe_cartan_eq_span] at h1
  -- the grading element
  have hdet : (b.A.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    have h1 : b.A.det ≠ 0 := Matrix.nondegenerate_iff_det_ne_zero.mp b.nondegen
    have h2 : (b.A.map (Int.cast : ℤ → ℂ)).det = ((b.A.det : ℤ) : ℂ) := by
      rw [Int.cast_det]
    rw [h2]
    exact_mod_cast h1
  obtain ⟨c, hc⟩ : ∃ c : ι → ℂ, ∀ i, ∑ j, (b.A i j : ℂ) * c j = 1 := by
    refine ⟨(b.A.map (Int.cast : ℤ → ℂ))⁻¹.mulVec 1, fun i => ?_⟩
    have h1 : (b.A.map (Int.cast : ℤ → ℂ)).mulVec
        ((b.A.map (Int.cast : ℤ → ℂ))⁻¹.mulVec 1) = 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have h2 := congrFun h1 i
    simpa [Matrix.mulVec, dotProduct] using h2
  have hhe : ∀ i j, ⁅b.h j, b.e i⁆ = (b.A i j : ℂ) • b.e i := by
    intro i j
    rw [b.lie_h_e, Int.cast_smul_eq_zsmul]
  have hhf : ∀ i j, ⁅b.h j, b.f i⁆ = (-(b.A i j : ℂ)) • b.f i := by
    intro i j
    rw [b.lie_h_f, neg_smul, neg_smul, Int.cast_smul_eq_zsmul]
  let h0 : L := -∑ j, c j • b.h j
  have h0e : ∀ i, ⁅h0, b.e i⁆ = (-1 : ℂ) • b.e i := by
    intro i
    change ⁅-∑ j, c j • b.h j, b.e i⁆ = _
    rw [neg_lie, sum_lie, neg_smul, ← hc i, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_lie, hhe, smul_smul, mul_comm]
  have h0f : ∀ i, ⁅h0, b.f i⁆ = (1 : ℂ) • b.f i := by
    intro i
    change ⁅-∑ j, c j • b.h j, b.f i⁆ = _
    rw [neg_lie, sum_lie, ← hc i, Finset.sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_lie, hhf, smul_smul, ← neg_smul]
    congr 1
    ring
  have h0X : ⁅h0, (X : L)⁆ = 0 := by
    generalize (X : L) = x at hXs
    induction hXs using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      change ⁅-∑ j, c j • b.h j, b.h k⁆ = _
      rw [neg_lie, sum_lie, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_lie, b.lie_h_h, smul_zero]
    | zero => exact lie_zero _
    | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
    | smul t u _ hu => rw [lie_smul, hu, smul_zero]
  have hXe : ∀ i, ∃ l : ℂ, ⁅(X : L), b.e i⁆ = l • b.e i := by
    intro i
    generalize (X : L) = x at hXs
    induction hXs using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact ⟨_, hhe i k⟩
    | zero => exact ⟨0, by rw [zero_lie, zero_smul]⟩
    | add u v _ _ hu hv =>
      obtain ⟨l, hl⟩ := hu
      obtain ⟨m, hm⟩ := hv
      exact ⟨l + m, by rw [add_lie, hl, hm, add_smul]⟩
    | smul t u _ hu =>
      obtain ⟨l, hl⟩ := hu
      exact ⟨t * l, by rw [smul_lie, hl, smul_smul]⟩
  have hXf : ∀ i, ∃ l : ℂ, ⁅(X : L), b.f i⁆ = l • b.f i := by
    intro i
    generalize (X : L) = x at hXs
    induction hXs using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact ⟨_, hhf i k⟩
    | zero => exact ⟨0, by rw [zero_lie, zero_smul]⟩
    | add u v _ _ hu hv =>
      obtain ⟨l, hl⟩ := hu
      obtain ⟨m, hm⟩ := hv
      exact ⟨l + m, by rw [add_lie, hl, hm, add_smul]⟩
    | smul t u _ hu =>
      obtain ⟨l, hl⟩ := hu
      exact ⟨t * l, by rw [smul_lie, hl, smul_smul]⟩
  have htop : Submodule.span ℂ (J (X : L) h0) = ⊤ := by
    refine J_top _ _ _ b.span_ef ?_
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨l, hl⟩ := hXe i
      exact ⟨l, _, hl, h0e i⟩
    · obtain ⟨l, hl⟩ := hXf i
      exact ⟨l, _, hl, h0f i⟩
  have hN1 : N ∈ F (X : L) h0 1 := by
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨l, hl⟩ := hXf i
    exact Submodule.subset_span ⟨l, 1, hl, h0f i, by simp⟩
  have hN2 : ⁅h0, N⁆ = N := by
    change ⁅h0, ∑ i, b.f i⁆ = ∑ i, b.f i
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h0f, one_smul]
  exact core (X : L) h0 N htop h0X hN2 hN1 hreg
