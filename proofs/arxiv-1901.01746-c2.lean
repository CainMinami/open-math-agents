import OMAStatements.S_arxiv_1901_01746_c2
import Mathlib

/-!
Proof of arxiv-1901.01746-c2. Source of the statement and of the overall argument: M. Emory, On the global
Gan-Gross-Prasad conjecture for general spin groups, Section 2, https://arxiv.org/abs/1901.01746.

Idea. Let g commute with the image of an elliptic parameter and have similitude factor c. An eigenspace of g for an
eigenvalue different from both square roots of c is stable and totally isotropic, hence zero, and so is the
intersection of the kernel and the range of g - l for l a square root of c; hence g ^ 2 = c. So S = scalars times T,
where T, the part of S in Sp or SO, consists of involutions, is finite, and meets the scalars in 1 and -1. This gives
S / S^0 Z = T / {1, -1}. In the symplectic case S_sc = T. In the orthogonal case S_sc is the preimage of T in Spin,
twice as large: an involution of determinant 1 is a product of an even number of reflections, so it lifts, and an even
element of the Clifford algebra which commutes with all vectors is a scalar.
-/

namespace OMA.P_arxiv_1901_01746_c2

open Matrix CliffordAlgebra OMA.S_arxiv_1901_01746_c2

lemma sq_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (H : Set (V →ₗ[ℂ] V))
    (hell : ∀ U : Submodule ℂ V, (∀ h ∈ H, ∀ u ∈ U, h u ∈ U) → (∀ u ∈ U, ∀ v ∈ U, B u v = 0) → U = ⊥)
    (g : V →ₗ[ℂ] V) (hc : ∀ h ∈ H, ∀ v, h (g v) = g (h v)) (c : ℂ) (c0 : c ≠ 0)
    (hg : ∀ x y, B (g x) (g y) = c * B x y) (x : V) : g (g x) = c • x := by
  have h1 : ∀ (μ : ℂ) (x : V), g x = μ • x → x ≠ 0 → μ * μ = c := by
    intro μ x hx hx0
    by_contra hne
    have hU := hell (LinearMap.ker (g - μ • LinearMap.id)) ?_ ?_
    · have hxU : x ∈ LinearMap.ker (g - μ • LinearMap.id) := by
        simp [hx]
      rw [hU] at hxU
      exact hx0 (by simpa using hxU)
    · intro h hh u hu
      have hu' : g u = μ • u := by simpa [sub_eq_zero] using hu
      have : g (h u) = μ • h u := by rw [← hc h hh, hu', map_smul]
      simp [this]
    · intro u hu v hv
      have hu' : g u = μ • u := by simpa [sub_eq_zero] using hu
      have hv' : g v = μ • v := by simpa [sub_eq_zero] using hv
      have h := hg u v
      rw [hu', hv'] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      have h2 : (μ * μ - c) * B u v = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd (sub_eq_zero.1 h3) hne
      · exact h3
  have h2 : ∀ (μ : ℂ) (y : V), μ * μ = c → g (g y - μ • y) = μ • (g y - μ • y) → g y - μ • y = 0 := by
    intro μ y hμ hy
    have μ0 : μ ≠ 0 := by rintro rfl; exact c0 (by simpa using hμ.symm)
    have hU := hell (LinearMap.ker (g - μ • LinearMap.id) ⊓ LinearMap.range (g - μ • LinearMap.id)) ?_ ?_
    · have hxU : g y - μ • y ∈ LinearMap.ker (g - μ • LinearMap.id) ⊓
          LinearMap.range (g - μ • LinearMap.id) := by
        refine ⟨?_, y, by simp⟩
        change _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker, LinearMap.sub_apply, hy]
        simp
      rw [hU] at hxU
      simpa using hxU
    · rintro h hh u ⟨hu, z, hz⟩
      have hu' : g u = μ • u := by simpa [sub_eq_zero] using hu
      refine ⟨?_, h z, ?_⟩
      · have : g (h u) = μ • h u := by rw [← hc h hh, hu', map_smul]
        simp [this]
      · rw [← hz]
        simp [hc h hh]
    · rintro u ⟨hu, -⟩ v ⟨-, z, hz⟩
      have hu' : g u = μ • u := by simpa [sub_eq_zero] using hu
      have h := hg u z
      rw [hu'] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      have h3 : B u (g z) = μ * B u z := by
        apply mul_left_cancel₀ μ0
        linear_combination h - B u z * hμ
      rw [← hz]
      simp [h3]
  by_contra hne
  set R := LinearMap.range (g ∘ₗ g - c • LinearMap.id) with hR
  have hgR : ∀ y ∈ R, g y ∈ R := by
    rintro y ⟨z, rfl⟩
    exact ⟨g z, by simp⟩
  have hnt : Nontrivial R := by
    refine ⟨⟨⟨g (g x) - c • x, x, by simp⟩, 0, ?_⟩⟩
    intro h
    exact hne (sub_eq_zero.1 (congrArg Subtype.val h))
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (g.restrict hgR)
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  have hy1 : g (y : V) = μ • (y : V) := by
    have := congrArg Subtype.val hy.apply_eq_smul
    simpa using this
  have hy0 : (y : V) ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have hμc := h1 μ y hy1 hy0
  obtain ⟨z, hz⟩ := y.2
  have hz' : (y : V) = g (g z + μ • z) - μ • (g z + μ • z) := by
    rw [← hz, ← hμc]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
      map_smul, smul_add, smul_smul]
    abel
  apply hy0
  rw [hz']
  apply h2 μ _ hμc
  rw [← hz']
  exact hy1


lemma trace_invol {n : Type*} [Fintype n] [DecidableEq n] (t : Matrix n n ℂ) (h : t * t = 1) :
    (∃ j : ℕ, j ≤ Fintype.card n ∧ t.trace = 2 * (j : ℂ) - Fintype.card n) ∧
    (t.trace = Fintype.card n → t = 1) := by
  set e : Matrix n n ℂ := (1/2 : ℂ) • (1 - t) with he
  have hid : e * e = e := by
    rw [he, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h, smul_smul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hid' : IsIdempotentElem (Matrix.toLin' e) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hid]
  have htr : t.trace = Fintype.card n - 2 * e.trace := by
    rw [he, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, smul_eq_mul]
    ring
  have h1 : LinearMap.trace ℂ (n → ℂ) (Matrix.toLin' e) = e.trace := Matrix.trace_toLin'_eq e
  have hp : LinearMap.trace ℂ (n → ℂ) (Matrix.toLin' e) =
      (Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ hid').trace
  have hle : Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)) ≤ Fintype.card n := by
    have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' e))
    simpa using this
  refine ⟨⟨Fintype.card n - Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)), Nat.sub_le _ _, ?_⟩, ?_⟩
  · rw [htr, ← h1, hp, Nat.cast_sub hle]
    ring
  · intro h2
    have h3 : e.trace = 0 := by
      rw [htr] at h2
      linear_combination (-1/2 : ℂ) * h2
    have h4 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hid').1 (h1.trans h3)
    have h5 : e = 0 := by simpa using h4
    have h6 : (1/2 : ℂ) • (1 - t) = 0 := by rw [← he]; exact h5
    rcases smul_eq_zero.1 h6 with h7 | h7
    · norm_num at h7
    · exact (sub_eq_zero.1 h7).symm

lemma finite_invol {n : Type*} [Fintype n] [DecidableEq n] (T : Set (Matrix n n ℂ))
    (h1 : ∀ t ∈ T, t * t = 1) (h2 : ∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) : T.Finite := by
  obtain ⟨F, hF, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) T).1
    (IsNoetherian.noetherian _)
  let f : Matrix n n ℂ → (F → ℂ) := fun t i => (t * (i : Matrix n n ℂ)).trace
  let K : Set ℂ := (fun j : ℕ => 2 * (j : ℂ) - Fintype.card n) '' (Set.Iic (Fintype.card n))
  have hK : K.Finite := (Set.finite_Iic _).image _
  have hfin : (Set.pi Set.univ (fun _ : F => K)).Finite := Set.Finite.pi' (fun _ => hK) |>.subset (by
    intro x hx i; exact hx i (Set.mem_univ i))
  apply Set.Finite.of_finite_image (f := f)
  · apply hfin.subset
    rintro _ ⟨t, ht, rfl⟩ i -
    obtain ⟨j, hj, hj'⟩ := (trace_invol _ (h1 _ (h2 t ht i (hF i.2)))).1
    exact ⟨j, hj, hj'.symm⟩
  · intro s hs t ht hst
    have h3 : ∀ x ∈ Submodule.span ℂ T, (s * x).trace = (t * x).trace := by
      intro x hx
      rw [hspan] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact congrFun hst ⟨x, hx⟩
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hx, hy]
      | smul a x _ hx => rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hx]
    have h4 := h3 t (Submodule.subset_span ht)
    rw [h1 t ht, Matrix.trace_one] at h4
    have h5 := (trace_invol _ (h1 _ (h2 s hs t ht))).2 h4
    calc s = s * (t * t) := by rw [h1 t ht, Matrix.mul_one]
      _ = t := by rw [← Matrix.mul_assoc, h5, Matrix.one_mul]


lemma cliff_scalar {V : Type*} [AddCommGroup V] [Module ℂ V] (Q : QuadraticForm ℂ V) {I : Type*} [DecidableEq I]
    (e : I → V) (h1 : ∀ i, Q (e i) = 1) (h2 : ∀ i j, i ≠ j → QuadraticMap.polar Q (e i) (e j) = 0)
    (s : Finset I) : ∀ x ∈ Algebra.adjoin ℂ ((fun i => ι Q (e i)) '' (s : Set I)), involute x = x →
      (∀ i, ι Q (e i) * x = x * ι Q (e i)) → x ∈ (⊥ : Subalgebra ℂ (CliffordAlgebra Q)) := by
  induction s using Finset.induction_on with
  | empty => intro x hx _ _; simpa using hx
  | insert j s hj ih =>
    intro x hx hinv hcom
    set A := Algebra.adjoin ℂ ((fun i => ι Q (e i)) '' (s : Set I)) with hA
    have hee : ι Q (e j) * ι Q (e j) = 1 := by rw [ι_sq_scalar, h1, map_one]
    have hinvA : ∀ a ∈ A, involute a ∈ A := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, hi, rfl⟩ := ha
        simp only [involute_ι]
        exact A.neg_mem (Algebra.subset_adjoin ⟨i, hi, rfl⟩)
      | algebraMap r => rw [AlgHom.commutes]; exact A.algebraMap_mem r
      | add a b _ _ ha hb => rw [map_add]; exact A.add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact A.mul_mem ha hb
    have hsw : ∀ a ∈ A, a * ι Q (e j) = ι Q (e j) * involute a := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, hi, rfl⟩ := ha
        have hij : i ≠ j := by rintro rfl; exact hj (by simpa using hi)
        have h3 := ι_mul_ι_add_swap (Q := Q) (e i) (e j)
        rw [h2 i j hij, map_zero] at h3
        simp only [involute_ι, mul_neg]
        exact eq_neg_of_add_eq_zero_left h3
      | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
      | add a b _ _ ha hb => rw [map_add, add_mul, mul_add, ha, hb]
      | mul a b _ _ ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    have hdec : ∃ a ∈ A, ∃ b ∈ A, x = a + ι Q (e j) * b := by
      clear hinv hcom
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        rw [Finset.coe_insert, Set.mem_insert_iff] at hi
        rcases hi with rfl | hi
        · exact ⟨0, A.zero_mem, 1, A.one_mem, by simp⟩
        · exact ⟨_, Algebra.subset_adjoin ⟨i, hi, rfl⟩, 0, A.zero_mem, by simp⟩
      | algebraMap r => exact ⟨_, A.algebraMap_mem r, 0, A.zero_mem, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        obtain ⟨c, hc, d, hd, rfl⟩ := hy
        exact ⟨a + c, A.add_mem ha hc, b + d, A.add_mem hb hd, by rw [mul_add]; abel⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        obtain ⟨c, hc, d, hd, rfl⟩ := hy
        refine ⟨a * c + involute b * d, A.add_mem (A.mul_mem ha hc) (A.mul_mem (hinvA b hb) hd),
          involute a * d + b * c, A.add_mem (A.mul_mem (hinvA a ha) hd) (A.mul_mem hb hc), ?_⟩
        have e1 : a * (ι Q (e j) * d) = ι Q (e j) * (involute a * d) := by
          rw [← mul_assoc, hsw a ha, mul_assoc]
        have e2 : ι Q (e j) * b * (ι Q (e j) * d) = involute b * d := by
          calc ι Q (e j) * b * (ι Q (e j) * d) = ι Q (e j) * (b * ι Q (e j)) * d := by noncomm_ring
            _ = (ι Q (e j) * ι Q (e j)) * (involute b * d) := by rw [hsw b hb]; noncomm_ring
            _ = involute b * d := by rw [hee, one_mul]
        rw [add_mul, mul_add, mul_add, e1, e2, mul_add]
        rw [mul_assoc (ι Q (e j)) b c]
        abel
    obtain ⟨a, ha, b, hb, hab⟩ := hdec
    have h3 : x = involute a + ι Q (e j) * involute b := by
      have h4 : x = ι Q (e j) * (x * ι Q (e j)) := by rw [← hcom j, ← mul_assoc, hee, one_mul]
      rw [h4, hab, add_mul, mul_assoc, hsw a ha, hsw b hb, mul_add, ← mul_assoc, hee, one_mul]
      congr 1
      rw [← mul_assoc, ← mul_assoc, hee, one_mul]
    have h5 : x = involute a - ι Q (e j) * involute b := by
      have h6 := hinv
      rw [hab] at h6
      rw [map_add, map_mul, involute_ι, ← hab] at h6
      rw [← h6]; noncomm_ring
    have h7 : x = involute a := by
      have h8 : (2 : ℂ) • x = (2 : ℂ) • involute a := by
        rw [two_smul, two_smul]
        nth_rewrite 1 [h3]
        rw [h5]; abel
      exact smul_right_injective _ (two_ne_zero) h8
    exact ih x (by rw [h7]; exact hinvA a ha) hinv hcom


abbrev ssq (N : ℕ) : QuadraticForm ℂ (Fin N → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : Fin N => (1 : ℂ))

lemma sq_apply (N : ℕ) (v : Fin N → ℂ) : ssq N v = v ⬝ᵥ v := by
  simp [ssq, QuadraticMap.weightedSumSquares_apply, dotProduct]

lemma sq_polar (N : ℕ) (u v : Fin N → ℂ) : QuadraticMap.polar (ssq N) u v = 2 * (u ⬝ᵥ v) := by
  unfold QuadraticMap.polar
  rw [sq_apply, sq_apply, sq_apply, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  ring

lemma dot_symm {N : ℕ} (t : Matrix (Fin N) (Fin N) ℂ) (hs : tᵀ = t) (v w : Fin N → ℂ) :
    (t *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (t *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]

lemma exists_neg_vec {N : ℕ} (t : Matrix (Fin N) (Fin N) ℂ) (h : t * t = 1) (hs : tᵀ = t) (hne : t ≠ 1) :
    ∃ u : Fin N → ℂ, u ⬝ᵥ u = -1 ∧ t *ᵥ u = -u := by
  by_contra hcon
  push Not at hcon
  have htt : ∀ v, t *ᵥ (t *ᵥ v) = v := by intro v; rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h0 : ∀ u : Fin N → ℂ, t *ᵥ u = -u → u ⬝ᵥ u = 0 := by
    intro u hu
    by_contra hu0
    obtain ⟨s, hs'⟩ := IsAlgClosed.exists_eq_mul_self (-(u ⬝ᵥ u)⁻¹)
    apply hcon (s • u)
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hs']
      field_simp
    · rw [Matrix.mulVec_smul, hu, smul_neg]
  have h1 : ∀ u w : Fin N → ℂ, t *ᵥ u = -u → t *ᵥ w = -w → u ⬝ᵥ w = 0 := by
    intro u w hu hw
    have h2 := h0 (u + w) (by rw [Matrix.mulVec_add, hu, hw]; abel)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h0 u hu, h0 w hw, dotProduct_comm w u] at h2
    linear_combination (1/2 : ℂ) * h2
  have h3 : ∀ v, t *ᵥ (v - t *ᵥ v) = -(v - t *ᵥ v) := by
    intro v; rw [Matrix.mulVec_sub, htt]; abel
  apply hne
  have h4 : ∀ v, t *ᵥ v = v := by
    intro v
    have h5 : v - t *ᵥ v = 0 := by
      apply dotProduct_eq_zero _
      intro w
      have h6 := h1 _ _ (h3 v) (h3 w)
      have h7 : (v - t *ᵥ v) ⬝ᵥ (w + t *ᵥ w) = 0 := by
        rw [sub_dotProduct, dotProduct_add, dotProduct_add, dot_symm t hs v (t *ᵥ w), htt, dot_symm t hs v w]
        ring
      rw [dotProduct_sub] at h6
      rw [dotProduct_add] at h7
      linear_combination (1/2 : ℂ) * h6 + (1/2 : ℂ) * h7
    exact (sub_eq_zero.1 h5).symm
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [h4, Matrix.one_mulVec]

noncomputable def rfn {N : ℕ} (u : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := 1 + (2 : ℂ) • vecMulVec u u

lemma rfn_mulVec {N : ℕ} (u v : Fin N → ℂ) : rfn u *ᵥ v = v + (2 * (u ⬝ᵥ v)) • u := by
  rw [rfn, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp
  ring

lemma rfn_transpose {N : ℕ} (u : Fin N → ℂ) : (rfn u)ᵀ = rfn u := by
  rw [rfn, transpose_add, transpose_one, transpose_smul, transpose_vecMulVec]

lemma ext_mulVec {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B := by
  apply Matrix.ext_of_mulVec_single
  intro i
  exact h _

lemma rfn_sq {N : ℕ} (u : Fin N → ℂ) (hu : u ⬝ᵥ u = -1) : rfn u * rfn u = 1 := by
  apply ext_mulVec
  intro v
  rw [← Matrix.mulVec_mulVec, rfn_mulVec u v, rfn_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, hu]
  ext i
  simp
  ring

lemma rfn_det {N : ℕ} (u : Fin N → ℂ) (hu : u ⬝ᵥ u = -1) : (rfn u).det = -1 := by
  have h : rfn u = 1 + replicateCol Unit ((2 : ℂ) • u) * replicateRow Unit u := by
    rw [rfn]
    congr 1
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]
    try ring
  rw [h, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu]
  norm_num

lemma iota_pin {N : ℕ} (u : Fin N → ℂ) (hu : u ⬝ᵥ u = -1) : ι (ssq N) u ∈ pinGroup (ssq N) := by
  have h1 : ι (ssq N) u * ι (ssq N) u = -1 := by rw [ι_sq_scalar, sq_apply, hu, map_neg, map_one]
  have h2 : star (ι (ssq N) u) * ι (ssq N) u = 1 := by rw [star_ι, neg_mul, h1, neg_neg]
  have h3 : ι (ssq N) u * star (ι (ssq N) u) = 1 := by rw [star_ι, mul_neg, h1, neg_neg]
  rw [pinGroup.mem_iff]
  refine ⟨⟨⟨ι (ssq N) u, star (ι (ssq N) u), h3, h2⟩, Subgroup.subset_closure ⟨u, rfl⟩, rfl⟩, ?_⟩
  exact ⟨h2, h3⟩

lemma iota_act {N : ℕ} (u v : Fin N → ℂ) (hu : u ⬝ᵥ u = -1) :
    ι (ssq N) u * ι (ssq N) v * star (ι (ssq N) u) = -ι (ssq N) (rfn u *ᵥ v) := by
  have h1 : ι (ssq N) u * ι (ssq N) u = -1 := by rw [ι_sq_scalar, sq_apply, hu, map_neg, map_one]
  have h2 := ι_mul_ι_add_swap (Q := ssq N) v u
  rw [sq_polar, dotProduct_comm] at h2
  have h3 : ι (ssq N) v * ι (ssq N) u = algebraMap ℂ _ (2 * (u ⬝ᵥ v)) - ι (ssq N) u * ι (ssq N) v := by
    rw [← h2]; abel
  rw [star_ι, mul_neg, mul_assoc, h3, mul_sub, ← mul_assoc, h1, rfn_mulVec, map_add, map_smul,
    ← Algebra.commutes, ← Algebra.smul_def]
  noncomm_ring

lemma lift_invol {N : ℕ} (d : ℕ) : ∀ t : Matrix (Fin N) (Fin N) ℂ, t * t = 1 → tᵀ = t →
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' t + LinearMap.id)) = d →
    ∃ p : ℕ, ∃ x ∈ pinGroup (ssq N), x ∈ evenOdd (ssq N) (p : ZMod 2) ∧ t.det = (-1) ^ p ∧
      ∀ v, x * ι (ssq N) v * star x = ((-1 : ℂ) ^ p) • ι (ssq N) (t *ᵥ v) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t ht hs hd
    by_cases h1 : t = 1
    · refine ⟨0, 1, (pinGroup (ssq N)).one_mem, ?_, by simp [h1], by intro v; simp [h1]⟩
      rw [Nat.cast_zero]
      exact (CliffordAlgebra.even (ssq N)).one_mem
    · obtain ⟨u, hu, htu⟩ := exists_neg_vec t ht hs h1
      have hact : ∀ v, (rfn u * t) *ᵥ v = t *ᵥ v - (2 * (u ⬝ᵥ v)) • u := by
        intro v
        rw [← Matrix.mulVec_mulVec, rfn_mulVec, ← dot_symm t hs, htu, neg_dotProduct]
        ext i; simp; ring
      have hcomm : rfn u * t = t * rfn u := by
        apply ext_mulVec
        intro v
        rw [hact, ← Matrix.mulVec_mulVec, rfn_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, htu]
        ext i; simp; ring
      have hr := rfn_sq u hu
      have ht2 : (rfn u * t) * (rfn u * t) = 1 := by
        calc (rfn u * t) * (rfn u * t) = (t * rfn u) * (rfn u * t) := by rw [hcomm]
          _ = t * (rfn u * rfn u) * t := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hr, Matrix.mul_one, ht]
      have hs2 : (rfn u * t)ᵀ = rfn u * t := by
        rw [transpose_mul, hs, rfn_transpose, hcomm]
      have hlt : LinearMap.ker (Matrix.toLin' (rfn u * t) + LinearMap.id) <
          LinearMap.ker (Matrix.toLin' t + LinearMap.id) := by
        rw [SetLike.lt_iff_le_and_exists]
        constructor
        · intro v hv
          have hv' : (rfn u * t) *ᵥ v + v = 0 := by simpa using hv
          rw [hact] at hv'
          have h5 : u ⬝ᵥ v = 0 := by
            have h6 := congrArg (fun z => u ⬝ᵥ z) hv'
            simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, hu, dotProduct_zero, smul_eq_mul] at h6
            rw [← dot_symm t hs, htu, neg_dotProduct] at h6
            linear_combination (1/2 : ℂ) * h6
          rw [h5] at hv'
          have h7 : t *ᵥ v + v = 0 := by simpa using hv'
          simpa using h7
        · refine ⟨u, by simp [htu], ?_⟩
          intro hv
          have hv' : (rfn u * t) *ᵥ u + u = 0 := by simpa using hv
          rw [hact, htu, hu] at hv'
          have h6 := congrArg (fun z => u ⬝ᵥ z) hv'
          simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, hu, dotProduct_zero, smul_eq_mul,
            dotProduct_neg] at h6
          norm_num at h6
      obtain ⟨p, x, hx, hxe, hdet, hxv⟩ := ih _ (by rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt hlt)
        (rfn u * t) ht2 hs2 rfl
      refine ⟨p + 1, ι (ssq N) u * x, (pinGroup (ssq N)).mul_mem (iota_pin u hu) hx, ?_, ?_, ?_⟩
      · have := SetLike.GradedMul.mul_mem (A := evenOdd (ssq N)) (ι_mem_evenOdd_one (ssq N) u) hxe
        rw [add_comm] at this
        exact_mod_cast this
      · have h5 : t.det = (rfn u).det * (rfn u * t).det := by
          rw [← det_mul, ← Matrix.mul_assoc, hr, Matrix.one_mul]
        rw [h5, hdet, rfn_det u hu, pow_succ]; ring
      · intro v
        rw [star_mul]
        calc ι (ssq N) u * x * ι (ssq N) v * (star x * star (ι (ssq N) u))
            = ι (ssq N) u * (x * ι (ssq N) v * star x) * star (ι (ssq N) u) := by noncomm_ring
          _ = ((-1 : ℂ) ^ p) • (ι (ssq N) u * ι (ssq N) ((rfn u * t) *ᵥ v) * star (ι (ssq N) u)) := by
              rw [hxv, mul_smul_comm, smul_mul_assoc]
          _ = ((-1 : ℂ) ^ (p + 1)) • ι (ssq N) (t *ᵥ v) := by
              rw [iota_act u _ hu, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hr, Matrix.one_mul, pow_succ,
                mul_neg_one, neg_smul, smul_neg]

lemma lift_spin {N : ℕ} (t : Matrix (Fin N) (Fin N) ℂ) (h : t * t = 1) (hs : tᵀ = t) (hdet : t.det = 1) :
    ∃ x ∈ spinGroup (ssq N), ∀ v, x * ι (ssq N) v * star x = ι (ssq N) (t *ᵥ v) := by
  obtain ⟨p, x, hx, hxe, hd, hv⟩ := lift_invol _ t h hs rfl
  rw [hdet] at hd
  have hp : Even p := by
    rcases Nat.even_or_odd p with hp | hp
    · exact hp
    · rw [hp.neg_one_pow] at hd; norm_num at hd
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · have hp0 : (p : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 hp
    rw [hp0] at hxe
    exact hxe
  · intro v; rw [hv, hp.neg_one_pow, one_smul]

lemma ker_spin {N : ℕ} (x : CliffordAlgebra (ssq N)) (hx : x ∈ spinGroup (ssq N))
    (h : ∀ v, x * ι (ssq N) v * star x = ι (ssq N) v) : x = 1 ∨ x = -1 := by
  have h1 : star x * x = 1 := spinGroup.star_mul_self_of_mem hx
  have hb : x ∈ (⊥ : Subalgebra ℂ (CliffordAlgebra (ssq N))) := by
    apply cliff_scalar (ssq N) (fun i : Fin N => Pi.single i (1 : ℂ)) ?_ ?_ Finset.univ x ?_
      (spinGroup.involute_eq hx) ?_
    · intro i; rw [sq_apply]; simp
    · intro i j hij; rw [sq_polar]; simp [hij]
    · have htop : Algebra.adjoin ℂ ((fun i : Fin N => ι (ssq N) (Pi.single i (1 : ℂ))) ''
          ((Finset.univ : Finset (Fin N)) : Set (Fin N))) = ⊤ := by
        rw [eq_top_iff, ← adjoin_range_ι, Algebra.adjoin_le_iff]
        rintro _ ⟨v, rfl⟩
        have hv : v = ∑ i, v i • (Pi.single i (1 : ℂ) : Fin N → ℂ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]
        apply Subalgebra.sum_mem
        intro i _
        rw [map_smul]
        apply Subalgebra.smul_mem
        exact Algebra.subset_adjoin ⟨i, by simp, rfl⟩
      rw [htop]; trivial
    · intro i
      have h2 := h (Pi.single i 1)
      calc ι (ssq N) (Pi.single i 1) * x = x * ι (ssq N) (Pi.single i 1) * (star x * x) := by
            rw [← mul_assoc, h2]
        _ = _ := by rw [h1, mul_one]
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hb
  rw [star_algebraMap, ← map_mul, ← map_one (algebraMap ℂ (CliffordAlgebra (ssq N)))] at h1
  have h3 := (algebraMap ℂ (CliffordAlgebra (ssq N))).injective h1
  rcases mul_self_eq_one_iff.1 h3 with h4 | h4
  · left; rw [h4, map_one]
  · right; rw [h4, map_neg, map_one]

lemma central_orth {N : ℕ} (t : Matrix (Fin N) (Fin N) ℂ) (h : t * t = 1) (hs : tᵀ = t)
    (hc : ∀ p q : Fin N → ℂ, p ⬝ᵥ p = -1 → q ⬝ᵥ q = -1 → t * (rfn p * rfn q) = rfn p * rfn q * t) :
    t = 1 ∨ t = -1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, htv⟩ := exists_neg_vec t h hs hcon.1
  obtain ⟨u, hu, htu'⟩ := exists_neg_vec (-t) (by simpa using h) (by rw [transpose_neg, hs])
    (by intro h2; exact hcon.2 (by rw [← h2, neg_neg]))
  have htu : t *ᵥ u = u := by
    rw [Matrix.neg_mulVec] at htu'
    exact neg_injective htu'
  have huv : u ⬝ᵥ v = 0 := by
    have h2 := dot_symm t hs u v
    rw [htu, htv, dotProduct_neg] at h2
    linear_combination (1/2 : ℂ) * h2
  obtain ⟨s, hs'⟩ := IsAlgClosed.exists_eq_mul_self (1/2 : ℂ)
  have hw : (s • (u + v)) ⬝ᵥ (s • (u + v)) = -1 := by
    rw [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add, hu, hv, huv,
      dotProduct_comm v u, huv, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hs']
    norm_num
  have h3 := hc u (s • (u + v)) hu hw
  have hru : t * rfn u = rfn u * t := by
    apply ext_mulVec
    intro z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rfn_mulVec, rfn_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, htu, ← dot_symm t hs, htu]
  have h4 : t * rfn (s • (u + v)) = rfn (s • (u + v)) * t := by
    have h5 : rfn u * (t * rfn (s • (u + v))) = rfn u * (rfn (s • (u + v)) * t) := by
      rw [← Matrix.mul_assoc, ← hru, Matrix.mul_assoc, h3, Matrix.mul_assoc]
    have h6 := congrArg (fun z => rfn u * z) h5
    simpa only [← Matrix.mul_assoc, rfn_sq u hu, Matrix.one_mul] using h6
  have h5 := congrArg (fun z => z *ᵥ (s • (u + v))) h4
  simp only [← Matrix.mulVec_mulVec] at h5
  have h7 : (s • (u + v)) ⬝ᵥ (t *ᵥ (s • (u + v))) = 0 := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, htu, htv, smul_dotProduct, dotProduct_smul, add_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_neg, dotProduct_neg, hu, hv, huv, dotProduct_comm v u, huv]
    simp
  generalize s • (u + v) = w at hw h5 h7
  rw [rfn_mulVec, rfn_mulVec, hw, h7, Matrix.mulVec_add, Matrix.mulVec_smul] at h5
  have h8 : t *ᵥ w = 0 := by
    have h9 : (2 : ℂ) • (t *ᵥ w) = 0 := by
      ext i
      have := congrFun h5 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linear_combination (-1 : ℂ) * this
    exact (smul_eq_zero.1 h9).resolve_left two_ne_zero
  have h10 : w = 0 := by
    have := congrArg (fun z => t *ᵥ z) h8
    simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.mulVec_zero] using this
  rw [h10] at hw
  simp at hw

/-- scalar matrices -/
noncomputable def scal (ι : Type) [Fintype ι] [DecidableEq ι] : ℂˣ →* GL ι ℂ :=
  Units.map (algebraMap ℂ (Matrix ι ι ℂ)).toMonoidHom

lemma scal_val {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℂˣ) :
    ((scal ι a : GL ι ℂ) : Matrix ι ι ℂ) = (a : ℂ) • 1 := by
  change algebraMap ℂ (Matrix ι ι ℂ) a = _
  rw [Algebra.algebraMap_eq_smul_one]

lemma scal_comm {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℂˣ) (g : GL ι ℂ) : g * scal ι a = scal ι a * g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scal_val, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]

lemma group_part {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G H T : Subgroup (GL ι ℂ))
    (hT : T ≤ cent G H) (hfin : Finite T)
    (h1 : ∀ t ∈ T, t * t = 1) (hneg : scal ι (-1) ∈ T) (hscal : ∀ a : ℂˣ, scal ι a ∈ cent G H)
    (hdec : ∀ g ∈ cent G H, ∃ a : ℂˣ, ∃ t ∈ T, g = scal ι a * t)
    (hcen : ∀ z ∈ cent G H, (∀ g ∈ G, g * z = z * g) → ∃ a : ℂˣ, z = scal ι a) :
    (Finite (CompGroup G H) ∧ ∀ x : CompGroup G H, x * x = 1) ∧
      Nat.card T = 2 * Nat.card (CompGroup G H) := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  set C : Subgroup (cent G H) := (scal ι).range.subgroupOf (cent G H) with hC
  have memC : ∀ g : cent G H, g ∈ C ↔ ∃ a, scal ι a = g := by
    intro g; rw [hC, Subgroup.mem_subgroupOf]; exact Iff.rfl
  have hCcl : IsClosed (C : Set (cent G H)) := by
    have hcont : Continuous fun g : cent G H => ((g : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp continuous_subtype_val
    have hset : (C : Set (cent G H)) = {g : cent G H | ((g : GL ι ℂ) : Matrix ι ι ℂ) =
        (((g : GL ι ℂ) : Matrix ι ι ℂ) i0 i0) • 1} := by
      ext g
      rw [SetLike.mem_coe, memC, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha⟩
        rw [← ha, scal_val]
        simp
      · intro hg
        have hne : ((g : GL ι ℂ) : Matrix ι ι ℂ) i0 i0 ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hg
          exact (g : GL ι ℂ).ne_zero hg
        refine ⟨Units.mk0 _ hne, Units.ext ?_⟩
        rw [scal_val, Units.val_mk0]
        exact hg.symm
    rw [hset]
    refine isClosed_eq hcont ?_
    exact ((continuous_apply_apply i0 i0).comp hcont).smul continuous_const
  let q : T → cent G H ⧸ C := fun t => QuotientGroup.mk ⟨t, hT t.2⟩
  have hCn : ∀ g : cent G H, ∀ z ∈ C, g * z = z * g := by
    intro g z hz
    obtain ⟨a, ha⟩ := (memC z).1 hz
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← ha]
    exact scal_comm a (g : GL ι ℂ)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, t, ht, hg⟩ := hdec g g.2
    refine ⟨⟨t, ht⟩, ?_⟩
    apply QuotientGroup.eq.2
    rw [memC]
    refine ⟨a, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hg, ← scal_comm]
    change scal ι a = t⁻¹ * (t * scal ι a)
    rw [inv_mul_cancel_left]
  have : Finite (cent G H ⧸ C) := Finite.of_surjective q hq
  have : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hCop : IsOpen (C : Set (cent G H)) := C.isOpen_of_isClosed_of_finiteIndex hCcl
  have hZ : centZero G H = C := by
    apply le_antisymm
    · apply sup_le
      · intro g hg
        exact (IsClopen.connectedComponent_subset ⟨hCcl, hCop⟩ C.one_mem) hg
      · intro z hz
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hz
        obtain ⟨y, hy, hyz⟩ := hz
        obtain ⟨a, ha⟩ := hcen z z.2 (by
          intro g hg
          have := congrArg G.subtype (Subgroup.mem_center_iff.1 hy ⟨g, hg⟩)
          rw [← hyz]; exact this)
        exact (memC z).2 ⟨a, ha.symm⟩
    · refine le_trans ?_ le_sup_right
      intro z hz
      obtain ⟨a, ha⟩ := (memC z).1 hz
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
      refine ⟨⟨z, z.2.1⟩, ?_, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      change (g : GL ι ℂ) * (z : GL ι ℂ) = z * g
      rw [← ha]; exact scal_comm a (g : GL ι ℂ)
  let f : T →* CompGroup G H := (QuotientGroup.mk' (centZero G H)).comp (Subgroup.inclusion hT)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, t, ht, hg⟩ := hdec g g.2
    refine ⟨⟨t, ht⟩, ?_⟩
    apply QuotientGroup.eq.2
    rw [hZ, memC]
    refine ⟨a, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hg, ← scal_comm]
    change scal ι a = t⁻¹ * (t * scal ι a)
    rw [inv_mul_cancel_left]
  have hker : Nat.card f.ker = 2 := by
    rw [Nat.card_eq_two_iff]
    have hmem : ∀ t : T, t ∈ f.ker ↔ ∃ a, scal ι a = t := by
      intro t
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk (Subgroup.inclusion hT t) : CompGroup G H) = 1 ↔ _
      rw [QuotientGroup.eq_one_iff, hZ, memC]
      exact Iff.rfl
    refine ⟨1, ⟨⟨scal ι (-1), hneg⟩, (hmem _).2 ⟨-1, rfl⟩⟩, ?_, ?_⟩
    · intro h
      have h2 : (1 : GL ι ℂ) = scal ι (-1) := congrArg (fun z : f.ker => ((z : T) : GL ι ℂ)) h
      have h3 := congrFun (congrFun (congrArg (fun z : GL ι ℂ => (z : Matrix ι ι ℂ)) h2) i0) i0
      simp only [scal_val] at h3
      simp at h3
      norm_num at h3
    · rw [Set.eq_univ_iff_forall]
      intro z
      obtain ⟨a, ha⟩ := (hmem z).1 z.2
      have h2 := h1 z z.1.2
      rw [← ha, ← map_mul] at h2
      have h3 := congrFun (congrFun (congrArg (fun z : GL ι ℂ => (z : Matrix ι ι ℂ)) h2) i0) i0
      simp only [scal_val, Units.val_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Units.val_mul] at h3
      rcases mul_self_eq_one_iff.1 h3 with h4 | h4
      · left
        apply Subtype.ext; apply Subtype.ext
        rw [← ha, Units.ext (u := a) (v := 1) h4, map_one]; rfl
      · right
        apply Subtype.ext; apply Subtype.ext
        rw [← ha, Units.ext (u := a) (v := -1) (by rw [h4]; simp)]
  refine ⟨⟨Finite.of_surjective f hf, ?_⟩, ?_⟩
  · intro x
    obtain ⟨t, rfl⟩ := hf x
    rw [← map_mul]
    have : t * t = 1 := Subtype.ext (h1 t t.2)
    rw [this, map_one]
  · rw [← Subgroup.card_mul_index f.ker, hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hf,
      Nat.card_congr (Subgroup.topEquiv (G := CompGroup G H)).toEquiv]

lemma card_cc (X : Type*) [TopologicalSpace X] [T1Space X] [Finite X] :
    Nat.card (ConnectedComponents X) = Nat.card X := by
  symm
  apply Nat.card_eq_of_bijective (fun x : X => (x : ConnectedComponents X))
  refine ⟨?_, ConnectedComponents.surjective_coe⟩
  intro x y h
  have h2 := ConnectedComponents.coe_eq_coe.1 h
  rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h2
  exact Set.singleton_injective h2

lemma cliff_t2 (k : ℕ) : T2Space (CliffordAlgebra (sumSq k)) := by
  have : IsModuleTopology ℂ (CliffordAlgebra (sumSq k)) := ⟨rfl⟩
  constructor
  intro x y hxy
  have : ∃ f : CliffordAlgebra (sumSq k) →ₗ[ℂ] ℂ, f x ≠ f y := by
    by_contra hcon
    push Not at hcon
    apply hxy
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℂ (x - y)).1
    intro f
    rw [map_sub, hcon f, sub_self]
  obtain ⟨f, hf⟩ := this
  exact separated_by_continuous (IsModuleTopology.continuous_of_linearMap f) hf

lemma exists_root (c : ℂˣ) : ∃ a : ℂˣ, a * a = c := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (c : ℂ)
  have hs0 : s ≠ 0 := by rintro rfl; exact c.ne_zero (by rw [hs, mul_zero])
  exact ⟨Units.mk0 s hs0, Units.ext (by rw [Units.val_mul, Units.val_mk0, ← hs])⟩

lemma sim_sq {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ) (H : Subgroup (GL ι ℂ)) (hell : Elliptic J H)
    (g : GL ι ℂ) (hg : g ∈ Subgroup.centralizer (H : Set (GL ι ℂ))) (c : ℂˣ)
    (hc : (g : Matrix ι ι ℂ)ᵀ * J * (g : Matrix ι ι ℂ) = (c : ℂ) • J) :
    (g : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ) = (c : ℂ) • 1 := by
  have key := sq_eq (Matrix.toLinearMap₂' ℂ J) ((fun h : GL ι ℂ => Matrix.toLin' (h : Matrix ι ι ℂ)) '' (H : Set (GL ι ℂ)))
    (by
      intro U h1 h2
      apply hell U
      · intro h hh u hu
        have := h1 _ ⟨h, hh, rfl⟩ u hu
        simpa using this
      · intro u hu v hv
        have := h2 u hu v hv
        rwa [Matrix.toLinearMap₂'_apply'] at this)
    (Matrix.toLin' (g : Matrix ι ι ℂ))
    (by
      rintro _ ⟨h, hh, rfl⟩ v
      have h1 := Subgroup.mem_centralizer_iff.1 hg h hh
      have h2 : (h : Matrix ι ι ℂ) * g = g * h := by
        rw [← Units.val_mul, h1, Units.val_mul]
      simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h2])
    (c : ℂ) c.ne_zero
    (by
      intro x y
      simp only [Matrix.toLinearMap₂'_apply', Matrix.toLin'_apply]
      have h1 : ((g : Matrix ι ι ℂ) *ᵥ x) ⬝ᵥ (J *ᵥ ((g : Matrix ι ι ℂ) *ᵥ y)) =
          x ⬝ᵥ (((g : Matrix ι ι ℂ)ᵀ * J * (g : Matrix ι ι ℂ)) *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec x, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
          ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
      rw [h1, hc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul])
  apply ext_mulVec
  intro v
  have h1 := key v
  simp only [Matrix.toLin'_apply] at h1
  rw [← Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma finite_T {ι : Type} [Fintype ι] [DecidableEq ι] (T : Subgroup (GL ι ℂ)) (h : ∀ t ∈ T, t * t = 1) : Finite T := by
  have h1 : ((fun t : GL ι ℂ => (t : Matrix ι ι ℂ)) '' (T : Set (GL ι ℂ))).Finite := by
    apply finite_invol
    · rintro _ ⟨t, ht, rfl⟩
      change (t : Matrix ι ι ℂ) * t = 1
      rw [← Units.val_mul, h t ht, Units.val_one]
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      exact ⟨s * t, T.mul_mem hs ht, rfl⟩
  exact (h1.of_finite_image (Units.val_injective.injOn)).to_subtype

/-- the matrix of a symplectic transvection -/
noncomputable def tvec {m : ℕ} (w : Fin m ⊕ Fin m → ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  1 + vecMulVec w (Matrix.J (Fin m) ℂ *ᵥ w)

/-- the inverse of a symplectic transvection -/
noncomputable def tvecInv {m : ℕ} (w : Fin m ⊕ Fin m → ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  1 - vecMulVec w (Matrix.J (Fin m) ℂ *ᵥ w)

lemma J_skew {m : ℕ} (x y : Fin m ⊕ Fin m → ℂ) :
    x ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ y) = -(y ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ x)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.J_transpose, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm]

lemma J_self {m : ℕ} (x : Fin m ⊕ Fin m → ℂ) : x ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ x) = 0 := by
  have h := J_skew x x
  linear_combination (1/2 : ℂ) * h

lemma tvec_mulVec {m : ℕ} (w x : Fin m ⊕ Fin m → ℂ) :
    tvec w *ᵥ x = x + (x ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ w)) • w := by
  rw [tvec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm]
  ext i; simp [mul_comm]

lemma tvecInv_mulVec {m : ℕ} (w x : Fin m ⊕ Fin m → ℂ) :
    tvecInv w *ᵥ x = x - (x ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ w)) • w := by
  rw [tvecInv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm]
  ext i; simp [mul_comm]

/-- a symplectic transvection as an invertible matrix -/
noncomputable def tvecU {m : ℕ} (w : Fin m ⊕ Fin m → ℂ) : GL (Fin m ⊕ Fin m) ℂ where
  val := tvec w
  inv := tvecInv w
  val_inv := by
    apply ext_mulVec
    intro x
    rw [← Matrix.mulVec_mulVec, tvec_mulVec, tvecInv_mulVec, sub_dotProduct, smul_dotProduct, J_self, smul_zero,
      sub_zero, Matrix.one_mulVec, sub_add_cancel]
  inv_val := by
    apply ext_mulVec
    intro x
    rw [← Matrix.mulVec_mulVec, tvecInv_mulVec, tvec_mulVec, add_dotProduct, smul_dotProduct, J_self, smul_zero,
      add_zero, Matrix.one_mulVec, add_sub_cancel_right]

lemma ext_bilin {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (h : ∀ x y : ι → ℂ, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y)) : A = B := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa using this

lemma tvecU_mem {m : ℕ} (w : Fin m ⊕ Fin m → ℂ) : tvecU w ∈ GSp m := by
  refine ⟨1, ?_⟩
  change (tvec w)ᵀ * Matrix.J (Fin m) ℂ * tvec w = _
  rw [Units.val_one, one_smul]
  apply ext_bilin
  intro x y
  have h1 : x ⬝ᵥ (((tvec w)ᵀ * Matrix.J (Fin m) ℂ * tvec w) *ᵥ y) =
      (tvec w *ᵥ x) ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ (tvec w *ᵥ y)) := by
    rw [Matrix.dotProduct_mulVec x, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
  rw [h1, tvec_mulVec, tvec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, J_self, J_skew w y]
  simp only [smul_eq_mul]
  ring

lemma central_symp {m : ℕ} (t : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) (h : t * t = 1)
    (hc : ∀ w, tvec w * t = t * tvec w) : t = 1 ∨ t = -1 := by
  by_contra hcon
  push Not at hcon
  have htt : ∀ v, t *ᵥ (t *ᵥ v) = v := by intro v; rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  obtain ⟨v, hv, htv⟩ : ∃ v, v ≠ 0 ∧ t *ᵥ v = -v := by
    by_contra h1
    push Not at h1
    apply hcon.1
    apply ext_mulVec
    intro x
    by_contra hx
    apply h1 (x - t *ᵥ x)
    · intro h2; apply hx; rw [Matrix.one_mulVec]; exact (sub_eq_zero.1 h2).symm
    · rw [Matrix.mulVec_sub, htt]; abel
  obtain ⟨u, hu, htu⟩ : ∃ u, u ≠ 0 ∧ t *ᵥ u = u := by
    by_contra h1
    push Not at h1
    apply hcon.2
    apply ext_mulVec
    intro x
    by_contra hx
    apply h1 (x + t *ᵥ x)
    · intro h2; apply hx; rw [Matrix.neg_mulVec, Matrix.one_mulVec]; exact eq_neg_of_add_eq_zero_right h2
    · rw [Matrix.mulVec_add, htt]; abel
  have htw : t *ᵥ (u + v) = u - v := by rw [Matrix.mulVec_add, htu, htv]; abel
  have htw2 : t *ᵥ (u - v) = u + v := by rw [Matrix.mulVec_sub, htu, htv]; abel
  have hw : u + v ≠ 0 := by
    intro h0
    have h1 := htw
    rw [h0, Matrix.mulVec_zero] at h1
    apply hu
    have h2 : (2 : ℂ) • u = 0 := by
      rw [two_smul]
      calc u + u = (u + v) + (u - v) := by abel
        _ = 0 := by rw [h0, ← h1, add_zero]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hJw : Matrix.J (Fin m) ℂ *ᵥ (u + v) ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun z => Matrix.J (Fin m) ℂ *ᵥ z) h0
    simp only [Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact neg_eq_zero.1 h1
  obtain ⟨x, hx⟩ : ∃ x, x ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ (u + v)) ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hJw (dotProduct_eq_zero _ (fun w => by rw [dotProduct_comm]; exact h1 w))
  have h1 := congrArg (fun z => z *ᵥ x) (hc (u + v))
  simp only [← Matrix.mulVec_mulVec] at h1
  rw [tvec_mulVec, tvec_mulVec, Matrix.mulVec_add t x, Matrix.mulVec_smul t, htw] at h1
  have h2 := add_left_cancel h1
  set p := x ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ (u + v)) with hp
  set q := (t *ᵥ x) ⬝ᵥ (Matrix.J (Fin m) ℂ *ᵥ (u + v)) with hq
  have h3 := congrArg (fun z => t *ᵥ z) h2
  simp only [Matrix.mulVec_smul, htw, htw2] at h3
  have h4 : (q - p) • u = 0 := by
    have : (2 : ℂ) • ((q - p) • u) = (q • (u + v) - p • (u - v)) + (q • (u - v) - p • (u + v)) := by
      ext i; simp; ring
    rw [h2, h3, sub_self, sub_self, add_zero] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h5 : (q + p) • v = 0 := by
    have : (2 : ℂ) • ((q + p) • v) = (q • (u + v) - p • (u - v)) - (q • (u - v) - p • (u + v)) := by
      ext i; simp; ring
    rw [h2, h3, sub_self, sub_self, sub_zero] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h6 := (smul_eq_zero.1 h4).resolve_right hu
  have h7 := (smul_eq_zero.1 h5).resolve_right hv
  apply hx
  linear_combination (1/2 : ℂ) * h7 - (1/2 : ℂ) * h6

lemma scal_centralizer {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι ℂ)) (a : ℂˣ) :
    scal ι a ∈ Subgroup.centralizer (H : Set (GL ι ℂ)) := by
  rw [Subgroup.mem_centralizer_iff]
  intro g _
  exact scal_comm a g

lemma scal_sim {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ) (a : ℂˣ) :
    ((scal ι a : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * J * ((scal ι a : GL ι ℂ) : Matrix ι ι ℂ) = ((a * a : ℂˣ) : ℂ) • J := by
  rw [scal_val, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, Units.val_mul]

lemma scal_mul_sim {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ) (a : ℂˣ) (g : GL ι ℂ) :
    ((scal ι a * g : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * J * ((scal ι a * g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((a * a : ℂˣ) : ℂ) • ((g : Matrix ι ι ℂ)ᵀ * J * (g : Matrix ι ι ℂ)) := by
  rw [Units.val_mul, scal_val, Matrix.smul_mul, Matrix.one_mul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Units.val_mul]

lemma scal_neg_one {ι : Type} [Fintype ι] [DecidableEq ι] (t : GL ι ℂ) (h : (t : Matrix ι ι ℂ) = -1) :
    t = scal ι (-1) := by
  apply Units.ext
  rw [h, scal_val]
  simp

lemma odd_part (m : ℕ) (hm : 0 < m) (H : Subgroup (GL (Fin m ⊕ Fin m) ℂ)) (hell : Elliptic (Matrix.J (Fin m) ℂ) H) :
    (Finite (CompGroup (GSp m) H) ∧ ∀ x : CompGroup (GSp m) H, x * x = 1) ∧
      Nat.card (ConnectedComponents (centScOdd m H)) = 2 * Nat.card (CompGroup (GSp m) H) := by
  have hne : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm⟩⟩
  have h1 : ∀ t ∈ centScOdd m H, t * t = 1 := by
    intro t ht
    have h2 := sim_sq _ H hell t ht.2.2 1 (by
      rw [Units.val_one, one_smul]; exact ht.1)
    apply Units.ext
    rw [Units.val_mul, h2]; simp
  have hfin := finite_T _ h1
  have hdec : ∀ g ∈ cent (GSp m) H, ∃ a : ℂˣ, ∃ t ∈ centScOdd m H, g = scal _ a * t := by
    intro g hg
    obtain ⟨c, hc⟩ := hg.1
    obtain ⟨a, ha⟩ := exists_root c
    have h2 : scal (Fin m ⊕ Fin m) a⁻¹ ∈ cent (GSp m) H := ⟨⟨_, scal_sim _ a⁻¹⟩, scal_centralizer H _⟩
    refine ⟨a, scal _ a⁻¹ * g, ⟨?_, Subgroup.mul_mem _ h2 hg⟩, ?_⟩
    · change _ = _
      rw [scal_mul_sim, hc, smul_smul, ← Units.val_mul, ← ha]
      have : a⁻¹ * a⁻¹ * (a * a) = 1 := by group
      rw [this, Units.val_one, one_smul]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have h3 := group_part (GSp m) H (centScOdd m H) inf_le_right hfin h1
    ⟨by change _ = _; rw [scal_sim]; simp, ⟨_, scal_sim _ _⟩, scal_centralizer H _⟩
    (fun a => ⟨⟨_, scal_sim _ a⟩, scal_centralizer H _⟩) hdec ?_
  · refine ⟨h3.1, ?_⟩
    rw [card_cc, h3.2]
  · intro z hz hzc
    obtain ⟨a, t, ht, rfl⟩ := hdec z hz
    have h4 : ∀ w, tvec w * (t : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) =
        (t : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) * tvec w := by
      intro w
      have h5 := hzc (tvecU w) (tvecU_mem w)
      have h6 : tvecU w * t = t * tvecU w := by
        have h7 : scal _ a * (tvecU w * t) = scal _ a * (t * tvecU w) := by
          rw [← mul_assoc, ← scal_comm, mul_assoc, h5, mul_assoc]
        exact mul_left_cancel h7
      exact congrArg (fun z : GL (Fin m ⊕ Fin m) ℂ => (z : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)) h6
    rcases central_symp _ (by rw [← Units.val_mul, h1 t ht, Units.val_one]) h4 with h5 | h5
    · exact ⟨a, by rw [Units.ext (u := t) (v := 1) h5, mul_one]⟩
    · exact ⟨a * (-1), by rw [scal_neg_one t h5, map_mul]⟩

/-- the complex orthogonal group -/
def orthSub (N : ℕ) : Subgroup (GL (Fin N) ℂ) where
  carrier := {g | (g : Matrix (Fin N) (Fin N) ℂ)ᵀ * (g : Matrix (Fin N) (Fin N) ℂ) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have ha' : (a : Matrix (Fin N) (Fin N) ℂ)ᵀ * (a : Matrix (Fin N) (Fin N) ℂ) = 1 := ha
    have hb' : (b : Matrix (Fin N) (Fin N) ℂ)ᵀ * (b : Matrix (Fin N) (Fin N) ℂ) = 1 := hb
    change ((a * b : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᵀ * ((a * b : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1
    rw [Units.val_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a : Matrix (Fin N) (Fin N) ℂ)ᵀ, ha',
      Matrix.one_mul, hb']
  inv_mem' := by
    intro a ha
    have ha' : (a : Matrix (Fin N) (Fin N) ℂ)ᵀ * (a : Matrix (Fin N) (Fin N) ℂ) = 1 := ha
    have h1 : ((a⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = (a : Matrix (Fin N) (Fin N) ℂ)ᵀ :=
      (Units.eq_inv_of_mul_eq_one_left (mul_eq_one_comm.1 ha')).symm
    change ((a⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᵀ * ((a⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1
    rw [h1, transpose_transpose]
    exact mul_eq_one_comm.1 ha'

/-- a reflection as an invertible matrix -/
noncomputable def rfnU {N : ℕ} (u : Fin N → ℂ) (hu : u ⬝ᵥ u = -1) : GL (Fin N) ℂ :=
  ⟨rfn u, rfn u, rfn_sq u hu, rfn_sq u hu⟩

lemma scal_GSO (k : ℕ) (a : ℂˣ) : scal (Fin (2 * k)) a ∈ GSO k := by
  refine ⟨a * a, ?_, ?_⟩
  · have := scal_sim (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) a
    rwa [Matrix.mul_one] at this
  · rw [scal_val, det_smul, det_one, mul_one, Fintype.card_fin, Units.val_mul, pow_mul, pow_two]

lemma even_T (k : ℕ) (hk : 0 < k) (H : Subgroup (GL (Fin (2 * k)) ℂ)) (hell : Elliptic 1 H) :
    (∀ t ∈ orthSub (2 * k) ⊓ cent (GSO k) H, t * t = 1 ∧
      (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)ᵀ = (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) ∧
      (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ).det = 1) := by
  intro t ht
  have h0 : (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)ᵀ * (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) = 1 := ht.1
  have h2 := sim_sq _ H hell t ht.2.2 1 (by
    rw [Units.val_one, one_smul, Matrix.mul_one]; exact h0)
  rw [Units.val_one, one_smul] at h2
  refine ⟨Units.ext (by rw [Units.val_mul, h2, Units.val_one]), ?_, ?_⟩
  · calc (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)ᵀ
        = (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)ᵀ * ((t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *
            (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)) := by rw [h2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h0, Matrix.one_mul]
  · obtain ⟨c, hc, hd⟩ := ht.2.1
    rw [h0] at hc
    have h3 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h3
    rw [hd, ← h3, one_pow]

lemma even_part (k : ℕ) (hk : 0 < k) (H : Subgroup (GL (Fin (2 * k)) ℂ)) (hell : Elliptic 1 H) :
    (Finite (CompGroup (GSO k) H) ∧ ∀ x : CompGroup (GSO k) H, x * x = 1) ∧
      Nat.card (orthSub (2 * k) ⊓ cent (GSO k) H : Subgroup _) = 2 * Nat.card (CompGroup (GSO k) H) := by
  have hne : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have hT := even_T k hk H hell
  have h1 : ∀ t ∈ orthSub (2 * k) ⊓ cent (GSO k) H, t * t = 1 := fun t ht => (hT t ht).1
  have hfin := finite_T _ h1
  have hdec : ∀ g ∈ cent (GSO k) H, ∃ a : ℂˣ, ∃ t ∈ orthSub (2 * k) ⊓ cent (GSO k) H, g = scal _ a * t := by
    intro g hg
    obtain ⟨c, hc, -⟩ := hg.1
    obtain ⟨a, ha⟩ := exists_root c
    have h2 : scal (Fin (2 * k)) a⁻¹ ∈ cent (GSO k) H := ⟨scal_GSO k _, scal_centralizer H _⟩
    refine ⟨a, scal _ a⁻¹ * g, ⟨?_, Subgroup.mul_mem _ h2 hg⟩, ?_⟩
    · change _ = _
      have h3 := scal_mul_sim 1 a⁻¹ g
      rw [Matrix.mul_one, Matrix.mul_one] at h3
      rw [h3, hc, smul_smul, ← Units.val_mul, ← ha]
      have : a⁻¹ * a⁻¹ * (a * a) = 1 := by group
      rw [this, Units.val_one, one_smul]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  refine group_part (GSO k) H (orthSub (2 * k) ⊓ cent (GSO k) H) inf_le_right hfin h1
    ⟨?_, scal_GSO k _, scal_centralizer H _⟩ (fun a => ⟨scal_GSO k a, scal_centralizer H _⟩) hdec ?_
  · have h3 := scal_sim (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) (-1)
    rw [Matrix.mul_one] at h3
    change _ = _
    rw [h3]; simp
  · intro z hz hzc
    obtain ⟨a, t, ht, rfl⟩ := hdec z hz
    have h4 : ∀ p q : Fin (2 * k) → ℂ, p ⬝ᵥ p = -1 → q ⬝ᵥ q = -1 →
        (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) * (rfn p * rfn q) =
          rfn p * rfn q * (t : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) := by
      intro p q hp hq
      have hmem : rfnU p hp * rfnU q hq ∈ GSO k := by
        refine ⟨1, ?_, ?_⟩
        · change (rfn p * rfn q)ᵀ * (rfn p * rfn q) = _
          rw [transpose_mul, rfn_transpose, rfn_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (rfn p),
            rfn_sq p hp, Matrix.one_mul, rfn_sq q hq, Units.val_one, one_smul]
        · change (rfn p * rfn q).det = _
          rw [det_mul, rfn_det p hp, rfn_det q hq]; simp
      have h5 := hzc _ hmem
      have h6 : (rfnU p hp * rfnU q hq) * t = t * (rfnU p hp * rfnU q hq) := by
        have h7 : scal _ a * ((rfnU p hp * rfnU q hq) * t) = scal _ a * (t * (rfnU p hp * rfnU q hq)) := by
          rw [← mul_assoc, ← scal_comm, mul_assoc, h5, mul_assoc]
        exact mul_left_cancel h7
      exact (congrArg (fun z : GL (Fin (2 * k)) ℂ => (z : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)) h6).symm
    rcases central_orth _ (by rw [← Units.val_mul, h1 t ht, Units.val_one]) (hT t ht).2.1 h4 with h5 | h5
    · exact ⟨a, by rw [Units.ext (u := t) (v := 1) h5, mul_one]⟩
    · exact ⟨a * (-1), by rw [scal_neg_one t h5, map_mul]⟩

lemma iota_inj {N : ℕ} {a b : Fin N → ℂ} (h : ι (ssq N) a = ι (ssq N) b) : a = b := by
  rw [← sub_eq_zero]
  apply dotProduct_eq_zero
  intro w
  have h1 : ι (ssq N) (a - b) = 0 := by rw [map_sub, h, sub_self]
  have h2 := ι_mul_ι_add_swap (Q := ssq N) (a - b) w
  rw [h1, zero_mul, mul_zero, add_zero, sq_polar] at h2
  have h3 := (algebraMap ℂ (CliffordAlgebra (ssq N))).injective (h2.symm.trans (map_zero _).symm)
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

lemma neg_one_spin {N : ℕ} (hN : 0 < N) : (-1 : CliffordAlgebra (ssq N)) ∈ spinGroup (ssq N) := by
  have hu : (Pi.single (⟨0, hN⟩ : Fin N) Complex.I : Fin N → ℂ) ⬝ᵥ Pi.single (⟨0, hN⟩ : Fin N) Complex.I = -1 := by
    simp
  have h1 := (pinGroup (ssq N)).mul_mem (iota_pin _ hu) (iota_pin _ hu)
  rw [ι_sq_scalar, sq_apply, hu, map_neg, map_one] at h1
  exact ⟨h1, (CliffordAlgebra.even (ssq N)).neg_mem (CliffordAlgebra.even (ssq N)).one_mem⟩

lemma even_sc (k : ℕ) (hk : 0 < k) (H : Subgroup (GL (Fin (2 * k)) ℂ)) (hell : Elliptic 1 H) :
    Nat.card (ConnectedComponents (centScEven k H)) =
      2 * Nat.card (orthSub (2 * k) ⊓ cent (GSO k) H : Subgroup _) := by
  have hT := even_T k hk H hell
  have hfin := finite_T (orthSub (2 * k) ⊓ cent (GSO k) H) (fun t ht => (hT t ht).1)
  have hex : ∀ t : (orthSub (2 * k) ⊓ cent (GSO k) H : Subgroup _), ∃ x : spinGroup (sumSq k),
      ∀ v, (x : CliffordAlgebra (sumSq k)) * ι (sumSq k) v * star (x : CliffordAlgebra (sumSq k)) =
        ι (sumSq k) (((t : GL (Fin (2 * k)) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) := by
    intro t
    obtain ⟨h1, h2, h3⟩ := hT t t.2
    obtain ⟨x, hx, hxv⟩ := lift_spin ((t : GL (Fin (2 * k)) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)
      (by rw [← Units.val_mul, h1, Units.val_one]) h2 h3
    exact ⟨⟨x, hx⟩, hxv⟩
  choose σ hσ using hex
  have hneg : ∀ x : spinGroup (sumSq k), -(x : CliffordAlgebra (sumSq k)) ∈ spinGroup (sumSq k) := by
    intro x
    rw [← neg_one_mul]
    exact (spinGroup (sumSq k)).mul_mem (neg_one_spin (by omega)) x.2
  let F : (orthSub (2 * k) ⊓ cent (GSO k) H : Subgroup _) × Bool → centScEven k H := fun p =>
    if p.2 then ⟨σ p.1, p.1, p.1.2.2, hσ p.1⟩
    else ⟨⟨_, hneg (σ p.1)⟩, p.1, p.1.2.2, fun v => by
      change -(σ p.1 : CliffordAlgebra (sumSq k)) * _ * star (-(σ p.1 : CliffordAlgebra (sumSq k))) = _
      rw [star_neg, mul_neg, neg_mul, neg_mul, neg_neg]
      exact hσ p.1 v⟩
  have hF : ∀ p, ((F p : spinGroup (sumSq k)) : CliffordAlgebra (sumSq k)) =
      if p.2 then (σ p.1 : CliffordAlgebra (sumSq k)) else -(σ p.1 : CliffordAlgebra (sumSq k)) := by
    rintro ⟨t, b⟩
    cases b <;> rfl
  have hFv : ∀ p v, ((F p : spinGroup (sumSq k)) : CliffordAlgebra (sumSq k)) * ι (sumSq k) v *
      star ((F p : spinGroup (sumSq k)) : CliffordAlgebra (sumSq k)) =
        ι (sumSq k) (((p.1 : GL (Fin (2 * k)) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) := by
    rintro ⟨t, b⟩ v
    rw [hF]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [star_neg, mul_neg, neg_mul, neg_mul, neg_neg]
      exact hσ t v
    · simpa using hσ t v
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨t, b⟩ ⟨t', b'⟩ h
      have ht : t = t' := by
        apply Subtype.ext
        apply Units.ext
        apply ext_mulVec
        intro v
        apply iota_inj
        have h1 := hFv ⟨t, b⟩ v
        have h2 := hFv ⟨t', b'⟩ v
        rw [h] at h1
        exact h1.symm.trans h2
      subst ht
      have h1 := hF ⟨t, b⟩
      have h2 := hF ⟨t, b'⟩
      rw [h, h2] at h1
      have h3 : (σ t : CliffordAlgebra (sumSq k)) ≠ -(σ t : CliffordAlgebra (sumSq k)) := by
        intro h4
        have h5 : (σ t : CliffordAlgebra (sumSq k)) = 0 := by
          have h6 : (2 : ℂ) • (σ t : CliffordAlgebra (sumSq k)) = 0 := by
            rw [two_smul]; nth_rewrite 2 [h4]; exact add_neg_cancel _
          exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
        have h7 := spinGroup.star_mul_self_of_mem (σ t).2
        rw [h5, mul_zero] at h7
        have h8 : algebraMap ℂ (CliffordAlgebra (sumSq k)) 0 = algebraMap ℂ (CliffordAlgebra (sumSq k)) 1 := by
          rw [map_zero, map_one, h7]
        exact zero_ne_one ((algebraMap ℂ (CliffordAlgebra (sumSq k))).injective h8)
      cases b <;> cases b'
      · rfl
      · simp only [Bool.false_eq_true, if_false, if_true] at h1; exact absurd h1 h3
      · simp only [Bool.false_eq_true, if_false, if_true] at h1; exact absurd h1.symm h3
      · rfl
    · rintro ⟨x, g, hg, hgv⟩
      have hx1 := spinGroup.star_mul_self_of_mem x.2
      have hx2 := spinGroup.mul_star_self_of_mem x.2
      have hQ : ∀ v, ((g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) ⬝ᵥ
          ((g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) = v ⬝ᵥ v := by
        intro v
        apply (algebraMap ℂ (CliffordAlgebra (sumSq k))).injective
        rw [← sq_apply, ← sq_apply, ← ι_sq_scalar, ← ι_sq_scalar, ← hgv]
        calc (x : CliffordAlgebra (sumSq k)) * ι (sumSq k) v * star (x : CliffordAlgebra (sumSq k)) *
              ((x : CliffordAlgebra (sumSq k)) * ι (sumSq k) v * star (x : CliffordAlgebra (sumSq k)))
            = (x : CliffordAlgebra (sumSq k)) * ι (sumSq k) v *
                (star (x : CliffordAlgebra (sumSq k)) * (x : CliffordAlgebra (sumSq k))) * ι (sumSq k) v *
                  star (x : CliffordAlgebra (sumSq k)) := by noncomm_ring
          _ = (x : CliffordAlgebra (sumSq k)) * (ι (sumSq k) v * ι (sumSq k) v) *
                star (x : CliffordAlgebra (sumSq k)) := by rw [hx1]; noncomm_ring
          _ = ι (sumSq k) v * ι (sumSq k) v := by
              rw [ι_sq_scalar, ← Algebra.commutes, mul_assoc, hx2, mul_one]
      have hgO : g ∈ orthSub (2 * k) := by
        obtain ⟨c, hc, -⟩ := hg.1
        have h1 := hQ (Pi.single ⟨0, by omega⟩ 1)
        have h2 : ∀ v, ((g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) ⬝ᵥ
            ((g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) = (c : ℂ) * (v ⬝ᵥ v) := by
          intro v
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec,
            Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
        rw [h2] at h1
        have h3 : (c : ℂ) = 1 := by simpa using h1
        change _ = _
        rw [hc, h3, one_smul]
      let t : (orthSub (2 * k) ⊓ cent (GSO k) H : Subgroup _) := ⟨g, hgO, hg⟩
      have hy1 := spinGroup.star_mul_self_of_mem (σ t).2
      have hy2 := spinGroup.mul_star_self_of_mem (σ t).2
      have hmem : (x : CliffordAlgebra (sumSq k)) * star (σ t : CliffordAlgebra (sumSq k)) ∈ spinGroup (sumSq k) :=
        (spinGroup (sumSq k)).mul_mem x.2 (spinGroup.star_mem (σ t).2)
      have hact : ∀ v, ((x : CliffordAlgebra (sumSq k)) * star (σ t : CliffordAlgebra (sumSq k))) * ι (sumSq k) v *
          star ((x : CliffordAlgebra (sumSq k)) * star (σ t : CliffordAlgebra (sumSq k))) = ι (sumSq k) v := by
        intro v
        have hw : (g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ
            (((g⁻¹ : GL (Fin (2 * k)) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) = v := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
        have h1 := hσ t (((g⁻¹ : GL (Fin (2 * k)) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v)
        have h2 := hgv (((g⁻¹ : GL (Fin (2 * k)) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v)
        rw [hw] at h2
        change _ = ι (sumSq k) ((g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ _) at h1
        rw [hw] at h1
        rw [star_mul, star_star]
        generalize ι (sumSq k) (((g⁻¹ : GL (Fin (2 * k)) ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v) = z at h1 h2
        nth_rewrite 1 [← h1]
        calc (x : CliffordAlgebra (sumSq k)) * star (σ t : CliffordAlgebra (sumSq k)) *
              ((σ t : CliffordAlgebra (sumSq k)) * z * star (σ t : CliffordAlgebra (sumSq k))) *
              ((σ t : CliffordAlgebra (sumSq k)) * star (x : CliffordAlgebra (sumSq k)))
            = (x : CliffordAlgebra (sumSq k)) * (star (σ t : CliffordAlgebra (sumSq k)) *
                (σ t : CliffordAlgebra (sumSq k))) * z * (star (σ t : CliffordAlgebra (sumSq k)) *
                  (σ t : CliffordAlgebra (sumSq k))) * star (x : CliffordAlgebra (sumSq k)) := by noncomm_ring
          _ = ι (sumSq k) v := by rw [hy1, mul_one, mul_one, h2]
      have hxy : (x : CliffordAlgebra (sumSq k)) =
          ((x : CliffordAlgebra (sumSq k)) * star (σ t : CliffordAlgebra (sumSq k))) *
            (σ t : CliffordAlgebra (sumSq k)) := by rw [mul_assoc, hy1, mul_one]
      rcases ker_spin _ hmem hact with h1 | h1
      · refine ⟨⟨t, true⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        rw [hF, hxy, h1, one_mul]; rfl
      · refine ⟨⟨t, false⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        rw [hF, hxy, h1, neg_one_mul]; rfl
  have hfin2 : Finite (centScEven k H) := Finite.of_surjective F hbij.2
  have ht2 := cliff_t2 k
  rw [card_cc, ← Nat.card_eq_of_bijective F hbij, Nat.card_prod]
  simp [mul_comm]

end OMA.P_arxiv_1901_01746_c2

open Matrix OMA.S_arxiv_1901_01746_c2 OMA.P_arxiv_1901_01746_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01746_c2.main := by
  intro m k hm hk L _ φ ψ hφ hψ
  obtain ⟨hA, hAsc⟩ := odd_part m hm (image φ) hφ
  obtain ⟨hB, hBt⟩ := even_part k hk (image ψ) hψ
  have hBsc := even_sc k hk (image ψ) hψ
  rw [hBt] at hBsc
  have hBsc' : Nat.card (ConnectedComponents (centScEven k (image ψ))) =
      4 * Nat.card (CompGroup (GSO k) (image ψ)) := by rw [hBsc]; ring
  refine ⟨hA, hB, hAsc, hBsc', ?_⟩
  have hfA := hA.1
  have hfB := hB.1
  have pA : IsPGroup 2 (CompGroup (GSp m) (image φ)) := fun x => ⟨1, by rw [pow_one, pow_two]; exact hA.2 x⟩
  have pB : IsPGroup 2 (CompGroup (GSO k) (image ψ)) := fun x => ⟨1, by rw [pow_one, pow_two]; exact hB.2 x⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 pA
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 pB
  refine ⟨2 + a + b, ?_, ?_⟩
  · rw [ha, hb]; push_cast; ring
  · rw [hAsc, hBsc', ha, hb]; push_cast; ring
