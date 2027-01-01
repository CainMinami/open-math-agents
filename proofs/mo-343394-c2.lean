import OMAStatements.S_mo_343394_c2
import Mathlib

namespace W5_343394
open OMA.S_mo_343394_c2 Matrix
open scoped Matrix.Module

theorem mulVec_ext {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

/-- an invariant subspace of a semisimple algebra has an equivariant projection -/
theorem split {n : ℕ} (B : Tuple n) (U : Submodule ℝ (Fin n → ℝ))
    (hU : ∀ i, ∀ u ∈ U, B i *ᵥ u ∈ U) (hs : GeneratesSemisimple B) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, (∀ i, Q * B i = B i * Q) ∧ (∀ v, Q *ᵥ v ∈ U) ∧
      ∀ u ∈ U, Q *ᵥ u = u := by
  have hs' : IsSemisimpleRing (Algebra.adjoin ℝ (Set.range B)) := hs
  have hinv : ∀ b ∈ Algebra.adjoin ℝ (Set.range B), ∀ u ∈ U, b *ᵥ u ∈ U := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hU i
    | algebraMap r =>
      intro u hu
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact U.smul_mem r hu
    | add x y _ _ hx hy =>
      intro u hu
      rw [Matrix.add_mulVec]; exact U.add_mem (hx u hu) (hy u hu)
    | mul x y _ _ hx hy =>
      intro u hu
      rw [← Matrix.mulVec_mulVec]; exact hx _ (hy u hu)
  let U' : Submodule (Algebra.adjoin ℝ (Set.range B)) (Fin n → ℝ) :=
    { carrier := U
      add_mem' := U.add_mem
      zero_mem' := U.zero_mem
      smul_mem' := fun b u hu => hinv b.1 b.2 u hu }
  obtain ⟨W, hW⟩ := exists_isCompl U'
  let P : (Fin n → ℝ) →ₗ[Algebra.adjoin ℝ (Set.range B)] (Fin n → ℝ) :=
    U'.subtype ∘ₗ U'.projectionOnto W hW
  have hQ : ∀ v, LinearMap.toMatrix' (P.restrictScalars ℝ) *ᵥ v = P v := fun v => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨LinearMap.toMatrix' (P.restrictScalars ℝ), fun i => ?_, fun v => ?_, fun u hu => ?_⟩
  · apply mulVec_ext
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ, hQ]
    exact P.map_smul ⟨B i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ v
  · rw [hQ]; exact (U'.projectionOnto W hW v).2
  · rw [hQ]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW (⟨u, hu⟩ : U'))

/-- matrices that map everything into `U` and kill `U` -/
def H {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | (∀ v, M *ᵥ v ∈ U) ∧ ∀ u ∈ U, M *ᵥ u = 0}
  add_mem' := by
    rintro M N ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun v => ?_, fun u hu => ?_⟩
    · rw [Matrix.add_mulVec]; exact U.add_mem (h1 v) (h3 v)
    · rw [Matrix.add_mulVec, h2 u hu, h4 u hu, add_zero]
  zero_mem' := ⟨fun v => by simp, fun u _ => by simp⟩
  smul_mem' := by
    rintro c M ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun u hu => ?_⟩
    · rw [Matrix.smul_mulVec]; exact U.smul_mem c (h1 v)
    · rw [Matrix.smul_mulVec, h2 u hu, smul_zero]

def L {n : ℕ} (A : Tuple n) (U : Submodule ℝ (Fin n → ℝ)) (hU : ∀ i, ∀ u ∈ U, A i *ᵥ u ∈ U) :
    H U →ₗ[ℝ] (Fin n → H U) where
  toFun X := fun i => ⟨A i * X.1 - X.1 * A i, by
    refine ⟨fun v => ?_, fun u hu => ?_⟩
    · rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact U.sub_mem (hU i _ (X.2.1 v)) (X.2.1 _)
    · rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, X.2.2 u hu,
        X.2.2 _ (hU i u hu), Matrix.mulVec_zero, sub_zero]⟩
  map_add' X Y := by
    ext1 i; apply Subtype.ext
    show A i * (X.1 + Y.1) - (X.1 + Y.1) * A i = (A i * X.1 - X.1 * A i) + (A i * Y.1 - Y.1 * A i)
    noncomm_ring
  map_smul' c X := by
    ext1 i; apply Subtype.ext
    show A i * (c • X.1) - (c • X.1) * A i = c • (A i * X.1 - X.1 * A i)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem part1 (n : ℕ) (A : Tuple n) (U : Submodule ℝ (Fin n → ℝ)) (h0 : U ≠ ⊥) (h1 : U ≠ ⊤)
    (hU : ∀ i, ∀ u ∈ U, A i *ᵥ u ∈ U) (p : Seminorm ℝ (Tuple n)) (ε : ℝ) (hε : 0 < ε) :
    ∃ E, p E < ε ∧ ¬ GeneratesSemisimple (A + E) := by
  -- the space `H U` is nonzero
  have hH : 0 < Module.finrank ℝ (H U) := by
    obtain ⟨u, hu, hu0⟩ := U.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨f, hf0, hf⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h1)
    have hm : ∀ v, LinearMap.toMatrix' (f.smulRight u) *ᵥ v = f v • u := fun v => by
      rw [LinearMap.toMatrix'_mulVec]; rfl
    have hmem : LinearMap.toMatrix' (f.smulRight u) ∈ H U := by
      refine ⟨fun v => ?_, fun w hw => ?_⟩
      · rw [hm]; exact U.smul_mem _ hu
      · rw [hm, LinearMap.mem_ker.1 (hf hw), zero_smul]
    have : Nontrivial (H U) := by
      refine ⟨⟨⟨_, hmem⟩, 0, fun h => hf0 ?_⟩⟩
      have h' : LinearMap.toMatrix' (f.smulRight u) = 0 := congrArg Subtype.val h
      refine LinearMap.ext fun v => ?_
      have h2 := hm v
      rw [h', Matrix.zero_mulVec] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_right hu0
    exact Module.finrank_pos
  have hn : 2 ≤ n := by
    have h2 := Submodule.finrank_lt h1
    have h3 : 0 < Module.finrank ℝ U :=
      Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.1 h)
    rw [Module.finrank_fin_fun] at h2
    omega
  -- a direction outside the image of `L`
  have hns : ¬ Function.Surjective (L A U hU) := by
    intro hs
    have := LinearMap.finrank_le_finrank_of_surjective hs
    rw [Module.finrank_pi_fintype] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  rw [Function.Surjective] at hns
  push Not at hns
  obtain ⟨φ, hφ⟩ := hns
  let F : Tuple n := fun i => (φ i).1
  have hinv : ∀ t : ℝ, ∀ i, ∀ u ∈ U, (A + t • F) i *ᵥ u ∈ U := by
    intro t i u hu
    show (A i + t • (φ i).1) *ᵥ u ∈ U
    rw [Matrix.add_mulVec, Matrix.smul_mulVec]
    exact U.add_mem (hU i u hu) (U.smul_mem t ((φ i).2.1 u))
  have key : ∀ (t : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ), (∀ i, Q * (A + t • F) i = (A + t • F) i * Q) →
      (∀ v, Q *ᵥ v ∈ U) → (∀ u ∈ U, Q *ᵥ u = u) → ∀ i, t • F i = A i * Q - Q * A i := by
    intro t Q h1 h2 h3 i
    have e1 : Q * F i = F i := mulVec_ext fun v => by
      rw [← Matrix.mulVec_mulVec, h3 _ ((φ i).2.1 v)]
    have e2 : F i * Q = 0 := mulVec_ext fun v => by
      rw [← Matrix.mulVec_mulVec, (φ i).2.2 _ (h2 v), Matrix.zero_mulVec]
    have := h1 i
    rw [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, e1, e2,
      smul_zero, add_zero] at this
    rw [← this]; abel
  have hnot : ∀ s t : ℝ, s ≠ t → GeneratesSemisimple (A + s • F) →
      ¬ GeneratesSemisimple (A + t • F) := by
    intro s t hst h1 h2
    obtain ⟨Q, q1, q2, q3⟩ := split _ U (hinv s) h1
    obtain ⟨R, r1, r2, r3⟩ := split _ U (hinv t) h2
    have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
    have hX : Q - R ∈ H U := by
      refine ⟨fun v => ?_, fun u hu => ?_⟩
      · rw [Matrix.sub_mulVec]; exact U.sub_mem (q2 v) (r2 v)
      · rw [Matrix.sub_mulVec, q3 u hu, r3 u hu, sub_self]
    apply hφ ((s - t)⁻¹ • ⟨Q - R, hX⟩)
    rw [map_smul, inv_smul_eq_iff₀ hst']
    ext1 i
    apply Subtype.ext
    show A i * (Q - R) - (Q - R) * A i = (s - t) • F i
    rw [sub_smul, key s Q q1 q2 q3 i, key t R r1 r2 r3 i]
    noncomm_ring
  have hp : 0 ≤ p F := apply_nonneg p F
  have ht : 0 < ε / (p F + 1) := by positivity
  have hsmall : ∀ t : ℝ, 0 < t → t ≤ ε / (p F + 1) → p (t • F) < ε := by
    intro t h1 h2
    rw [map_smul_eq_mul, Real.norm_of_nonneg h1.le]
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  by_cases h : GeneratesSemisimple (A + (ε / (p F + 1)) • F)
  · exact ⟨_, hsmall (ε / (p F + 1) / 2) (by positivity) (by linarith),
      hnot _ _ (by linarith [half_lt_self ht]) h⟩
  · exact ⟨_, hsmall _ ht le_rfl, h⟩

/-- a commuting family over `ℂ` has a common eigenvector -/
theorem common {ι V : Type} [Finite ι] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (f : ι → Module.End ℂ V) (hc : ∀ i j, Commute (f i) (f j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i v = c • v := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ χ : ι → ℂ, (⨅ i ∈ s, (f i).eigenspace (χ i)) ≠ ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert j s hj ih =>
      obtain ⟨χ, hχ⟩ := ih
      set N := ⨅ i ∈ s, (f i).eigenspace (χ i) with hN
      have hmaps : ∀ x ∈ N, f j x ∈ N := by
        intro x hx
        simp only [hN, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hx ⊢
        intro i hi
        have := LinearMap.congr_fun (hc i j).eq x
        simp only [Module.End.mul_apply] at this
        rw [this, hx i hi, map_smul]
      have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hχ
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((f j).restrict hmaps)
      obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
      refine ⟨Function.update χ j μ, (Submodule.ne_bot_iff _).2 ⟨x.1, ?_, fun h => hx.2 (Subtype.ext h)⟩⟩
      simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Finset.mem_insert]
      rintro i (rfl | hi)
      · rw [Function.update_self]
        exact congrArg Subtype.val hx.apply_eq_smul
      · rw [Function.update_of_ne (fun h : i = j => hj (h ▸ hi))]
        have h2 := x.2
        simp only [hN, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at h2
        exact h2 i hi
  obtain ⟨χ, hχ⟩ := key Finset.univ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hv
  exact ⟨v, hv0, fun i => ⟨χ i, hv i (Finset.mem_univ i)⟩⟩

theorem invariant (n : ℕ) (A : Tuple n) (hn : 3 ≤ n) (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ U : Submodule ℝ (Fin n → ℝ), U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ i, ∀ u ∈ U, A i *ᵥ u ∈ U := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w, hw0, hw⟩ := common (V := Fin n → ℂ)
    (fun i => Matrix.toLinAlgEquiv' ((A i).map (algebraMap ℝ ℂ))) (by
      intro i j
      have h := ((hc i j).map (algebraMap ℝ ℂ).mapMatrix).map (Matrix.toLinAlgEquiv' (R := ℂ))
      exact h)
  let a : Fin n → ℝ := fun k => (w k).re
  let b : Fin n → ℝ := fun k => (w k).im
  have hAa : ∀ i, ∃ c d : ℝ, A i *ᵥ a = c • a - d • b ∧ A i *ᵥ b = d • a + c • b := by
    intro i
    obtain ⟨c, hc⟩ := hw i
    have h1 : ∀ k, ∑ j, ((A i k j : ℝ) : ℂ) * w j = c * w k := fun k => congrFun hc k
    refine ⟨c.re, c.im, ?_, ?_⟩ <;> ext k
    · have := congrArg Complex.re (h1 k)
      simpa [Matrix.mulVec, dotProduct, a, b] using this
    · have := congrArg Complex.im (h1 k)
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at this
      simp only [Matrix.mulVec, dotProduct, a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  have ha : a ∈ Submodule.span ℝ ({a, b} : Set (Fin n → ℝ)) := Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span ℝ ({a, b} : Set (Fin n → ℝ)) := Submodule.subset_span (by simp)
  refine ⟨Submodule.span ℝ {a, b}, fun h => hw0 ?_, fun h => ?_, fun i u hu => ?_⟩
  · rw [h, Submodule.mem_bot] at ha hb
    ext k
    exact Complex.ext (congrFun ha k) (congrFun hb k)
  · have h1 := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset (Fin n → ℝ))
    have h2 := Finset.card_le_two (a := a) (b := b)
    rw [Set.finrank, Finset.coe_pair, h, finrank_top, Module.finrank_fin_fun] at h1
    omega
  · obtain ⟨c, d, h1, h2⟩ := hAa i
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb))) (Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)))

theorem part2 (n : ℕ) (A : Tuple n) (hn : 3 ≤ n) (hc : ∀ i j, Commute (A i) (A j))
    (p : Seminorm ℝ (Tuple n)) :
    (∀ ε : ℝ, 0 < ε → ∃ E, p E < ε ∧ ¬ GeneratesSemisimple (A + E)) ∧
        (GeneratesSemisimple A → (∀ E, p E = 0 → E = 0) →
          ¬ ∃ E, ¬ GeneratesSemisimple (A + E) ∧
            ∀ F, ¬ GeneratesSemisimple (A + F) → p E ≤ p F) := by
  obtain ⟨U, h0, h1, hU⟩ := invariant n A hn hc
  have h := part1 n A U h0 h1 hU p
  refine ⟨h, ?_⟩
  rintro hA hp ⟨E, hE, hmin⟩
  have hpos : 0 < p E := by
    refine lt_of_le_of_ne (apply_nonneg p E) fun h => hE ?_
    rw [hp E h.symm, add_zero]; exact hA
  obtain ⟨F, hF, hF'⟩ := h _ hpos
  exact absurd (hmin F hF') (not_le.2 hF)

/-- a tuple of `2 × 2` matrices with a member without real eigenvectors generates a semisimple
algebra -/
theorem semisimple_two (B : Tuple 2)
    (h : ∀ x : Fin 2 → ℝ, x ≠ 0 → x 0 * (B 0 *ᵥ x) 1 - x 1 * (B 0 *ᵥ x) 0 ≠ 0) :
    GeneratesSemisimple B := by
  show IsSemisimpleRing (Algebra.adjoin ℝ (Set.range B))
  set S := Algebra.adjoin ℝ (Set.range B) with hS
  have hsimple : IsSimpleModule S (Fin 2 → ℝ) := by
    rw [isSimpleModule_iff]
    refine ⟨fun N => ?_⟩
    by_cases hN : N = ⊥
    · exact Or.inl hN
    right
    obtain ⟨x, hx, hx0⟩ := N.exists_mem_ne_zero_of_ne_bot hN
    have hBx : B 0 *ᵥ x ∈ N := N.smul_mem (⟨B 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ : S) hx
    have hsm : ∀ (c : ℝ) (v : Fin 2 → ℝ), v ∈ N → c • v ∈ N := by
      intro c v hv
      have := N.smul_mem (algebraMap ℝ S c) hv
      rwa [algebraMap_smul] at this
    have hD := h x hx0
    set y := B 0 *ᵥ x
    rw [eq_top_iff]
    intro z _
    have : z = ((z 0 * y 1 - z 1 * y 0) / (x 0 * y 1 - x 1 * y 0)) • x
        + ((x 0 * z 1 - x 1 * z 0) / (x 0 * y 1 - x 1 * y 0)) • y := by
      ext k
      fin_cases k
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]; ring
    rw [this]
    exact N.add_mem (hsm _ _ hx) (hsm _ _ hBx)
  have hart : IsArtinianRing S := IsArtinianRing.of_finite ℝ S
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro s hs
  have h1 := IsSemisimpleModule.jacobson_le_annihilator S (Fin 2 → ℝ) hs
  rw [Module.mem_annihilator] at h1
  rw [Submodule.mem_bot]
  apply Subtype.ext
  exact mulVec_ext fun v => (h1 v).trans (Matrix.zero_mulVec v).symm

theorem part3 : ∃ A : Tuple 2, (∀ i j, Commute (A i) (A j)) ∧
      (∃ E, ¬ GeneratesSemisimple (A + E)) ∧
      ∀ E : Tuple 2, (∀ i j k, |E i j k| < 1 / 2) → GeneratesSemisimple (A + E) := by
  refine ⟨fun _ => !![0, -1; 1, 0], fun i j => Commute.refl _, ?_, ?_⟩
  · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
    obtain ⟨E, -, hE⟩ := part1 2 0 (Submodule.span ℝ {![1, 0]}) (by simpa using hv) (by
        intro h
        have h1 := finrank_span_singleton (K := ℝ) hv
        rw [h, finrank_top, Module.finrank_fin_fun] at h1
        omega) (by intro i u _; simp) 0 1 one_pos
    refine ⟨E - fun _ => !![0, -1; 1, 0], ?_⟩
    rw [zero_add] at hE
    rwa [add_sub_cancel]
  · intro E hE
    apply semisimple_two
    intro x hx
    have h1 := abs_lt.1 (hE 0 0 0)
    have h2 := abs_lt.1 (hE 0 0 1)
    have h3 := abs_lt.1 (hE 0 1 0)
    have h4 := abs_lt.1 (hE 0 1 1)
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hcon
      have a0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have a1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (by ext k; fin_cases k <;> simp [a0, a1])
    have e : x 0 * (((fun _ => !![0, -1; 1, 0]) + E : Tuple 2) 0 *ᵥ x) 1
        - x 1 * (((fun _ => !![0, -1; 1, 0]) + E : Tuple 2) 0 *ᵥ x) 0
        = (1 + E 0 1 0) * x 0 ^ 2 + (E 0 1 1 - E 0 0 0) * (x 0 * x 1)
          + (1 - E 0 0 1) * x 1 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [e]
    apply ne_of_gt
    have hxy : |(E 0 1 1 - E 0 0 0) * (x 0 * x 1)| ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
      rw [abs_mul]
      have a1 : |E 0 1 1 - E 0 0 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have a2 : |x 0 * x 1| ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 :=
        abs_le.2 ⟨by nlinarith [sq_nonneg (x 0 + x 1)], by nlinarith [sq_nonneg (x 0 - x 1)]⟩
      nlinarith [abs_nonneg (x 0 * x 1)]
    have hxy' := (abs_le.1 hxy).1
    rcases lt_or_ge 0 (x 0 ^ 2) with h | h
    · nlinarith [mul_pos (by linarith : 0 < E 0 1 0 + 1 / 2) h,
        mul_nonneg (by linarith : 0 ≤ 1 / 2 - E 0 0 1) (sq_nonneg (x 1))]
    · have h' : 0 < x 1 ^ 2 := by linarith
      nlinarith [mul_pos (by linarith : 0 < 1 / 2 - E 0 0 1) h',
        mul_nonneg (by linarith : 0 ≤ E 0 1 0 + 1 / 2) (sq_nonneg (x 0))]

end W5_343394

theorem OMA.solution : type_of% @OMA.S_mo_343394_c2.main :=
  ⟨W5_343394.part1, W5_343394.part2, W5_343394.part3⟩
