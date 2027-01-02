import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1
-- Agent: claudecode
-- Model: claude-sonnet-5-6-xhigh
-- wp-in-parallelohedron.R1.H1.R1.H2 from its complete reduction tree on main: the reductions and the accepted proofs of all hypotheses
-- are joined here unchanged apart from import lines, the names of their final theorems and identical
-- duplicate declarations, followed by the assembly lines.  Each part keeps its own credit comments.

/- ===== verbatim: reductions/wp-in-parallelohedron.R1.H1.R1.H2.R1.lean (import lines dropped) ===== -/
section ASM1

/-!
A weighted unimodular zonotope is affinely equivalent to a Voronoi cell.
The dual lattice consists of vectors with integer pairings against all segment
generators. The weighted sum of squares of these pairings gives the metric
used for the bisectors. Integer vertices of signed box slices suffice to
recover every zonotope support inequality from those bisectors.

The weighted inner product construction adapts the range compression in
wp-in-parallelohedron.R1.H1.R1.H3.R1.lean.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1

open Set Module OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace BigOperators Pointwise Topology

variable {d m : ℕ}

private lemma basis_in_spanning_set (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : Submodule.span ℝ S = ⊤) :
    ∃ b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), ∀ j, b j ∈ S := by
  classical
  let B := (linearIndepOn_empty ℝ id).extend (empty_subset S)
  let b : Basis B ℝ (EuclideanSpace ℝ (Fin d)) := Basis.ofSpan (le_of_eq hS.symm)
  let hFinite : Finite B := b.linearIndependent.finite
  let hFintype : Fintype B := Fintype.ofFinite B
  have hb : ∀ i, b i ∈ S := fun i => Basis.ofSpan_subset _ (mem_range_self i)
  have hcard : Fintype.card B = d := by
    rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨b.reindex e, fun j => by simpa using hb (e.symm j)⟩

private lemma inner_zero_of_spanning {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Submodule.span ℝ S = ⊤) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ s ∈ S, ⟪x, s⟫ = 0) : x = 0 := by
  have h : x ∈ (Submodule.span ℝ S)ᗮ := (Submodule.mem_orthogonal' _ _).mpr fun s hs =>
    (Submodule.span_le (p := (innerₗ (EuclideanSpace ℝ (Fin d)) x).ker)).mpr
      (fun z hz => LinearMap.mem_ker.mpr (hx z hz)) hs
  rwa [hS, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h

/-- Compress the weighted coordinate map to its range, keeping its inner products. -/
private lemma weighted_inner_product
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hs : Submodule.span ℝ (range u) = ⊤) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x y, ⟪L x, L y⟫ = ∑ i, 2 * a i * (⟪x, u i⟫ * ⟪y, u i⟫) := by
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun i => Real.sqrt (2 * a i) • innerₗ (EuclideanSpace ℝ (Fin d)) (u i))
  have hT (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
      T x i = Real.sqrt (2 * a i) * ⟪x, u i⟫ := by
    change Real.sqrt (2 * a i) * ⟪u i, x⟫ = _
    rw [real_inner_comm]
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [T.ker.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply inner_zero_of_spanning hs
    rintro - ⟨i, rfl⟩
    have hc : T x i = 0 := by rw [hx]; rfl
    rw [hT] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Real.sqrt_pos.mpr (by linarith [ha i])).ne'
  let j := LinearEquiv.ofInjective T hinj
  let U := ((stdOrthonormalBasis ℝ T.range).reindex (finCongr j.finrank_eq.symm)).repr.trans
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm
  refine ⟨j.trans U.toLinearEquiv, fun x y => ?_⟩
  change ⟪U (j x), U (j y)⟫ = _
  rw [U.inner_map_map, Submodule.coe_inner]
  change ⟪T x, T y⟫ = _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply, conj_trivial, hT, hT]
  calc
    _ = (Real.sqrt (2 * a i)) ^ 2 * (⟪x, u i⟫ * ⟪y, u i⟫) := by ring
    _ = _ := by rw [Real.sq_sqrt (by linarith [ha i])]

/-- At a vertex of a box slice, the normals of the tight inequalities span the space. -/
private lemma active_normals_span
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (l r : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪y, u i⟫ ∈ Icc (l i) (r i)}.extremePoints ℝ) :
    Submodule.span ℝ (u '' {i | ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i}) = ⊤ := by
  classical
  let S := u '' {i | ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i}
  change Submodule.span ℝ S = ⊤
  by_contra hn
  have hn' : (Submodule.span ℝ S)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hn
  obtain ⟨w, hw, hw0⟩ := ((Submodule.span ℝ S)ᗮ.ne_bot_iff).mp hn'
  have horth (i : Fin m) (hi : ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i) : ⟪w, u i⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hbox : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i, ⟪x + t • w, u i⟫ ∈ Icc (l i) (r i) ∧
        ⟪x - t • w, u i⟫ ∈ Icc (l i) (r i) := by
    rw [Filter.eventually_all]
    intro i
    have hxi := hx.1 i
    by_cases hi : ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i
    · exact Filter.Eventually.of_forall fun t => by
        simpa [inner_add_left, inner_sub_left, real_inner_smul_left, horth i hi] using hxi
    · have hxi' : ⟪x, u i⟫ ∈ Ioo (l i) (r i) :=
        ⟨lt_of_le_of_ne hxi.1 (Ne.symm (fun h => hi (Or.inl h))),
          lt_of_le_of_ne hxi.2 (fun h => hi (Or.inr h))⟩
      have hp : Continuous (fun t : ℝ => ⟪x + t • w, u i⟫) :=
        (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
      have hm : Continuous (fun t : ℝ => ⟪x - t • w, u i⟫) :=
        (continuous_const.sub (continuous_id.smul continuous_const)).inner continuous_const
      have hp' := hp.continuousAt.eventually_mem (s := Ioo (l i) (r i))
        (Ioo_mem_nhds (show l i < ⟪x + (0 : ℝ) • w, u i⟫ by simpa using hxi'.1)
          (show ⟪x + (0 : ℝ) • w, u i⟫ < r i by simpa using hxi'.2))
      have hm' := hm.continuousAt.eventually_mem (s := Ioo (l i) (r i))
        (Ioo_mem_nhds (show l i < ⟪x - (0 : ℝ) • w, u i⟫ by simpa using hxi'.1)
          (show ⟪x - (0 : ℝ) • w, u i⟫ < r i by simpa using hxi'.2))
      exact (hp'.and hm').mono fun _ ht => ⟨Ioo_subset_Icc_self ht.1, Ioo_subset_Icc_self ht.2⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hbox
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (by linarith)]
    linarith
  have he := hb ht
  have hmid : midpoint ℝ (x + (ε / 2) • w) (x - (ε / 2) • w) = x := by
    rw [midpoint_eq_smul_add, show x + (ε / 2) • w + (x - (ε / 2) • w) = x + x by abel,
      ← two_smul ℝ x, smul_smul]
    norm_num
  have hxseg := hmid ▸ midpoint_mem_segment (𝕜 := ℝ) (x + (ε / 2) • w) (x - (ε / 2) • w)
  have heq := (mem_extremePoints_iff_forall_segment.mp hx).2 _ (fun i => (he i).1) _
    (fun i => (he i).2) hxseg
  apply hw0
  have hnz : (ε / 2 : ℝ) ≠ 0 := by positivity
  rcases heq with heq | heq
  · exact (smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hnz
  · exact (smul_eq_zero.mp (sub_eq_self.mp heq)).resolve_left hnz


/-- Integral coordinates in every generating basis make the vertices of each
box slice with integer endpoints integral in all of the generator directions. -/
private lemma integral_vertices
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (l r : Fin m → ℤ)
    (hu : ∀ (I : Fin d → Fin m) (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ j, b j = u (I j)) → ∀ i j, ∃ n : ℤ, b.repr (u i) j = n)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin d) |
      ∀ i, ⟪y, u i⟫ ∈ Icc (l i : ℝ) (r i : ℝ)}.extremePoints ℝ) :
    ∀ i, ∃ n : ℤ, ⟪x, u i⟫ = n := by
  classical
  obtain ⟨b, hb⟩ := basis_in_spanning_set _
    (active_normals_span u (fun i => l i) (fun i => r i) hx)
  choose I hI heq using hb
  have hz (j : Fin d) : ∃ n : ℤ, ⟪x, b j⟫ = n := by
    rw [← heq j]
    rcases hI j with h | h
    · exact ⟨l (I j), h⟩
    · exact ⟨r (I j), h⟩
  choose z hz using hz
  intro i
  choose n hn using hu I b (fun j => (heq j).symm) i
  refine ⟨∑ j, n j * z j, ?_⟩
  calc
    ⟪x, u i⟫ = ⟪x, ∑ j, (b.repr (u i) j) • b j⟫ := by rw [b.sum_repr]
    _ = _ := by simp only [inner_sum, real_inner_smul_right, hn, hz, Int.cast_sum, Int.cast_mul]

private lemma compact_box_slice
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (hs : Submodule.span ℝ (range u) = ⊤)
    (l r : Fin m → ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪y, u i⟫ ∈ Icc (l i) (r i)} := by
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun i => innerₗ (EuclideanSpace ℝ (Fin d)) (u i)
  have he (y : EuclideanSpace ℝ (Fin d)) (i : Fin m) : f y i = ⟪y, u i⟫ :=
    show ⟪u i, y⟫ = ⟪y, u i⟫ from real_inner_comm _ _
  have hk : f.ker = ⊥ := by
    rw [f.ker.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply inner_zero_of_spanning hs
    rintro - ⟨i, rfl⟩
    rw [← he, hx]
    rfl
  have h : {y : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪y, u i⟫ ∈ Icc (l i) (r i)} =
      f ⁻¹' Icc l r := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, he, forall_and]
  rw [h]
  exact (LinearMap.isClosedEmbedding_of_injective hk).isCompact_preimage isCompact_Icc

/-- The support function of a sum of symmetric segments, computed by separation. -/
private lemma zonotope_support
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∃ t : Fin m → ℝ, (∀ i, |t i| ≤ a i) ∧ ∑ i, t i • u i = x) ↔
      ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, x⟫ ≤ ∑ i, a i * |⟪v, u i⟫| := by
  classical
  constructor
  · rintro ⟨t, ht, rfl⟩ v
    rw [inner_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right]
    calc
      _ ≤ |t i * ⟪v, u i⟫| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)
  · intro hx
    let B : Set (Fin m → ℝ) := Icc (-a) a
    let f : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      ∑ i, (LinearMap.proj i).smulRight (u i)
    have hf (t : Fin m → ℝ) : f t = ∑ i, t i • u i := by
      simp [f]
    suffices h : x ∈ f '' B by
      obtain ⟨t, ht, he⟩ := h
      exact ⟨t, fun i => abs_le.mpr ⟨ht.1 i, ht.2 i⟩, (hf t).symm.trans he⟩
    by_contra hn
    obtain ⟨g, c, hg, gc⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (-a) a).linear_image f)
      ((isCompact_Icc.image f.continuous_of_finiteDimensional).isClosed) hn
    let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm g
    have hvg (w : EuclideanSpace ℝ (Fin d)) : ⟪v, w⟫ = g w :=
      InnerProductSpace.toDual_symm_apply
    let t (i : Fin m) := if 0 ≤ ⟪v, u i⟫ then a i else -a i
    have ht : t ∈ B := by
      constructor <;> intro i <;> dsimp [t] <;> split_ifs <;> linarith [ha i]
    have hform : g (f t) = ∑ i, a i * |⟪v, u i⟫| := by
      rw [← hvg (f t), hf, inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right]
      by_cases hi : 0 ≤ ⟪v, u i⟫
      · simp [t, hi, abs_of_nonneg hi]
      · simp [t, hi, abs_of_neg (lt_of_not_ge hi)]
    have hc := hg (f t) ⟨t, ht, rfl⟩
    rw [hform] at hc
    have hh := hx v
    rw [hvg x] at hh
    linarith

/-- On each signed box slice the support inequality is linear. Its vertices
have integral coordinates of absolute value at most one. -/
private lemma lattice_inequalities_imply_support
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (hs : Submodule.span ℝ (range u) = ⊤)
    (hu : ∀ (I : Fin d → Fin m) (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ j, b j = u (I j)) → ∀ i j, ∃ n : ℤ, b.repr (u i) j = n)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ v : EuclideanSpace ℝ (Fin d), (∀ i, ∃ n : ℤ, ⟪v, u i⟫ = n) →
      ⟪v, x⟫ ≤ ∑ i, a i * ⟪v, u i⟫ ^ 2)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪y, x⟫ ≤ ∑ i, a i * |⟪y, u i⟫| := by
  classical
  let l (i : Fin m) : ℤ := if 0 ≤ ⟪y, u i⟫ then 0 else -1
  let r (i : Fin m) : ℤ := if 0 ≤ ⟪y, u i⟫ then 1 else 0
  let C := {v : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪v, u i⟫ ∈ Icc (l i : ℝ) (r i : ℝ)}
  have abs_eq (v : EuclideanSpace ℝ (Fin d))
      (hv : ∀ i, 0 ≤ ⟪y, u i⟫ → 0 ≤ ⟪v, u i⟫)
      (hv' : ∀ i, ¬ 0 ≤ ⟪y, u i⟫ → ⟪v, u i⟫ ≤ 0) (i : Fin m) :
      |⟪v, u i⟫| = (if 0 ≤ ⟪y, u i⟫ then (1 : ℝ) else -1) * ⟪v, u i⟫ := by
    split_ifs with h
    · simp [abs_of_nonneg (hv i h)]
    · simp [abs_of_nonpos (hv' i h)]
  let g : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    ∑ i, (a i * (if 0 ≤ ⟪y, u i⟫ then (1 : ℝ) else -1)) • innerₗ _ (u i)
  have hg (v : EuclideanSpace ℝ (Fin d)) :
      g v = ∑ i, a i * ((if 0 ≤ ⟪y, u i⟫ then (1 : ℝ) else -1) * ⟪v, u i⟫) := by
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply,
      mul_assoc, real_inner_comm (u _) v]
  let F : Set (EuclideanSpace ℝ (Fin d)) := {v | ⟪v, x⟫ ≤ g v}
  have FCC : Convex ℝ F := by
    have hF : F = (innerₗ _ x - g) ⁻¹' Iic (0 : ℝ) := by
      ext v
      simp [F, real_inner_comm x v]
    rw [hF]
    exact (convex_Iic (0 : ℝ)).linear_preimage _
  have Fclosed : IsClosed F := isClosed_le (continuous_id.inner continuous_const) g.continuous_of_finiteDimensional
  have Cconv : Convex ℝ C := by
    intro v hv w hw s t hs' ht' hst i
    simpa [inner_add_left, real_inner_smul_left] using
      (convex_Icc (l i : ℝ) (r i : ℝ)) (hv i) (hw i) hs' ht' hst
  have EC : C.extremePoints ℝ ⊆ F := by
    intro v hv
    have hz := integral_vertices u l r hu hv
    have hvi := hx v hz
    change ⟪v, x⟫ ≤ g v
    rw [hg]
    refine hvi.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    congr 1
    have hh := hv.1 i
    obtain ⟨n, hn⟩ := hz i
    split_ifs with hi
    · have h : (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1 := by
        simpa [l, r, hi, hn] using hh
      have hlo : (0 : ℤ) ≤ n := by exact_mod_cast h.1
      have hhi : n ≤ 1 := by exact_mod_cast h.2
      interval_cases n <;> norm_num [hn]
    · have h : (-1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 0 := by
        simpa [l, r, hi, hn] using hh
      have hlo : (-1 : ℤ) ≤ n := by exact_mod_cast h.1
      have hhi : n ≤ 0 := by exact_mod_cast h.2
      interval_cases n <;> norm_num [hn]
  have hCF : C ⊆ F := by
    have hC : IsCompact C := compact_box_slice u hs _ _
    rw [← closure_convexHull_extremePoints hC Cconv]
    exact closure_minimal (convexHull_min EC FCC) Fclosed
  let M := 1 + ∑ i, |⟪y, u i⟫|
  have hM : 0 < M := by
    have : 0 ≤ ∑ i, |⟪y, u i⟫| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M]
    linarith
  have hMC : M⁻¹ • y ∈ C := by
    intro i
    have hi : |⟪y, u i⟫| ≤ M := by
      have hh := Finset.single_le_sum (f := fun j => |⟪y, u j⟫|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      dsimp [M]
      linarith
    have hbound := abs_le.mp hi
    change ⟪M⁻¹ • y, u i⟫ ∈ Icc (l i : ℝ) (r i : ℝ)
    rw [real_inner_smul_left, ← div_eq_inv_mul]
    by_cases h : 0 ≤ ⟪y, u i⟫
    · simpa [l, r, h] using ⟨div_nonneg h hM.le, (div_le_one hM).mpr hbound.2⟩
    · simpa [l, r, h] using ⟨(le_div_iff₀ hM).mpr (by simpa using hbound.1),
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hM.le⟩
  have hF : ⟪M⁻¹ • y, x⟫ ≤ g (M⁻¹ • y) := hCF hMC
  rw [real_inner_smul_left, map_smul, smul_eq_mul,
    mul_le_mul_iff_right₀ (inv_pos.mpr hM), hg] at hF
  simpa only [← abs_eq y (fun _ h => h) (fun _ h => le_of_not_ge h)] using hF

private lemma mem_lattice_iff_integral_repr
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ lattice b ↔ ∀ j, ∃ n : ℤ, b.repr v j = n := by
  classical
  unfold lattice
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩ j
    use n j
    simp [← Int.cast_smul_eq_zsmul ℝ, Finsupp.single_apply]
  · intro h
    choose n hn using h
    exact ⟨n, by simpa only [← Int.cast_smul_eq_zsmul ℝ, ← hn] using b.sum_repr v⟩

/-- A spanning unimodular system of generators yields a Euclidean Voronoi
cell via the quadratic form given by the sum of weighted squares. -/
private lemma unimodular_zonotope_voronoi
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hs : Submodule.span ℝ (range u) = ⊤)
    (hu : ∀ (I : Fin d → Fin m) (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ j, b j = u (I j)) → ∀ i j, ∃ n : ℤ, b.repr (u i) j = n)
    (c : EuclideanSpace ℝ (Fin d)) (P : Set (EuclideanSpace ℝ (Fin d)))
    (hP : P = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ a i) ∧ c + ∑ i, t i • u i = x}) :
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))), A '' P = voronoiCell b := by
  classical
  obtain ⟨b₀, hb₀⟩ := basis_in_spanning_set _ hs
  choose I hI using hb₀
  let D : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ _).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm
  obtain ⟨L, hL⟩ := weighted_inner_product u a ha hs
  let b := b₀.dualBasis.map (D.symm.trans L)
  have he (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) : b.repr (L v) j = ⟪v, b₀ j⟫ := by
    have hDv : (D.symm.trans L) (D v) = L v := by simp
    rw [← hDv]
    simp [b, D]
  have hb (v : EuclideanSpace ℝ (Fin d)) :
      L v ∈ lattice b ↔ ∀ i, ∃ n : ℤ, ⟪v, u i⟫ = n := by
    rw [mem_lattice_iff_integral_repr]
    simp_rw [he]
    constructor
    · intro h i
      choose z hz using h
      choose n hn using hu I b₀ (fun j => (hI j).symm) i
      refine ⟨∑ j, n j * z j, ?_⟩
      conv_lhs => rw [← b₀.sum_repr (u i)]
      simp only [inner_sum, real_inner_smul_right, hn, hz, Int.cast_sum, Int.cast_mul]
    · intro h j
      rw [← hI j]
      exact h (I j)
  let L' := L.toLinearMap.adjoint
  have hL' : Function.Injective L' := by
    apply LinearMap.ker_eq_bot.mp
    rw [L'.ker.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨y, rfl⟩ := L.surjective x
    have hh := LinearMap.adjoint_inner_left L.toLinearMap y (L y)
    change ⟪L' (L y), y⟫ = ⟪L y, L y⟫ at hh
    rw [hx, inner_zero_left] at hh
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp hh.symm
  let J := (LinearEquiv.ofInjectiveEndo L' hL').symm
  have hj (x v : EuclideanSpace ℝ (Fin d)) : ⟪J x, L v⟫ = ⟪x, v⟫ := by
    calc
      _ = ⟪L' (J x), v⟫ := (LinearMap.adjoint_inner_left L.toLinearMap v (J x)).symm
      _ = _ := by
        change ⟪(LinearEquiv.ofInjectiveEndo L' hL') (J x), v⟫ = _
        rw [LinearEquiv.apply_symm_apply]
  have hv (x : EuclideanSpace ℝ (Fin d)) :
      J x ∈ voronoiCell b ↔ ∀ v : EuclideanSpace ℝ (Fin d),
        (∀ i, ∃ n : ℤ, ⟪v, u i⟫ = n) → ⟪v, x⟫ ≤ ∑ i, a i * ⟪v, u i⟫ ^ 2 := by
    have comp (v : EuclideanSpace ℝ (Fin d)) :
        ‖J x‖ ≤ ‖J x - L v‖ ↔ ⟪v, x⟫ ≤ ∑ i, a i * ⟪v, u i⟫ ^ 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq (L v), hL, hj, real_inner_comm x v]
      simp_rw [← sq, mul_assoc (2 : ℝ), ← Finset.mul_sum]
      constructor <;> intro h <;> linarith
    constructor
    · intro h v hInt
      exact (comp v).mp (h (L v) ((hb v).mpr hInt))
    · intro h w hw
      obtain ⟨v, rfl⟩ := L.surjective w
      exact (comp v).mpr (h v ((hb v).mp hw))
  let A := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)).trans J.toAffineEquiv
  have hA (x : EuclideanSpace ℝ (Fin d)) : A (c + x) = J x := by
    change J (-c + (c + x)) = J x
    rw [← add_assoc, neg_add_cancel, zero_add]
  refine ⟨A, b, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := J.surjective y
  rw [hv]
  constructor
  · rintro ⟨z, hz, hez⟩
    rw [hP] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hA] at hez
    have hx := (zonotope_support u a (fun i => (ha i).le) x).mp ⟨t, ht, J.injective hez⟩
    intro v hInt
    refine (hx v).trans (Finset.sum_le_sum fun i _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (ha i).le
    obtain ⟨n, hn⟩ := hInt i
    rw [hn]
    by_cases h : n = 0
    · simp [h]
    · have hge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
      have hh := mul_le_mul_of_nonneg_right hge (abs_nonneg (n : ℝ))
      simpa only [one_mul, ← sq, sq_abs] using hh
  · intro hx
    have hx' := lattice_inequalities_imply_support u a hs hu hx
    obtain ⟨t, ht, htx⟩ := (zonotope_support u a (fun i => (ha i).le) x).mpr hx'
    exact ⟨c + x, by rw [hP]; exact ⟨t, ht, by rw [htx]⟩, hA x⟩

/-- The two vectors of a planar basis and their sum form a unimodular system. -/
private lemma planar_unimodular_triple (p q : EuclideanSpace ℝ (Fin 2))
    (I : Fin 2 → Fin 3) (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hb : ∀ j, b j = (![p, q, p + q] : Fin 3 → _) (I j)) :
    ∀ i j, ∃ n : ℤ, b.repr ((![p, q, p + q] : Fin 3 → _) i) j = n := by
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (range b)
  have hL (j : Fin 2) : (![p, q, p + q] : Fin 3 → _) (I j) ∈ L := by
    rw [← hb]
    exact Submodule.subset_span (mem_range_self j)
  have hinj : I 0 ≠ I 1 := by
    intro he
    have hh : b 0 = b 1 := by rw [hb 0, hb 1, he]
    exact (by decide : (0 : Fin 2) ≠ 1) (b.injective hh)
  have allmem : ∀ i : Fin 3, (![p, q, p + q] : Fin 3 → _) i ∈ L := by
    have h₀ := hL 0
    have h₁ := hL 1
    generalize hI₀ : I 0 = i₀ at h₀ hinj
    generalize hI₁ : I 1 = i₁ at h₁ hinj
    suffices h : p ∈ L ∧ q ∈ L by
      intro i
      fin_cases i
      · exact h.1
      · exact h.2
      · exact L.add_mem h.1 h.2
    fin_cases i₀ <;> fin_cases i₁ <;> try exact (hinj rfl).elim
    · exact ⟨h₀, h₁⟩
    · exact ⟨h₀, by simpa using L.sub_mem h₁ h₀⟩
    · exact ⟨h₁, h₀⟩
    · exact ⟨by simpa using L.sub_mem h₁ h₀, h₀⟩
    · exact ⟨h₁, by simpa using L.sub_mem h₀ h₁⟩
    · exact ⟨by simpa using L.sub_mem h₀ h₁, h₁⟩
  intro i
  exact (mem_lattice_iff_integral_repr b _).mp (allmem i)

private lemma span_pos_rescaled
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hs : Submodule.span ℝ (range u) = ⊤) :
    Submodule.span ℝ (range fun i => (a i)⁻¹ • u i) = ⊤ := by
  rw [← top_le_iff, ← hs]
  apply Submodule.span_le.mpr
  rintro - ⟨i, rfl⟩
  have hh := Submodule.smul_mem (Submodule.span ℝ (range fun i => (a i)⁻¹ • u i))
    (a i) (Submodule.subset_span (mem_range_self i))
  rwa [smul_smul, mul_inv_cancel₀ (ha i).ne', one_smul] at hh

private lemma rescale_segments
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (c : EuclideanSpace ℝ (Fin d)) :
    {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x} =
    {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ a i) ∧ c + ∑ i, t i • ((a i)⁻¹ • u i) = x} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i => a i * t i, fun i => ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (ha i)]
      simpa using mul_le_mul_of_nonneg_left (ht i) (ha i).le
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (ha i).ne', one_mul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i => t i * (a i)⁻¹, fun i => ?_, by simp only [smul_smul]⟩
    · rw [abs_mul, abs_of_pos (inv_pos.mpr (ha i))]
      simpa [(ha i).ne'] using mul_le_mul_of_nonneg_right (ht i) (inv_pos.mpr (ha i)).le

/-- Fedorov's planar classification in Minkowski-sum form. A non-parallelotope
planar tile is a centrally symmetric hexagon, with three segment directions
which can be oriented and rescaled to a basis and its sum. -/
def H1 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 2)), IsParallelohedron P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      P = A '' {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1}) →
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (a : Fin 3 → ℝ), (∀ i, 0 < a i) ∧
      P = {x | ∃ t : Fin 3 → ℝ, (∀ i, |t i| ≤ a i) ∧
        c + ∑ i, t i • (![e 0, e 1, e 0 + e 1] : Fin 3 → _) i = x}

/-- Minkowski and Venkov's facet symmetry, with the zonotope characterization
by centrally symmetric two-dimensional faces, gives a segment-sum
presentation for every three-dimensional parallelohedron. -/
def H2 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 3)), IsParallelohedron P →
    ∃ (m : ℕ) (c : EuclideanSpace ℝ (Fin 3)) (u : Fin m → EuclideanSpace ℝ (Fin 3)),
      Submodule.span ℝ (range u) = ⊤ ∧
      P = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}

/-- McMullen's space-tiling zonotope criterion in dimension three. The segment
generators of a full-dimensional translative tile can be scaled to a
unimodular system, as in Deza and Grishukhin's regularity condition. -/
def H3 : Prop :=
  ∀ (m : ℕ) (c : EuclideanSpace ℝ (Fin 3)) (u : Fin m → EuclideanSpace ℝ (Fin 3)),
    Submodule.span ℝ (range u) = ⊤ →
    IsParallelohedron {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x} →
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧
      ∀ (I : Fin 3 → Fin m) (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
        (∀ j, b j = (a (I j))⁻¹ • u (I j)) →
        ∀ i j, ∃ n : ℤ, b.repr ((a i)⁻¹ • u i) j = n

theorem main : H1 → H2 → H3 → OMA.R_wp_in_parallelohedron_R1_H1_R1.H2 := by
  intro hplanar hzonotope hscale d hd hD _ P hP _ hnot
  have hdim : d = 2 ∨ d = 3 := by omega
  rcases hdim with rfl | rfl
  · obtain ⟨c, e, a, ha, he⟩ := hplanar P hP hnot
    let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 1, e 0 + e 1]
    have hs : Submodule.span ℝ (range u) = ⊤ := by
      apply top_unique
      rw [← e.span_eq]
      apply Submodule.span_mono
      rintro - ⟨j, rfl⟩
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    exact unimodular_zonotope_voronoi u a ha hs (planar_unimodular_triple _ _) c P he
  · obtain ⟨m, c, u, hs, hu⟩ := hzonotope P hP
    obtain ⟨a, ha, hUni⟩ := hscale m c u hs (hu ▸ hP)
    exact unimodular_zonotope_voronoi _ a ha (span_pos_rescaled u a ha hs) hUni c P
      (hu.trans (rescale_segments u a ha c))

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1
end ASM1

/- ===== verbatim: proofs/wp-in-parallelohedron.R1.H1.R1.H2.R1.H1.lean (import lines dropped, final theorem renamed) ===== -/
section ASM2

-- Proof of wp-in-parallelohedron.R1.H1.R1.H2.R1.H1
-- Credit: @para1lel

namespace OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H1

open Set Module Finset OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace BigOperators Pointwise Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Part 1: Elementary 2D Euclidean linear algebra -/

private def mkE2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma mkE2_zero (a b : ℝ) : (mkE2 a b) 0 = a := rfl
private lemma mkE2_one (a b : ℝ) : (mkE2 a b) 1 = b := rfl

private lemma e2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private def rot90 (v : E2) : E2 := mkE2 (-(v 1)) (v 0)

private def cross (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma rot90_zero (v : E2) : (rot90 v) 0 = -(v 1) := rfl
private lemma rot90_one (v : E2) : (rot90 v) 1 = v 0 := rfl

private lemma inner_eq (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma rot90_add (x y : E2) : rot90 (x + y) = rot90 x + rot90 y := by
  apply e2_ext
  · change -((x + y) 1) = -(x 1) + -(y 1); simp [PiLp.add_apply]; ring
  · change (x + y) 0 = x 0 + y 0; simp [PiLp.add_apply]

private lemma rot90_sub (x y : E2) : rot90 (x - y) = rot90 x - rot90 y := by
  apply e2_ext
  · change -((x - y) 1) = -(x 1) - -(y 1); simp [PiLp.sub_apply]; ring
  · change (x - y) 0 = x 0 - y 0; simp [PiLp.sub_apply]

private lemma rot90_smul (c : ℝ) (x : E2) : rot90 (c • x) = c • rot90 x := by
  apply e2_ext
  · change -((c • x) 1) = c * -(x 1); simp [PiLp.smul_apply]
  · change (c • x) 0 = c * x 0; simp [PiLp.smul_apply]

private lemma rot90_neg (x : E2) : rot90 (-x) = -rot90 x := by
  apply e2_ext
  · change -((-x) 1) = -(-(x 1)); simp [PiLp.neg_apply]
  · change (-x) 0 = -(x 0); simp [PiLp.neg_apply]

private lemma rot90_rot90 (x : E2) : rot90 (rot90 x) = -x := by
  apply e2_ext
  · change -(x 0) = (-x) 0; simp [PiLp.neg_apply]
  · change -(x 1) = (-x) 1; simp [PiLp.neg_apply]

private lemma norm_rot90 (u : E2) : ‖rot90 u‖ = ‖u‖ := by
  have hsq : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, rot90_zero, rot90_one]
    ring
  nlinarith [norm_nonneg (rot90 u), norm_nonneg u]

private lemma inner_rot90_self (u : E2) : ⟪u, rot90 u⟫ = 0 := by
  rw [inner_eq, rot90_zero, rot90_one]
  ring

private lemma inner_rot90_left (u v : E2) : ⟪rot90 u, v⟫ = cross u v := by
  rw [inner_eq, rot90_zero, rot90_one, cross]
  ring

private lemma inner_rot90_right (u v : E2) : ⟪u, rot90 v⟫ = -cross u v := by
  rw [inner_eq, rot90_zero, rot90_one, cross]
  ring

private lemma cross_anticomm (u v : E2) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma cross_self (u : E2) : cross u u = 0 := by
  simp [cross]; ring

private lemma decomp_orthonormal {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    x = ⟪u, x⟫ • u + ⟪rot90 u, x⟫ • rot90 u := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_eq u
    rw [hu] at this
    linarith
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq, rot90_zero, rot90_one]
    calc
      x 0 = (u 0 ^ 2 + u 1 ^ 2) * x 0 := by rw [h1, one_mul]
      _ = (u 0 * x 0 + u 1 * x 1) * u 0 + (-u 1 * x 0 + u 0 * x 1) * -u 1 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq, rot90_zero, rot90_one]
    calc
      x 1 = (u 0 ^ 2 + u 1 ^ 2) * x 1 := by rw [h1, one_mul]
      _ = (u 0 * x 0 + u 1 * x 1) * u 1 + (-u 1 * x 0 + u 0 * x 1) * u 0 := by ring

private lemma inner_decomp_unit {u : E2} (hu : ‖u‖ = 1) (a b : ℝ) :
    ⟪u, a • u + b • rot90 u⟫ = a ∧ ⟪rot90 u, a • u + b • rot90 u⟫ = b := by
  have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h2 : ⟪rot90 u, rot90 u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  have h3 : ⟪u, rot90 u⟫ = 0 := inner_rot90_self u
  have h4 : ⟪rot90 u, u⟫ = 0 := by rw [real_inner_comm, h3]
  constructor
  · rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h3]; ring
  · rw [inner_add_right, inner_smul_right, inner_smul_right, h4, h2]; ring

private lemma unit_eq_or_neg_of_cross_zero {u v : E2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : cross u v = 0) : v = u ∨ v = -u := by
  have hdec := decomp_orthonormal hu v
  rw [inner_rot90_left, hc, zero_smul, add_zero] at hdec
  have hnorm : |⟪u, v⟫| = 1 := by
    have h2 : ‖v‖ = |⟪u, v⟫| * ‖u‖ := by
      conv_lhs => rw [hdec]
      rw [norm_smul, Real.norm_eq_abs]
    rw [hu, hv, mul_one] at h2
    exact h2.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h | h
  · left; rw [h, one_smul] at hdec; exact hdec
  · right; rw [h, neg_one_smul] at hdec; exact hdec

private lemma unit_eq_or_neg_of_inner_zero {u w : E2} (hu : ‖u‖ = 1) (hw : w ≠ 0)
    (hi : ⟪u, w⟫ = 0) :
    u = ‖rot90 w‖⁻¹ • rot90 w ∨ u = -(‖rot90 w‖⁻¹ • rot90 w) := by
  have hrw : ‖rot90 w‖ ≠ 0 := by rw [norm_rot90]; exact norm_ne_zero_iff.mpr hw
  set v : E2 := ‖rot90 w‖⁻¹ • rot90 w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hrw]
  have hc : cross v u = 0 := by
    rw [← inner_rot90_left]
    change ⟪rot90 (‖rot90 w‖⁻¹ • rot90 w), u⟫ = 0
    rw [rot90_smul, rot90_rot90, inner_smul_left, inner_neg_left, real_inner_comm, hi]
    simp
  exact unit_eq_or_neg_of_cross_zero hv hu hc

/-! ### Part 2: H-representation and faces of a 2D convex polygon -/

private noncomputable def hSupp (S : Finset E2) (hS : S.Nonempty) (u : E2) : ℝ :=
  S.sup' hS (fun s => ⟪u, s⟫)

private lemma inner_le_hSupp {S : Finset E2} {hS : S.Nonempty} {u x : E2}
    (hx : x ∈ convexHull ℝ (S : Set E2)) : ⟪u, x⟫ ≤ hSupp S hS u := by
  have hconv : Convex ℝ {y : E2 | ⟪u, y⟫ ≤ hSupp S hS u} := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    have ha' : ⟪u, a⟫ ≤ hSupp S hS u := ha
    have hb' : ⟪u, b⟫ ≤ hSupp S hS u := hb
    change ⟪u, t₁ • a + t₂ • b⟫ ≤ hSupp S hS u
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      t₁ * ⟪u, a⟫ + t₂ * ⟪u, b⟫ ≤ t₁ * hSupp S hS u + t₂ * hSupp S hS u := by gcongr
      _ = (t₁ + t₂) * hSupp S hS u := by ring
      _ = hSupp S hS u := by rw [hsum, one_mul]
  have hsub : (S : Set E2) ⊆ {y : E2 | ⟪u, y⟫ ≤ hSupp S hS u} := by
    intro s hs
    exact Finset.le_sup' (f := fun s => ⟪u, s⟫) (Finset.mem_coe.mp hs)
  exact convexHull_min hsub hconv hx

private lemma exists_mem_S_inner_eq_hSupp (S : Finset E2) (hS : S.Nonempty) (u : E2) :
    ∃ s ∈ S, ⟪u, s⟫ = hSupp S hS u := by
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup' hS (fun s => ⟪u, s⟫)
  exact ⟨s, hs, h.symm⟩

private lemma hSupp_smul_pos {S : Finset E2} {hS : S.Nonempty} {c : ℝ} (hc : 0 < c) (u : E2) :
    hSupp S hS (c • u) = c * hSupp S hS u := by
  apply le_antisymm
  · rw [hSupp, Finset.sup'_le_iff]
    intro s hs
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun s => ⟪u, s⟫) hs) hc.le
  · obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS u
    rw [← hseq]
    have hle : ⟪c • u, s⟫ ≤ hSupp S hS (c • u) :=
      Finset.le_sup' (f := fun s => ⟪c • u, s⟫) hs
    rw [inner_smul_left] at hle
    simpa only [RCLike.conj_to_real] using hle

private lemma face_eq_convexHull_filter {S : Finset E2} (hS : S.Nonempty) (u : E2) :
    {x ∈ convexHull ℝ (S : Set E2) | ⟪u, x⟫ = hSupp S hS u} =
      convexHull ℝ ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) := by
  ext x
  constructor
  · rintro ⟨hx, hux⟩
    rw [_root_.convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw, hwsum, hz, rfl⟩
    have hcm : t.centerMass w z = ∑ i ∈ t, w i • z i := by
      rw [Finset.centerMass, hwsum, inv_one, one_smul]
    rw [hcm] at hux ⊢
    have hdiff_nonneg : ∀ i ∈ t, 0 ≤ w i * (hSupp S hS u - ⟪u, z i⟫) := by
      intro i hi
      refine mul_nonneg (hw i hi) ?_
      have hzi : z i ∈ S := Finset.mem_coe.mp (hz i hi)
      have hle : ⟪u, z i⟫ ≤ hSupp S hS u := Finset.le_sup' (f := fun s => ⟪u, s⟫) hzi
      linarith
    have hdiff_sum : ∑ i ∈ t, w i * (hSupp S hS u - ⟪u, z i⟫) = 0 := by
      have h1 : ∑ i ∈ t, w i * (hSupp S hS u - ⟪u, z i⟫) =
          (∑ i ∈ t, w i) * hSupp S hS u - ∑ i ∈ t, w i * ⟪u, z i⟫ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have h2 : ∑ i ∈ t, w i * ⟪u, z i⟫ = ⟪u, ∑ i ∈ t, w i • z i⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right]
      rw [h1, hwsum, one_mul, h2, hux, sub_self]
    have hall : ∀ i ∈ t, w i * (hSupp S hS u - ⟪u, z i⟫) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
    let t' := t.filter (fun i => w i ≠ 0)
    have ht'_sum : ∑ i ∈ t', w i = 1 := by
      rw [← hwsum]
      exact Finset.sum_filter_of_ne fun i _ hne => hne
    have ht'_val : ∑ i ∈ t', w i • z i = ∑ i ∈ t, w i • z i := by
      refine Finset.sum_filter_of_ne fun i _ hne => ?_
      intro hw0
      exact hne (by rw [hw0, zero_smul])
    rw [_root_.convexHull_eq]
    refine ⟨ι, t', w, z, ?_, ht'_sum, ?_, ?_⟩
    · intro i hi; exact hw i (Finset.mem_filter.mp hi).1
    · intro i hi
      obtain ⟨hit, hwnz⟩ := Finset.mem_filter.mp hi
      have hmul0 := hall i hit
      rcases mul_eq_zero.mp hmul0 with h0 | hsub0
      · exact (hwnz h0).elim
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hz i hit), by linarith⟩)
    · rw [Finset.centerMass, ht'_sum, inv_one, one_smul, ht'_val]
  · intro hx
    have hsub : ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) ⊆ (S : Set E2) := by
      intro s hs; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1
    refine ⟨convexHull_mono hsub hx, ?_⟩
    have hconv : Convex ℝ {y : E2 | ⟪u, y⟫ = hSupp S hS u} := by
      intro a ha b hb t₁ t₂ _ _ hsum
      have ha' : ⟪u, a⟫ = hSupp S hS u := ha
      have hb' : ⟪u, b⟫ = hSupp S hS u := hb
      change ⟪u, t₁ • a + t₂ • b⟫ = hSupp S hS u
      rw [inner_add_right, inner_smul_right, inner_smul_right, ha', hb']
      calc
        t₁ * hSupp S hS u + t₂ * hSupp S hS u = (t₁ + t₂) * hSupp S hS u := by ring
        _ = hSupp S hS u := by rw [hsum, one_mul]
    have hsub2 : ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) ⊆
        {y : E2 | ⟪u, y⟫ = hSupp S hS u} := by
      intro s hs; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    exact convexHull_min hsub2 hconv hx

private noncomputable def candNormals (S : Finset E2) : Finset E2 :=
  (S.offDiag.image fun p => ‖rot90 (p.2 - p.1)‖⁻¹ • rot90 (p.2 - p.1)) ∪
    (S.offDiag.image fun p => -(‖rot90 (p.2 - p.1)‖⁻¹ • rot90 (p.2 - p.1)))

private noncomputable def edgeNormals (S : Finset E2) (hS : S.Nonempty) : Finset E2 :=
  (candNormals S).filter fun u =>
    ‖u‖ = 1 ∧ 2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card

private lemma mem_edgeNormals_iff {S : Finset E2} (hS : S.Nonempty) {u : E2} (hu : ‖u‖ = 1) :
    u ∈ edgeNormals S hS ↔ 2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2.2
  · intro hcard
    refine Finset.mem_filter.mpr ⟨?_, hu, hcard⟩
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hcard)
    obtain ⟨hs₁S, hs₁eq⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨hs₂S, hs₂eq⟩ := Finset.mem_filter.mp hs₂
    have hdiff : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hperp : ⟪u, s₂ - s₁⟫ = 0 := by rw [inner_sub_right, hs₂eq, hs₁eq, sub_self]
    have hmem_off : (s₁, s₂) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hs₁S, hs₂S, hne⟩
    rcases unit_eq_or_neg_of_inner_zero hu hdiff hperp with h | h
    · rw [candNormals, Finset.mem_union]
      left
      exact Finset.mem_image.mpr ⟨(s₁, s₂), hmem_off, h.symm⟩
    · rw [candNormals, Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨(s₁, s₂), hmem_off, h.symm⟩

private lemma two_le_filter_of_exists_ne_in_face {S : Finset E2} (hS : S.Nonempty) (u : E2)
    {x y : E2} (hx : x ∈ convexHull ℝ (S : Set E2)) (hux : ⟪u, x⟫ = hSupp S hS u)
    (hy : y ∈ convexHull ℝ (S : Set E2)) (huy : ⟪u, y⟫ = hSupp S hS u) (hxy : x ≠ y) :
    2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card := by
  have hx' : x ∈ convexHull ℝ ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) := by
    rw [← face_eq_convexHull_filter hS u]; exact ⟨hx, hux⟩
  have hy' : y ∈ convexHull ℝ ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) := by
    rw [← face_eq_convexHull_filter hS u]; exact ⟨hy, huy⟩
  by_contra hlt
  have hle1 : (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨p, hp⟩
  have hsub : ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) ⊆ ({p} : Set E2) := by
    intro z hz
    exact Finset.mem_singleton.mp (hp (Finset.mem_coe.mp hz))
  have hx'' : x ∈ ({p} : Set E2) := by
    rw [← convexHull_singleton (𝕜 := ℝ) p]
    exact convexHull_mono hsub hx'
  have hy'' : y ∈ ({p} : Set E2) := by
    rw [← convexHull_singleton (𝕜 := ℝ) p]
    exact convexHull_mono hsub hy'
  exact hxy (by rw [Set.mem_singleton_iff.mp hx'', Set.mem_singleton_iff.mp hy''])

private lemma inner_lt_hSupp_of_mem_interior {S : Finset E2} (hS : S.Nonempty)
    {x u : E2} (hx : x ∈ interior (convexHull ℝ (S : Set E2))) (hu : u ≠ 0) :
    ⟪u, x⟫ < hSupp S hS u := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set t : ℝ := ε / (2 * ‖u‖)
  have ht_pos : 0 < t := by positivity
  have hdist : dist (x + t • u) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc
      ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [hnorm_pos.ne']
      _ < ε := by linarith
  have hmem : x + t • u ∈ convexHull ℝ (S : Set E2) := hball hdist
  have hle := inner_le_hSupp (hS := hS) (u := u) hmem
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < t * ‖u‖ ^ 2 := by positivity
  linarith

private lemma polygon_eq_iInter_halfspaces {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty) :
    convexHull ℝ (S : Set E2) =
      ⋂ u ∈ edgeNormals S hS, {x : E2 | ⟪u, x⟫ ≤ hSupp S hS u} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx u _
    exact inner_le_hSupp hx
  · intro hall
    by_contra hxnot
    have hclosed : IsClosed (convexHull ℝ (S : Set E2)) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed
    obtain ⟨f, α, hfx, hfP⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ (S : Set E2)) hclosed hxnot
    let v : E2 := -((InnerProductSpace.toDual ℝ E2).symm f)
    have hv_eq : ∀ y : E2, ⟪v, y⟫ = -f y := fun y => by
      simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨s, hs⟩ := hS
      have h1 := hfP s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs))
      have h2 : f x = 0 := by
        have := hv_eq x; rw [hv0, inner_zero_left] at this; linarith
      have h3 : f s = 0 := by
        have := hv_eq s; rw [hv0, inner_zero_left] at this; linarith
      linarith
    set u : E2 := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hux_gt : hSupp S hS u < ⟪u, x⟫ := by
      obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS u
      rw [← hseq]
      have hfs := hfP s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs))
      have h1 : ⟪u, s⟫ = ‖v‖⁻¹ * (-f s) := by
        rw [inner_smul_left]; simp only [RCLike.conj_to_real]; rw [hv_eq]
      have h2 : ⟪u, x⟫ = ‖v‖⁻¹ * (-f x) := by
        rw [inner_smul_left]; simp only [RCLike.conj_to_real]; rw [hv_eq]
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (norm_pos_iff.mpr hv_ne))
    let Su := S.filter fun s => ⟪u, s⟫ = hSupp S hS u
    by_cases hcard : 2 ≤ Su.card
    · have hu_mem : u ∈ edgeNormals S hS := (mem_edgeNormals_iff hS hu_norm).mpr hcard
      linarith [hall u hu_mem]
    · obtain ⟨s₀, hs₀S, hs₀eq⟩ := exists_mem_S_inner_eq_hSupp S hS u
      have hs₀Su : s₀ ∈ Su := Finset.mem_filter.mpr ⟨hs₀S, hs₀eq⟩
      have hSu_uniq : ∀ s ∈ Su, s = s₀ := by
        intro s hs
        by_contra hne
        have h2 : 2 ≤ Su.card := Finset.one_lt_card.mpr ⟨s, hs, s₀, hs₀Su, hne⟩
        exact hcard h2
      let T := S.erase s₀
      have hT_lt : ∀ s ∈ T, ⟪u, s - s₀⟫ < 0 := by
        intro s hs
        obtain ⟨hne, hsS⟩ := Finset.mem_erase.mp hs
        have hle : ⟪u, s⟫ ≤ hSupp S hS u := Finset.le_sup' (f := fun s => ⟪u, s⟫) hsS
        have hlt : ⟪u, s⟫ < hSupp S hS u := by
          refine lt_of_le_of_ne hle fun heq => hne (hSu_uniq s (Finset.mem_filter.mpr ⟨hsS, heq⟩))
        rw [inner_sub_right, hs₀eq]
        linarith
      have hT_ne : T.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hSsub : (S : Set E2) ⊆ ({s₀} : Set E2) := by
          intro s hs
          by_contra hne
          have hmemT : s ∈ T := Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hs⟩
          rw [hemp] at hmemT
          exact Finset.notMem_empty s hmemT
        obtain ⟨p, hp⟩ := hint
        have hp' : p ∈ ({s₀} : Set E2) := by
          rw [← convexHull_singleton (𝕜 := ℝ) s₀]
          exact convexHull_mono hSsub (interior_subset hp)
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
        have hlt := inner_lt_hSupp_of_mem_interior hS (u := u) hp hu_ne
        rw [Set.mem_singleton_iff.mp hp', hs₀eq] at hlt
        exact lt_irrefl _ hlt
      let slope : E2 → ℝ := fun s => ⟪rot90 u, s - s₀⟫ / (-⟪u, s - s₀⟫)
      obtain ⟨s₁, hs₁T, hs₁min⟩ := Finset.exists_min_image T slope hT_ne
      obtain ⟨s₂, hs₂T, hs₂max⟩ := Finset.exists_max_image T slope hT_ne
      set m₁ := slope s₁
      set m₂ := slope s₂
      have hm_lt : m₁ < m₂ := by
        refine lt_of_le_of_ne (hs₁min s₂ hs₂T) fun hmeq => ?_
        -- All points of S lie on the line orthogonal to rot90 u + m₁ • u
        set w : E2 := rot90 u + m₁ • u
        have hw_ne : w ≠ 0 := by
          intro hw0
          have h0 : ⟪rot90 u, w⟫ = 0 := by rw [hw0, inner_zero_right]
          have h1 : ⟪rot90 u, w⟫ = 1 := by
            have heq : w = m₁ • u + (1 : ℝ) • rot90 u := by
              rw [one_smul, add_comm]
            rw [heq]
            exact (inner_decomp_unit hu_norm m₁ 1).2
          linarith
        have hwall : ∀ s ∈ S, ⟪w, s⟫ = ⟪w, s₀⟫ := by
          intro s hs
          by_cases hss₀ : s = s₀
          · rw [hss₀]
          · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hss₀, hs⟩
            have hsm : slope s = m₁ := le_antisymm (hmeq ▸ hs₂max s hsT) (hs₁min s hsT)
            have hneg : 0 < -⟪u, s - s₀⟫ := by linarith [hT_lt s hsT]
            have hnum : ⟪rot90 u, s - s₀⟫ = m₁ * (-⟪u, s - s₀⟫) := by
              have := (div_eq_iff hneg.ne').mp hsm
              exact this
            have hsub0 : ⟪w, s - s₀⟫ = 0 := by
              rw [inner_add_left, inner_smul_left]
              simp only [RCLike.conj_to_real]
              linarith
            rw [inner_sub_right] at hsub0
            linarith
        have hSup_eq : hSupp S hS w = ⟪w, s₀⟫ := by
          apply le_antisymm
          · rw [hSupp, Finset.sup'_le_iff]; intro s hs; exact (hwall s hs).le
          · exact Finset.le_sup' (f := fun s => ⟪w, s⟫) hs₀S
        have hSup_neg : hSupp S hS (-w) = -⟪w, s₀⟫ := by
          apply le_antisymm
          · rw [hSupp, Finset.sup'_le_iff]
            intro s hs
            rw [inner_neg_left, hwall s hs]
          · have hle : ⟪-w, s₀⟫ ≤ hSupp S hS (-w) := Finset.le_sup' (f := fun s => ⟪-w, s⟫) hs₀S
            rwa [inner_neg_left] at hle
        obtain ⟨p, hp⟩ := hint
        have h1 := inner_lt_hSupp_of_mem_interior hS hp hw_ne
        have h2 := inner_lt_hSupp_of_mem_interior hS hp (neg_ne_zero.mpr hw_ne)
        rw [hSup_eq] at h1
        rw [hSup_neg, inner_neg_left] at h2
        linarith
      set wPlus : E2 := rot90 u + m₂ • u
      set wMinus : E2 := -rot90 u - m₁ • u
      have hwPlus_le : ∀ s ∈ S, ⟪wPlus, s - s₀⟫ ≤ 0 := by
        intro s hs
        by_cases hss₀ : s = s₀
        · rw [hss₀, sub_self, inner_zero_right]
        · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hss₀, hs⟩
          have hneg : 0 < -⟪u, s - s₀⟫ := by linarith [hT_lt s hsT]
          have hle : slope s ≤ m₂ := hs₂max s hsT
          have h1 : ⟪rot90 u, s - s₀⟫ ≤ m₂ * (-⟪u, s - s₀⟫) :=
            (div_le_iff₀ hneg).mp hle
          rw [inner_add_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          linarith
      have hwPlus_s2 : ⟪wPlus, s₂ - s₀⟫ = 0 := by
        have hneg : 0 < -⟪u, s₂ - s₀⟫ := by linarith [hT_lt s₂ hs₂T]
        have h1 : ⟪rot90 u, s₂ - s₀⟫ = m₂ * (-⟪u, s₂ - s₀⟫) :=
          (div_eq_iff hneg.ne').mp rfl
        rw [inner_add_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        linarith
      have hwMinus_le : ∀ s ∈ S, ⟪wMinus, s - s₀⟫ ≤ 0 := by
        intro s hs
        by_cases hss₀ : s = s₀
        · rw [hss₀, sub_self, inner_zero_right]
        · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hss₀, hs⟩
          have hneg : 0 < -⟪u, s - s₀⟫ := by linarith [hT_lt s hsT]
          have hle : m₁ ≤ slope s := hs₁min s hsT
          have h1 : m₁ * (-⟪u, s - s₀⟫) ≤ ⟪rot90 u, s - s₀⟫ :=
            (le_div_iff₀ hneg).mp hle
          rw [inner_sub_left, inner_neg_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          linarith
      have hwMinus_s1 : ⟪wMinus, s₁ - s₀⟫ = 0 := by
        have hneg : 0 < -⟪u, s₁ - s₀⟫ := by linarith [hT_lt s₁ hs₁T]
        have h1 : ⟪rot90 u, s₁ - s₀⟫ = m₁ * (-⟪u, s₁ - s₀⟫) :=
          (div_eq_iff hneg.ne').mp rfl
        rw [inner_sub_left, inner_neg_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        linarith
      have hsum_w : wPlus + wMinus = (m₂ - m₁) • u := by
        simp only [wPlus, wMinus, sub_smul]
        abel
      have hsum_pos : 0 < ⟪wPlus, x - s₀⟫ + ⟪wMinus, x - s₀⟫ := by
        rw [← inner_add_left, hsum_w, inner_smul_left]
        simp only [RCLike.conj_to_real]
        have hux_sub : 0 < ⟪u, x - s₀⟫ := by rw [inner_sub_right, hs₀eq]; linarith
        exact mul_pos (sub_pos.mpr hm_lt) hux_sub
      have hwPlus_ne : wPlus ≠ 0 := by
        intro h0
        have h1 : ⟪rot90 u, wPlus⟫ = 0 := by rw [h0, inner_zero_right]
        have h2 : ⟪rot90 u, wPlus⟫ = 1 := by
          have heq : wPlus = m₂ • u + (1 : ℝ) • rot90 u := by
            rw [one_smul, add_comm]
          rw [heq]
          exact (inner_decomp_unit hu_norm m₂ 1).2
        linarith
      have hwMinus_ne : wMinus ≠ 0 := by
        intro h0
        have h1 : ⟪rot90 u, wMinus⟫ = 0 := by rw [h0, inner_zero_right]
        have h2 : ⟪rot90 u, wMinus⟫ = -1 := by
          have heq : wMinus = (-m₁) • u + (-1 : ℝ) • rot90 u := by
            simp only [wMinus, neg_smul, one_smul, sub_eq_add_neg]
            rw [add_comm]
          rw [heq]
          exact (inner_decomp_unit hu_norm (-m₁) (-1)).2
        linarith
      have hfinish : ∀ (w : E2) (sw : E2), w ≠ 0 → sw ∈ S → sw ≠ s₀ →
          (∀ s ∈ S, ⟪w, s - s₀⟫ ≤ 0) → ⟪w, sw - s₀⟫ = 0 → 0 < ⟪w, x - s₀⟫ → False := by
        intro w sw hwne hswS hswne hwle hwsweq hwxpos
        set uw : E2 := ‖w‖⁻¹ • w
        have huw_norm : ‖uw‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwne)]
        have hinv_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hwne)
        have hSup_uw : hSupp S hS uw = ⟪uw, s₀⟫ := by
          apply le_antisymm
          · rw [hSupp, Finset.sup'_le_iff]
            intro s hs
            have h1 := hwle s hs
            rw [inner_sub_right] at h1
            rw [inner_smul_left, inner_smul_left]
            simp only [RCLike.conj_to_real]
            exact mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
          · exact Finset.le_sup' (f := fun s => ⟪uw, s⟫) hs₀S
        have hsw_eq : ⟪uw, sw⟫ = hSupp S hS uw := by
          rw [hSup_uw, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          rw [inner_sub_right] at hwsweq
          have hEq : ⟪w, sw⟫ = ⟪w, s₀⟫ := by linarith
          rw [hEq]
        have hcard2 : 2 ≤ (S.filter fun s => ⟪uw, s⟫ = hSupp S hS uw).card :=
          Finset.one_lt_card.mpr ⟨sw, Finset.mem_filter.mpr ⟨hswS, hsw_eq⟩,
            s₀, Finset.mem_filter.mpr ⟨hs₀S, hSup_uw.symm⟩, hswne⟩
        have huw_mem : uw ∈ edgeNormals S hS := (mem_edgeNormals_iff hS huw_norm).mpr hcard2
        have hle_x := hall uw huw_mem
        rw [hSup_uw, inner_smul_left, inner_smul_left] at hle_x
        simp only [RCLike.conj_to_real] at hle_x
        rw [inner_sub_right] at hwxpos
        have : ⟪w, x⟫ ≤ ⟪w, s₀⟫ := le_of_mul_le_mul_left hle_x hinv_pos
        linarith
      by_cases hp : 0 < ⟪wPlus, x - s₀⟫
      · exact hfinish wPlus s₂ hwPlus_ne (Finset.mem_erase.mp hs₂T).2 (Finset.mem_erase.mp hs₂T).1
          hwPlus_le hwPlus_s2 hp
      · exact hfinish wMinus s₁ hwMinus_ne (Finset.mem_erase.mp hs₁T).2 (Finset.mem_erase.mp hs₁T).1
          hwMinus_le hwMinus_s1 (by linarith)

private lemma interior_polygon_eq {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty) :
    interior (convexHull ℝ (S : Set E2)) =
      ⋂ u ∈ edgeNormals S hS, {x : E2 | ⟪u, x⟫ < hSupp S hS u} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx u hu
    have hu_norm : ‖u‖ = 1 := (Finset.mem_filter.mp hu).2.1
    exact inner_lt_hSupp_of_mem_interior hS hx (by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm)
  · intro hlt
    have hopen : IsOpen (⋂ u ∈ edgeNormals S hS, {y : E2 | ⟪u, y⟫ < hSupp S hS u}) := by
      refine (edgeNormals S hS).finite_toSet.isOpen_biInter fun u _ => ?_
      exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hsub : (⋂ u ∈ edgeNormals S hS, {y : E2 | ⟪u, y⟫ < hSupp S hS u}) ⊆
        convexHull ℝ (S : Set E2) := by
      rw [polygon_eq_iInter_halfspaces hS hint]
      intro y hy
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy ⊢
      exact fun u hu => (hy u hu).le
    exact interior_maximal hsub hopen (by simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hlt)

private lemma closure_interior_polygon_eq {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty) :
    closure (interior (convexHull ℝ (S : Set E2))) = convexHull ℝ (S : Set E2) := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed
  · intro x hx
    obtain ⟨x₀, hx₀⟩ := hint
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx_le : ∀ u ∈ edgeNormals S hS, ⟪u, x⟫ ≤ hSupp S hS u := fun u _ => inner_le_hSupp hx
    have hx₀_lt : ∀ u ∈ edgeNormals S hS, ⟪u, x₀⟫ < hSupp S hS u := by
      rw [interior_polygon_eq hS ⟨x₀, hx₀⟩] at hx₀
      simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hx₀
    set d := ‖x₀ - x‖ + 1
    have hd_pos : 0 < d := by positivity
    set t : ℝ := min (1 / 2) (ε / (2 * d))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • x + t • x₀, ?_, ?_⟩
    · rw [interior_polygon_eq hS ⟨x₀, hx₀⟩]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro u hu
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : (1 - t) * ⟪u, x⟫ ≤ (1 - t) * hSupp S hS u :=
        mul_le_mul_of_nonneg_left (hx_le u hu) (by linarith)
      have h2 : t * ⟪u, x₀⟫ < t * hSupp S hS u :=
        mul_lt_mul_of_pos_left (hx₀_lt u hu) ht_pos
      linarith
    · rw [dist_eq_norm]
      have heq : x - ((1 - t) • x + t • x₀) = (-t) • (x₀ - x) := by module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have ht_le : t ≤ ε / (2 * d) := min_le_right _ _
      calc
        t * ‖x₀ - x‖ ≤ (ε / (2 * d)) * d := by
          gcongr
          linarith
        _ = ε / 2 := by field_simp [hd_pos.ne']
        _ < ε := by linarith

/-! ### Part 3: Face intervals, lattice finiteness, and opposite edges of equal length -/

private lemma edgeNormals_norm {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : ‖u‖ = 1 :=
  (Finset.mem_filter.mp hu).2.1

private lemma edgeNormals_ne_zero {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : u ≠ 0 := by
  intro h0
  have h1 := edgeNormals_norm hu
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma edgeNormals_card_ge_two {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : 2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card :=
  (Finset.mem_filter.mp hu).2.2

private lemma edgeNormals_face_nonempty {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (edgeNormals_card_ge_two hu))

private noncomputable def edgeMin {S : Finset E2} {hS : S.Nonempty} (u : E2)
    (hu : u ∈ edgeNormals S hS) : ℝ :=
  (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).inf' (edgeNormals_face_nonempty hu) (fun s => ⟪rot90 u, s⟫)

private noncomputable def edgeMax {S : Finset E2} {hS : S.Nonempty} (u : E2)
    (hu : u ∈ edgeNormals S hS) : ℝ :=
  (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).sup' (edgeNormals_face_nonempty hu) (fun s => ⟪rot90 u, s⟫)

private lemma edgeMin_lt_edgeMax {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : edgeMin u hu < edgeMax u hu := by
  have hcard := edgeNormals_card_ge_two hu
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hcard)
  have hu_norm := edgeNormals_norm hu
  have h1 : ⟪u, s₁⟫ = hSupp S hS u := (Finset.mem_filter.mp hs₁).2
  have h2 : ⟪u, s₂⟫ = hSupp S hS u := (Finset.mem_filter.mp hs₂).2
  have hdiff : ⟪rot90 u, s₁⟫ ≠ ⟪rot90 u, s₂⟫ := by
    intro heq
    apply hne
    rw [decomp_orthonormal hu_norm s₁, decomp_orthonormal hu_norm s₂, h1, h2, heq]
  have hle₁ : edgeMin u hu ≤ ⟪rot90 u, s₁⟫ :=
    Finset.inf'_le (f := fun s => ⟪rot90 u, s⟫) hs₁
  have hle₂ : edgeMin u hu ≤ ⟪rot90 u, s₂⟫ :=
    Finset.inf'_le (f := fun s => ⟪rot90 u, s⟫) hs₂
  have hge₁ : ⟪rot90 u, s₁⟫ ≤ edgeMax u hu :=
    Finset.le_sup' (f := fun s => ⟪rot90 u, s⟫) hs₁
  have hge₂ : ⟪rot90 u, s₂⟫ ≤ edgeMax u hu :=
    Finset.le_sup' (f := fun s => ⟪rot90 u, s⟫) hs₂
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · linarith
  · linarith

private lemma mem_face_iff_coord {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) (x : E2) :
    (x ∈ convexHull ℝ (S : Set E2) ∧ ⟪u, x⟫ = hSupp S hS u) ↔
      ∃ t ∈ Set.Icc (edgeMin u hu) (edgeMax u hu), x = hSupp S hS u • u + t • rot90 u := by
  have hu_norm := edgeNormals_norm hu
  let Su := S.filter fun s => ⟪u, s⟫ = hSupp S hS u
  have hSu_ne : Su.Nonempty := edgeNormals_face_nonempty hu
  constructor
  · rintro ⟨hx, hux⟩
    have hxf : x ∈ convexHull ℝ (Su : Set E2) := by
      rw [← face_eq_convexHull_filter hS u]; exact ⟨hx, hux⟩
    have hconv : Convex ℝ {y : E2 | edgeMin u hu ≤ ⟪rot90 u, y⟫ ∧ ⟪rot90 u, y⟫ ≤ edgeMax u hu} := by
      intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      change edgeMin u hu ≤ ⟪rot90 u, t₁ • a + t₂ • b⟫ ∧ ⟪rot90 u, t₁ • a + t₂ • b⟫ ≤ edgeMax u hu
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      constructor
      · calc
          edgeMin u hu = (t₁ + t₂) * edgeMin u hu := by rw [hsum, one_mul]
          _ = t₁ * edgeMin u hu + t₂ * edgeMin u hu := by ring
          _ ≤ t₁ * ⟪rot90 u, a⟫ + t₂ * ⟪rot90 u, b⟫ := by gcongr
      · calc
          t₁ * ⟪rot90 u, a⟫ + t₂ * ⟪rot90 u, b⟫ ≤ t₁ * edgeMax u hu + t₂ * edgeMax u hu := by gcongr
          _ = (t₁ + t₂) * edgeMax u hu := by ring
          _ = edgeMax u hu := by rw [hsum, one_mul]
    have hsub : (Su : Set E2) ⊆
        {y : E2 | edgeMin u hu ≤ ⟪rot90 u, y⟫ ∧ ⟪rot90 u, y⟫ ≤ edgeMax u hu} := by
      intro s hs
      have hs' := Finset.mem_coe.mp hs
      exact ⟨Finset.inf'_le (f := fun s => ⟪rot90 u, s⟫) hs',
        Finset.le_sup' (f := fun s => ⟪rot90 u, s⟫) hs'⟩
    have hxI := convexHull_min hsub hconv hxf
    refine ⟨⟪rot90 u, x⟫, hxI, ?_⟩
    conv_lhs => rw [decomp_orthonormal hu_norm x, hux]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    obtain ⟨s₁, hs₁, hs₁eq⟩ := Finset.exists_mem_eq_inf' hSu_ne (fun s => ⟪rot90 u, s⟫)
    obtain ⟨s₂, hs₂, hs₂eq⟩ := Finset.exists_mem_eq_sup' hSu_ne (fun s => ⟪rot90 u, s⟫)
    have hlen : 0 < edgeMax u hu - edgeMin u hu := sub_pos.mpr (edgeMin_lt_edgeMax hu)
    have hs₁_decomp : s₁ = hSupp S hS u • u + edgeMin u hu • rot90 u := by
      conv_lhs => rw [decomp_orthonormal hu_norm s₁]
      rw [(Finset.mem_filter.mp hs₁).2, ← hs₁eq]
      rfl
    have hs₂_decomp : s₂ = hSupp S hS u • u + edgeMax u hu • rot90 u := by
      conv_lhs => rw [decomp_orthonormal hu_norm s₂]
      rw [(Finset.mem_filter.mp hs₂).2, ← hs₂eq]
      rfl
    let w₂ : ℝ := (t - edgeMin u hu) / (edgeMax u hu - edgeMin u hu)
    let w₁ : ℝ := 1 - w₂
    have hw₂_nn : 0 ≤ w₂ := div_nonneg (by linarith) hlen.le
    have hw₁_nn : 0 ≤ w₁ := by
      have : w₂ ≤ 1 := (div_le_one hlen).mpr (by linarith)
      linarith
    have hcomb : hSupp S hS u • u + t • rot90 u = w₁ • s₁ + w₂ • s₂ := by
      rw [hs₁_decomp, hs₂_decomp]
      have hsum : w₁ + w₂ = 1 := by ring
      have ht_eq : w₁ * edgeMin u hu + w₂ * edgeMax u hu = t := by
        simp only [w₁, w₂]
        field_simp [hlen.ne']
        ring
      calc
        hSupp S hS u • u + t • rot90 u
            = ((w₁ + w₂) * hSupp S hS u) • u + (w₁ * edgeMin u hu + w₂ * edgeMax u hu) • rot90 u := by
              rw [hsum, one_mul, ht_eq]
        _ = w₁ • (hSupp S hS u • u + edgeMin u hu • rot90 u) +
            w₂ • (hSupp S hS u • u + edgeMax u hu • rot90 u) := by
              rw [add_mul, add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul,
                mul_smul, mul_smul]
              abel
    have hs₁P : s₁ ∈ convexHull ℝ (S : Set E2) :=
      subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr (Finset.mem_filter.mp hs₁).1)
    have hs₂P : s₂ ∈ convexHull ℝ (S : Set E2) :=
      subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr (Finset.mem_filter.mp hs₂).1)
    constructor
    · rw [hcomb]
      exact (convex_convexHull ℝ (S : Set E2)) hs₁P hs₂P hw₁_nn hw₂_nn (by ring)
    · exact (inner_decomp_unit hu_norm (hSupp S hS u) t).1

private lemma relint_face_strict_other {S : Finset E2} {hS : S.Nonempty}
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    {u : E2} (hu : u ∈ edgeNormals S hS) {t : ℝ}
    (ht : t ∈ Set.Ioo (edgeMin u hu) (edgeMax u hu)) :
    ∀ w ∈ edgeNormals S hS, w ≠ u → ⟪w, hSupp S hS u • u + t • rot90 u⟫ < hSupp S hS w := by
  intro w hw hwu
  set x := hSupp S hS u • u + t • rot90 u
  have hxP : x ∈ convexHull ℝ (S : Set E2) :=
    ((mem_face_iff_coord hu x).mpr ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩).1
  have hle : ⟪w, x⟫ ≤ hSupp S hS w := inner_le_hSupp hxP
  refine lt_of_le_of_ne hle fun heq => ?_
  have hu_norm := edgeNormals_norm hu
  have hw_norm := edgeNormals_norm hw
  have hwnu : w ≠ -u := by
    intro hneg
    obtain ⟨x₀, hx₀⟩ := hint
    have h1 := inner_lt_hSupp_of_mem_interior hS hx₀ (edgeNormals_ne_zero hu)
    have h2 := inner_lt_hSupp_of_mem_interior hS hx₀ (edgeNormals_ne_zero hw)
    have h3 : ⟪u, x⟫ = hSupp S hS u := (inner_decomp_unit hu_norm (hSupp S hS u) t).1
    rw [hneg, inner_neg_left, h3] at heq
    rw [hneg, inner_neg_left] at h2
    linarith
  have hcne : cross u w ≠ 0 := by
    intro hc0
    rcases unit_eq_or_neg_of_cross_zero hu_norm hw_norm hc0 with h | h
    · exact hwu h
    · exact hwnu h
  have hwr_ne : ⟪w, rot90 u⟫ ≠ 0 := by
    rw [inner_rot90_right, cross_anticomm]
    simpa using hcne
  set ε := min (t - edgeMin u hu) (edgeMax u hu - t)
  have hε_pos : 0 < ε := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hx_plus : hSupp S hS u • u + (t + ε) • rot90 u ∈ convexHull ℝ (S : Set E2) :=
    ((mem_face_iff_coord hu _).mpr ⟨t + ε,
      ⟨by linarith [ht.1], by linarith [min_le_right (t - edgeMin u hu) (edgeMax u hu - t)]⟩, rfl⟩).1
  have hx_minus : hSupp S hS u • u + (t - ε) • rot90 u ∈ convexHull ℝ (S : Set E2) :=
    ((mem_face_iff_coord hu _).mpr ⟨t - ε,
      ⟨by linarith [min_le_left (t - edgeMin u hu) (edgeMax u hu - t)], by linarith [ht.2]⟩, rfl⟩).1
  have h1 : ⟪w, x + ε • rot90 u⟫ ≤ hSupp S hS w := by
    have hxp : x + ε • rot90 u = hSupp S hS u • u + (t + ε) • rot90 u := by
      simp only [x, add_smul]; abel
    rw [hxp]; exact inner_le_hSupp hx_plus
  have h2 : ⟪w, x - ε • rot90 u⟫ ≤ hSupp S hS w := by
    have hxm : x - ε • rot90 u = hSupp S hS u • u + (t - ε) • rot90 u := by
      simp only [x, sub_smul]; abel
    rw [hxm]; exact inner_le_hSupp hx_minus
  rw [inner_add_right, inner_smul_right, heq] at h1
  rw [inner_sub_right, inner_smul_right, heq] at h2
  have hpos1 : ε * ⟪w, rot90 u⟫ ≤ 0 := by linarith
  have hpos2 : 0 ≤ ε * ⟪w, rot90 u⟫ := by linarith
  have hzero : ε * ⟪w, rot90 u⟫ = 0 := le_antisymm hpos1 hpos2
  rcases mul_eq_zero.mp hzero with h | h
  · linarith
  · exact hwr_ne h

private lemma relint_face_halfball_in_interior {S : Finset E2} {hS : S.Nonempty}
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    {u : E2} (hu : u ∈ edgeNormals S hS) {t : ℝ}
    (ht : t ∈ Set.Ioo (edgeMin u hu) (edgeMax u hu)) :
    ∃ δ > 0, ∀ y : E2, ‖y - (hSupp S hS u • u + t • rot90 u)‖ < δ →
      ⟪u, y⟫ < hSupp S hS u → y ∈ interior (convexHull ℝ (S : Set E2)) := by
  set x := hSupp S hS u • u + t • rot90 u
  let others := (edgeNormals S hS).erase u
  by_cases hemp : others.Nonempty
  · obtain ⟨w₀, hw₀, hw₀min⟩ := Finset.exists_min_image others (fun w => hSupp S hS w - ⟪w, x⟫) hemp
    have hδ_pos : 0 < hSupp S hS w₀ - ⟪w₀, x⟫ := by
      obtain ⟨hne, hw₀mem⟩ := Finset.mem_erase.mp hw₀
      linarith [relint_face_strict_other hint hu ht w₀ hw₀mem hne]
    refine ⟨hSupp S hS w₀ - ⟪w₀, x⟫, hδ_pos, fun y hy huy => ?_⟩
    rw [interior_polygon_eq hS hint]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro w hw
    by_cases hwu : w = u
    · rwa [hwu]
    · have hwo : w ∈ others := Finset.mem_erase.mpr ⟨hwu, hw⟩
      have hmin := hw₀min w hwo
      have hcs : ⟪w, y - x⟫ ≤ ‖w‖ * ‖y - x‖ := real_inner_le_norm w (y - x)
      rw [edgeNormals_norm hw, one_mul, inner_sub_right] at hcs
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨1, one_pos, fun y _ huy => ?_⟩
    rw [interior_polygon_eq hS hint]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro w hw
    by_cases hwu : w = u
    · rwa [hwu]
    · have : w ∈ others := Finset.mem_erase.mpr ⟨hwu, hw⟩
      rw [hemp] at this
      exact (Finset.notMem_empty w this).elim

private lemma interval_sum_le_of_disjoint {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) (F : Finset ι), F.card = n →
      ∀ (α β : ι → ℝ) (a b : ℝ), a ≤ b →
      (∀ i ∈ F, a ≤ α i ∧ α i < β i ∧ β i ≤ b) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Set.Ioo (α i) (β i)) (Set.Ioo (α j) (β j))) →
      ∑ i ∈ F, (β i - α i) ≤ b - a := by
  intro n
  induction n with
  | zero =>
    intro F hF α β a b hab _ _
    rw [Finset.card_eq_zero.mp hF, Finset.sum_empty]
    linarith
  | succ k ih =>
    intro F hF α β a b hab hsub hdisj
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image F β hFne
    have hle_α : ∀ j ∈ F.erase i₀, β j ≤ α i₀ := by
      intro j hj
      obtain ⟨hjne, hjF⟩ := Finset.mem_erase.mp hj
      by_contra hgt
      push Not at hgt
      have hβj : β j ≤ β i₀ := hmax j hjF
      have hαj : α j < β j := (hsub j hjF).2.1
      let m := (max (α j) (α i₀) + β j) / 2
      have hmlt : max (α j) (α i₀) < β j := max_lt hαj hgt
      have hm1 : m ∈ Set.Ioo (α j) (β j) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_left (α j) (α i₀)], by linarith⟩
      have hm2 : m ∈ Set.Ioo (α i₀) (β i₀) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_right (α j) (α i₀)], by linarith⟩
      exact Set.disjoint_left.mp (hdisj j hjF i₀ hi₀ hjne) hm1 hm2
    have hcard' : (F.erase i₀).card = k := by
      rw [Finset.card_erase_of_mem hi₀, hF]; omega
    have ha_le_α : a ≤ α i₀ := (hsub i₀ hi₀).1
    have hih := ih (F.erase i₀) hcard' α β a (α i₀) ha_le_α
      (fun j hj => ⟨(hsub j (Finset.mem_erase.mp hj).2).1,
        (hsub j (Finset.mem_erase.mp hj).2).2.1, hle_α j hj⟩)
      (fun j hj l hl hne => hdisj j (Finset.mem_erase.mp hj).2 l (Finset.mem_erase.mp hl).2 hne)
    rw [← Finset.add_sum_erase F (fun i => β i - α i) hi₀]
    linarith [(hsub i₀ hi₀).2.2]

private lemma sub_le_interval_sum_of_cover {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) (F : Finset ι), F.card = n →
      ∀ (α β : ι → ℝ) (a b : ℝ) (E : Set ℝ), E.Finite → a ≤ b →
      (∀ i ∈ F, a ≤ α i ∧ α i < β i ∧ β i ≤ b) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Set.Ioo (α i) (β i)) (Set.Ioo (α j) (β j))) →
      Set.Ioo a b ⊆ (⋃ i ∈ F, Set.Icc (α i) (β i)) ∪ E →
      b - a ≤ ∑ i ∈ F, (β i - α i) := by
  intro n
  induction n with
  | zero =>
    intro F hF α β a b E hE hab _ _ hcov
    rw [Finset.card_eq_zero.mp hF] at hcov ⊢
    rw [Finset.sum_empty]
    by_contra hlt
    have hab_lt : a < b := by linarith
    have hsubE : Set.Ioo a b ⊆ E := by
      intro t ht
      rcases hcov ht with hU | hEt
      · simp at hU
      · exact hEt
    exact (Set.Ioo_infinite hab_lt) (hE.subset hsubE)
  | succ k ih =>
    intro F hF α β a b E hE hab hsub hdisj hcov
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image F β hFne
    have hβ_eq : β i₀ = b := by
      refine le_antisymm (hsub i₀ hi₀).2.2 ?_
      by_contra hlt
      push Not at hlt
      have hsubE : Set.Ioo (β i₀) b ⊆ E := by
        intro t ht
        have ht_ab : t ∈ Set.Ioo a b := ⟨lt_trans (lt_of_le_of_lt (hsub i₀ hi₀).1 (hsub i₀ hi₀).2.1) ht.1, ht.2⟩
        rcases hcov ht_ab with hU | hEt
        · simp only [Set.mem_iUnion, Set.mem_Icc] at hU
          obtain ⟨j, hjF, _, htj⟩ := hU
          linarith [hmax j hjF, ht.1]
        · exact hEt
      exact (Set.Ioo_infinite hlt) (hE.subset hsubE)
    have hle_α : ∀ j ∈ F.erase i₀, β j ≤ α i₀ := by
      intro j hj
      obtain ⟨hjne, hjF⟩ := Finset.mem_erase.mp hj
      by_contra hgt
      push Not at hgt
      have hβj : β j ≤ β i₀ := hmax j hjF
      have hαj : α j < β j := (hsub j hjF).2.1
      let m := (max (α j) (α i₀) + β j) / 2
      have hmlt : max (α j) (α i₀) < β j := max_lt hαj hgt
      have hm1 : m ∈ Set.Ioo (α j) (β j) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_left (α j) (α i₀)], by linarith⟩
      have hm2 : m ∈ Set.Ioo (α i₀) (β i₀) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_right (α j) (α i₀)], by linarith⟩
      exact Set.disjoint_left.mp (hdisj j hjF i₀ hi₀ hjne) hm1 hm2
    have hcard' : (F.erase i₀).card = k := by
      rw [Finset.card_erase_of_mem hi₀, hF]; omega
    have hcov' : Set.Ioo a (α i₀) ⊆ (⋃ j ∈ F.erase i₀, Set.Icc (α j) (β j)) ∪ E := by
      intro t ht
      have ht_ab : t ∈ Set.Ioo a b :=
        ⟨ht.1, lt_of_lt_of_le (lt_trans ht.2 (hsub i₀ hi₀).2.1) (hsub i₀ hi₀).2.2⟩
      rcases hcov ht_ab with hU | hEt
      · left
        simp only [Set.mem_iUnion, Set.mem_Icc] at hU ⊢
        obtain ⟨j, hjF, ht1, ht2⟩ := hU
        have hjne : j ≠ i₀ := by
          intro heq; rw [heq] at ht1; linarith [ht.2]
        exact ⟨j, Finset.mem_erase.mpr ⟨hjne, hjF⟩, ht1, ht2⟩
      · right; exact hEt
    have hih := ih (F.erase i₀) hcard' α β a (α i₀) E hE (hsub i₀ hi₀).1
      (fun j hj => ⟨(hsub j (Finset.mem_erase.mp hj).2).1,
        (hsub j (Finset.mem_erase.mp hj).2).2.1, hle_α j hj⟩)
      (fun j hj l hl hne => hdisj j (Finset.mem_erase.mp hj).2 l (Finset.mem_erase.mp hl).2 hne)
      hcov'
    rw [← Finset.add_sum_erase F (fun i => β i - α i) hi₀, hβ_eq]
    linarith

private lemma lattice_repr_int (b : Basis (Fin 2) ℝ E2) {v : E2} (hv : v ∈ lattice b)
    (i : Fin 2) : ∃ k : ℤ, b.repr v i = (k : ℝ) := by
  refine Submodule.span_induction (p := fun w _ => ∃ k : ℤ, b.repr w i = (k : ℝ))
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    rw [Basis.repr_self, Finsupp.single_apply]
    by_cases hji : j = i
    · refine ⟨1, ?_⟩; simp [hji]
    · refine ⟨0, ?_⟩; simp [hji]
  · refine ⟨0, ?_⟩; simp
  · rintro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    rw [map_add, Finsupp.add_apply, hkx, hky, Int.cast_add]
  · rintro z x _ ⟨kx, hkx⟩
    refine ⟨z * kx, ?_⟩
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, hkx, Int.cast_mul]

private lemma finite_lattice_norm_le (b : Basis (Fin 2) ℝ E2) (R : ℝ) :
    {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ R}.Finite := by
  let L : E2 →L[ℝ] (Fin 2 → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hL : ∀ x : E2, ∀ i : Fin 2, |b.repr x i| ≤ ‖L‖ * ‖x‖ := by
    intro x i
    have h1 : ‖L x i‖ ≤ ‖L x‖ := norm_le_pi_norm (L x) i
    have h2 : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    have h3 : L x i = b.repr x i := rfl
    rw [h3, Real.norm_eq_abs] at h1
    exact h1.trans h2
  set M : ℤ := Int.ceil (‖L‖ * max R 0) + 1
  let φ : E2 → (Fin 2 → ℤ) := fun v i => Int.floor (b.repr v i)
  have hinj : Set.InjOn φ {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ R} := by
    intro v₁ hv₁ v₂ hv₂ hEq
    apply b.repr.injective
    ext i
    obtain ⟨k₁, hk₁⟩ := lattice_repr_int b hv₁.1 i
    obtain ⟨k₂, hk₂⟩ := lattice_repr_int b hv₂.1 i
    have hf1 : φ v₁ i = k₁ := by simp [φ, hk₁]
    have hf2 : φ v₂ i = k₂ := by simp [φ, hk₂]
    have hk : k₁ = k₂ := by rw [← hf1, ← hf2, hEq]
    rw [hk₁, hk₂, hk]
  have hbox : (φ '' {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ R}) ⊆
      Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-M) M) := by
    rintro _ ⟨v, ⟨hvL, hvR⟩, rfl⟩ i _
    obtain ⟨k, hk⟩ := lattice_repr_int b hvL i
    have hφ : φ v i = k := by simp [φ, hk]
    have habs : |(k : ℝ)| ≤ ‖L‖ * max R 0 := by
      rw [← hk]
      exact (hL v i).trans (mul_le_mul_of_nonneg_left (hvR.trans (le_max_left R 0)) (norm_nonneg L))
    have hleM : (k : ℝ) ≤ (M : ℝ) := by
      have h1 : (k : ℝ) ≤ |(k : ℝ)| := le_abs_self _
      have h2 : ‖L‖ * max R 0 ≤ Int.ceil (‖L‖ * max R 0) := Int.le_ceil _
      have h3 : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
      linarith
    have hgeM : ((-M : ℤ) : ℝ) ≤ (k : ℝ) := by
      have h1 : -(k : ℝ) ≤ |(k : ℝ)| := neg_le_abs _
      have h2 : ‖L‖ * max R 0 ≤ Int.ceil (‖L‖ * max R 0) := Int.le_ceil _
      have h3 : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
      simp only [Int.cast_neg]
      linarith
    rw [hφ]
    exact ⟨Int.cast_le.mp hgeM, Int.cast_le.mp hleM⟩
  have hfin_box : (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-M) M)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc (-M) M
  exact Set.Finite.of_finite_image (hfin_box.subset hbox) hinj

private lemma parallelohedron_opposite_edge {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    (b : Basis (Fin 2) ℝ E2)
    (hcov : ∀ x : E2, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set E2))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set E2)))
        ((fun x => w + x) '' interior (convexHull ℝ (S : Set E2))))
    {u : E2} (hu : u ∈ edgeNormals S hS) :
    ∃ (hnu : -u ∈ edgeNormals S hS),
      edgeMax (-u) hnu - edgeMin (-u) hnu = edgeMax u hu - edgeMin u hu ∧
      ∃ v ∈ lattice b, v ≠ 0 ∧ ∃ x : E2,
        x ∈ convexHull ℝ (S : Set E2) ∧ ⟪u, x⟫ = hSupp S hS u ∧
        edgeMin u hu < ⟪rot90 u, x⟫ ∧ ⟪rot90 u, x⟫ < edgeMax u hu ∧
        x - v ∈ convexHull ℝ (S : Set E2) ∧ ⟪-u, x - v⟫ = hSupp S hS (-u) ∧
        edgeMin (-u) hnu < ⟪rot90 (-u), x - v⟫ ∧ ⟪rot90 (-u), x - v⟫ < edgeMax (-u) hnu := by
  let P := convexHull ℝ (S : Set E2)
  have hP_compact : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hP_closed : IsClosed P := hP_compact.isClosed
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (S : Set E2)
  obtain ⟨R, hR⟩ := hP_compact.isBounded.subset_closedBall (0 : E2)
  have hP_norm : ∀ y ∈ P, ‖y‖ ≤ R := fun y hy => by
    have := hR hy; simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hR_nn : 0 ≤ R := by
    obtain ⟨s, hs⟩ := hS
    exact (norm_nonneg s).trans (hP_norm s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs)))
  have hV_fin : {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ 2 * R + 1}.Finite :=
    finite_lattice_norm_le b (2 * R + 1)
  let Vall : Finset E2 := hV_fin.toFinset.erase 0
  have hVall_mem : ∀ v : E2, v ∈ Vall ↔ v ≠ 0 ∧ v ∈ lattice b ∧ ‖v‖ ≤ 2 * R + 1 := by
    intro v
    simp [Vall, Set.Finite.mem_toFinset]
  -- Core separation lemma: for ANY edge normal w and ANY v ∈ L \ {0} whose translate meets F(w) in 2 points
  have hsep : ∀ (w : E2) (hw : w ∈ edgeNormals S hS) (v : E2), v ∈ lattice b → v ≠ 0 →
      ∀ (t₁ t₂ : ℝ), t₁ < t₂ →
        t₁ ∈ Set.Icc (edgeMin w hw) (edgeMax w hw) →
        t₂ ∈ Set.Icc (edgeMin w hw) (edgeMax w hw) →
        hSupp S hS w • w + t₁ • rot90 w - v ∈ P →
        hSupp S hS w • w + t₂ • rot90 w - v ∈ P →
        (∃ hnw : -w ∈ edgeNormals S hS,
          hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w) := by
    intro w hw v hvL hvne t₁ t₂ htlt ht₁ ht₂ hp₁ hp₂
    have hw_norm := edgeNormals_norm hw
    let tm := (t₁ + t₂) / 2
    have htm_oo : tm ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) := by
      dsimp only [tm]
      exact ⟨by linarith [ht₁.1], by linarith [ht₂.2]⟩
    set xm := hSupp S hS w • w + tm • rot90 w
    have hxm_sub : xm - v ∈ P := by
      have heq : xm - v = (1 / 2 : ℝ) • (hSupp S hS w • w + t₁ • rot90 w - v) +
          (1 / 2 : ℝ) • (hSupp S hS w • w + t₂ • rot90 w - v) := by
        simp only [xm, tm]
        have h1 : ((t₁ + t₂) / 2) • rot90 w = (1 / 2 : ℝ) • (t₁ • rot90 w) + (1 / 2 : ℝ) • (t₂ • rot90 w) := by
          rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
        rw [h1]
        module
      rw [heq]
      exact hP_conv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
    -- Step 1: ∀ p ∈ P, ⟪w, v + p⟫ ≥ hSupp S hS w
    have hge_all : ∀ p ∈ P, hSupp S hS w ≤ ⟪w, v + p⟫ := by
      intro p hp
      by_contra hlt
      push Not at hlt
      -- Approximate p by p' ∈ interior P with ⟪w, v + p'⟫ < hSupp w
      have hp_cl : p ∈ closure (interior P) := by rw [closure_interior_polygon_eq hS hint]; exact hp
      rw [Metric.mem_closure_iff] at hp_cl
      have hgap : 0 < hSupp S hS w - ⟪w, v + p⟫ := by linarith
      obtain ⟨p', hp'int, hdistp⟩ := hp_cl (hSupp S hS w - ⟪w, v + p⟫) hgap
      have hp'_lt : ⟪w, v + p'⟫ < hSupp S hS w := by
        have hcs : ⟪w, p' - p⟫ ≤ ‖w‖ * ‖p' - p‖ := real_inner_le_norm w (p' - p)
        rw [hw_norm, one_mul, inner_sub_right] at hcs
        have hdp : ‖p' - p‖ < hSupp S hS w - ⟪w, v + p⟫ := by
          rw [dist_eq_norm, norm_sub_rev] at hdistp; exact hdistp
        rw [inner_add_right] at hdp ⊢
        linarith
      obtain ⟨δ, hδpos, hhalf⟩ := relint_face_halfball_in_interior hint hw htm_oo
      set d := ‖v + p' - xm‖ + 1
      have hd_pos : 0 < d := by positivity
      set ε := min (1 / 2) (δ / (2 * d))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set q := (1 - ε) • (xm - v) + ε • p'
      have hq_int : q ∈ interior P := by
        rw [interior_polygon_eq hS hint]
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro w' hw'
        have h1 : ⟪w', xm - v⟫ ≤ hSupp S hS w' := inner_le_hSupp hxm_sub
        have h2 : ⟪w', p'⟫ < hSupp S hS w' := by
          rw [interior_polygon_eq hS hint] at hp'int
          exact (Set.mem_iInter₂.mp hp'int) w' hw'
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hm1 : (1 - ε) * ⟪w', xm - v⟫ ≤ (1 - ε) * hSupp S hS w' :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have hm2 : ε * ⟪w', p'⟫ < ε * hSupp S hS w' := mul_lt_mul_of_pos_left h2 hε_pos
        linarith
      set y := v + q
      have hy_eq : y = (1 - ε) • xm + ε • (v + p') := by simp only [y, q]; module
      have hy_dist : ‖y - xm‖ < δ := by
        have hsub : y - xm = ε • (v + p' - xm) := by rw [hy_eq]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        calc
          ε * ‖v + p' - xm‖ ≤ (δ / (2 * d)) * d := by
            gcongr
            · exact min_le_right _ _
            · linarith
          _ = δ / 2 := by field_simp [hd_pos.ne']
          _ < δ := by linarith
      have hy_lt : ⟪w, y⟫ < hSupp S hS w := by
        rw [hy_eq, inner_add_right, inner_smul_right, inner_smul_right]
        have hxm_w : ⟪w, xm⟫ = hSupp S hS w := (inner_decomp_unit hw_norm (hSupp S hS w) tm).1
        rw [hxm_w]
        nlinarith
      have hy_int0 : y ∈ (fun x => (0 : E2) + x) '' interior P :=
        ⟨y, hhalf y hy_dist hy_lt, zero_add y⟩
      have hy_intv : y ∈ (fun x => v + x) '' interior P := ⟨q, hq_int, rfl⟩
      exact Set.disjoint_left.mp (hdisj 0 (zero_mem _) v hvL hvne.symm) hy_int0 hy_intv
    have hSupp_neg : hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w := by
      apply le_antisymm
      · rw [hSupp, Finset.sup'_le_iff]
        intro s hs
        have h1 := hge_all s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs))
        rw [inner_add_right] at h1
        rw [inner_neg_left]
        linarith
      · have hle := inner_le_hSupp (hS := hS) (u := -w) hxm_sub
        have hxm_w : ⟪w, xm⟫ = hSupp S hS w := (inner_decomp_unit hw_norm (hSupp S hS w) tm).1
        rw [inner_neg_left, inner_sub_right, hxm_w] at hle
        linarith
    have hnw_norm : ‖-w‖ = 1 := by rw [norm_neg, hw_norm]
    have hx1_eq : ⟪-w, hSupp S hS w • w + t₁ • rot90 w - v⟫ = hSupp S hS (-w) := by
      rw [hSupp_neg, inner_neg_left, inner_sub_right,
        (inner_decomp_unit hw_norm (hSupp S hS w) t₁).1]
      ring
    have hx2_eq : ⟪-w, hSupp S hS w • w + t₂ • rot90 w - v⟫ = hSupp S hS (-w) := by
      rw [hSupp_neg, inner_neg_left, inner_sub_right,
        (inner_decomp_unit hw_norm (hSupp S hS w) t₂).1]
      ring
    have hne12 : hSupp S hS w • w + t₁ • rot90 w - v ≠ hSupp S hS w • w + t₂ • rot90 w - v := by
      intro heq
      have h1 : ⟪rot90 w, hSupp S hS w • w + t₁ • rot90 w⟫ =
          ⟪rot90 w, hSupp S hS w • w + t₂ • rot90 w⟫ := by
        have : hSupp S hS w • w + t₁ • rot90 w = hSupp S hS w • w + t₂ • rot90 w :=
          sub_left_inj.mp heq
        rw [this]
      rw [(inner_decomp_unit hw_norm _ t₁).2, (inner_decomp_unit hw_norm _ t₂).2] at h1
      linarith
    have hnw_mem : -w ∈ edgeNormals S hS :=
      (mem_edgeNormals_iff hS hnw_norm).mpr
        (two_le_filter_of_exists_ne_in_face hS (-w) hp₁ hx1_eq hp₂ hx2_eq hne12)
    exact ⟨hnw_mem, hSupp_neg⟩
  -- Step 2: For any edge normal w, cover (edgeMin w, edgeMax w) by Vall
  have hcover_edge : ∀ (w : E2) (hw : w ∈ edgeNormals S hS) (t : ℝ),
      t ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) →
      ∃ v ∈ Vall, hSupp S hS w • w + t • rot90 w - v ∈ P := by
    intro w hw t ht
    have hw_norm := edgeNormals_norm hw
    set x := hSupp S hS w • w + t • rot90 w
    have hxP : x ∈ P := ((mem_face_iff_coord hw x).mpr ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩).1
    have hstep : ∀ n : ℕ, ∃ v ∈ Vall, x + ((n + 1 : ℝ)⁻¹) • w - v ∈ P := by
      intro n
      set xn := x + ((n + 1 : ℝ)⁻¹) • w
      obtain ⟨v, hvL, hxv⟩ := hcov xn
      have hvne : v ≠ 0 := by
        intro hv0
        rw [hv0, sub_zero] at hxv
        have hle := inner_le_hSupp (hS := hS) (u := w) hxv
        have hxw : ⟪w, x⟫ = hSupp S hS w := (inner_decomp_unit hw_norm (hSupp S hS w) t).1
        rw [inner_add_right, inner_smul_right, hxw, real_inner_self_eq_norm_sq, hw_norm,
          one_pow, mul_one] at hle
        have hpos : (0 : ℝ) < ((n + 1 : ℝ)⁻¹) := inv_pos.mpr (by positivity)
        linarith
      have hvn : ‖v‖ ≤ 2 * R + 1 := by
        have hveq : v = x + ((n + 1 : ℝ)⁻¹) • w - (xn - v) := by simp [xn]
        calc
          ‖v‖ = ‖x + ((n + 1 : ℝ)⁻¹) • w - (xn - v)‖ := congrArg norm hveq
          _ ≤ ‖x + ((n + 1 : ℝ)⁻¹) • w‖ + ‖xn - v‖ := norm_sub_le _ _
          _ ≤ (‖x‖ + ‖((n + 1 : ℝ)⁻¹) • w‖) + R := by
              gcongr
              · exact norm_add_le _ _
              · exact hP_norm _ hxv
          _ ≤ (R + 1) + R := by
              have h1 : ‖x‖ ≤ R := hP_norm x hxP
              have h2 : ‖((n + 1 : ℝ)⁻¹) • w‖ ≤ 1 := by
                rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
                exact inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
              linarith
          _ = 2 * R + 1 := by ring
      exact ⟨v, (hVall_mem v).mpr ⟨hvne, hvL, hvn⟩, hxv⟩
    choose f hfV hfP using hstep
    have hinf : ∃ v ∈ Vall, Set.Infinite {n : ℕ | f n = v} := by
      have hrange : Set.range f ⊆ (Vall : Set E2) := by
        rintro _ ⟨n, rfl⟩; exact hfV n
      have hfin : (Set.range f).Finite := Vall.finite_toSet.subset hrange
      obtain ⟨y, hyinf⟩ := Finite.exists_infinite_fiber (f := fun n : ℕ => (⟨f n, hfV n⟩ : {v // v ∈ Vall}))
      refine ⟨y.1, y.2, ?_⟩
      have hinf_set : ((fun n : ℕ => (⟨f n, hfV n⟩ : {v // v ∈ Vall})) ⁻¹' {y}).Infinite :=
        Set.infinite_coe_iff.mp hyinf
      refine hinf_set.mono ?_
      intro n hn
      exact congrArg Subtype.val (Set.mem_singleton_iff.mp hn)
    obtain ⟨v, hvV, hvinf⟩ := hinf
    refine ⟨v, hvV, ?_⟩
    -- x - v is in closure P = P
    rw [← hP_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    obtain ⟨n, hn_eq, hn_ge⟩ := hvinf.exists_gt N
    refine ⟨x + ((n + 1 : ℝ)⁻¹) • w - v, ?_, ?_⟩
    · have := hfP n; rwa [hn_eq] at this
    · rw [dist_eq_norm]
      have hdiff : x - v - (x + ((n + 1 : ℝ)⁻¹) • w - v) = -(((n + 1 : ℝ)⁻¹) • w) := by abel
      rw [hdiff, norm_neg, norm_smul, hw_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity))]
      have hNlt : 1 / ε < (n : ℝ) + 1 := by
        have h1 : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_ge
        linarith
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc
        ((n : ℝ) + 1)⁻¹ < (1 / ε)⁻¹ := inv_strictAnti₀ (by positivity) hNlt
        _ = ε := by field_simp [hε.ne']
  -- Step 3: Show some v ∈ Vall hits F(u) in ≥ 2 points, giving -u ∈ edgeNormals
  have hex_two : ∃ v ∈ Vall, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      t₁ ∈ Set.Icc (edgeMin u hu) (edgeMax u hu) ∧
      t₂ ∈ Set.Icc (edgeMin u hu) (edgeMax u hu) ∧
      hSupp S hS u • u + t₁ • rot90 u - v ∈ P ∧
      hSupp S hS u • u + t₂ • rot90 u - v ∈ P := by
    by_contra hno
    push Not at hno
    -- For each v ∈ Vall, {t ∈ Ioo | ... ∈ P} has at most 1 point, contradicting infinite Ioo
    have hsub_fin : (Set.Ioo (edgeMin u hu) (edgeMax u hu)).Finite := by
      have hcovU : Set.Ioo (edgeMin u hu) (edgeMax u hu) ⊆
          ⋃ v ∈ Vall, {t ∈ Set.Ioo (edgeMin u hu) (edgeMax u hu) | hSupp S hS u • u + t • rot90 u - v ∈ P} := by
        intro t ht
        obtain ⟨v, hvV, hvp⟩ := hcover_edge u hu t ht
        exact Set.mem_iUnion₂.mpr ⟨v, hvV, ht, hvp⟩
      refine (Vall.finite_toSet.biUnion fun v hvV => ?_).subset hcovU
      refine Set.Subsingleton.finite ?_
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno v hvV t₁ t₂ hlt (Set.Ioo_subset_Icc_self ht₁.1) (Set.Ioo_subset_Icc_self ht₂.1) ht₁.2 ht₂.2
      · exact hno v hvV t₂ t₁ hgt (Set.Ioo_subset_Icc_self ht₂.1) (Set.Ioo_subset_Icc_self ht₁.1) ht₂.2 ht₁.2
    exact (Set.Ioo_infinite (edgeMin_lt_edgeMax hu)) hsub_fin
  obtain ⟨v₀, hv₀V, t₁₀, t₂₀, htlt₀, ht₁₀, ht₂₀, hp₁₀, hp₂₀⟩ := hex_two
  obtain ⟨hv₀ne, hv₀L, _⟩ := (hVall_mem v₀).mp hv₀V
  obtain ⟨hnu, _⟩ := hsep u hu v₀ hv₀L hv₀ne t₁₀ t₂₀ htlt₀ ht₁₀ ht₂₀ hp₁₀ hp₂₀
  -- Step 4: Now for BOTH u and -u, characterize the nondegenerate overlap intervals and prove length equality!
  have hlen_formula : ∀ (w : E2) (hw : w ∈ edgeNormals S hS) (hnw : -w ∈ edgeNormals S hS),
      let α : E2 → ℝ := fun v => max (edgeMin w hw) (⟪rot90 w, v⟫ - edgeMax (-w) hnw)
      let β : E2 → ℝ := fun v => min (edgeMax w hw) (⟪rot90 w, v⟫ - edgeMin (-w) hnw)
      let F : Finset E2 := Vall.filter fun v =>
        hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w ∧ α v < β v
      edgeMax w hw - edgeMin w hw = ∑ v ∈ F, (β v - α v) := by
    intro w hw hnw
    dsimp only
    set α : E2 → ℝ := fun v => max (edgeMin w hw) (⟪rot90 w, v⟫ - edgeMax (-w) hnw)
    set β : E2 → ℝ := fun v => min (edgeMax w hw) (⟪rot90 w, v⟫ - edgeMin (-w) hnw)
    set F : Finset E2 := Vall.filter fun v =>
      hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w ∧ α v < β v
    have hw_norm := edgeNormals_norm hw
    -- Characterization when hSupp (-w) = ⟪w, v⟫ - hSupp w
    have hmem_Icc : ∀ (v : E2), hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w →
        ∀ t ∈ Set.Icc (edgeMin w hw) (edgeMax w hw),
          (hSupp S hS w • w + t • rot90 w - v ∈ P ↔ t ∈ Set.Icc (α v) (β v)) := by
      intro v hsup t ht
      have hnw_inner : ⟪-w, hSupp S hS w • w + t • rot90 w - v⟫ = hSupp S hS (-w) := by
        rw [hsup, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).1]
        ring
      have hrot_inner : ⟪rot90 (-w), hSupp S hS w • w + t • rot90 w - v⟫ = ⟪rot90 w, v⟫ - t := by
        rw [rot90_neg, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).2]
        ring
      constructor
      · intro hmem
        obtain ⟨s, hsI, hseq⟩ := (mem_face_iff_coord hnw _).mp ⟨hmem, hnw_inner⟩
        have hs_val : s = ⟪rot90 w, v⟫ - t := by
          have := congrArg (fun z => ⟪rot90 (-w), z⟫) hseq
          rw [hrot_inner, (inner_decomp_unit (edgeNormals_norm hnw) _ s).2] at this
          exact this.symm
        rw [hs_val] at hsI
        exact ⟨max_le ht.1 (by linarith [hsI.2]), le_min ht.2 (by linarith [hsI.1])⟩
      · intro htI
        refine ((mem_face_iff_coord hnw _).mpr ⟨⟪rot90 w, v⟫ - t,
          ⟨by linarith [(le_min_iff.mp htI.2).2], by linarith [(max_le_iff.mp htI.1).2]⟩, ?_⟩).1
        conv_lhs => rw [decomp_orthonormal (edgeNormals_norm hnw) (hSupp S hS w • w + t • rot90 w - v)]
        rw [hnw_inner, hrot_inner]
    have hF_sub : ∀ v ∈ F, edgeMin w hw ≤ α v ∧ α v < β v ∧ β v ≤ edgeMax w hw := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact ⟨le_max_left _ _, hv'.2, min_le_left _ _⟩
    have hF_disj : ∀ v₁ ∈ F, ∀ v₂ ∈ F, v₁ ≠ v₂ →
        Disjoint (Set.Ioo (α v₁) (β v₁)) (Set.Ioo (α v₂) (β v₂)) := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨hv₁V, hsup₁, _⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂V, hsup₂, _⟩ := Finset.mem_filter.mp hv₂
      obtain ⟨_, hv₁L, _⟩ := (hVall_mem v₁).mp hv₁V
      obtain ⟨_, hv₂L, _⟩ := (hVall_mem v₂).mp hv₂V
      set x := hSupp S hS w • w + t • rot90 w
      have hcoord : ∀ (v : E2), hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w →
          t ∈ Set.Ioo (α v) (β v) →
          x - v = hSupp S hS (-w) • (-w) + (⟪rot90 w, v⟫ - t) • rot90 (-w) ∧
          ⟪rot90 w, v⟫ - t ∈ Set.Ioo (edgeMin (-w) hnw) (edgeMax (-w) hnw) := by
        intro v hsup htI
        have h1 : ⟪-w, x - v⟫ = hSupp S hS (-w) := by
          rw [hsup, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).1]; ring
        have h2 : ⟪rot90 (-w), x - v⟫ = ⟪rot90 w, v⟫ - t := by
          rw [rot90_neg, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).2]; ring
        constructor
        · conv_lhs => rw [decomp_orthonormal (edgeNormals_norm hnw) (x - v)]
          rw [h1, h2]
        · constructor
          · have : t < ⟪rot90 w, v⟫ - edgeMin (-w) hnw := lt_of_lt_of_le htI.2 (min_le_right _ _)
            linarith
          · have : ⟪rot90 w, v⟫ - edgeMax (-w) hnw < t := lt_of_le_of_lt (le_max_right _ _) htI.1
            linarith
      obtain ⟨heq₁, hoo₁⟩ := hcoord v₁ hsup₁ ht₁
      obtain ⟨heq₂, hoo₂⟩ := hcoord v₂ hsup₂ ht₂
      obtain ⟨δ₁, hδ₁, hhb₁⟩ := relint_face_halfball_in_interior hint hnw hoo₁
      obtain ⟨δ₂, hδ₂, hhb₂⟩ := relint_face_halfball_in_interior hint hnw hoo₂
      let ε := min δ₁ δ₂ / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; positivity
      have hε_lt1 : ε < δ₁ := by dsimp only [ε]; linarith [min_le_left δ₁ δ₂]
      have hε_lt2 : ε < δ₂ := by dsimp only [ε]; linarith [min_le_right δ₁ δ₂]
      have hmem_int : ∀ (v : E2) (δ : ℝ),
          (∀ y, ‖y - (x - v)‖ < δ → ⟪-w, y⟫ < hSupp S hS (-w) → y ∈ interior P) →
          hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w → ε < δ →
          x + ε • w ∈ (fun z => v + z) '' interior P := by
        intro v δ hhb hsup hεlt
        refine ⟨(x - v) + ε • w, hhb ((x - v) + ε • w) ?_ ?_, by abel⟩
        · rw [add_sub_cancel_left, norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos hε_pos]
          exact hεlt
        · rw [inner_add_right, inner_smul_right, inner_neg_left, inner_sub_right,
            (inner_decomp_unit hw_norm _ t).1, inner_neg_left, real_inner_self_eq_norm_sq,
            hw_norm, one_pow]
          linarith
      have hm1 := hmem_int v₁ δ₁ (by rwa [← heq₁] at hhb₁) hsup₁ hε_lt1
      have hm2 := hmem_int v₂ δ₂ (by rwa [← heq₂] at hhb₂) hsup₂ hε_lt2
      exact Set.disjoint_left.mp (hdisj v₁ hv₁L v₂ hv₂L hne) hm1 hm2
    -- Build finite exception set E for v ∈ Vall \ F (each hits Ioo in at most 1 point)
    let E : Set ℝ := ⋃ v ∈ Vall \ F,
      {t ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) | hSupp S hS w • w + t • rot90 w - v ∈ P}
    have hE_fin : E.Finite := by
      refine (Vall \ F).finite_toSet.biUnion fun v hv => ?_
      obtain ⟨hvV, hvnotF⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨hvne, hvL, _⟩ := (hVall_mem v).mp hvV
      refine Set.Subsingleton.finite ?_
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      have htwo : ∀ a b : ℝ, a < b → a ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) →
          b ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) →
          hSupp S hS w • w + a • rot90 w - v ∈ P →
          hSupp S hS w • w + b • rot90 w - v ∈ P → False := by
        intro a b hab ha hb hpa hpb
        obtain ⟨_, hsup⟩ := hsep w hw v hvL hvne a b hab
          (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb) hpa hpb
        have haI := (hmem_Icc v hsup a (Set.Ioo_subset_Icc_self ha)).mp hpa
        have hbI := (hmem_Icc v hsup b (Set.Ioo_subset_Icc_self hb)).mp hpb
        have hlt : α v < β v := lt_of_le_of_lt haI.1 (lt_of_lt_of_le hab hbI.2)
        exact hvnotF (Finset.mem_filter.mpr ⟨hvV, hsup, hlt⟩)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact htwo t₁ t₂ hlt ht₁.1 ht₂.1 ht₁.2 ht₂.2
      · exact htwo t₂ t₁ hgt ht₂.1 ht₁.1 ht₂.2 ht₁.2
    have hcov_F : Set.Ioo (edgeMin w hw) (edgeMax w hw) ⊆
        (⋃ v ∈ F, Set.Icc (α v) (β v)) ∪ E := by
      intro t ht
      obtain ⟨v, hvV, hvp⟩ := hcover_edge w hw t ht
      by_cases hvF : v ∈ F
      · left
        have hsup := (Finset.mem_filter.mp hvF).2.1
        exact Set.mem_iUnion₂.mpr ⟨v, hvF, (hmem_Icc v hsup t (Set.Ioo_subset_Icc_self ht)).mp hvp⟩
      · right
        exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvV, hvF⟩, ht, hvp⟩
    exact le_antisymm
      (sub_le_interval_sum_of_cover F.card F rfl α β _ _ E hE_fin
        (edgeMin_lt_edgeMax hw).le hF_sub hF_disj hcov_F)
      (interval_sum_le_of_disjoint F.card F rfl α β _ _ (edgeMin_lt_edgeMax hw).le hF_sub hF_disj)
  -- Compare F_u and F_{-u} via v ↦ -v!
  have hlu := hlen_formula u hu hnu
  dsimp only at hlu
  have hlnu := hlen_formula (-u) hnu (by rwa [neg_neg])
  dsimp only at hlnu
  have hmin_nn : edgeMin (-(-u)) (by rwa [neg_neg]) = edgeMin u hu := by
    simp only [edgeMin, neg_neg]
  have hmax_nn : edgeMax (-(-u)) (by rwa [neg_neg]) = edgeMax u hu := by
    simp only [edgeMax, neg_neg]
  set αu : E2 → ℝ := fun v => max (edgeMin u hu) (⟪rot90 u, v⟫ - edgeMax (-u) hnu)
  set βu : E2 → ℝ := fun v => min (edgeMax u hu) (⟪rot90 u, v⟫ - edgeMin (-u) hnu)
  set Fu : Finset E2 := Vall.filter fun v =>
    hSupp S hS (-u) = ⟪u, v⟫ - hSupp S hS u ∧ αu v < βu v
  set αnu : E2 → ℝ := fun v => max (edgeMin (-u) hnu) (⟪rot90 (-u), v⟫ - edgeMax u hu)
  set βnu : E2 → ℝ := fun v => min (edgeMax (-u) hnu) (⟪rot90 (-u), v⟫ - edgeMin u hu)
  set Fnu : Finset E2 := Vall.filter fun v =>
    hSupp S hS u = ⟪-u, v⟫ - hSupp S hS (-u) ∧ αnu v < βnu v
  have hlu' : edgeMax u hu - edgeMin u hu = ∑ v ∈ Fu, (βu v - αu v) := hlu
  have hlnu' : edgeMax (-u) hnu - edgeMin (-u) hnu = ∑ v ∈ Fnu, (βnu v - αnu v) := by
    rw [hlnu]
    refine Finset.sum_congr ?_ fun v _ => ?_
    · ext v
      simp only [Fnu, Finset.mem_filter, neg_neg, αnu, βnu]
    · simp only [αnu, βnu, hmin_nn, hmax_nn]
  have hterm_eq : ∀ v : E2, βnu (-v) - αnu (-v) = βu v - αu v := by
    intro v
    have hc : ⟪rot90 (-u), -v⟫ = ⟪rot90 u, v⟫ := by
      rw [rot90_neg, inner_neg_left, inner_neg_right, neg_neg]
    simp only [αnu, βnu, αu, βu, hc]
    set c := ⟪rot90 u, v⟫
    set a₁ := edgeMin u hu
    set b₁ := edgeMax u hu
    set a₂ := edgeMin (-u) hnu
    set b₂ := edgeMax (-u) hnu
    -- Case split on min/max via linarith!
    rcases le_total b₂ (c - a₁) with h1 | h1 <;>
    rcases le_total a₂ (c - b₁) with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2, min_eq_left (by linarith : b₁ ≤ c - a₂),
        max_eq_right (by linarith : a₁ ≤ c - b₂)]; ring
    · rw [min_eq_left h1, max_eq_left h2, min_eq_right (by linarith : c - a₂ ≤ b₁),
        max_eq_right (by linarith : a₁ ≤ c - b₂)]; ring
    · rw [min_eq_right h1, max_eq_right h2, min_eq_left (by linarith : b₁ ≤ c - a₂),
        max_eq_left (by linarith : c - b₂ ≤ a₁)]; ring
    · rw [min_eq_right h1, max_eq_left h2, min_eq_right (by linarith : c - a₂ ≤ b₁),
        max_eq_left (by linarith : c - b₂ ≤ a₁)]; ring
  have hbij : ∑ v ∈ Fnu, (βnu v - αnu v) = ∑ v ∈ Fu, (βu v - αu v) := by
    refine Finset.sum_nbij (fun v => -v) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvV, hsup, hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvne, hvL, hvn⟩ := (hVall_mem v).mp hvV
      refine Finset.mem_filter.mpr ⟨(hVall_mem (-v)).mpr ⟨neg_ne_zero.mpr hvne, neg_mem hvL, by rwa [norm_neg]⟩, ?_, ?_⟩
      · rw [inner_neg_left] at hsup
        rw [inner_neg_right]; linarith
      · have := hterm_eq (-v); rw [neg_neg] at this; linarith
    · intro v₁ _ v₂ _ h; exact neg_injective h
    · intro v hv
      obtain ⟨hvV, hsup, hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvne, hvL, hvn⟩ := (hVall_mem v).mp hvV
      refine ⟨-v, Finset.mem_filter.mpr ⟨(hVall_mem (-v)).mpr ⟨neg_ne_zero.mpr hvne, neg_mem hvL, by rwa [norm_neg]⟩, ?_, ?_⟩, neg_neg v⟩
      · rw [inner_neg_left, inner_neg_right, neg_neg]; linarith
      · have := hterm_eq v; linarith
    · intro v _
      have := hterm_eq (-v); rw [neg_neg] at this; exact this
  have hlen_eq : edgeMax (-u) hnu - edgeMin (-u) hnu = edgeMax u hu - edgeMin u hu := by
    rw [hlnu', hbij, ← hlu']
  -- Extract witness (v, x) from Fu nonempty (since sum > 0)
  have hFu_ne : Fu.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hlu'
    linarith [edgeMin_lt_edgeMax hu]
  obtain ⟨v, hvFu⟩ := hFu_ne
  obtain ⟨hvV, hsup, hlt⟩ := Finset.mem_filter.mp hvFu
  obtain ⟨hvne, hvL, _⟩ := (hVall_mem v).mp hvV
  let t := (αu v + βu v) / 2
  have ht_oo : t ∈ Set.Ioo (αu v) (βu v) := by dsimp only [t]; exact ⟨by linarith, by linarith⟩
  have ht_u : edgeMin u hu < t ∧ t < edgeMax u hu :=
    ⟨lt_of_le_of_lt (le_max_left _ _) ht_oo.1, lt_of_lt_of_le ht_oo.2 (min_le_left _ _)⟩
  have ht_nu : edgeMin (-u) hnu < ⟪rot90 u, v⟫ - t ∧ ⟪rot90 u, v⟫ - t < edgeMax (-u) hnu := by
    have h1 : ⟪rot90 u, v⟫ - edgeMax (-u) hnu < t := lt_of_le_of_lt (le_max_right _ _) ht_oo.1
    have h2 : t < ⟪rot90 u, v⟫ - edgeMin (-u) hnu := lt_of_lt_of_le ht_oo.2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  set x := hSupp S hS u • u + t • rot90 u
  have hxP : x ∈ P := ((mem_face_iff_coord hu x).mpr ⟨t, ⟨ht_u.1.le, ht_u.2.le⟩, rfl⟩).1
  have hxu : ⟪u, x⟫ = hSupp S hS u := (inner_decomp_unit (edgeNormals_norm hu) _ t).1
  have hxrot : ⟪rot90 u, x⟫ = t := (inner_decomp_unit (edgeNormals_norm hu) _ t).2
  have hxv_nu : ⟪-u, x - v⟫ = hSupp S hS (-u) := by
    rw [hsup, inner_neg_left, inner_sub_right, hxu]; ring
  have hxv_rot : ⟪rot90 (-u), x - v⟫ = ⟪rot90 u, v⟫ - t := by
    rw [rot90_neg, inner_neg_left, inner_sub_right, hxrot]; ring
  have hxvP : x - v ∈ P := by
    refine ((mem_face_iff_coord hnu (x - v)).mpr ⟨⟪rot90 u, v⟫ - t, ⟨ht_nu.1.le, ht_nu.2.le⟩, ?_⟩).1
    conv_lhs => rw [decomp_orthonormal (edgeNormals_norm hnu) (x - v)]
    rw [hxv_nu, hxv_rot]
  refine ⟨hnu, hlen_eq, v, hvL, hvne, x, hxP, hxu, ?_, ?_, hxvP, hxv_nu, ?_, ?_⟩
  · rw [hxrot]; exact ht_u.1
  · rw [hxrot]; exact ht_u.2
  · rw [hxv_rot]; exact ht_nu.1
  · rw [hxv_rot]; exact ht_nu.2

/-! ### Part 4: Equal opposite edges imply P = c + Z (zonogon representation) -/

private def isUpper (u : E2) : Prop := 0 < u 1 ∨ (u 1 = 0 ∧ 0 < u 0)

private lemma isUpper_or_neg {u : E2} (hu : ‖u‖ = 1) : isUpper u ∨ isUpper (-u) := by
  by_cases h1 : 0 < u 1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : u 1 < 0
    · right; left; simp [PiLp.neg_apply]; linarith
    · have hu1 : u 1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have hsq : u 0 ^ 2 = 1 := by
        have := norm_sq_eq u; rw [hu, hu1] at this; nlinarith
      have hne : u 0 ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; simp [PiLp.neg_apply, hu1]; linarith
      · left; right; exact ⟨hu1, hgt⟩

private lemma not_isUpper_neg {u : E2} (hu : isUpper u) : ¬ isUpper (-u) := by
  intro hneg
  rcases hu with h1 | ⟨h1, h0⟩ <;> rcases hneg with hn1 | ⟨hn1, hn0⟩
  · simp [PiLp.neg_apply] at hn1; linarith
  · simp [PiLp.neg_apply] at hn1; linarith
  · simp [PiLp.neg_apply] at hn1; linarith
  · simp [PiLp.neg_apply] at hn0; linarith

private lemma cramer_e2 (a b c : E2) :
    cross b c • a + cross a b • c = cross a c • b := by
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross]; ring

private lemma cross_neg_left (u v : E2) : cross (-u) v = -cross u v := by
  simp [cross, PiLp.neg_apply]; ring

private lemma cross_neg_right (u v : E2) : cross u (-v) = -cross u v := by
  simp [cross, PiLp.neg_apply]; ring

private lemma cross_smul_left (c : ℝ) (u v : E2) : cross (c • u) v = c * cross u v := by
  simp [cross, PiLp.smul_apply]; ring

private lemma cross_smul_right (c : ℝ) (u v : E2) : cross u (c • v) = c * cross u v := by
  simp [cross, PiLp.smul_apply]; ring

private lemma cross_rot90_rot90 (u v : E2) : cross (rot90 u) (rot90 v) = cross u v := by
  simp [cross, rot90_zero, rot90_one]; ring

private lemma upper_cross_trans {u v w : E2}
    (hu : ‖u‖ = 1 ∧ isUpper u) (hv : ‖v‖ = 1 ∧ isUpper v) (hw : ‖w‖ = 1 ∧ isUpper w)
    (huv : 0 < cross u v) (hvw : 0 < cross v w) : 0 < cross u w := by
  have hv1_pos : 0 < v 1 := by
    rcases hv.2 with h | ⟨hv1, hv0⟩
    · exact h
    · have hu1_nn : 0 ≤ u 1 := by rcases hu.2 with h | ⟨h, _⟩ <;> linarith
      have hc : cross u v = -u 1 * v 0 := by simp [cross, hv1]
      nlinarith
  have hu1_nn : 0 ≤ u 1 := by rcases hu.2 with h | ⟨h, _⟩ <;> linarith
  have hw1_nn : 0 ≤ w 1 := by rcases hw.2 with h | ⟨h, _⟩ <;> linarith
  have hid : v 1 * cross u w = u 1 * cross v w + w 1 * cross u v := by
    simp only [cross]; ring
  have hsum_pos : 0 < u 1 * cross v w + w 1 * cross u v := by
    by_cases hu1 : 0 < u 1
    · have h1 : 0 < u 1 * cross v w := mul_pos hu1 hvw
      have h2 : 0 ≤ w 1 * cross u v := mul_nonneg hw1_nn huv.le
      linarith
    · have hu1z : u 1 = 0 := le_antisymm (not_lt.mp hu1) hu1_nn
      by_cases hw1 : 0 < w 1
      · have h1 : 0 ≤ u 1 * cross v w := mul_nonneg hu1_nn hvw.le
        have h2 : 0 < w 1 * cross u v := mul_pos hw1 huv
        linarith
      · have hw1z : w 1 = 0 := le_antisymm (not_lt.mp hw1) hw1_nn
        have hu0 : u 0 = 1 := by
          have hsq := norm_sq_eq u; rw [hu.1, hu1z] at hsq
          have hpos : 0 < u 0 := by rcases hu.2 with h | ⟨_, h⟩; linarith; exact h
          nlinarith
        have hw0 : w 0 = 1 := by
          have hsq := norm_sq_eq w; rw [hw.1, hw1z] at hsq
          have hpos : 0 < w 0 := by rcases hw.2 with h | ⟨_, h⟩; linarith; exact h
          nlinarith
        have huw : u = w := e2_ext (by linarith) (by linarith)
        rw [huw] at huv
        rw [cross_anticomm] at hvw
        linarith
  nlinarith

private lemma upper_trichotomy {u v : E2}
    (hu : ‖u‖ = 1 ∧ isUpper u) (hv : ‖v‖ = 1 ∧ isUpper v) (hne : u ≠ v) :
    0 < cross u v ∨ 0 < cross v u := by
  have hcne : cross u v ≠ 0 := by
    intro hc0
    rcases unit_eq_or_neg_of_cross_zero hu.1 hv.1 hc0 with h | h
    · exact hne h.symm
    · rw [h] at hv; exact not_isUpper_neg hu.2 hv.2
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · right; rw [cross_anticomm]; linarith
  · left; exact hgt

private lemma exists_min_upper : ∀ (n : ℕ) (F : Finset E2), F.card = n + 1 →
    (∀ u ∈ F, ‖u‖ = 1 ∧ isUpper u) →
    ∃ x ∈ F, ∀ y ∈ F, y ≠ x → 0 < cross x y := by
  intro n
  induction n with
  | zero =>
    intro F hF _
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hF
    refine ⟨x, by simp [hx], fun y hy hne => ?_⟩
    rw [hx, Finset.mem_singleton] at hy
    exact (hne hy).elim
  | succ k ih =>
    intro F hF hup
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hcard' : (F.erase a).card = k + 1 := by rw [Finset.card_erase_of_mem ha, hF]; omega
    obtain ⟨x, hx, hxmin⟩ := ih (F.erase a) hcard' (fun u hu => hup u (Finset.mem_erase.mp hu).2)
    have hxF : x ∈ F := (Finset.mem_erase.mp hx).2
    have hax : a ≠ x := (Finset.mem_erase.mp hx).1.symm
    rcases upper_trichotomy (hup a ha) (hup x hxF) hax with hax_lt | hxa_lt
    · refine ⟨a, ha, fun y hy hya => ?_⟩
      by_cases hyx : y = x
      · rwa [hyx]
      · exact upper_cross_trans (hup a ha) (hup x hxF) (hup y hy) hax_lt
          (hxmin y (Finset.mem_erase.mpr ⟨hya, hy⟩) hyx)
    · refine ⟨x, hxF, fun y hy hyx => ?_⟩
      by_cases hya : y = a
      · rwa [hya]
      · exact hxmin y (Finset.mem_erase.mpr ⟨hya, hy⟩) hyx

private lemma exists_sorted_upper : ∀ (n : ℕ) (F : Finset E2), F.card = n →
    (∀ u ∈ F, ‖u‖ = 1 ∧ isUpper u) →
    ∃ u : Fin n → E2,
      (∀ i, u i ∈ F) ∧ (∀ x ∈ F, ∃ i, u i = x) ∧
      (∀ i j : Fin n, i < j → 0 < cross (u i) (u j)) := by
  intro n
  induction n with
  | zero =>
    intro F hF _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun x hx => ?_, fun i => Fin.elim0 i⟩
    rw [Finset.card_eq_zero.mp hF] at hx
    exact (Finset.notMem_empty x hx).elim
  | succ k ih =>
    intro F hF hup
    obtain ⟨x₀, hx₀, hx₀min⟩ := exists_min_upper k F hF hup
    have hcard' : (F.erase x₀).card = k := by rw [Finset.card_erase_of_mem hx₀, hF]; omega
    obtain ⟨u', hu'mem, hu'surj, hu'ord⟩ := ih (F.erase x₀) hcard'
      (fun u hu => hup u (Finset.mem_erase.mp hu).2)
    refine ⟨Fin.cons x₀ u', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hx₀ (fun j => (Finset.mem_erase.mp (hu'mem j)).2) i
    · intro x hx
      by_cases hxx₀ : x = x₀
      · exact ⟨0, by simp [hxx₀]⟩
      · obtain ⟨j, hj⟩ := hu'surj x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩)
        exact ⟨j.succ, by simp [hj]⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hjmem := Finset.mem_erase.mp (hu'mem j')
          exact hx₀min (u' j') hjmem.2 hjmem.1
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hu'ord i' j' (Fin.succ_lt_succ_iff.mp hij)

-- Standalone cyclic helpers for 2m normals!
private def cycVec {m : ℕ} (u : Fin m → E2) (k : Fin (2 * m)) : E2 :=
  if h : k.1 < m then u ⟨k.1, h⟩ else -(u ⟨k.1 - m, by omega⟩)

private def cycNext {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) : Fin (2 * m) :=
  if h : k.1 + 1 < 2 * m then ⟨k.1 + 1, h⟩ else ⟨0, by omega⟩

private def cycDist {m : ℕ} (k r : Fin (2 * m)) : ℕ :=
  if k.1 ≤ r.1 then r.1 - k.1 else r.1 + 2 * m - k.1

private lemma cycDist_lt {m : ℕ} (k r : Fin (2 * m)) : cycDist k r < 2 * m := by
  unfold cycDist; split_ifs <;> omega

private lemma cycNext_val {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    (cycNext hm k).1 = if k.1 + 1 < 2 * m then k.1 + 1 else 0 := by
  unfold cycNext; split_ifs <;> rfl

private lemma cycDist_next {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    cycDist k (cycNext hm k) = 1 := by
  unfold cycDist
  rw [cycNext_val]
  split_ifs <;> omega

private lemma cycDist_shift {m : ℕ} (hm : 0 < m) (k r : Fin (2 * m)) (hne : cycDist k r ≠ 0) :
    cycDist (cycNext hm k) r = cycDist k r - 1 := by
  unfold cycDist at hne ⊢
  rw [cycNext_val]
  split_ifs at hne ⊢ <;> omega

private lemma cycDist_step {m : ℕ} (hm : 0 < m) (r k : Fin (2 * m)) :
    cycDist r (cycNext hm k) = if cycDist r k + 1 < 2 * m then cycDist r k + 1 else 0 := by
  unfold cycDist
  rw [cycNext_val]
  split_ifs <;> omega

private lemma cycVec_low {m : ℕ} (u : Fin m → E2) (k : ℕ) (hk : k < m) :
    cycVec u ⟨k, by omega⟩ = u ⟨k, hk⟩ := by
  unfold cycVec; simp [hk]

private lemma cycVec_high {m : ℕ} (u : Fin m → E2) (k : ℕ) (hk : k < m) :
    cycVec u ⟨k + m, by omega⟩ = -(u ⟨k, hk⟩) := by
  unfold cycVec
  have hnot : ¬ (k + m < m) := by omega
  rw [dif_neg hnot]
  congr 1; apply congrArg u; exact Fin.ext (by dsimp only; omega)

private lemma cycVec_cross_pos {m : ℕ} (u : Fin m → E2)
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (k r : Fin (2 * m)) (h1 : 0 < cycDist k r) (h2 : cycDist k r < m) :
    0 < cross (cycVec u k) (cycVec u r) := by
  unfold cycDist at h1 h2
  unfold cycVec
  by_cases hle : k.1 ≤ r.1
  · rw [if_pos hle] at h1 h2
    by_cases hk : k.1 < m <;> by_cases hr : r.1 < m
    · rw [dif_pos hk, dif_pos hr]
      exact huord ⟨k.1, hk⟩ ⟨r.1, hr⟩ (by change k.1 < r.1; omega)
    · rw [dif_pos hk, dif_neg hr, cross_neg_right]
      have := huord ⟨r.1 - m, by omega⟩ ⟨k.1, hk⟩ (by change r.1 - m < k.1; omega)
      rw [cross_anticomm] at this; linarith
    · omega
    · rw [dif_neg hk, dif_neg hr, cross_neg_left, cross_neg_right, neg_neg]
      exact huord ⟨k.1 - m, by omega⟩ ⟨r.1 - m, by omega⟩ (by change k.1 - m < r.1 - m; omega)
  · rw [if_neg hle] at h1 h2
    have hk : ¬ (k.1 < m) := by omega
    have hr : r.1 < m := by omega
    rw [dif_neg hk, dif_pos hr, cross_neg_left]
    have := huord ⟨r.1, hr⟩ ⟨k.1 - m, by omega⟩ (by change r.1 < k.1 - m; omega)
    rw [cross_anticomm] at this; linarith

private lemma cycVec_eq_of_dist_zero {m : ℕ} (u : Fin m → E2) (k r : Fin (2 * m))
    (h0 : cycDist k r = 0) : cycVec u r = cycVec u k := by
  unfold cycDist at h0
  have hkr : r = k := Fin.ext (by split_ifs at h0 <;> omega)
  rw [hkr]

private lemma cycVec_neg_of_dist_m {m : ℕ} (u : Fin m → E2) (k r : Fin (2 * m))
    (hm : cycDist k r = m) : cycVec u r = -(cycVec u k) := by
  unfold cycDist at hm
  unfold cycVec
  by_cases hle : k.1 ≤ r.1
  · rw [if_pos hle] at hm
    have hk : k.1 < m := by omega
    have hr : ¬ (r.1 < m) := by omega
    rw [dif_pos hk, dif_neg hr]
    congr 1; apply congrArg u; exact Fin.ext (by dsimp only; omega)
  · rw [if_neg hle] at hm
    have hk : ¬ (k.1 < m) := by omega
    have hr : r.1 < m := by omega
    rw [dif_neg hk, dif_pos hr, neg_neg]
    apply congrArg u; exact Fin.ext (by dsimp only; omega)

private lemma cycVec_cross_neg {m : ℕ} (u : Fin m → E2)
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (k r : Fin (2 * m)) (hgt : m < cycDist k r) :
    cross (cycVec u k) (cycVec u r) < 0 := by
  have hrev1 : 0 < cycDist r k := by unfold cycDist at hgt ⊢; split_ifs at hgt ⊢ <;> omega
  have hrev2 : cycDist r k < m := by unfold cycDist at hgt ⊢; split_ifs at hgt ⊢ <;> omega
  have hpos := cycVec_cross_pos u huord r k hrev1 hrev2
  rw [cross_anticomm] at hpos
  linarith

private lemma adjacent_vertices_match {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    {m : ℕ} (hm : 2 ≤ m) (u : Fin m → E2)
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (hv_edge : ∀ k : Fin (2 * m), cycVec u k ∈ edgeNormals S hS)
    (hv_surj : ∀ w ∈ edgeNormals S hS, ∃ k : Fin (2 * m), cycVec u k = w)
    (k : Fin (2 * m)) :
    let hm0 : 0 < m := by omega
    let v := cycVec u
    hSupp S hS (v k) • v k + edgeMax (v k) (hv_edge k) • rot90 (v k) =
      hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k)) := by
  intro hm0 v
  let P := convexHull ℝ (S : Set E2)
  have hv_norm : ∀ j : Fin (2 * m), ‖v j‖ = 1 := fun j => edgeNormals_norm (hv_edge j)
  have hcross_nxt : 0 < cross (v k) (v (cycNext hm0 k)) :=
    cycVec_cross_pos u huord k (cycNext hm0 k)
      (by rw [cycDist_next]; omega) (by rw [cycDist_next]; omega)
  let pPlus : E2 := hSupp S hS (v k) • v k + edgeMax (v k) (hv_edge k) • rot90 (v k)
  have hpP : pPlus ∈ P :=
    ((mem_face_iff_coord (hv_edge k) pPlus).mpr
      ⟨edgeMax (v k) (hv_edge k), ⟨(edgeMin_lt_edgeMax (hv_edge k)).le, le_rfl⟩, rfl⟩).1
  have hp_vk : ⟪v k, pPlus⟫ = hSupp S hS (v k) := (inner_decomp_unit (hv_norm k) _ _).1
  have hex_r : ∃ r : Fin (2 * m), 0 < cross (v k) (v r) ∧ ⟪v r, pPlus⟫ = hSupp S hS (v r) := by
    by_contra hno
    push Not at hno
    let Pos := (edgeNormals S hS).filter fun w => 0 < ⟪w, rot90 (v k)⟫
    have hstrict : ∀ w ∈ Pos, ⟪w, pPlus⟫ < hSupp S hS w := by
      intro w hw
      obtain ⟨hwE, hwpos⟩ := Finset.mem_filter.mp hw
      obtain ⟨r, rfl⟩ := hv_surj w hwE
      have hcr : 0 < cross (v k) (v r) := by
        rw [inner_rot90_right, cross_anticomm] at hwpos; linarith
      exact lt_of_le_of_ne (inner_le_hSupp hpP) (hno r hcr)
    have hex_ε : ∃ ε > 0, ∀ w ∈ Pos, ε * ⟪w, rot90 (v k)⟫ ≤ hSupp S hS w - ⟪w, pPlus⟫ := by
      by_cases hne : Pos.Nonempty
      · obtain ⟨w₀, hw₀, hw₀min⟩ := Finset.exists_min_image Pos
          (fun w => (hSupp S hS w - ⟪w, pPlus⟫) / ⟪w, rot90 (v k)⟫) hne
        have hpos0 : 0 < (hSupp S hS w₀ - ⟪w₀, pPlus⟫) / ⟪w₀, rot90 (v k)⟫ :=
          div_pos (sub_pos.mpr (hstrict w₀ hw₀)) (Finset.mem_filter.mp hw₀).2
        refine ⟨_, hpos0, fun w hw => ?_⟩
        exact (le_div_iff₀ (Finset.mem_filter.mp hw).2).mp (hw₀min w hw)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun w hw => by rw [hne] at hw; exact (Finset.notMem_empty w hw).elim⟩
    obtain ⟨ε, hεpos, hε⟩ := hex_ε
    set y := pPlus + ε • rot90 (v k)
    have hyP : y ∈ P := by
      change y ∈ convexHull ℝ (S : Set E2)
      rw [polygon_eq_iInter_halfspaces hS hint]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro w hw
      rw [inner_add_right, inner_smul_right]
      by_cases hpos : 0 < ⟪w, rot90 (v k)⟫
      · linarith [hε w (Finset.mem_filter.mpr ⟨hw, hpos⟩)]
      · have h1 : ε * ⟪w, rot90 (v k)⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεpos.le (not_lt.mp hpos)
        linarith [inner_le_hSupp (hS := hS) (u := w) hpP]
    have hy_vk : ⟪v k, y⟫ = hSupp S hS (v k) := by
      rw [inner_add_right, inner_smul_right, hp_vk, inner_rot90_self, mul_zero, add_zero]
    obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord (hv_edge k) y).mp ⟨hyP, hy_vk⟩
    have ht_val : t = edgeMax (v k) (hv_edge k) + ε := by
      have h1 := congrArg (fun z => ⟪rot90 (v k), z⟫) hteq
      rw [(inner_decomp_unit (hv_norm k) _ t).2] at h1
      have h2 : ⟪rot90 (v k), y⟫ = edgeMax (v k) (hv_edge k) + ε := by
        simp only [y, pPlus]
        rw [inner_add_right, inner_smul_right, (inner_decomp_unit (hv_norm k) _ _).2,
          real_inner_self_eq_norm_sq, norm_rot90, hv_norm k, one_pow, mul_one]
      linarith
    linarith [htI.2]
  obtain ⟨r, hcr_pos, hr_eq⟩ := hex_r
  have hr_eq_nxt : r = cycNext hm0 k := by
    by_contra hne
    have hlt2m := cycDist_lt k r
    have hd_lt : 0 < cycDist k r ∧ cycDist k r < m := by
      by_contra hnot
      by_cases hd0 : cycDist k r = 0
      · have hEq : v r = v k := cycVec_eq_of_dist_zero u k r hd0
        rw [hEq, cross_self] at hcr_pos; linarith
      · by_cases hdm : cycDist k r = m
        · have hNeg : v r = -(v k) := cycVec_neg_of_dist_m u k r hdm
          rw [hNeg, cross_neg_right, cross_self, neg_zero] at hcr_pos; linarith
        · linarith [cycVec_cross_neg u huord k r (by omega)]
    have hd_ne1 : cycDist k r ≠ 1 := by
      intro hd1
      apply hne
      apply Fin.ext
      rw [cycNext_val]
      unfold cycDist at hd1
      split_ifs at hd1 ⊢ <;> omega
    have hcr_nxt_r : 0 < cross (v (cycNext hm0 k)) (v r) := by
      have hd' := cycDist_shift hm0 k r (by omega)
      exact cycVec_cross_pos u huord (cycNext hm0 k) r (by omega) (by omega)
    let α : ℝ := cross (v (cycNext hm0 k)) (v r) / cross (v k) (v r)
    let β : ℝ := cross (v k) (v (cycNext hm0 k)) / cross (v k) (v r)
    have hα_pos : 0 < α := div_pos hcr_nxt_r hcr_pos
    have hβ_pos : 0 < β := div_pos hcross_nxt hcr_pos
    have hcomb : v (cycNext hm0 k) = α • v k + β • v r := by
      have hcr := cramer_e2 (v k) (v (cycNext hm0 k)) (v r)
      have hinv : (cross (v k) (v r))⁻¹ • (cross (v (cycNext hm0 k)) (v r) • v k +
          cross (v k) (v (cycNext hm0 k)) • v r) = v (cycNext hm0 k) := by
        rw [hcr, smul_smul, inv_mul_cancel₀ hcr_pos.ne', one_smul]
      rw [← hinv, smul_add, smul_smul, smul_smul]
      simp only [α, β, div_eq_inv_mul]
    have hSup_nxt : hSupp S hS (v (cycNext hm0 k)) = α * hSupp S hS (v k) + β * hSupp S hS (v r) := by
      apply le_antisymm
      · rw [hSupp, Finset.sup'_le_iff]
        intro s hs
        rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        have h1 : ⟪v k, s⟫ ≤ hSupp S hS (v k) := Finset.le_sup' (f := fun s => ⟪v k, s⟫) hs
        have h2 : ⟪v r, s⟫ ≤ hSupp S hS (v r) := Finset.le_sup' (f := fun s => ⟪v r, s⟫) hs
        have hm1 := mul_le_mul_of_nonneg_left h1 hα_pos.le
        have hm2 := mul_le_mul_of_nonneg_left h2 hβ_pos.le
        linarith
      · have hle : ⟪v (cycNext hm0 k), pPlus⟫ ≤ hSupp S hS (v (cycNext hm0 k)) := inner_le_hSupp hpP
        have hlhs : ⟪v (cycNext hm0 k), pPlus⟫ = α * hSupp S hS (v k) + β * hSupp S hS (v r) := by
          rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          rw [hp_vk, hr_eq]
        linarith
    have huniq : ∀ y ∈ P, ⟪v (cycNext hm0 k), y⟫ = hSupp S hS (v (cycNext hm0 k)) → y = pPlus := by
      intro y hyP hynxt
      rw [hSup_nxt] at hynxt
      rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left] at hynxt
      simp only [RCLike.conj_to_real] at hynxt
      have h1 : ⟪v k, y⟫ ≤ hSupp S hS (v k) := inner_le_hSupp hyP
      have h2 : ⟪v r, y⟫ ≤ hSupp S hS (v r) := inner_le_hSupp hyP
      have hyk : ⟪v k, y⟫ = hSupp S hS (v k) := by nlinarith
      have hyr : ⟪v r, y⟫ = hSupp S hS (v r) := by nlinarith
      have hdk : ⟪v k, y - pPlus⟫ = 0 := by rw [inner_sub_right, hyk, hp_vk, sub_self]
      have hdr : ⟪v r, y - pPlus⟫ = 0 := by rw [inner_sub_right, hyr, hr_eq, sub_self]
      have hrot_z : ⟪rot90 (v k), y - pPlus⟫ = 0 := by
        have hdec := decomp_orthonormal (hv_norm k) (y - pPlus)
        rw [hdk, zero_smul, zero_add] at hdec
        have h3 : ⟪v r, ⟪rot90 (v k), y - pPlus⟫ • rot90 (v k)⟫ = 0 := by rwa [← hdec]
        rw [inner_smul_right, inner_rot90_right, cross_anticomm] at h3
        rcases mul_eq_zero.mp h3 with h0 | h0
        · exact h0
        · linarith
      have hdiff0 : y - pPlus = 0 := by
        rw [decomp_orthonormal (hv_norm k) (y - pPlus), hdk, hrot_z, zero_smul, zero_smul, add_zero]
      exact sub_eq_zero.mp hdiff0
    let qMin : E2 := hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k))
    let qMax : E2 := hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMax (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k))
    have h1 : qMin = pPlus :=
      huniq qMin
        (((mem_face_iff_coord (hv_edge (cycNext hm0 k)) qMin).mpr
          ⟨edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)), ⟨le_rfl, (edgeMin_lt_edgeMax _).le⟩, rfl⟩).1)
        (inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).1
    have h2 : qMax = pPlus :=
      huniq qMax
        (((mem_face_iff_coord (hv_edge (cycNext hm0 k)) qMax).mpr
          ⟨edgeMax (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)), ⟨(edgeMin_lt_edgeMax _).le, le_rfl⟩, rfl⟩).1)
        (inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).1
    have hcoord := congrArg (fun z => ⟪rot90 (v (cycNext hm0 k)), z⟫) (h1.trans h2.symm)
    rw [(inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).2,
      (inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).2] at hcoord
    linarith [edgeMin_lt_edgeMax (hv_edge (cycNext hm0 k))]
  rw [hr_eq_nxt] at hr_eq
  obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord (hv_edge (cycNext hm0 k)) pPlus).mp ⟨hpP, hr_eq⟩
  have ht_eq_min : t = edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) := by
    refine le_antisymm ?_ htI.1
    by_contra hgt
    push Not at hgt
    let ε := t - edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k))
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    let z := hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k))
    have hzP : z ∈ P :=
      ((mem_face_iff_coord (hv_edge (cycNext hm0 k)) z).mpr
        ⟨edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)), ⟨le_rfl, (edgeMin_lt_edgeMax _).le⟩, rfl⟩).1
    have hzeq : z = pPlus - ε • rot90 (v (cycNext hm0 k)) := by
      rw [hteq]; simp only [z, ε, sub_smul]; abel
    have hle := inner_le_hSupp (hS := hS) (u := v k) hzP
    rw [hzeq, inner_sub_right, inner_smul_right, hp_vk, inner_rot90_right] at hle
    have hpos : 0 < ε * cross (v k) (v (cycNext hm0 k)) := mul_pos hεpos hcross_nxt
    linarith
  change pPlus = _
  rw [hteq, ht_eq_min]

private lemma zonogon_sector_decomp {m : ℕ} (hm : 2 ≤ m) (u : Fin m → E2)
    (hu_norm : ∀ i, ‖u i‖ = 1) (hu_up : ∀ i, isUpper (u i))
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (len : Fin m → ℝ) (_hlen_pos : ∀ i, 0 < len i)
    {q : E2} (hq_norm : ‖q‖ = 1) :
    let hm0 : 0 < m := by omega
    let v := cycVec u
    let w : Fin m → E2 := fun i => (len i / 2) • rot90 (u i)
    ∃ (k : Fin (2 * m)) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      q = a • v k + b • v (cycNext hm0 k) ∧
      (∑ i : Fin m, |⟪q, w i⟫|) =
        a * (∑ i : Fin m, |⟪v k, w i⟫|) + b * (∑ i : Fin m, |⟪v (cycNext hm0 k), w i⟫|) := by
  intro hm0 v w
  have hcross_nxt : ∀ k : Fin (2 * m), 0 < cross (v k) (v (cycNext hm0 k)) := fun k =>
    cycVec_cross_pos u huord k (cycNext hm0 k)
      (by rw [cycDist_next]; omega) (by rw [cycDist_next]; omega)
  have hfind : ∃ k : Fin (2 * m), 0 ≤ cross (v k) q ∧ 0 ≤ cross q (v (cycNext hm0 k)) := by
    by_cases hmem : ∃ k : Fin (2 * m), v k = q
    · obtain ⟨k, hk⟩ := hmem
      exact ⟨k, by rw [hk, cross_self], by rw [← hk]; exact (hcross_nxt k).le⟩
    · push Not at hmem
      have hfind_upper : ∀ q' : E2, ‖q'‖ = 1 → isUpper q' → (∀ i : Fin m, u i ≠ q') →
          ∃ k : Fin (2 * m), 0 ≤ cross (v k) q' ∧ 0 ≤ cross q' (v (cycNext hm0 k)) := by
        intro q' hq'n hq'u hq'ne
        let Before := Finset.univ.filter fun i : Fin m => 0 < cross (u i) q'
        by_cases hBne : Before.Nonempty
        · obtain ⟨i₀, hi₀, hi₀max⟩ := Finset.exists_max_image Before Fin.val hBne
          have hcr1 : 0 < cross (u i₀) q' := (Finset.mem_filter.mp hi₀).2
          refine ⟨⟨i₀.1, by omega⟩, by rw [show v ⟨i₀.1, by omega⟩ = u i₀ from cycVec_low u i₀.1 i₀.2]; exact hcr1.le, ?_⟩
          have hnxt_eq : cycNext hm0 ⟨i₀.1, by omega⟩ = ⟨i₀.1 + 1, by omega⟩ := by
            apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
          rw [hnxt_eq]
          by_cases hlt : i₀.1 + 1 < m
          · rw [show v ⟨i₀.1 + 1, by omega⟩ = u ⟨i₀.1 + 1, hlt⟩ from cycVec_low u (i₀.1 + 1) hlt]
            rcases upper_trichotomy ⟨hq'n, hq'u⟩ ⟨hu_norm _, hu_up _⟩ (hq'ne _).symm with h | h
            · exact h.le
            · exfalso
              have hmemB : (⟨i₀.1 + 1, hlt⟩ : Fin m) ∈ Before := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              have := hi₀max _ hmemB
              change i₀.1 + 1 ≤ i₀.1 at this
              omega
          · have hi0_top : i₀.1 + 1 = m := by omega
            have hv_n : v ⟨i₀.1 + 1, by omega⟩ = -(u ⟨0, by omega⟩) := by
              have hidx : (⟨i₀.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨0 + m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx]; exact cycVec_high u 0 (by omega)
            rw [hv_n, cross_neg_right, cross_anticomm, neg_neg]
            by_cases hi00 : i₀ = ⟨0, by omega⟩
            · rw [← hi00]; exact hcr1.le
            · have h0lt : (⟨0, by omega⟩ : Fin m) < i₀ := by
                change 0 < i₀.1; exact Nat.pos_of_ne_zero fun hz => hi00 (Fin.ext hz)
              exact (upper_cross_trans ⟨hu_norm _, hu_up _⟩ ⟨hu_norm i₀, hu_up i₀⟩ ⟨hq'n, hq'u⟩
                (huord _ i₀ h0lt) hcr1).le
        · rw [Finset.not_nonempty_iff_eq_empty] at hBne
          have hcr_all : ∀ i : Fin m, 0 < cross q' (u i) := by
            intro i
            rcases upper_trichotomy ⟨hq'n, hq'u⟩ ⟨hu_norm i, hu_up i⟩ (hq'ne i).symm with h | h
            · exact h
            · exfalso
              have : i ∈ Before := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hBne] at this; exact Finset.notMem_empty i this
          refine ⟨⟨2 * m - 1, by omega⟩, ?_, ?_⟩
          · have hv_last : v ⟨2 * m - 1, by omega⟩ = -(u ⟨m - 1, by omega⟩) := by
              have hidx : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = ⟨(m - 1) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx]; exact cycVec_high u (m - 1) (by omega)
            rw [hv_last, cross_neg_left, cross_anticomm, neg_neg]
            exact (hcr_all ⟨m - 1, by omega⟩).le
          · have hnxt_last : cycNext hm0 ⟨2 * m - 1, by omega⟩ = ⟨0, by omega⟩ := by
              apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
            rw [hnxt_last, show v ⟨0, by omega⟩ = u ⟨0, by omega⟩ from cycVec_low u 0 (by omega)]
            exact (hcr_all ⟨0, by omega⟩).le
      rcases isUpper_or_neg hq_norm with hqu | hqnu
      · exact hfind_upper q hq_norm hqu (fun i heq => hmem ⟨i.1, by omega⟩ (by
          change cycVec u ⟨i.1, by omega⟩ = q; rw [cycVec_low u i.1 i.2]; exact heq))
      · obtain ⟨k, hk1, hk2⟩ := hfind_upper (-q) (by rw [norm_neg, hq_norm]) hqnu
          (fun i heq => hmem ⟨i.1 + m, by omega⟩ (by
            change cycVec u ⟨i.1 + m, by omega⟩ = q; rw [cycVec_high u i.1 i.2, heq, neg_neg]))
        let k' : Fin (2 * m) := if h : k.1 < m then ⟨k.1 + m, by omega⟩ else ⟨k.1 - m, by omega⟩
        have hk'_val : k'.1 = if k.1 < m then k.1 + m else k.1 - m := by
          dsimp only [k']; split_ifs <;> rfl
        have hvk' : v k' = -(v k) := by
          refine cycVec_neg_of_dist_m u k k' ?_
          unfold cycDist; rw [hk'_val]; split_ifs <;> omega
        have hvnxtk' : v (cycNext hm0 k') = -(v (cycNext hm0 k)) := by
          refine cycVec_neg_of_dist_m u (cycNext hm0 k) (cycNext hm0 k') ?_
          unfold cycDist; rw [cycNext_val, cycNext_val, hk'_val]; split_ifs <;> omega
        refine ⟨k', ?_, ?_⟩
        · rw [hvk', cross_neg_left]; rw [cross_neg_right] at hk1; linarith
        · rw [hvnxtk', cross_neg_right]; rw [cross_neg_left] at hk2; linarith
  obtain ⟨k, hcr1, hcr2⟩ := hfind
  have hden : 0 < cross (v k) (v (cycNext hm0 k)) := hcross_nxt k
  let a : ℝ := cross q (v (cycNext hm0 k)) / cross (v k) (v (cycNext hm0 k))
  let b : ℝ := cross (v k) q / cross (v k) (v (cycNext hm0 k))
  have ha : 0 ≤ a := div_nonneg hcr2 hden.le
  have hb : 0 ≤ b := div_nonneg hcr1 hden.le
  have hq_eq : q = a • v k + b • v (cycNext hm0 k) := by
    have hcr := cramer_e2 (v k) q (v (cycNext hm0 k))
    have hinv : (cross (v k) (v (cycNext hm0 k)))⁻¹ •
        (cross q (v (cycNext hm0 k)) • v k + cross (v k) q • v (cycNext hm0 k)) = q := by
      rw [hcr, smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
    rw [← hinv, smul_add, smul_smul, smul_smul]
    simp only [a, b, div_eq_inv_mul]
  have hsame_sign : ∀ i : Fin m, 0 ≤ ⟪v k, w i⟫ * ⟪v (cycNext hm0 k), w i⟫ := by
    intro i
    have hwi : ∀ z : E2, ⟪z, w i⟫ = (len i / 2) * cross (u i) z := fun z => by
      dsimp only [w]
      rw [inner_smul_right, inner_rot90_right, cross_anticomm]
      ring
    rw [hwi (v k), hwi (v (cycNext hm0 k))]
    have hsq : 0 ≤ (len i / 2) * (len i / 2) := mul_self_nonneg _
    have hprod : 0 ≤ cross (u i) (v k) * cross (u i) (v (cycNext hm0 k)) := by
      let r : Fin (2 * m) := ⟨i.1, by omega⟩
      have hui : u i = v r := (cycVec_low u i.1 i.2).symm
      rw [hui]
      have hd2 := cycDist_step hm0 r k
      have hlt1 := cycDist_lt r k
      by_cases h0 : cycDist r k = 0
      · have hEq : v k = v r := cycVec_eq_of_dist_zero u r k h0
        rw [hEq, cross_self, zero_mul]
      · by_cases hm' : cycDist r k = m
        · have hNeg : v k = -(v r) := cycVec_neg_of_dist_m u r k hm'
          rw [hNeg, cross_neg_right, cross_self, neg_zero, zero_mul]
        · by_cases hm1 : cycDist r k = m - 1
          · have hd2m : cycDist r (cycNext hm0 k) = m := by rw [hd2]; split_ifs <;> omega
            have hNeg : v (cycNext hm0 k) = -(v r) := cycVec_neg_of_dist_m u r (cycNext hm0 k) hd2m
            rw [hNeg, cross_neg_right, cross_self, neg_zero, mul_zero]
          · by_cases h2m1 : cycDist r k = 2 * m - 1
            · have hd20 : cycDist r (cycNext hm0 k) = 0 := by rw [hd2]; split_ifs <;> omega
              have hEq : v (cycNext hm0 k) = v r := cycVec_eq_of_dist_zero u r (cycNext hm0 k) hd20
              rw [hEq, cross_self, mul_zero]
            · by_cases hlow : cycDist r k < m
              · have hd2_lt1 : 0 < cycDist r (cycNext hm0 k) := by rw [hd2]; split_ifs <;> omega
                have hd2_lt2 : cycDist r (cycNext hm0 k) < m := by rw [hd2]; split_ifs <;> omega
                exact mul_nonneg (cycVec_cross_pos u huord r k (by omega) hlow).le
                  (cycVec_cross_pos u huord r (cycNext hm0 k) hd2_lt1 hd2_lt2).le
              · have hd2_gt : m < cycDist r (cycNext hm0 k) := by rw [hd2]; split_ifs <;> omega
                exact mul_nonneg_of_nonpos_of_nonpos
                  (cycVec_cross_neg u huord r k (by omega)).le
                  (cycVec_cross_neg u huord r (cycNext hm0 k) hd2_gt).le
    have hmul : (len i / 2) * cross (u i) (v k) * ((len i / 2) * cross (u i) (v (cycNext hm0 k))) =
        ((len i / 2) * (len i / 2)) * (cross (u i) (v k) * cross (u i) (v (cycNext hm0 k))) := by ring
    rw [hmul]
    exact mul_nonneg hsq hprod
  refine ⟨k, a, b, ha, hb, hq_eq, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq_eq, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hprod_nn : 0 ≤ (a * ⟪v k, w i⟫) * (b * ⟪v (cycNext hm0 k), w i⟫) := by
    have : (a * ⟪v k, w i⟫) * (b * ⟪v (cycNext hm0 k), w i⟫) =
        (a * b) * (⟪v k, w i⟫ * ⟪v (cycNext hm0 k), w i⟫) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg ha hb) (hsame_sign i)
  have habs_add : ∀ x y : ℝ, 0 ≤ x * y → |x + y| = |x| + |y| := by
    intro x y hxy
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg hx, abs_of_nonneg hy]
    · have h0 : x * y = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) hxy
      rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp
    · have h0 : x * y = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) hxy
      rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos hx, abs_of_nonpos hy]; ring
  rw [habs_add _ _ hprod_nn, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma zonogon_of_equal_opposite_edges {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    (hneg : ∀ u ∈ edgeNormals S hS, -u ∈ edgeNormals S hS)
    (hlen : ∀ u (hu : u ∈ edgeNormals S hS),
      edgeMax (-u) (hneg u hu) - edgeMin (-u) (hneg u hu) = edgeMax u hu - edgeMin u hu) :
    ∃ (m : ℕ) (c : E2) (u : Fin m → E2) (len : Fin m → ℝ),
      2 ≤ m ∧
      (∀ i, u i ∈ edgeNormals S hS) ∧
      (∀ i, isUpper (u i)) ∧
      (∀ i j : Fin m, i < j → 0 < cross (u i) (u j)) ∧
      (∀ i, 0 < len i) ∧
      (∀ i, hSupp S hS (u i) - hSupp S hS (-(u i)) = 2 * ⟪u i, c⟫) ∧
      (∀ x : E2, x ∈ convexHull ℝ (S : Set E2) ↔ 2 • c - x ∈ convexHull ℝ (S : Set E2)) ∧
      convexHull ℝ (S : Set E2) =
        {x : E2 | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧
          c + ∑ i : Fin m, t i • ((len i / 2) • rot90 (u i)) = x} := by
  classical
  let P := convexHull ℝ (S : Set E2)
  have hP_compact : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  obtain ⟨R, hR⟩ := hP_compact.isBounded.subset_closedBall (0 : E2)
  have hP_norm : ∀ y ∈ P, ‖y‖ ≤ R := fun y hy => by
    have := hR hy; simpa [Metric.mem_closedBall, dist_eq_norm] using this
  let Uplus : Finset E2 := (edgeNormals S hS).filter isUpper
  set m := Uplus.card
  obtain ⟨u, humem, husurj, huord⟩ := exists_sorted_upper m Uplus rfl
    (fun w hw => ⟨edgeNormals_norm (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
  have hu_edge : ∀ i : Fin m, u i ∈ edgeNormals S hS := fun i => (Finset.mem_filter.mp (humem i)).1
  have hu_up : ∀ i : Fin m, isUpper (u i) := fun i => (Finset.mem_filter.mp (humem i)).2
  have hu_norm : ∀ i : Fin m, ‖u i‖ = 1 := fun i => edgeNormals_norm (hu_edge i)
  have hall_edge : ∀ w ∈ edgeNormals S hS, ∃ i : Fin m, w = u i ∨ w = -(u i) := by
    intro w hw
    rcases isUpper_or_neg (edgeNormals_norm hw) with hup | hnup
    · obtain ⟨i, hi⟩ := husurj w (Finset.mem_filter.mpr ⟨hw, hup⟩)
      exact ⟨i, Or.inl hi.symm⟩
    · obtain ⟨i, hi⟩ := husurj (-w) (Finset.mem_filter.mpr ⟨hneg w hw, hnup⟩)
      exact ⟨i, Or.inr (by rw [hi, neg_neg])⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hcases : m = 0 ∨ m = 1 := by omega
    obtain ⟨x₀, hx₀⟩ := hint
    have hx₀P : x₀ ∈ P := interior_subset hx₀
    rcases hcases with hm0 | hm1
    · have hUempty : edgeNormals S hS = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw
        obtain ⟨i, _⟩ := hall_edge w hw
        have := i.2; omega
      have hmem : x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0 ∈ P := by
        change x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0 ∈ convexHull ℝ (S : Set E2)
        rw [polygon_eq_iInter_halfspaces hS ⟨x₀, hx₀⟩, hUempty]; simp
      have hnorm := hP_norm _ hmem
      have h1 : ‖mkE2 1 0‖ = 1 := by
        have hsq : ‖mkE2 1 0‖ ^ 2 = 1 := by rw [norm_sq_eq, mkE2_zero, mkE2_one]; norm_num
        nlinarith [norm_nonneg (mkE2 1 0)]
      have h2 : R + 1 ≤ ‖x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0‖ := by
        have htri := norm_sub_le (x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0) x₀
        rw [add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith [norm_nonneg x₀, hP_norm x₀ hx₀P])] at htri
        linarith
      linarith
    · let i0 : Fin m := ⟨0, by omega⟩
      have hmem : x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0) ∈ P := by
        change x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0) ∈ convexHull ℝ (S : Set E2)
        rw [polygon_eq_iInter_halfspaces hS ⟨x₀, hx₀⟩]
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro w hw
        obtain ⟨j, hj⟩ := hall_edge w hw
        have hji : j = i0 := Fin.ext (by omega)
        rw [hji] at hj
        rcases hj with rfl | rfl
        · rw [inner_add_right, inner_smul_right, inner_rot90_self, mul_zero, add_zero]
          exact inner_le_hSupp hx₀P
        · rw [inner_add_right, inner_smul_right, inner_neg_left (u i0) (rot90 (u i0)),
            inner_rot90_self, neg_zero, mul_zero, add_zero]
          exact inner_le_hSupp hx₀P
      have hnorm := hP_norm _ hmem
      have h1 : ‖rot90 (u i0)‖ = 1 := by rw [norm_rot90, hu_norm i0]
      have h2 : R + 1 ≤ ‖x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0)‖ := by
        have htri := norm_sub_le (x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0)) x₀
        rw [add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith [norm_nonneg x₀, hP_norm x₀ hx₀P])] at htri
        linarith
      linarith
  have hm0 : 0 < m := by omega
  let v := cycVec u
  have hv_edge : ∀ k : Fin (2 * m), v k ∈ edgeNormals S hS := by
    intro k; unfold v cycVec; split_ifs with h
    · exact hu_edge ⟨k.1, h⟩
    · exact hneg _ (hu_edge ⟨k.1 - m, by omega⟩)
  have hv_norm : ∀ k : Fin (2 * m), ‖v k‖ = 1 := fun k => edgeNormals_norm (hv_edge k)
  have hv_surj : ∀ w ∈ edgeNormals S hS, ∃ k : Fin (2 * m), v k = w := by
    intro w hw
    obtain ⟨i, rfl | rfl⟩ := hall_edge w hw
    · exact ⟨⟨i.1, by omega⟩, cycVec_low u i.1 i.2⟩
    · exact ⟨⟨i.1 + m, by omega⟩, cycVec_high u i.1 i.2⟩
  let pMinus : Fin (2 * m) → E2 := fun k =>
    hSupp S hS (v k) • v k + edgeMin (v k) (hv_edge k) • rot90 (v k)
  let pPlus : Fin (2 * m) → E2 := fun k =>
    hSupp S hS (v k) • v k + edgeMax (v k) (hv_edge k) • rot90 (v k)
  have hpPlus_eq : ∀ k : Fin (2 * m), pPlus k = pMinus (cycNext hm0 k) :=
    fun k => adjacent_vertices_match hS hint hm_ge2 u huord hv_edge hv_surj k
  let len : Fin m → ℝ := fun i => edgeMax (u i) (hu_edge i) - edgeMin (u i) (hu_edge i)
  have hlen_pos : ∀ i : Fin m, 0 < len i := fun i => sub_pos.mpr (edgeMin_lt_edgeMax (hu_edge i))
  let w : Fin m → E2 := fun i => (len i / 2) • rot90 (u i)
  have hstep_low : ∀ (k : ℕ) (hk : k < m),
      pMinus ⟨k + 1, by omega⟩ = pMinus ⟨k, by omega⟩ + (2 : ℝ) • w ⟨k, hk⟩ := by
    intro k hk
    have hnxt : cycNext hm0 ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
    rw [← hnxt, ← hpPlus_eq ⟨k, by omega⟩]
    have hv_eq : v ⟨k, by omega⟩ = u ⟨k, hk⟩ := cycVec_low u k hk
    have hdiff : pPlus ⟨k, by omega⟩ - pMinus ⟨k, by omega⟩ =
        (edgeMax (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩) -
         edgeMin (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩)) • rot90 (v ⟨k, by omega⟩) := by
      simp only [pPlus, pMinus, sub_smul]; abel
    have hlen_k : edgeMax (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩) -
        edgeMin (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩) = len ⟨k, hk⟩ := by
      simp only [len, edgeMax, edgeMin, hv_eq]
    have h2w : (2 : ℝ) • w ⟨k, hk⟩ = len ⟨k, hk⟩ • rot90 (u ⟨k, hk⟩) := by
      simp only [w, smul_smul]; congr 1; ring
    rw [h2w, ← hv_eq, ← hlen_k, ← hdiff]
    abel
  have hstep_high : ∀ (k : ℕ) (hk : k + 1 < m),
      pMinus ⟨k + 1 + m, by omega⟩ = pMinus ⟨k + m, by omega⟩ - (2 : ℝ) • w ⟨k, by omega⟩ := by
    intro k hk
    have hnxt : cycNext hm0 ⟨k + m, by omega⟩ = ⟨k + 1 + m, by omega⟩ := by
      apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
    rw [← hnxt, ← hpPlus_eq ⟨k + m, by omega⟩]
    have hv_eq : v ⟨k + m, by omega⟩ = -(u ⟨k, by omega⟩) := cycVec_high u k (by omega)
    have hdiff : pPlus ⟨k + m, by omega⟩ - pMinus ⟨k + m, by omega⟩ =
        (edgeMax (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩) -
         edgeMin (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩)) • rot90 (v ⟨k + m, by omega⟩) := by
      simp only [pPlus, pMinus, sub_smul]; abel
    have hlen_k : edgeMax (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩) -
        edgeMin (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩) = len ⟨k, by omega⟩ := by
      have heq_len := hlen (u ⟨k, by omega⟩) (hu_edge ⟨k, by omega⟩)
      simp only [len, edgeMax, edgeMin, hv_eq] at heq_len ⊢
      exact heq_len
    have h2w : -((2 : ℝ) • w ⟨k, by omega⟩) = len ⟨k, by omega⟩ • rot90 (-(u ⟨k, by omega⟩)) := by
      simp only [w, rot90_neg, smul_neg, smul_smul]
      congr 1; congr 1; ring
    have hsub : pPlus ⟨k + m, by omega⟩ - pMinus ⟨k + m, by omega⟩ = -((2 : ℝ) • w ⟨k, by omega⟩) := by
      rw [hdiff, hlen_k, hv_eq, ← h2w]
    calc
      pPlus ⟨k + m, by omega⟩ = pMinus ⟨k + m, by omega⟩ + (pPlus ⟨k + m, by omega⟩ - pMinus ⟨k + m, by omega⟩) := by abel
      _ = pMinus ⟨k + m, by omega⟩ + -((2 : ℝ) • w ⟨k, by omega⟩) := by rw [hsub]
      _ = pMinus ⟨k + m, by omega⟩ - (2 : ℝ) • w ⟨k, by omega⟩ := by abel
  have hprefix_low : ∀ (k : ℕ) (hk : k ≤ m),
      pMinus ⟨k, by omega⟩ = pMinus ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), (2 : ℝ) • w i := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter (fun i : Fin m => i.1 < 0)) = ∅ := by ext i; simp
      rw [hemp, Finset.sum_empty, add_zero]
    | succ k ih =>
      intro hk
      rw [hstep_low k (by omega), ih (by omega), add_assoc]
      congr 1
      have hfilt : (Finset.univ.filter (fun i : Fin m => i.1 < k + 1)) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin m => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.1 < k) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  have hprefix_high : ∀ (k : ℕ) (hk : k < m),
      pMinus ⟨k + m, by omega⟩ = pMinus ⟨m, by omega⟩ -
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), (2 : ℝ) • w i := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter (fun i : Fin m => i.1 < 0)) = ∅ := by ext i; simp
      have hz : (⟨0 + m, by omega⟩ : Fin (2 * m)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hz, hemp, Finset.sum_empty, sub_zero]
    | succ k ih =>
      intro hk
      rw [hstep_high k hk, ih (by omega)]
      have hfilt : (Finset.univ.filter (fun i : Fin m => i.1 < k + 1)) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin m => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.1 < k) := by simp
      rw [hfilt, Finset.sum_insert hnotmem]
      abel
  let c : E2 := pMinus ⟨0, by omega⟩ + ∑ i : Fin m, w i
  have hpMinus_low_c : ∀ k : Fin m,
      pMinus ⟨k.1, by omega⟩ - c =
        ∑ i : Fin m, (if i.1 < k.1 then (1 : ℝ) else (-1 : ℝ)) • w i := by
    intro k
    rw [hprefix_low k.1 (le_of_lt k.2)]
    dsimp only [c]
    have hsplit : ∑ i : Fin m, w i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1), w i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k.1), w i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < k.1) w).symm
    have hsplit2 : ∑ i : Fin m, (if i.1 < k.1 then (1 : ℝ) else (-1 : ℝ)) • w i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1), (1 : ℝ) • w i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k.1), (-1 : ℝ) • w i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < k.1)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_; rw [if_pos (Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi => ?_; rw [if_neg (Finset.mem_filter.mp hi).2]
    rw [hsplit2, hsplit, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    simp only [one_smul, neg_one_smul, two_smul]
    abel
  have hpMinus_high_c : ∀ k : Fin m,
      pMinus ⟨k.1 + m, by omega⟩ - c = -(pMinus ⟨k.1, by omega⟩ - c) := by
    intro k
    rw [hprefix_high k.1 k.2, hprefix_low m le_rfl, hprefix_low k.1 (le_of_lt k.2)]
    have hall : (Finset.univ.filter (fun i : Fin m => i.1 < m)) = Finset.univ := by ext i; simp
    rw [hall]
    dsimp only [c]
    rw [← Finset.smul_sum, two_smul]
    abel
  let hZ : E2 → ℝ := fun q => ∑ i : Fin m, |⟪q, w i⟫|
  have hSupp_u_eq : ∀ k : Fin m, hSupp S hS (u k) = ⟪u k, c⟫ + hZ (u k) := by
    intro k
    have hv_eq : v ⟨k.1, by omega⟩ = u k := cycVec_low u k.1 k.2
    have h1 : ⟪u k, pMinus ⟨k.1, by omega⟩ - c⟫ = hSupp S hS (u k) - ⟪u k, c⟫ := by
      rw [inner_sub_right]
      have h2 : ⟪v ⟨k.1, by omega⟩, pMinus ⟨k.1, by omega⟩⟫ = hSupp S hS (v ⟨k.1, by omega⟩) :=
        (inner_decomp_unit (hv_norm ⟨k.1, by omega⟩) _ _).1
      rw [hv_eq] at h2; linarith
    have h2 : ⟪u k, pMinus ⟨k.1, by omega⟩ - c⟫ = hZ (u k) := by
      rw [hpMinus_low_c k, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]
      have hiw : ⟪u k, w i⟫ = (len i / 2) * cross (u i) (u k) := by
        dsimp only [w]; rw [inner_smul_right, inner_rot90_right, cross_anticomm]; ring
      by_cases hik : i.1 < k.1
      · rw [if_pos hik, one_mul]
        have hpos : 0 ≤ ⟪u k, w i⟫ := by
          rw [hiw]; exact mul_nonneg (by linarith [hlen_pos i]) (huord i k hik).le
        exact (abs_of_nonneg hpos).symm
      · rw [if_neg hik]
        by_cases heq : i = k
        · rw [hiw, heq, cross_self, mul_zero]; simp
        · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hik) (Ne.symm heq)
          have hneg' : ⟪u k, w i⟫ ≤ 0 := by
            have h1' : ⟪u k, w i⟫ = -((len i / 2) * cross (u k) (u i)) := by
              rw [hiw, cross_anticomm]; ring
            rw [h1']
            have := mul_nonneg (show 0 ≤ len i / 2 by linarith [hlen_pos i]) (huord k i hgt).le
            linarith
          rw [abs_of_nonpos hneg']; ring
    linarith
  have hSupp_neg_u_eq : ∀ k : Fin m, hSupp S hS (-(u k)) = ⟪-(u k), c⟫ + hZ (-(u k)) := by
    intro k
    have hv_eq : v ⟨k.1 + m, by omega⟩ = -(u k) := cycVec_high u k.1 k.2
    have h1 : ⟪-(u k), pMinus ⟨k.1 + m, by omega⟩ - c⟫ = hSupp S hS (-(u k)) - ⟪-(u k), c⟫ := by
      rw [inner_sub_right]
      have h2 : ⟪v ⟨k.1 + m, by omega⟩, pMinus ⟨k.1 + m, by omega⟩⟫ =
          hSupp S hS (v ⟨k.1 + m, by omega⟩) :=
        (inner_decomp_unit (hv_norm ⟨k.1 + m, by omega⟩) _ _).1
      rw [hv_eq] at h2; linarith
    have h2 : ⟪-(u k), pMinus ⟨k.1 + m, by omega⟩ - c⟫ = hZ (-(u k)) := by
      rw [hpMinus_high_c k, inner_neg_left, inner_neg_right, neg_neg]
      have hZneg : hZ (-(u k)) = hZ (u k) := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [inner_neg_left, abs_neg]
      rw [hZneg]
      have h3 := hSupp_u_eq k
      have h4 : ⟪u k, pMinus ⟨k.1, by omega⟩ - c⟫ = hSupp S hS (u k) - ⟪u k, c⟫ := by
        rw [inner_sub_right]
        have hv0 : v ⟨k.1, by omega⟩ = u k := cycVec_low u k.1 k.2
        have h5 : ⟪v ⟨k.1, by omega⟩, pMinus ⟨k.1, by omega⟩⟫ = hSupp S hS (v ⟨k.1, by omega⟩) :=
          (inner_decomp_unit (hv_norm ⟨k.1, by omega⟩) _ _).1
        rw [hv0] at h5; linarith
      linarith
    linarith
  have hSupp_v_eq : ∀ k : Fin (2 * m), hSupp S hS (v k) = ⟪v k, c⟫ + hZ (v k) := by
    intro k; unfold v cycVec; split_ifs with hk
    · exact hSupp_u_eq ⟨k.1, hk⟩
    · exact hSupp_neg_u_eq ⟨k.1 - m, by omega⟩
  let cZ : Set E2 := {x : E2 | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i : Fin m, t i • w i = x}
  have hP_eq_cZ : P = cZ := by
    apply Set.Subset.antisymm
    · have hcZ_conv : Convex ℝ cZ := by
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hsum
        refine ⟨fun i => a * t₁ i + b * t₂ i, fun i => ?_, ?_⟩
        · calc
            |a * t₁ i + b * t₂ i| ≤ |a * t₁ i| + |b * t₂ i| := abs_add_le _ _
            _ = a * |t₁ i| + b * |t₂ i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * 1 + b * 1 := by gcongr; exact ht₁ i; exact ht₂ i
            _ = 1 := by linarith
        · have hcomb : ∑ i : Fin m, (a * t₁ i + b * t₂ i) • w i =
              a • (∑ i : Fin m, t₁ i • w i) + b • (∑ i : Fin m, t₂ i • w i) := by
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [add_smul, mul_smul, mul_smul]
          rw [hcomb]
          calc
            c + (a • ∑ i, t₁ i • w i + b • ∑ i, t₂ i • w i)
                = (a + b) • c + (a • ∑ i, t₁ i • w i + b • ∑ i, t₂ i • w i) := by rw [hsum, one_smul]
            _ = a • (c + ∑ i, t₁ i • w i) + b • (c + ∑ i, t₂ i • w i) := by
                simp only [add_smul, smul_add]; abel
      have hcZ_closed : IsClosed cZ := by
        let box : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
        have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
        let F : (Fin m → ℝ) → E2 := fun t => c + ∑ i : Fin m, t i • w i
        have hF_cont : Continuous F :=
          continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
        have himg : F '' box = cZ := by
          ext x
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t, fun i => abs_le.mpr (ht i (Set.mem_univ i)), rfl⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t, fun i _ => abs_le.mp (ht i), rfl⟩
        rw [← himg]
        exact (hbox_comp.image hF_cont).isClosed
      intro x hxP
      by_contra hxnot
      obtain ⟨f, α, hfx, hfZ⟩ := geometric_hahn_banach_point_closed hcZ_conv hcZ_closed hxnot
      let q0 : E2 := -((InnerProductSpace.toDual ℝ E2).symm f)
      have hq0_eq : ∀ y : E2, ⟪q0, y⟫ = -f y := fun y => by simp [q0]
      have hq0_ne : q0 ≠ 0 := by
        intro h0
        have hc_mem : c ∈ cZ := ⟨0, fun _ => by norm_num, by simp⟩
        have h1 := hfZ c hc_mem
        have h2 : f x = 0 := by have := hq0_eq x; rw [h0, inner_zero_left] at this; linarith
        have h3 : f c = 0 := by have := hq0_eq c; rw [h0, inner_zero_left] at this; linarith
        linarith
      set q : E2 := ‖q0‖⁻¹ • q0
      have hq_norm : ‖q‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0_ne)]
      have hq_gt : hZ q < ⟪q, x - c⟫ := by
        let t : Fin m → ℝ := fun i => if 0 ≤ ⟪q, w i⟫ then 1 else -1
        have htz : c + ∑ i, t i • w i ∈ cZ := ⟨t, fun i => by dsimp only [t]; split_ifs <;> norm_num, rfl⟩
        have hfz := hfZ _ htz
        have h1 : ⟪q, c + ∑ i, t i • w i⟫ < ⟪q, x⟫ := by
          rw [inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          rw [hq0_eq, hq0_eq]
          exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (norm_pos_iff.mpr hq0_ne))
        have h2 : ⟪q, ∑ i, t i • w i⟫ = hZ q := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_right]; dsimp only [t]
          split_ifs with hnn
          · rw [one_mul, abs_of_nonneg hnn]
          · rw [abs_of_neg (not_le.mp hnn)]; ring
        rw [inner_add_right, h2] at h1
        rw [inner_sub_right]; linarith
      obtain ⟨k, a, b, ha, hb, hq_eq, hZ_lin⟩ :=
        zonogon_sector_decomp hm_ge2 u hu_norm hu_up huord len hlen_pos hq_norm
      have h1 : ⟪v k, x - c⟫ ≤ hZ (v k) := by
        rw [inner_sub_right]; linarith [inner_le_hSupp (hS := hS) (u := v k) hxP, hSupp_v_eq k]
      have h2 : ⟪v (cycNext hm0 k), x - c⟫ ≤ hZ (v (cycNext hm0 k)) := by
        rw [inner_sub_right]; linarith [inner_le_hSupp (hS := hS) (u := v (cycNext hm0 k)) hxP, hSupp_v_eq (cycNext hm0 k)]
      have hle_q : ⟪q, x - c⟫ ≤ hZ q := by
        have hZ_lin' : hZ q = a * hZ (v k) + b * hZ (v (cycNext hm0 k)) := hZ_lin
        rw [hZ_lin', hq_eq, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        have hm1 := mul_le_mul_of_nonneg_left h1 ha
        have hm2 := mul_le_mul_of_nonneg_left h2 hb
        linarith
      linarith
    · rintro _ ⟨t, ht, rfl⟩
      change c + ∑ i : Fin m, t i • w i ∈ convexHull ℝ (S : Set E2)
      rw [polygon_eq_iInter_halfspaces hS hint]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro q hq
      obtain ⟨k, rfl⟩ := hv_surj q hq
      rw [hSupp_v_eq k, inner_add_right]
      have hz : ⟪v k, ∑ i : Fin m, t i • w i⟫ ≤ hZ (v k) := by
        rw [inner_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [inner_smul_right]
        calc
          t i * ⟪v k, w i⟫ ≤ |t i * ⟪v k, w i⟫| := le_abs_self _
          _ = |t i| * |⟪v k, w i⟫| := abs_mul _ _
          _ ≤ 1 * |⟪v k, w i⟫| := mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)
          _ = |⟪v k, w i⟫| := one_mul _
      linarith
  refine ⟨m, c, u, len, hm_ge2, hu_edge, hu_up, huord, hlen_pos, ?_, ?_, hP_eq_cZ⟩
  · intro i
    have hZneg : hZ (-(u i)) = hZ (u i) := by
      refine Finset.sum_congr rfl fun j _ => ?_; rw [inner_neg_left, abs_neg]
    have h1 := hSupp_u_eq i
    have h2 := hSupp_neg_u_eq i
    rw [inner_neg_left, hZneg] at h2
    linarith
  · intro x
    change x ∈ P ↔ 2 • c - x ∈ P
    rw [hP_eq_cZ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun i => -t i, fun i => by rw [abs_neg]; exact ht i, ?_⟩
      simp only [neg_smul, Finset.sum_neg_distrib, two_smul]
      abel
    · rintro ⟨t, ht, heq⟩
      refine ⟨fun i => -t i, fun i => by rw [abs_neg]; exact ht i, ?_⟩
      have hx : x = 2 • c - (c + ∑ i : Fin m, t i • w i) := by rw [heq]; abel
      rw [hx]
      simp only [neg_smul, Finset.sum_neg_distrib, two_smul]
      abel

/-! ### Part 5: Minkowski mod-2L parity bound (m ≤ 3) and classification into hexagon -/

private lemma half_mem_lattice_of_even (b : Basis (Fin 2) ℝ E2) {v : E2} (hv : v ∈ lattice b)
    (heven : ∀ j : Fin 2, ((Int.floor (b.repr v j) : ℤ) : ZMod 2) = 0) :
    (1 / 2 : ℝ) • v ∈ lattice b := by
  have hcoord : ∀ j : Fin 2, ∃ r : ℤ, b.repr v j = (2 * r : ℝ) := by
    intro j
    obtain ⟨k, hk⟩ := lattice_repr_int b hv j
    have hfl : Int.floor (b.repr v j) = k := by rw [hk, Int.floor_intCast]
    have hz : (k : ZMod 2) = 0 := by rw [← hfl]; exact heven j
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hz
    refine ⟨r, ?_⟩
    rw [hk, hr]
    push_cast
    ring
  choose r hr using hcoord
  have hv_sum : v = ∑ j : Fin 2, b.repr v j • b j := (b.sum_repr v).symm
  have hhalf : (1 / 2 : ℝ) • v = ∑ j : Fin 2, (r j : ℤ) • b j := by
    rw [hv_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr j, smul_smul]
    have h1 : (1 / 2 : ℝ) * (2 * (r j : ℝ)) = (r j : ℝ) := by ring
    rw [h1]
    exact (Int.cast_smul_eq_zsmul ℝ (r j) (b j))
  rw [hhalf]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (r j) (Submodule.subset_span (Set.mem_range_self j))

private lemma linearEquiv_of_cross_ne_zero {e₀ e₁ : E2} (hc : cross e₀ e₁ ≠ 0) :
    ∃ L : (Fin 2 → ℝ) ≃ₗ[ℝ] E2, ∀ t : Fin 2 → ℝ, L t = t 0 • e₀ + t 1 • e₁ := by
  let D := cross e₀ e₁
  have hD : D ≠ 0 := hc
  let toF : (Fin 2 → ℝ) → E2 := fun t => t 0 • e₀ + t 1 • e₁
  let invF : E2 → (Fin 2 → ℝ) := fun x =>
    ![(x 0 * e₁ 1 - x 1 * e₁ 0) / D, (e₀ 0 * x 1 - e₀ 1 * x 0) / D]
  refine ⟨{
    toFun := toF
    invFun := invF
    map_add' := fun s t => by
      simp only [toF, Pi.add_apply, add_smul]; abel
    map_smul' := fun a t => by
      simp only [toF, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
    left_inv := fun t => by
      ext i
      fin_cases i
      · change (toF t 0 * e₁ 1 - toF t 1 * e₁ 0) / D = t 0
        simp only [toF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hD]
        dsimp only [D, cross]; ring
      · change (e₀ 0 * toF t 1 - e₀ 1 * toF t 0) / D = t 1
        simp only [toF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hD]
        dsimp only [D, cross]; ring
    right_inv := fun x => by
      apply e2_ext
      · change (x 0 * e₁ 1 - x 1 * e₁ 0) / D * e₀ 0 + (e₀ 0 * x 1 - e₀ 1 * x 0) / D * e₁ 0 = x 0
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        dsimp only [D, cross]; ring
      · change (x 0 * e₁ 1 - x 1 * e₁ 0) / D * e₀ 1 + (e₀ 0 * x 1 - e₀ 1 * x 0) / D * e₁ 1 = x 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        dsimp only [D, cross]; ring
  }, fun _ => rfl⟩

private lemma two_d_parallelohedron_is_hexagon :
    OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H1 := by
  intro P hP hnot
  obtain ⟨⟨S, hPS⟩, hint_ne, b, hcov, hdisj⟩ := hP
  subst hPS
  let P := convexHull ℝ (S : Set E2)
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := hint_ne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpP : p ∈ convexHull ℝ (S : Set E2) := interior_subset hp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hpP
    exact hpP
  have hopp := fun (u : E2) (hu : u ∈ edgeNormals S hS) =>
    parallelohedron_opposite_edge hS hint_ne b hcov hdisj hu
  have hneg : ∀ u ∈ edgeNormals S hS, -u ∈ edgeNormals S hS := fun u hu => (hopp u hu).1
  have hlen : ∀ u (hu : u ∈ edgeNormals S hS),
      edgeMax (-u) (hneg u hu) - edgeMin (-u) (hneg u hu) = edgeMax u hu - edgeMin u hu :=
    fun u hu => (hopp u hu).2.1
  obtain ⟨m, c, u, len, hm_ge2, hu_edge, hu_up, huord, hlen_pos, hsup_diff, hsymm, hP_eq_cZ⟩ :=
    zonogon_of_equal_opposite_edges hS hint_ne hneg hlen
  -- Center c lies in interior P
  have hc_int : c ∈ interior P := by
    rw [interior_polygon_eq hS hint_ne]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro q hq
    obtain ⟨p, hp⟩ := hint_ne
    have hp1 := inner_lt_hSupp_of_mem_interior hS hp (edgeNormals_ne_zero hq)
    have hp2 := inner_lt_hSupp_of_mem_interior hS hp (neg_ne_zero.mpr (edgeNormals_ne_zero hq))
    rw [inner_neg_left] at hp2
    have hqc : hSupp S hS q - hSupp S hS (-q) = 2 * ⟪q, c⟫ := by
      have hle1 : hSupp S hS q - 2 * ⟪q, c⟫ ≤ hSupp S hS (-q) := by
        obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS q
        have hsP : s ∈ P := subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs)
        have hsym : 2 • c - s ∈ P := (hsymm s).mp hsP
        have h1 := inner_le_hSupp (hS := hS) (u := -q) hsym
        rw [inner_neg_left, inner_sub_right, two_smul, inner_add_right, hseq] at h1
        linarith
      have hle2 : hSupp S hS (-q) + 2 * ⟪q, c⟫ ≤ hSupp S hS q := by
        obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS (-q)
        have hsP : s ∈ P := subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs)
        have hsym : 2 • c - s ∈ P := (hsymm s).mp hsP
        have h1 := inner_le_hSupp (hS := hS) (u := q) hsym
        rw [inner_sub_right, two_smul, inner_add_right] at h1
        rw [inner_neg_left] at hseq
        linarith
      linarith
    linarith
  -- For each i : Fin m, extract lattice neighbor v_vec i ≠ 0 with c + (1/2)•v_vec i ∈ relint(face P (u i))!
  have hmid : ∀ i : Fin m, ∃ v ∈ lattice b, v ≠ 0 ∧
      ∃ t ∈ Set.Ioo (edgeMin (u i) (hu_edge i)) (edgeMax (u i) (hu_edge i)),
        c + (1 / 2 : ℝ) • v = hSupp S hS (u i) • u i + t • rot90 (u i) := by
    intro i
    obtain ⟨hnu, _, v, hvL, hvne, x, hxP, hxu, hxt1, hxt2, hxvP, hxv_nu, hxv_t1, hxv_t2⟩ :=
      hopp (u i) (hu_edge i)
    have hui_norm := edgeNormals_norm (hu_edge i)
    -- Relate edgeMin/edgeMax of -u i to edgeMin/edgeMax of u i via central symmetry hsymm!
    have hmin_rel : edgeMin (u i) (hu_edge i) = 2 * ⟪rot90 (u i), c⟫ + edgeMin (-(u i)) hnu := by
      apply le_antisymm
      · let z₀ := hSupp S hS (-(u i)) • (-(u i)) + edgeMin (-(u i)) hnu • rot90 (-(u i))
        have hz₀P : z₀ ∈ P := ((mem_face_iff_coord hnu z₀).mpr
          ⟨edgeMin (-(u i)) hnu, ⟨le_rfl, (edgeMin_lt_edgeMax hnu).le⟩, rfl⟩).1
        have hyP : 2 • c - z₀ ∈ P := (hsymm z₀).mp hz₀P
        have hyu : ⟪u i, 2 • c - z₀⟫ = hSupp S hS (u i) := by
          rw [inner_sub_right, two_smul, inner_add_right]
          have hz_nu : ⟪-(u i), z₀⟫ = hSupp S hS (-(u i)) :=
            (inner_decomp_unit (edgeNormals_norm hnu) _ _).1
          rw [inner_neg_left] at hz_nu
          linarith [hsup_diff i]
        obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord (hu_edge i) (2 • c - z₀)).mp ⟨hyP, hyu⟩
        have ht_val : t = 2 * ⟪rot90 (u i), c⟫ + edgeMin (-(u i)) hnu := by
          have h1 := congrArg (fun q => ⟪rot90 (u i), q⟫) hteq
          rw [(inner_decomp_unit hui_norm _ t).2, inner_sub_right, two_smul, inner_add_right] at h1
          have hz_rot : ⟪rot90 (-(u i)), z₀⟫ = edgeMin (-(u i)) hnu :=
            (inner_decomp_unit (edgeNormals_norm hnu) _ _).2
          rw [rot90_neg, inner_neg_left] at hz_rot
          linarith
        linarith [htI.1]
      · let q₀ := hSupp S hS (u i) • u i + edgeMin (u i) (hu_edge i) • rot90 (u i)
        have hq₀P : q₀ ∈ P := ((mem_face_iff_coord (hu_edge i) q₀).mpr
          ⟨edgeMin (u i) (hu_edge i), ⟨le_rfl, (edgeMin_lt_edgeMax (hu_edge i)).le⟩, rfl⟩).1
        have hzP : 2 • c - q₀ ∈ P := (hsymm q₀).mp hq₀P
        have hznu : ⟪-(u i), 2 • c - q₀⟫ = hSupp S hS (-(u i)) := by
          rw [inner_neg_left, inner_sub_right, two_smul, inner_add_right, (inner_decomp_unit hui_norm _ _).1]
          linarith [hsup_diff i]
        obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord hnu (2 • c - q₀)).mp ⟨hzP, hznu⟩
        have ht_val : t = edgeMin (u i) (hu_edge i) - 2 * ⟪rot90 (u i), c⟫ := by
          have h1 := congrArg (fun q => ⟪rot90 (-(u i)), q⟫) hteq
          rw [(inner_decomp_unit (edgeNormals_norm hnu) _ t).2, rot90_neg, inner_neg_left,
            inner_sub_right, two_smul, inner_add_right, (inner_decomp_unit hui_norm _ _).2] at h1
          linarith
        linarith [htI.1]
    have hmax_rel : edgeMax (u i) (hu_edge i) = 2 * ⟪rot90 (u i), c⟫ + edgeMax (-(u i)) hnu := by
      have hle := hlen (u i) (hu_edge i)
      linarith
    let y := 2 • c - (x - v)
    let mid := c + (1 / 2 : ℝ) • v
    have hmid_eq : mid = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
      simp only [mid, y]
      have h2c : (1 / 2 : ℝ) • (2 • c) = c := by rw [two_smul, smul_add, ← add_smul]; norm_num
      calc
        c + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (2 • c) + (1 / 2 : ℝ) • v := by rw [h2c]
        _ = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (2 • c - (x - v)) := by module
    have hmid_u : ⟪u i, mid⟫ = hSupp S hS (u i) := by
      rw [hmid_eq, inner_add_right, inner_smul_right, inner_smul_right, hxu]
      have hyu : ⟪u i, y⟫ = hSupp S hS (u i) := by
        simp only [y]
        rw [inner_sub_right, two_smul, inner_add_right]
        rw [inner_neg_left] at hxv_nu
        linarith [hsup_diff i]
      rw [hyu]; ring
    let tm := ⟪rot90 (u i), mid⟫
    have htm_oo : tm ∈ Set.Ioo (edgeMin (u i) (hu_edge i)) (edgeMax (u i) (hu_edge i)) := by
      have hyrot : ⟪rot90 (u i), y⟫ = 2 * ⟪rot90 (u i), c⟫ + ⟪rot90 (-(u i)), x - v⟫ := by
        simp only [y]; rw [inner_sub_right, two_smul, inner_add_right, rot90_neg, inner_neg_left]; ring
      have htm_eq : tm = (1 / 2 : ℝ) * ⟪rot90 (u i), x⟫ + (1 / 2 : ℝ) * ⟪rot90 (u i), y⟫ := by
        simp only [tm, hmid_eq, inner_add_right, inner_smul_right]
      constructor <;> linarith
    refine ⟨v, hvL, hvne, tm, htm_oo, ?_⟩
    conv_lhs => rw [decomp_orthonormal hui_norm (c + (1 / 2 : ℝ) • v)]
    rw [hmid_u]
  choose v_vec hvL hvne t_vec ht_oo hmid_eq using hmid
  -- Parity map par : Fin m → (Fin 2 → ZMod 2)
  let par : Fin m → (Fin 2 → ZMod 2) := fun i j => ((Int.floor (b.repr (v_vec i) j) : ℤ) : ZMod 2)
  have hpar_ne_zero : ∀ i : Fin m, par i ≠ 0 := by
    intro i hpar0
    have heven : ∀ j : Fin 2, ((Int.floor (b.repr (v_vec i) j) : ℤ) : ZMod 2) = 0 := fun j =>
      congrFun hpar0 j
    let w := (1 / 2 : ℝ) • v_vec i
    have hwL : w ∈ lattice b := half_mem_lattice_of_even b (hvL i) heven
    have hwne : w ≠ 0 := smul_ne_zero (by norm_num) (hvne i)
    have hcw_P : c + w ∈ P := by
      rw [show c + w = hSupp S hS (u i) • u i + t_vec i • rot90 (u i) from hmid_eq i]
      exact ((mem_face_iff_coord (hu_edge i) _).mpr ⟨t_vec i, Set.Ioo_subset_Icc_self (ht_oo i), rfl⟩).1
    have hcw_cl : c + w ∈ closure (interior P) := by
      rw [closure_interior_polygon_eq hS hint_ne]; exact hcw_P
    have hopen_w : IsOpen ((fun x => w + x) '' interior P) :=
      (isOpenMap_add_left w) _ isOpen_interior
    have hcw_in : c + w ∈ (fun x => w + x) '' interior P := ⟨c, hc_int, add_comm w c⟩
    obtain ⟨z, hz_w, hz_int⟩ := mem_closure_iff.mp hcw_cl _ hopen_w hcw_in
    have hz_0 : z ∈ (fun x => (0 : E2) + x) '' interior P := ⟨z, hz_int, zero_add z⟩
    exact Set.disjoint_left.mp (hdisj 0 (zero_mem _) w hwL hwne.symm) hz_0 hz_w
  have hpar_inj : Function.Injective par := by
    intro i j hij
    by_contra hne
    have hsubL : v_vec i - v_vec j ∈ lattice b := sub_mem (hvL i) (hvL j)
    have heven : ∀ l : Fin 2, ((Int.floor (b.repr (v_vec i - v_vec j) l) : ℤ) : ZMod 2) = 0 := by
      intro l
      obtain ⟨ki, hki⟩ := lattice_repr_int b (hvL i) l
      obtain ⟨kj, hkj⟩ := lattice_repr_int b (hvL j) l
      have hfl_i : Int.floor (b.repr (v_vec i) l) = ki := by rw [hki, Int.floor_intCast]
      have hfl_j : Int.floor (b.repr (v_vec j) l) = kj := by rw [hkj, Int.floor_intCast]
      have hsub_r : b.repr (v_vec i - v_vec j) l = ((ki - kj : ℤ) : ℝ) := by
        rw [map_sub, Finsupp.sub_apply, hki, hkj, Int.cast_sub]
      have hfl_s : Int.floor (b.repr (v_vec i - v_vec j) l) = ki - kj := by
        rw [hsub_r, Int.floor_intCast]
      rw [hfl_s, Int.cast_sub]
      have heq_l : (ki : ZMod 2) = (kj : ZMod 2) := by
        rw [← hfl_i, ← hfl_j]; exact congrFun hij l
      exact sub_eq_zero.mpr heq_l
    let w := (1 / 2 : ℝ) • (v_vec i - v_vec j)
    have hwL : w ∈ lattice b := half_mem_lattice_of_even b hsubL heven
    have hui_ne_uj : u i ≠ u j := by
      intro heq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := huord i j hlt; rw [heq, cross_self] at this; linarith
      · have := huord j i hgt; rw [heq, cross_self] at this; linarith
    have hwne : w ≠ 0 := by
      intro hw0
      have hv_eq : v_vec i = v_vec j := by
        have h1 : v_vec i - v_vec j = 0 := (smul_eq_zero.mp hw0).resolve_left (by norm_num)
        exact sub_eq_zero.mp h1
      have hmi_eq : hSupp S hS (u i) • u i + t_vec i • rot90 (u i) =
          hSupp S hS (u j) • u j + t_vec j • rot90 (u j) := by
        rw [← hmid_eq i, ← hmid_eq j, hv_eq]
      have hlt := relint_face_strict_other hint_ne (hu_edge i) (ht_oo i) (u j) (hu_edge j) hui_ne_uj.symm
      rw [hmi_eq, (inner_decomp_unit (edgeNormals_norm (hu_edge j)) _ _).1] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨δi, hδi, hhbi⟩ := relint_face_halfball_in_interior hint_ne (hu_edge i) (ht_oo i)
    obtain ⟨δj, hδj, hhbj⟩ := relint_face_halfball_in_interior hint_ne (hu_edge j) (ht_oo j)
    let d := -(u i + u j)
    have hd_ne : u i + u j ≠ 0 := by
      intro h0
      have hneg' : u j = -(u i) := eq_neg_of_add_eq_zero_right h0
      have := hu_up j
      rw [hneg'] at this
      exact not_isUpper_neg (hu_up i) this
    have hdot_pos : 0 < 1 + ⟪u i, u j⟫ := by
      have hnorm_pos : 0 < ‖u i + u j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        edgeNormals_norm (hu_edge i), edgeNormals_norm (hu_edge j), one_pow,
        real_inner_comm (u i) (u j)] at hnorm_pos
      linarith
    have hdi : ⟪u i, d⟫ < 0 := by
      dsimp only [d]
      rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq,
        edgeNormals_norm (hu_edge i), one_pow]
      linarith
    have hdj : ⟪u j, d⟫ < 0 := by
      dsimp only [d]
      rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq,
        edgeNormals_norm (hu_edge j), one_pow, real_inner_comm (u i) (u j)]
      linarith
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hd_ne)
    let ε := min δi δj / (2 * ‖d‖)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hεd_lt_i : ε * ‖d‖ < δi := by
      dsimp only [ε]
      have h1 : min δi δj / (2 * ‖d‖) * ‖d‖ = min δi δj / 2 := by field_simp [hd_norm_pos.ne']
      rw [h1]; linarith [min_le_left δi δj]
    have hεd_lt_j : ε * ‖d‖ < δj := by
      dsimp only [ε]
      have h1 : min δi δj / (2 * ‖d‖) * ‖d‖ = min δi δj / 2 := by field_simp [hd_norm_pos.ne']
      rw [h1]; linarith [min_le_right δi δj]
    let mi := c + (1 / 2 : ℝ) • v_vec i
    let mj := c + (1 / 2 : ℝ) • v_vec j
    have hmi_int : mi + ε • d ∈ interior P := by
      refine hhbi (mi + ε • d) ?_ ?_
      · rw [← hmid_eq i, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        exact hεd_lt_i
      · rw [inner_add_right, inner_smul_right, show ⟪u i, mi⟫ = hSupp S hS (u i) by
          rw [show mi = hSupp S hS (u i) • u i + t_vec i • rot90 (u i) from hmid_eq i]
          exact (inner_decomp_unit (edgeNormals_norm (hu_edge i)) _ _).1]
        nlinarith
    have hmj_int : mj + ε • d ∈ interior P := by
      refine hhbj (mj + ε • d) ?_ ?_
      · rw [← hmid_eq j, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        exact hεd_lt_j
      · rw [inner_add_right, inner_smul_right, show ⟪u j, mj⟫ = hSupp S hS (u j) by
          rw [show mj = hSupp S hS (u j) • u j + t_vec j • rot90 (u j) from hmid_eq j]
          exact (inner_decomp_unit (edgeNormals_norm (hu_edge j)) _ _).1]
        nlinarith
    have hshift : w + (mj + ε • d) = mi + ε • d := by
      simp only [w, mi, mj, smul_sub]; abel
    have hz0 : mi + ε • d ∈ (fun x => (0 : E2) + x) '' interior P := ⟨mi + ε • d, hmi_int, zero_add _⟩
    have hzw : mi + ε • d ∈ (fun x => w + x) '' interior P := ⟨mj + ε • d, hmj_int, hshift⟩
    exact Set.disjoint_left.mp (hdisj 0 (zero_mem _) w hwL hwne.symm) hz0 hzw
  have hm_le3 : m ≤ 3 := by
    have hcard_img : (Finset.univ.image par).card = m := by
      rw [Finset.card_image_of_injective _ hpar_inj, Finset.card_fin]
    have hsub : Finset.univ.image par ⊆ (Finset.univ : Finset (Fin 2 → ZMod 2)).erase 0 := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hpar_ne_zero i, Finset.mem_univ _⟩
    have hcard3 : ((Finset.univ : Finset (Fin 2 → ZMod 2)).erase 0).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    omega
  -- Rule out m = 2 (parallelogram contradicts hnot)
  have hm_ne2 : m ≠ 2 := by
    intro hm2
    subst hm2
    let w : Fin 2 → E2 := fun i => (len i / 2) • rot90 (u i)
    have hcr : 0 < cross (w 0) (w 1) := by
      dsimp only [w]
      rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
      have h1 : 0 < len 0 / 2 := by linarith [hlen_pos 0]
      have h2 : 0 < len 1 / 2 := by linarith [hlen_pos 1]
      have h3 : 0 < cross (u 0) (u 1) := huord 0 1 (by decide)
      positivity
    obtain ⟨L, hL⟩ := linearEquiv_of_cross_ne_zero hcr.ne'
    let eEq : E2 ≃ₗ[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
    let A : E2 ≃ᵃ[ℝ] E2 := (eEq.trans L).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E2 c)
    apply hnot
    refine ⟨A, ?_⟩
    rw [hP_eq_cZ]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨eEq.symm t, ?_, ?_⟩
      · intro i; exact ht i
      · simp only [A, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, hL, Fin.sum_univ_two]
        abel
    · rintro ⟨y, hy, rfl⟩
      refine ⟨eEq y, fun i => hy i, ?_⟩
      simp only [A, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply,
        AffineEquiv.constVAdd_apply, vadd_eq_add, hL, Fin.sum_univ_two]
      abel
  -- Therefore m = 3: construct the hexagon basis e and positive weights a!
  have hm3 : m = 3 := by omega
  subst hm3
  let w : Fin 3 → E2 := fun i => (len i / 2) • rot90 (u i)
  have hcr01 : 0 < cross (w 0) (w 1) := by
    dsimp only [w]; rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
    have h1 : 0 < len 0 / 2 := by linarith [hlen_pos 0]
    have h2 : 0 < len 1 / 2 := by linarith [hlen_pos 1]
    have h3 : 0 < cross (u 0) (u 1) := huord 0 1 (by decide)
    positivity
  have hcr12 : 0 < cross (w 1) (w 2) := by
    dsimp only [w]; rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
    have h1 : 0 < len 1 / 2 := by linarith [hlen_pos 1]
    have h2 : 0 < len 2 / 2 := by linarith [hlen_pos 2]
    have h3 : 0 < cross (u 1) (u 2) := huord 1 2 (by decide)
    positivity
  have hcr02 : 0 < cross (w 0) (w 2) := by
    dsimp only [w]; rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
    have h1 : 0 < len 0 / 2 := by linarith [hlen_pos 0]
    have h2 : 0 < len 2 / 2 := by linarith [hlen_pos 2]
    have h3 : 0 < cross (u 0) (u 2) := huord 0 2 (by decide)
    positivity
  let α : ℝ := cross (w 1) (w 2) / cross (w 0) (w 2)
  let β : ℝ := cross (w 0) (w 1) / cross (w 0) (w 2)
  have hα_pos : 0 < α := div_pos hcr12 hcr02
  have hβ_pos : 0 < β := div_pos hcr01 hcr02
  let e₀ : E2 := α • w 0
  let e₁ : E2 := β • w 2
  have he_sum : e₀ + e₁ = w 1 := by
    have hcr := cramer_e2 (w 0) (w 1) (w 2)
    have hinv : (cross (w 0) (w 2))⁻¹ •
        (cross (w 1) (w 2) • w 0 + cross (w 0) (w 1) • w 2) = w 1 := by
      rw [hcr, smul_smul, inv_mul_cancel₀ hcr02.ne', one_smul]
    calc
      e₀ + e₁ = ((cross (w 0) (w 2))⁻¹ * cross (w 1) (w 2)) • w 0 +
          ((cross (w 0) (w 2))⁻¹ * cross (w 0) (w 1)) • w 2 := by
        simp only [e₀, e₁, α, β, div_eq_inv_mul]
      _ = (cross (w 0) (w 2))⁻¹ • (cross (w 1) (w 2) • w 0 + cross (w 0) (w 1) • w 2) := by
        rw [smul_add, mul_smul, mul_smul]
      _ = w 1 := hinv
  have hcr_e : cross e₀ e₁ ≠ 0 := by
    dsimp only [e₀, e₁]
    rw [cross_smul_left, cross_smul_right]
    exact ne_of_gt (mul_pos hα_pos (mul_pos hβ_pos hcr02))
  obtain ⟨L, hL⟩ := linearEquiv_of_cross_ne_zero hcr_e
  let e : Basis (Fin 2) ℝ E2 := Basis.ofEquivFun L.symm
  have he0 : e 0 = e₀ := by
    apply L.symm.injective
    have h1 : L.symm (e 0) = Pi.single (0 : Fin 2) (1 : ℝ) := by
      change e.equivFun (e 0) = Pi.single 0 1
      ext i
      rw [Basis.equivFun_self]
      fin_cases i <;> simp
    rw [h1, LinearEquiv.eq_symm_apply, hL]
    simp
  have he1 : e 1 = e₁ := by
    apply L.symm.injective
    have h1 : L.symm (e 1) = Pi.single (1 : Fin 2) (1 : ℝ) := by
      change e.equivFun (e 1) = Pi.single 1 1
      ext i
      rw [Basis.equivFun_self]
      fin_cases i <;> simp
    rw [h1, LinearEquiv.eq_symm_apply, hL]
    simp
  let a : Fin 3 → ℝ := ![α⁻¹, β⁻¹, 1]
  have ha_pos : ∀ i : Fin 3, 0 < a i := by
    intro i; fin_cases i
    · exact inv_pos.mpr hα_pos
    · exact inv_pos.mpr hβ_pos
    · exact one_pos
  refine ⟨c, e, a, ha_pos, ?_⟩
  rw [hP_eq_cZ]
  ext x
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, he0, he1, he_sum]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨![s 0 * α⁻¹, s 2 * β⁻¹, s 1], ?_, ?_⟩
    · intro i; fin_cases i
      · change |s 0 * α⁻¹| ≤ α⁻¹
        rw [abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
        calc |s 0| * α⁻¹ ≤ 1 * α⁻¹ := mul_le_mul_of_nonneg_right (hs 0) (inv_pos.mpr hα_pos).le
          _ = α⁻¹ := one_mul _
      · change |s 2 * β⁻¹| ≤ β⁻¹
        rw [abs_mul, abs_of_pos (inv_pos.mpr hβ_pos)]
        calc |s 2| * β⁻¹ ≤ 1 * β⁻¹ := mul_le_mul_of_nonneg_right (hs 2) (inv_pos.mpr hβ_pos).le
          _ = β⁻¹ := one_mul _
      · change |s 1| ≤ 1; exact hs 1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, e₀, e₁, w, smul_smul]
      have h1 : s 0 * α⁻¹ * (α * (len 0 / 2)) = s 0 * (len 0 / 2) := by field_simp [hα_pos.ne']
      have h2 : s 2 * β⁻¹ * (β * (len 2 / 2)) = s 2 * (len 2 / 2) := by field_simp [hβ_pos.ne']
      rw [h1, h2]
      abel
  · rintro ⟨t, ht, rfl⟩
    refine ⟨![t 0 * α, t 2, t 1 * β], ?_, ?_⟩
    · intro i; fin_cases i
      · change |t 0 * α| ≤ 1
        rw [abs_mul, abs_of_pos hα_pos]
        have hle : |t 0| ≤ α⁻¹ := ht 0
        calc |t 0| * α ≤ α⁻¹ * α := mul_le_mul_of_nonneg_right hle hα_pos.le
          _ = 1 := inv_mul_cancel₀ hα_pos.ne'
      · change |t 2| ≤ 1
        exact ht 2
      · change |t 1 * β| ≤ 1
        rw [abs_mul, abs_of_pos hβ_pos]
        have hle : |t 1| ≤ β⁻¹ := ht 1
        calc |t 1| * β ≤ β⁻¹ * β := mul_le_mul_of_nonneg_right hle hβ_pos.le
          _ = 1 := inv_mul_cancel₀ hβ_pos.ne'
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, e₀, e₁, w, smul_smul]
      have h1 : t 0 * α * (len 0 / 2) = t 0 * (α * (len 0 / 2)) := by ring
      have h2 : t 1 * β * (len 2 / 2) = t 1 * (β * (len 2 / 2)) := by ring
      rw [h1, h2]
      abel

end OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H1

theorem OMA.asm_leaf2 : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H1 :=
  OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H1.two_d_parallelohedron_is_hexagon
end ASM2

/- ===== verbatim: proofs/wp-in-parallelohedron.R1.H1.R1.H2.R1.H2.lean (import lines dropped, final theorem renamed) ===== -/
section ASM3

/-!
3D Fedorov / Venkov-McMullen Theorem:
Every three-dimensional parallelohedron is a zonotope.

Self-contained proof in four stages:
1. Polar-body H-representation and facet structure for full-dimensional convex polytopes.
2. Central symmetry of P via Minkowski's convex body theorem and a self-contained
   multiplicative Brunn-Minkowski slicing inequality with equality analysis via the centroid.
3. Central symmetry of every 2D facet of P via the periodic face-union equality U = V
   and an interior/exterior 1D edge-length balance + 2D peeling induction.
4. 3D zonotope peeling induction on extreme points: every 3D convex polytope whose exposed
   faces are all centrally symmetric is a finite Minkowski sum of line segments.
-/

namespace OMA_Parallelohedron_H2

open Set Module MeasureTheory Filter OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace BigOperators Pointwise Topology ENNReal

/-! ### Section 1: Elementary Convexity, Support Functions, Exposed Faces, Frames -/

private lemma exists_orthonormalBasis_with_first {d : ℕ}
    (v : EuclideanSpace ℝ (Fin (d + 1))) (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))), b 0 = v := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Fintype.card (Fin (d + 1)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let i0 : Fin (d + 1) := 0
  have horth : Orthonormal ℝ (({i0} : Set (Fin (d + 1))).domRestrict (fun _ : Fin (d + 1) => v)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a = ⟨i0, mem_singleton i0⟩ := Subtype.ext (mem_singleton_iff.mp a.2)
    have hb : b = ⟨i0, mem_singleton i0⟩ := Subtype.ext (mem_singleton_iff.mp b.2)
    subst ha hb
    simp [hv]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb i0 (mem_singleton i0)⟩

private lemma exists_unit_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ v = ‖v‖ • u ∧ u = ‖v‖⁻¹ • v := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, rfl⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  · rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]

private lemma convex_comb_mem_Icc {a b r₁ r₂ : ℝ} (hab : a ≤ b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr12 : r₁ + r₂ = 1) :
    r₁ * a + r₂ * b ∈ Icc a b :=
  ⟨by have h1 := mul_nonneg hr₂ (sub_nonneg.mpr hab)
      have h2 : r₁ * a + r₂ * a = a := by linear_combination a * hr12
      linarith,
   by have h1 := mul_nonneg hr₁ (sub_nonneg.mpr hab)
      have h2 : r₁ * b + r₂ * b = b := by linear_combination b * hr12
      linarith⟩

private lemma eq_of_convex_comb_eq_max {x y c r₁ r₂ : ℝ}
    (hx : x ≤ c) (hy : y ≤ c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr12 : r₁ + r₂ = 1) (hsum : r₁ * x + r₂ * y = c) :
    x = c ∧ y = c := by
  have hc : r₁ * c + r₂ * c = c := by linear_combination c * hr12
  constructor
  · by_contra hne
    have hlt : x < c := lt_of_le_of_ne hx hne
    have h1 := mul_lt_mul_of_pos_left hlt hr₁
    have h2 := mul_le_mul_of_nonneg_left hy hr₂.le
    linarith
  · by_contra hne
    have hlt : y < c := lt_of_le_of_ne hy hne
    have h1 := mul_le_mul_of_nonneg_left hx hr₁.le
    have h2 := mul_lt_mul_of_pos_left hlt hr₂
    linarith

private lemma seg_convex_comb {d : ℕ} (base e : EuclideanSpace ℝ (Fin d))
    {a b r₁ r₂ : ℝ} (hr12 : r₁ + r₂ = 1) :
    r₁ • (base + a • e) + r₂ • (base + b • e) = base + (r₁ * a + r₂ * b) • e := by
  have h1 : (r₁ + r₂) • base = base := by rw [hr12, one_smul]
  rw [smul_add, smul_add, smul_smul r₁ a e, smul_smul r₂ b e]
  calc r₁ • base + (r₁ * a) • e + (r₂ • base + (r₂ * b) • e)
      = (r₁ + r₂) • base + (r₁ * a + r₂ * b) • e := by rw [add_smul, add_smul]; abel
    _ = base + (r₁ * a + r₂ * b) • e := by rw [h1]

private lemma mem_segment_of_mem_Icc_line {d : ℕ} (base e : EuclideanSpace ℝ (Fin d))
    {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc a b) :
    base + s • e ∈ segment ℝ (base + a • e) (base + b • e) := by
  by_cases hEq : a = b
  · have hsa : s = a := le_antisymm (hEq ▸ hs.2) hs.1
    rw [hsa]; exact left_mem_segment ℝ _ _
  · have hlt : a < b := lt_of_le_of_ne hab hEq
    refine ⟨(b - s) / (b - a), (s - a) / (b - a),
      div_nonneg (by linarith [hs.2]) (by linarith),
      div_nonneg (by linarith [hs.1]) (by linarith),
      by field_simp [(sub_pos.mpr hlt).ne']; ring, ?_⟩
    rw [seg_convex_comb base e (by field_simp [(sub_pos.mpr hlt).ne']; ring)]
    congr 2; field_simp [(sub_pos.mpr hlt).ne']; ring

private lemma convex_combo_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) {x y : E} (hx : x ∈ P) (hy : y ∈ interior P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy ⊢
  obtain ⟨r, hr, hball⟩ := hy
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  have hy' : y + t⁻¹ • (z - ((1 - t) • x + t • y)) ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht0)]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hmul : t⁻¹ * ‖z - ((1 - t) • x + t • y)‖ < t⁻¹ * (t * r) :=
      mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
    rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul
  have hmem := hP hx (hball hy') (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
  have heq : (1 - t) • x + t • (y + t⁻¹ • (z - ((1 - t) • x + t • y))) = z := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rwa [heq] at hmem

private lemma closure_interior_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) (hclosed : IsClosed P) (hint : (interior P).Nonempty) :
    closure (interior P) = P := by
  refine Subset.antisymm (closure_minimal interior_subset hclosed) fun x hx => ?_
  obtain ⟨y, hy⟩ := hint
  rw [Metric.mem_closure_iff]
  intro ε hε
  let M := ‖y - x‖ + 1
  have hM : 0 < M := by positivity
  let t := min (1 : ℝ) (ε / (2 * M))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  refine ⟨(1 - t) • x + t • y, convex_combo_mem_interior hP hx hy ht0 ht1, ?_⟩
  rw [dist_eq_norm]
  have hsub : x - ((1 - t) • x + t • y) = -(t • (y - x)) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have htle : t ≤ ε / (2 * M) := min_le_right _ _
  calc t * ‖y - x‖ ≤ (ε / (2 * M)) * M :=
        mul_le_mul htle (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

private lemma smul_subset_interior_of_zero_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r • P ⊆ interior P := by
  rintro _ ⟨x, hx, rfl⟩
  have h := convex_combo_mem_interior hP hx h0 (by linarith : 0 < 1 - r) (by linarith : 1 - r ≤ 1)
  simpa using h

private lemma convex_translate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : Convex ℝ P) (c : E) :
    Convex ℝ ((fun x => c + x) '' P) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hP hx hy ha hb hab, ?_⟩
  have hc1 : (a + b) • c = c := by rw [hab, one_smul]
  rw [smul_add, smul_add]
  calc c + (a • x + b • y) = (a + b) • c + (a • x + b • y) := by rw [hc1]
    _ = a • c + a • x + (b • c + b • y) := by rw [add_smul]; abel

private lemma isCompact_segment' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image' ℝ a b]
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

private lemma isometry_add_left' {E : Type*} [NormedAddCommGroup E] (c : E) :
    Isometry (fun x : E => c + x) := by
  rw [isometry_iff_dist_eq]
  intro x y
  simp [dist_eq_norm]

private lemma interior_neg_eq {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousNeg E]
    (s : Set E) : interior (-s) = -(interior s) := by
  let h : E ≃ₜ E := ⟨Equiv.neg E, continuous_neg, continuous_neg⟩
  have h1 : h '' s = -s := by
    ext x; simp only [mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hEq⟩ => by
        have hxy : -x = y := by change -y = x at hEq; rw [← hEq, neg_neg]
        rw [hxy]; exact hy,
      fun hx => ⟨-x, hx, neg_neg x⟩⟩
  have h2 : h '' interior s = -(interior s) := by
    ext x; simp only [mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hEq⟩ => by
        have hxy : -x = y := by change -y = x at hEq; rw [← hEq, neg_neg]
        rw [hxy]; exact hy,
      fun hx => ⟨-x, hx, neg_neg x⟩⟩
  rw [← h1, ← h2]
  exact (h.image_interior s).symm

private lemma interior_add_left_image {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    (c : E) (s : Set E) : interior ((fun x => c + x) '' s) = (fun x => c + x) '' interior s :=
  ((Homeomorph.addLeft c).image_interior s).symm

private lemma closure_add_left_image {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    (c : E) (s : Set E) : closure ((fun x => c + x) '' s) = (fun x => c + x) '' closure s :=
  ((Homeomorph.addLeft c).image_closure s).symm

private lemma basis_in_spanning_set' {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : Submodule.span ℝ S = ⊤) :
    ∃ b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), ∀ j, b j ∈ S := by
  classical
  let B := (linearIndepOn_empty ℝ id).extend (empty_subset S)
  let b : Basis B ℝ (EuclideanSpace ℝ (Fin d)) := Basis.ofSpan (le_of_eq hS.symm)
  let _ : Finite B := b.linearIndependent.finite
  let _ : Fintype B := Fintype.ofFinite B
  have hb : ∀ i, b i ∈ S := fun i => Basis.ofSpan_subset _ (mem_range_self i)
  have hcard : Fintype.card B = d := by
    rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨b.reindex e, fun j => by simpa using hb (e.symm j)⟩

private lemma inner_zero_of_spanning' {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Submodule.span ℝ S = ⊤) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ s ∈ S, ⟪x, s⟫ = 0) : x = 0 := by
  have h : x ∈ (Submodule.span ℝ S)ᗮ := (Submodule.mem_orthogonal' _ _).mpr fun s hs =>
    (Submodule.span_le (p := (innerₗ (EuclideanSpace ℝ (Fin d)) x).ker)).mpr
      (fun z hz => LinearMap.mem_ker.mpr (hx z hz)) hs
  rwa [hS, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h

/-- Support function of a set in Euclidean space. -/
private noncomputable def supportFn {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun x => ⟪v, x⟫) '' P)

private lemma supportFn_attained {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hne : P.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ P, ⟪v, x⟫ = supportFn P v := by
  have hcont : ContinuousOn (fun x => ⟪v, x⟫) P :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x, hxP, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨x, hxP, ?_⟩
  unfold supportFn
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (hne.image _) ?_ ?_
  · rintro _ ⟨y, hyP, rfl⟩
    exact hmax hyP
  · intro w hw
    exact ⟨⟪v, x⟫, ⟨x, hxP, rfl⟩, hw⟩

private lemma inner_le_supportFn {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, x⟫ ≤ supportFn P v := by
  have hne : P.Nonempty := ⟨x, hx⟩
  obtain ⟨y, hyP, hy⟩ := supportFn_attained hcomp hne v
  have hbd : BddAbove ((fun z => ⟪v, z⟫) '' P) :=
    (hcomp.image (continuous_const.inner continuous_id)).bddAbove
  exact le_csSup hbd ⟨x, hx, rfl⟩

private lemma supportFn_le_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hne : P.Nonempty) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    supportFn P v ≤ c ↔ ∀ x ∈ P, ⟪v, x⟫ ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFn hcomp hx v).trans h
  · intro h
    obtain ⟨x, hxP, hx⟩ := supportFn_attained hcomp hne v
    rw [← hx]
    exact h x hxP

private lemma mem_iff_forall_inner_le_supportFn {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) (hne : P.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ P ↔ ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, x⟫ ≤ supportFn P v := by
  constructor
  · intro hx v
    exact inner_le_supportFn hcomp hx v
  · intro hx
    by_contra hnot
    obtain ⟨g, c, hgc, hcx⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
    let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm g
    have hvg : ∀ y, ⟪v, y⟫ = g y := fun _ => InnerProductSpace.toDual_symm_apply
    have hsup : supportFn P v ≤ c :=
      (supportFn_le_iff hcomp hne v c).mpr fun y hy => by
        rw [hvg]; exact (hgc y hy).le
    have hle := hx v
    rw [hvg] at hle
    linarith

private lemma eq_of_supportFn_eq {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBne : B.Nonempty)
    (h : ∀ v, supportFn A v = supportFn B v) : A = B := by
  ext x
  rw [mem_iff_forall_inner_le_supportFn hA hAc hAne,
    mem_iff_forall_inner_le_supportFn hB hBc hBne]
  simp_rw [h]

private lemma supportFn_add {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) :
    supportFn (A + B) v = supportFn A v + supportFn B v := by
  have hAB : IsCompact (A + B) := hA.add hB
  have hABne : (A + B).Nonempty := hAne.add hBne
  obtain ⟨a, ha, ha_eq⟩ := supportFn_attained hA hAne v
  obtain ⟨b, hb, hb_eq⟩ := supportFn_attained hB hBne v
  apply le_antisymm
  · rw [supportFn_le_iff hAB hABne]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_right]
    exact add_le_add (inner_le_supportFn hA hx v) (inner_le_supportFn hB hy v)
  · rw [← ha_eq, ← hb_eq, ← inner_add_right]
    exact inner_le_supportFn hAB (Set.add_mem_add ha hb) v

private lemma supportFn_neg {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    supportFn (-A) v = supportFn A (-v) := by
  have hneg : IsCompact (-A) := hA.neg
  have hne : (-A).Nonempty := hAne.neg
  apply le_antisymm
  · rw [supportFn_le_iff hneg hne]
    intro x hx
    have h := inner_le_supportFn hA (Set.mem_neg.mp hx) (-v)
    simpa [inner_neg_right, inner_neg_left] using h
  · rw [supportFn_le_iff hA hAne]
    intro x hx
    have h := inner_le_supportFn hneg (Set.neg_mem_neg.mpr hx) v
    simpa [inner_neg_right, inner_neg_left] using h

private lemma supportFn_vadd {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (c v : EuclideanSpace ℝ (Fin d)) :
    supportFn ((fun x => c + x) '' A) v = ⟪v, c⟫ + supportFn A v := by
  have hsc : ({c} : Set (EuclideanSpace ℝ (Fin d))) + A = (fun x => c + x) '' A := by
    ext y; simp
  rw [← hsc, supportFn_add isCompact_singleton (singleton_nonempty c) hA hAne]
  congr 1
  unfold supportFn
  simp

private lemma supportFn_symm_segment {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    supportFn (segment ℝ (-u) u) v = |⟪v, u⟫| := by
  have hcomp : IsCompact (segment ℝ (-u) u) := isCompact_segment' (-u) u
  have hne : (segment ℝ (-u) u).Nonempty := ⟨-u, left_mem_segment ℝ (-u) u⟩
  apply le_antisymm
  · rw [supportFn_le_iff hcomp hne]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right]
    have h1 : a * -⟪v, u⟫ + b * ⟪v, u⟫ = (b - a) * ⟪v, u⟫ := by ring
    rw [h1]
    calc (b - a) * ⟪v, u⟫ ≤ |(b - a) * ⟪v, u⟫| := le_abs_self _
      _ = |b - a| * |⟪v, u⟫| := abs_mul _ _
      _ ≤ 1 * |⟪v, u⟫| := mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = |⟪v, u⟫| := one_mul _
  · by_cases h : 0 ≤ ⟪v, u⟫
    · rw [abs_of_nonneg h]
      exact inner_le_supportFn hcomp (right_mem_segment ℝ (-u) u) v
    · rw [abs_of_neg (lt_of_not_ge h)]
      have hm := inner_le_supportFn hcomp (left_mem_segment ℝ (-u) u) v
      simpa [inner_neg_right] using hm

/-- The exposed face of `P` in direction `v`. -/
private noncomputable def exposedFace {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ P | ⟪v, x⟫ = supportFn P v}

private lemma exposedFace_nonempty {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hne : P.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    (exposedFace P v).Nonempty := by
  obtain ⟨x, hxP, hx⟩ := supportFn_attained hcomp hne v
  exact ⟨x, hxP, hx⟩

private lemma exposedFace_isCompact {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (v : EuclideanSpace ℝ (Fin d)) :
    IsCompact (exposedFace P v) := by
  refine hcomp.of_isClosed_subset ?_ (fun _ hx => hx.1)
  exact hcomp.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

private lemma exposedFace_convex {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ P) (v : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (exposedFace P v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2, ← add_mul,
    hab, one_mul]

private lemma exposedFace_add {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) :
    exposedFace (A + B) v = exposedFace A v + exposedFace B v := by
  ext z
  simp only [exposedFace, Set.mem_ofPred_eq, Set.mem_add]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hEq⟩
    rw [supportFn_add hA hAne hB hBne, inner_add_right] at hEq
    have h1 := inner_le_supportFn hA ha v
    have h2 := inner_le_supportFn hB hb v
    exact ⟨a, ⟨ha, by linarith⟩, b, ⟨hb, by linarith⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hae⟩, b, ⟨hb, hbe⟩, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [inner_add_right, supportFn_add hA hAne hB hBne, hae, hbe]

private lemma exposedFace_extremePoints_subset {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (v : EuclideanSpace ℝ (Fin d)) :
    (exposedFace P v).extremePoints ℝ ⊆ P.extremePoints ℝ := by
  intro x hx
  refine mem_extremePoints_iff_forall_segment.mpr ⟨hx.1.1, fun y hy z hz hxyz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hxyz
  have h1 := inner_le_supportFn hcomp hy v
  have h2 := inner_le_supportFn hcomp hz v
  have hsum : a * ⟪v, y⟫ + b * ⟪v, z⟫ = supportFn P v := by
    have := hx.1.2
    rw [← heq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
    exact this
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_smul, one_smul, zero_add] at heq
    exact Or.inr heq
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_smul, one_smul, add_zero] at heq
      exact Or.inl heq
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have heqs := eq_of_convex_comb_eq_max h1 h2 ha' hb' hab hsum
      have hyF : y ∈ exposedFace P v := ⟨hy, heqs.1⟩
      have hzF : z ∈ exposedFace P v := ⟨hz, heqs.2⟩
      exact (mem_extremePoints_iff_forall_segment.mp hx).2 y hyF z hzF ⟨a, b, ha, hb, hab, heq⟩

private lemma exposedFace_singleton_mem_extremePoints {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) {v x : EuclideanSpace ℝ (Fin d)}
    (hF : exposedFace P v = {x}) :
    x ∈ P.extremePoints ℝ := by
  have hx : x ∈ (exposedFace P v).extremePoints ℝ := by
    rw [hF, extremePoints_singleton]; rfl
  exact exposedFace_extremePoints_subset hcomp v hx

/-- Central symmetry of a set in Euclidean space. -/
private def IsCentSymm {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin d), ∀ x, x ∈ P ↔ (2 : ℝ) • c - x ∈ P

private lemma isCentSymm_iff_supportFn {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) (hne : P.Nonempty) :
    IsCentSymm P ↔ ∃ c : EuclideanSpace ℝ (Fin d),
      ∀ v, supportFn P v - ⟪v, c⟫ = supportFn P (-v) - ⟪-v, c⟫ := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun v => ?_⟩
    have hset : P = (fun y => (2 : ℝ) • c + y) '' (-P) := by
      ext x
      simp only [mem_image, Set.mem_neg]
      constructor
      · intro hx
        refine ⟨x - (2 : ℝ) • c, ?_, by abel⟩
        have := (hc x).mp hx
        simpa [sub_eq_add_neg, neg_add, add_comm] using this
      · rintro ⟨y, hy, rfl⟩
        apply (hc _).mpr
        have hEq : (2 : ℝ) • c - ((2 : ℝ) • c + y) = -y := by abel
        rwa [hEq]
    have hsup : supportFn P v = ⟪v, (2 : ℝ) • c⟫ + supportFn P (-v) := by
      conv_lhs => rw [hset]
      rw [supportFn_vadd hcomp.neg hne.neg, supportFn_neg hcomp hne]
    rw [hsup, real_inner_smul_right, inner_neg_left]
    ring
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hset : P = (fun y => (2 : ℝ) • c + y) '' (-P) := by
      apply eq_of_supportFn_eq hcomp hconv hne
        (hcomp.neg.image (continuous_const_add ((2 : ℝ) • c)))
        (convex_translate hconv.neg ((2 : ℝ) • c))
        (hne.neg.image _)
      intro v
      rw [supportFn_vadd hcomp.neg hne.neg, supportFn_neg hcomp hne, real_inner_smul_right]
      have hcv := hc v
      rw [inner_neg_left] at hcv
      linarith
    intro x
    constructor
    · intro hx
      rw [hset] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hEq : (2 : ℝ) • c - ((2 : ℝ) • c + y) = -y := by abel
      rw [hEq]
      exact hy
    · intro hx
      rw [hset]
      refine ⟨x - (2 : ℝ) • c, ?_, by abel⟩
      simpa [sub_eq_add_neg, neg_add, add_comm] using hx

private lemma isCentSymm_of_add_centSymm {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBne : B.Nonempty)
    (hAB : IsCentSymm (A + B)) (hBs : IsCentSymm B) :
    IsCentSymm A := by
  obtain ⟨c, hc⟩ := (isCentSymm_iff_supportFn (hA.add hB) (hAc.add hBc) (hAne.add hBne)).mp hAB
  obtain ⟨cB, hcB⟩ := (isCentSymm_iff_supportFn hB hBc hBne).mp hBs
  rw [isCentSymm_iff_supportFn hA hAc hAne]
  refine ⟨c - cB, fun v => ?_⟩
  have h1 := hc v
  have h2 := hcB v
  rw [supportFn_add hA hAne hB hBne v, supportFn_add hA hAne hB hBne (-v)] at h1
  rw [inner_sub_right, inner_sub_right]
  linarith

private lemma isCentSymm_segment {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    IsCentSymm (segment ℝ a b) := by
  refine ⟨(2⁻¹ : ℝ) • (a + b), fun x => ?_⟩
  have h2 : (2 : ℝ) • ((2⁻¹ : ℝ) • (a + b)) = a + b := by
    rw [smul_smul]; norm_num
  rw [h2]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, s, ht, hs, by linarith, ?_⟩
    calc t • a + s • b = (s + t) • a + (s + t) • b - (s • a + t • b) := by
          rw [add_smul, add_smul]; abel
      _ = (a + b) - (s • a + t • b) := by rw [hst, one_smul, one_smul]
  · rintro ⟨s, t, hs, ht, hst, hEq⟩
    refine ⟨t, s, ht, hs, by linarith, ?_⟩
    have hx : x = (a + b) - (s • a + t • b) := by
      rw [hEq]; abel
    rw [hx]
    calc t • a + s • b = (s + t) • a + (s + t) • b - (s • a + t • b) := by
          rw [add_smul, add_smul]; abel
      _ = (a + b) - (s • a + t • b) := by rw [hst, one_smul, one_smul]

private lemma isCentSymm_vadd {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsCentSymm P) (t : EuclideanSpace ℝ (Fin d)) :
    IsCentSymm ((fun x => t + x) '' P) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨t + c, fun x => ?_⟩
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    rw [smul_add, two_smul ℝ t, two_smul ℝ c]; abel
  · rintro ⟨y, hy, hEq⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    have hx : x = (2 : ℝ) • (t + c) - (t + y) := by rw [hEq]; abel
    rw [hx, smul_add, two_smul ℝ t, two_smul ℝ c]; abel

private lemma isCentSymm_linearIsometry_image {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    {P : Set (EuclideanSpace ℝ (Fin d₁))} (hP : IsCentSymm P) :
    IsCentSymm (L '' P) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨L c, fun x => ?_⟩
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    rw [map_sub, map_smul]
  · rintro ⟨y, hy, hEq⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    have hx : x = (2 : ℝ) • L c - L y := by rw [hEq]; abel
    rw [hx, map_sub, map_smul]

private lemma exposedFace_convexHull_filter {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (_hne : S.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) v =
      convexHull ℝ ((S.filter (fun s => ⟪v, s⟫ = supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) v)) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  apply Subset.antisymm
  · intro x hx
    have hxP : x ∈ P := hx.1
    dsimp [P] at hxP
    rw [convexHull_eq] at hxP
    obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hxP
    have hsup : ∀ i ∈ t, ⟪v, z i⟫ ≤ supportFn P v := fun i hi =>
      inner_le_supportFn hcomp (subset_convexHull ℝ _ (hzS i hi)) v
    have hsum_eq : ∑ i ∈ t, w i * ⟪v, z i⟫ = supportFn P v := by
      have h := hx.2
      rw [t.centerMass_eq_of_sum_1 z hw1, inner_sum] at h
      simpa [real_inner_smul_right] using h
    have hzero : ∀ i ∈ t, 0 < w i → ⟪v, z i⟫ = supportFn P v := by
      intro i hi hwi
      by_contra hlt
      have hstrict : ⟪v, z i⟫ < supportFn P v := lt_of_le_of_ne (hsup i hi) hlt
      have hlt_sum : ∑ j ∈ t, w j * ⟪v, z j⟫ < ∑ j ∈ t, w j * supportFn P v :=
        Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hsup j hj) (hw0 j hj))
          ⟨i, hi, mul_lt_mul_of_pos_left hstrict hwi⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hlt_sum
      linarith
    rw [t.centerMass_eq_of_sum_1 z hw1]
    let t' := t.filter (fun i => 0 < w i)
    have hsum_w : ∑ i ∈ t', w i = 1 := by
      rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
      have hle : w i ≤ 0 := not_lt.mp (fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩))
      linarith [hw0 i hi]
    have hsum_z : ∑ i ∈ t, w i • z i = ∑ i ∈ t', w i • z i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
      have hle : w i ≤ 0 := not_lt.mp (fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩))
      have hwz : w i = 0 := le_antisymm hle (hw0 i hi)
      simp [hwz]
    rw [hsum_z]
    refine (convex_convexHull ℝ _).sum_mem (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
      hsum_w (fun i hi => ?_)
    have hi' := Finset.mem_filter.mp hi
    apply subset_convexHull ℝ
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_coe.mp (hzS i hi'.1), hzero i hi'.1 hi'.2⟩
  · refine convexHull_min ?_ (exposedFace_convex hconv v)
    intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hs.1), hs.2⟩

/-! ### Section 2: Polar Body and H-Representation of Full-Dimensional Polytopes -/

private def polarBody {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ x ∈ P, ⟪w, x⟫ ≤ 1}

private lemma polarBody_eq_finset {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) = {w | ∀ s ∈ S, ⟪w, s⟫ ≤ 1} := by
  ext w
  simp only [polarBody, Set.mem_ofPred_eq]
  constructor
  · intro h s hs
    exact h s (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs))
  · intro h x hx
    have hsub : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {y | ⟪w, y⟫ ≤ 1} := by
      refine convexHull_min (fun s hs => h s (Finset.mem_coe.mp hs)) ?_
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at ha hb ⊢
      nlinarith
    exact hsub hx

private lemma polarBody_convex {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (polarBody P) := by
  intro u hu v hv a b ha hb hab x hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := hu x hx
  have h2 := hv x hx
  nlinarith

private lemma polarBody_isCompact {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P) :
    IsCompact (polarBody P) := by
  have hclosed : IsClosed (polarBody P) := by
    have : polarBody P = ⋂ x ∈ P, {w | ⟪w, x⟫ ≤ 1} := by ext w; simp [polarBody]
    rw [this]
    exact isClosed_biInter fun x _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  obtain ⟨r, hr, hball⟩ := h0
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 / r, fun w hw => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hw0 : w = 0
  · subst hw0; simp; positivity
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hmem : ((r / 2) / ‖w‖) • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hr) hwn), div_mul_cancel₀ _ hwn.ne']
      linarith
    have hle := hw _ (hball hmem)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hcalc : (r / 2) / ‖w‖ * ‖w‖ ^ 2 = (r / 2) * ‖w‖ := by field_simp [hwn.ne']
    rw [hcalc] at hle
    rw [le_div_iff₀ hr]
    linarith

private lemma polarBody_extreme_active_span {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ) :
    Submodule.span ℝ {s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1} = ⊤ := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := {s | s ∈ S ∧ ⟪w, s⟫ = 1}
  by_contra hne
  have hne' : (Submodule.span ℝ A)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hne
  obtain ⟨z, hz, hz0⟩ := ((Submodule.span ℝ A)ᗮ.ne_bot_iff).mp hne'
  have horth : ∀ s ∈ S, ⟪w, s⟫ = 1 → ⟪z, s⟫ = 0 := fun s hs hws =>
    (Submodule.mem_orthogonal' _ _).mp hz _ (Submodule.subset_span ⟨hs, hws⟩)
  have hpol_eq := polarBody_eq_finset S
  have hwS : ∀ s ∈ S, ⟪w, s⟫ ≤ 1 := by
    have := hw.1
    rw [hpol_eq] at this
    exact this
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0,
      w + t • z ∈ polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
      w - t • z ∈ polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [hpol_eq]
    have hall : ∀ s ∈ S, ∀ᶠ t : ℝ in 𝓝 0, ⟪w + t • z, s⟫ ≤ 1 ∧ ⟪w - t • z, s⟫ ≤ 1 := by
      intro s hs
      by_cases hws : ⟪w, s⟫ = 1
      · exact Eventually.of_forall fun t => by
          simp [inner_add_left, inner_sub_left, real_inner_smul_left, horth s hs hws, hws]
      · have hlt : ⟪w, s⟫ < 1 := lt_of_le_of_ne (hwS s hs) hws
        have hp : Continuous (fun t : ℝ => ⟪w + t • z, s⟫) :=
          (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
        have hm : Continuous (fun t : ℝ => ⟪w - t • z, s⟫) :=
          (continuous_const.sub (continuous_id.smul continuous_const)).inner continuous_const
        have hp' := hp.continuousAt.eventually_mem
          (Iio_mem_nhds (show ⟪w + (0 : ℝ) • z, s⟫ < 1 by simpa using hlt))
        have hm' := hm.continuousAt.eventually_mem
          (Iio_mem_nhds (show ⟪w - (0 : ℝ) • z, s⟫ < 1 by simpa using hlt))
        exact (hp'.and hm').mono fun _ ht => ⟨ht.1.le, ht.2.le⟩
    have hfin := (Filter.eventually_all_finset S).mpr hall
    exact hfin.mono fun t ht => ⟨fun s hs => (ht s hs).1, fun s hs => (ht s hs).2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have ⟨hp, hm⟩ := hball ht
  have hmid : midpoint ℝ (w + (ε / 2) • z) (w - (ε / 2) • z) = w := by
    rw [midpoint_eq_smul_add,
      show w + (ε / 2) • z + (w - (ε / 2) • z) = w + w by abel,
      ← two_smul ℝ w, smul_smul]
    norm_num
  have hseg_mid : w ∈ segment ℝ (w + (ε / 2) • z) (w - (ε / 2) • z) := by
    have hm' := midpoint_mem_segment (𝕜 := ℝ) (w + (ε / 2) • z) (w - (ε / 2) • z)
    rwa [hmid] at hm'
  have heq := (mem_extremePoints_iff_forall_segment.mp hw).2 _ hp _ hm hseg_mid
  apply hz0
  have hnz : (ε / 2 : ℝ) ≠ 0 := (half_pos hε).ne'
  rcases heq with h | h
  · exact (smul_eq_zero.mp (add_eq_left.mp h)).resolve_left hnz
  · exact (smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left hnz

private lemma polarBody_extremePoints_finite {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    ((polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ).Finite := by
  classical
  let E := (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ
  have hchoose : ∀ w : E, ∃ f : Fin d → S,
      Submodule.span ℝ (range (fun j => (f j : EuclideanSpace ℝ (Fin d)))) = ⊤ ∧
      ∀ j, ⟪(w : EuclideanSpace ℝ (Fin d)), (f j : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
    intro w
    obtain ⟨b, hb⟩ := basis_in_spanning_set' _ (polarBody_extreme_active_span S w.2)
    refine ⟨fun j => ⟨b j, (hb j).1⟩, ?_, fun j => (hb j).2⟩
    simp [b.span_eq]
  choose f hfspan hf1 using hchoose
  have hinj : Function.Injective f := by
    intro w₁ w₂ hEq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inner_zero_of_spanning' (hfspan w₁)
    rintro _ ⟨j, rfl⟩
    rw [inner_sub_left, hf1 w₁ j, hEq, hf1 w₂ j, sub_self]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

private lemma mem_iff_forall_polar_extreme {d : ℕ}
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ↔ ∀ w ∈ W, ⟪w, x⟫ ≤ 1 := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  constructor
  · intro hx w hw
    have hwP : w ∈ polarBody P := (hW ▸ Finset.mem_coe.mpr hw).1
    exact hwP x hx
  · intro hx
    by_contra hnot
    obtain ⟨g, c, hgc, hcx⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
    have hc : 0 < c := by
      have := hgc 0 (interior_subset h0)
      simpa using this
    let u := c⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm g
    have hu_inner : ∀ y, ⟪u, y⟫ = c⁻¹ * g y := fun y => by
      dsimp [u]
      rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    have huP : u ∈ polarBody P := fun y hy => by
      rw [hu_inner]
      have := (hgc y hy).le
      rw [← div_eq_inv_mul, div_le_one hc]
      exact this
    have hux : 1 < ⟪u, x⟫ := by
      rw [hu_inner, ← div_eq_inv_mul, one_lt_div hc]
      exact hcx
    let H : Set (EuclideanSpace ℝ (Fin d)) := {w | ⟪w, x⟫ ≤ 1}
    have hHclosed : IsClosed H :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    have hHconv : Convex ℝ H := fun a ha b hb s t hs ht hst => by
      simp only [H, Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
      nlinarith
    have hsub : (polarBody P).extremePoints ℝ ⊆ H := fun w hw => by
      exact hx w (Finset.mem_coe.mp (hW.symm ▸ hw))
    have hpol_sub : polarBody P ⊆ H := by
      rw [← closure_convexHull_extremePoints (polarBody_isCompact h0) (polarBody_convex P)]
      exact closure_minimal (convexHull_min hsub hHconv) hHclosed
    exact absurd (hpol_sub huP) (not_le.mpr hux)

private lemma polar_extreme_ne_zero {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    w ≠ 0 := by
  intro hw0
  subst hw0
  have hsp := polarBody_extreme_active_span S (hW ▸ Finset.mem_coe.mpr hw)
  have hemp : {s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪(0 : EuclideanSpace ℝ (Fin d)), s⟫ = 1} = ∅ := by
    ext s; simp
  rw [hemp, Submodule.span_empty] at hsp
  have h0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [← finrank_top, ← hsp, finrank_bot]
  rw [finrank_euclideanSpace, Fintype.card_fin] at h0
  omega

private lemma polar_extreme_supportFn_eq_one {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) w = 1 := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hne : P.Nonempty := ⟨0, interior_subset h0⟩
  apply le_antisymm
  · rw [supportFn_le_iff hcomp hne]
    exact fun x hx => (mem_iff_forall_polar_extreme h0 hW x).mp hx w hw
  · obtain ⟨b, hb⟩ := basis_in_spanning_set' _ (polarBody_extreme_active_span S
      (hW ▸ Finset.mem_coe.mpr hw))
    have hs := hb ⟨0, hd⟩
    have hmem : b ⟨0, hd⟩ ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr hs.1)
    rw [← hs.2]
    exact inner_le_supportFn hcomp hmem w

private lemma mem_interior_iff_forall_polar_extreme {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ↔ ∀ w ∈ W, ⟪w, x⟫ < 1 := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  constructor
  · intro hx w hw
    have hle := (mem_iff_forall_polar_extreme h0 hW x).mp (interior_subset hx) w hw
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    have hw0 := polar_extreme_ne_zero hd hW hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hy : x + ((r / 2) / ‖w‖) • w ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hr) hwn), div_mul_cancel₀ _ hwn.ne']
      linarith
    have hle' := (mem_iff_forall_polar_extreme h0 hW _).mp (hball hy) w hw
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq] at hle'
    have hpos : 0 < (r / 2) / ‖w‖ * ‖w‖ ^ 2 := by positivity
    linarith
  · intro hx
    let U : Set (EuclideanSpace ℝ (Fin d)) := ⋂ w ∈ W, {y | ⟪w, y⟫ < 1}
    have hUopen : IsOpen U := isOpen_biInter_finset fun w _ =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hUsub : U ⊆ P := fun y hy => by
      rw [mem_iff_forall_polar_extreme h0 hW]
      intro w hw
      exact (mem_iInter₂.mp hy w hw).le
    have hxU : x ∈ U := mem_iInter₂.mpr fun w hw => hx w hw
    exact mem_interior.mpr ⟨U, hUsub, hUopen, hxU⟩

private def facetRelint {d : ℕ} (W : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪w, x⟫ = 1 ∧ ∀ w' ∈ W, w' ≠ w → ⟪w', x⟫ < 1}

private lemma facetRelint_nonempty {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    (facetRelint W w).Nonempty := by
  classical
  let A := S.filter (fun s => ⟪w, s⟫ = 1)
  have hsp := polarBody_extreme_active_span S (hW ▸ Finset.mem_coe.mpr hw)
  have hAeq : (A : Set (EuclideanSpace ℝ (Fin d))) = {s | s ∈ S ∧ ⟪w, s⟫ = 1} := by
    ext s; simp [A]
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hemp : {s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1} = ∅ := by
      rw [← hAeq, h, Finset.coe_empty]
    rw [hemp, Submodule.span_empty] at hsp
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← finrank_top, ← hsp, finrank_bot]
    rw [finrank_euclideanSpace, Fintype.card_fin] at hcard
    omega
  have hcardpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
  let c : EuclideanSpace ℝ (Fin d) := (A.card : ℝ)⁻¹ • ∑ s ∈ A, s
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    rw [real_inner_smul_right, inner_sum]
    have hsum : ∑ s ∈ A, ⟪w, s⟫ = (A.card : ℝ) := by
      calc ∑ s ∈ A, ⟪w, s⟫ = ∑ _s ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2
        _ = (A.card : ℝ) := by simp
    rw [hsum, inv_mul_cancel₀ hcardpos.ne']
  · intro w' hw' hne
    have hw'le : ∀ s ∈ A, ⟪w', s⟫ ≤ 1 := fun s hs =>
      (mem_iff_forall_polar_extreme h0 hW s).mp
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hs).1)) w' hw'
    have hex : ∃ s ∈ A, ⟪w', s⟫ < 1 := by
      by_contra hall
      push Not at hall
      have heq : w' - w = 0 := by
        apply inner_zero_of_spanning' hsp
        intro s hs
        have hsA : s ∈ A := Finset.mem_filter.mpr hs
        rw [inner_sub_left, hs.2, le_antisymm (hw'le s hsA) (hall s hsA), sub_self]
      exact hne (sub_eq_zero.mp heq)
    obtain ⟨s₀, hs₀, hlt₀⟩ := hex
    dsimp [c]
    rw [real_inner_smul_right, inner_sum]
    have hsumlt : ∑ s ∈ A, ⟪w', s⟫ < ∑ _s ∈ A, (1 : ℝ) :=
      Finset.sum_lt_sum hw'le ⟨s₀, hs₀, hlt₀⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsumlt
    calc (A.card : ℝ)⁻¹ * ∑ s ∈ A, ⟪w', s⟫ < (A.card : ℝ)⁻¹ * (A.card : ℝ) :=
          mul_lt_mul_of_pos_left hsumlt (inv_pos.mpr hcardpos)
      _ = 1 := inv_mul_cancel₀ hcardpos.ne'

private lemma facetRelint_subset_exposedFace {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    facetRelint W w ⊆ exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) w := by
  intro x hx
  refine ⟨(mem_iff_forall_polar_extreme h0 hW x).mpr fun w' hw' => ?_, ?_⟩
  · by_cases heq : w' = w
    · subst heq; exact hx.1.le
    · exact (hx.2 w' hw' heq).le
  · rw [polar_extreme_supportFn_eq_one hd h0 hW hw]
    exact hx.1

private lemma closure_facetRelint_eq_exposedFace {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    closure (facetRelint W w) = exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) w := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hFclosed : IsClosed (exposedFace P w) := (exposedFace_isCompact hcomp w).isClosed
  apply Subset.antisymm
  · exact closure_minimal (facetRelint_subset_exposedFace hd h0 hW hw) hFclosed
  · intro x hx
    obtain ⟨c, hc⟩ := facetRelint_nonempty hd h0 hW hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M := ‖c - x‖ + 1
    have hM : 0 < M := by positivity
    let t := min (1 : ℝ) (ε / (2 * M))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hsup1 := polar_extreme_supportFn_eq_one hd h0 hW hw
    refine ⟨(1 - t) • x + t • c, ⟨?_, ?_⟩, ?_⟩
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hsup1, hc.1]
      ring
    · intro w' hw' hne
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h1 := (mem_iff_forall_polar_extreme h0 hW x).mp hx.1 w' hw'
      have h2 := hc.2 w' hw' hne
      nlinarith
    · rw [dist_eq_norm]
      have hsub : x - ((1 - t) • x + t • c) = -(t • (c - x)) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      calc t * ‖c - x‖ ≤ (ε / (2 * M)) * M :=
            mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hM.ne']
        _ < ε := half_lt_self hε

private lemma facetRelint_nbhd_interior {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ facetRelint W w) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ⟪w, y⟫ < 1 → y ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  let W' := W.erase w
  have hall : ∀ w' ∈ W', ∀ᶠ y in 𝓝 x, ⟪w', y⟫ < 1 := fun w' hw' => by
    have hne : w' ≠ w := (Finset.mem_erase.mp hw').1
    have hw'W : w' ∈ W := (Finset.mem_erase.mp hw').2
    exact (continuous_const.inner continuous_id).continuousAt.eventually_mem
      (Iio_mem_nhds (hx.2 w' hw'W hne))
  have hfin := (Filter.eventually_all_finset W').mpr hall
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hfin
  refine ⟨δ, hδ, fun y hy hwy => ?_⟩
  rw [mem_interior_iff_forall_polar_extreme hd h0 hW]
  intro w' hw'
  by_cases heq : w' = w
  · subst heq; exact hwy
  · exact hball hy w' (Finset.mem_erase.mpr ⟨heq, hw'⟩)


/-! ### Section 3: Pillar 1 — Brunn-Minkowski Slicing and Central Symmetry of Parallelohedra -/

private lemma compact_convex_real_eq_Icc {A : Set ℝ}
    (hcomp : IsCompact A) (hconv : Convex ℝ A) (hint : (interior A).Nonempty) :
    ∃ a b : ℝ, a < b ∧ A = Icc a b := by
  have hne : A.Nonempty := hint.mono interior_subset
  obtain ⟨a, haA, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hbA, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  have hEq : A = Icc a b := by
    apply Subset.antisymm
    · exact fun x hx => ⟨hmin hx, hmax hx⟩
    · exact fun x hx => hconv.ordConnected.out haA hbA hx
  have hlt : a < b := by
    rcases lt_or_eq_of_le (show a ≤ b from hmin hbA) with h | heq
    · exact h
    · exfalso
      obtain ⟨y, hy⟩ := hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
      obtain ⟨r, hr, hball⟩ := hy
      have h1 : y + r / 2 ∈ A := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith)
      have h2 : y - r / 2 ∈ A := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
        linarith)
      rw [hEq, heq] at h1 h2
      linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨a, b, hlt, hEq⟩

private lemma bm_1d {A B : Set ℝ}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAi : (interior A).Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBi : (interior B).Nonempty) :
    Real.sqrt ((volume A).toReal * (volume B).toReal) ≤
      (volume ((2⁻¹ : ℝ) • (A + B))).toReal := by
  obtain ⟨a₁, a₂, ha, rfl⟩ := compact_convex_real_eq_Icc hA hAc hAi
  obtain ⟨b₁, b₂, hb, rfl⟩ := compact_convex_real_eq_Icc hB hBc hBi
  have hsub : Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) ⊆ (2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂) := by
    intro z hz
    have hden : 0 < (a₂ - a₁) + (b₂ - b₁) := by linarith
    let t := (2 * z - (a₁ + b₁)) / ((a₂ - a₁) + (b₂ - b₁))
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hz.1]) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hz.2])
    let x := (1 - t) * a₁ + t * a₂
    let y := (1 - t) * b₁ + t * b₂
    have hx : x ∈ Icc a₁ a₂ := ⟨by nlinarith, by nlinarith⟩
    have hy : y ∈ Icc b₁ b₂ := ⟨by nlinarith, by nlinarith⟩
    refine ⟨x + y, Set.add_mem_add hx hy, ?_⟩
    change 2⁻¹ * (x + y) = z
    have hxy : x + y = (a₁ + b₁) + t * ((a₂ - a₁) + (b₂ - b₁)) := by dsimp [x, y]; ring
    rw [hxy]
    dsimp [t]
    rw [div_mul_cancel₀ _ hden.ne']
    ring
  have hCcomp : IsCompact ((2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂)) :=
    (isCompact_Icc.add isCompact_Icc).image (continuous_const_smul (2⁻¹ : ℝ))
  have hmono : volume (Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) ≤
      volume ((2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂)) := measure_mono hsub
  have hreal : (volume (Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2))).toReal ≤
      (volume ((2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂))).toReal :=
    ENNReal.toReal_mono hCcomp.measure_lt_top.ne hmono
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hreal
  rw [Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  refine le_trans ?_ hreal
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg ((a₂ - a₁) - (b₂ - b₁))]

private lemma addHaar_image_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) (c : X) (s : Set X) :
    μ ((fun y => r • y + c) '' s) = ENNReal.ofReal (r ^ Module.finrank ℝ X) * μ s := by
  have himg : (fun y => r • y + c) '' s = (fun y => y + (-c)) ⁻¹' (r • s) := by
    ext z
    simp only [mem_image, mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by abel⟩
    · rintro ⟨y, hy, hEq⟩
      refine ⟨y, hy, ?_⟩
      have : r • y + c = z := by
        have h := congrArg (· + c) hEq
        simpa [add_assoc] using h
      exact this
  rw [himg, measure_preimage_add_right, Measure.addHaar_smul_of_nonneg μ hr]

private lemma slice_interval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set (ℝ × X)} (hcomp : IsCompact A) (hconv : Convex ℝ A) (hint : (interior A).Nonempty) :
    ∃ a₁ a₂ : ℝ, a₁ < a₂ ∧ Prod.fst '' A = Icc a₁ a₂ := by
  have h1 : IsCompact (Prod.fst '' A) := hcomp.image continuous_fst
  have h2 : Convex ℝ (Prod.fst '' A) := hconv.linear_image (LinearMap.fst ℝ ℝ X)
  have h3 : (interior (Prod.fst '' A)).Nonempty := by
    obtain ⟨⟨t₀, x₀⟩, htx⟩ := hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htx
    obtain ⟨r, hr, hball⟩ := htx
    refine ⟨t₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun t ht => ?_⟩)⟩
    refine ⟨(t, x₀), hball ?_, rfl⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ht, by simp [hr]⟩
  exact compact_convex_real_eq_Icc h1 h2 h3

private lemma slice_interior_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set (ℝ × X)} (hconv : Convex ℝ A) (hint : (interior A).Nonempty)
    {a₁ a₂ : ℝ} (hproj : Prod.fst '' A = Icc a₁ a₂) {t : ℝ} (ht : t ∈ Ioo a₁ a₂) :
    ∃ x : X, (t, x) ∈ interior A := by
  obtain ⟨⟨t₀, x₀⟩, htx₀⟩ := hint
  have ha₁ : a₁ ∈ Prod.fst '' A := by rw [hproj]; exact left_mem_Icc.mpr (lt_trans ht.1 ht.2).le
  have ha₂ : a₂ ∈ Prod.fst '' A := by rw [hproj]; exact right_mem_Icc.mpr (lt_trans ht.1 ht.2).le
  obtain ⟨⟨t₁, x₁⟩, hx₁A, rfl⟩ := ha₁
  obtain ⟨⟨t₂, x₂⟩, hx₂A, rfl⟩ := ha₂
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hden : 0 < t₀ - t₁ := by linarith [ht.1]
    let s := (t - t₁) / (t₀ - t₁)
    have hs0 : 0 < s := div_pos (by linarith [ht.1]) hden
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hmem := convex_combo_mem_interior hconv hx₁A htx₀ hs0 hs1
    refine ⟨(1 - s) • x₁ + s • x₀, ?_⟩
    have hf : (1 - s) * t₁ + s * t₀ = t := by
      dsimp [s]; field_simp [hden.ne']; ring
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hf] using hmem
  · exact ⟨x₀, htx₀⟩
  · have hden : 0 < t₂ - t₀ := by linarith [ht.2]
    let s := (t₂ - t) / (t₂ - t₀)
    have hs0 : 0 < s := div_pos (by linarith [ht.2]) hden
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hmem := convex_combo_mem_interior hconv hx₂A htx₀ hs0 hs1
    refine ⟨(1 - s) • x₂ + s • x₀, ?_⟩
    have hf : (1 - s) * t₂ + s * t₀ = t := by
      dsimp [s]; field_simp [hden.ne']; ring
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hf] using hmem

private lemma slice_section_props {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {A : Set (ℝ × X)} (hcomp : IsCompact A) (hconv : Convex ℝ A) (hint : (interior A).Nonempty)
    {a₁ a₂ : ℝ} (hproj : Prod.fst '' A = Icc a₁ a₂) :
    (∀ t, μ (Prod.mk t ⁻¹' A) ≤ μ (Prod.snd '' A)) ∧
    (∀ t ∈ Ioo a₁ a₂,
      IsCompact (Prod.mk t ⁻¹' A) ∧ Convex ℝ (Prod.mk t ⁻¹' A) ∧
      (interior (Prod.mk t ⁻¹' A)).Nonempty ∧ 0 < (μ (Prod.mk t ⁻¹' A)).toReal) ∧
    ContinuousOn (fun t => (μ (Prod.mk t ⁻¹' A)).toReal) (Ioo a₁ a₂) := by
  have hSndComp : IsCompact (Prod.snd '' A) := hcomp.image continuous_snd
  have hSndLtTop : μ (Prod.snd '' A) < ∞ := hSndComp.measure_lt_top
  have hle : ∀ t, μ (Prod.mk t ⁻¹' A) ≤ μ (Prod.snd '' A) := fun t =>
    measure_mono fun y hy => ⟨(t, y), hy, rfl⟩
  have hsec : ∀ t ∈ Ioo a₁ a₂,
      IsCompact (Prod.mk t ⁻¹' A) ∧ Convex ℝ (Prod.mk t ⁻¹' A) ∧
      (interior (Prod.mk t ⁻¹' A)).Nonempty ∧ 0 < (μ (Prod.mk t ⁻¹' A)).toReal := by
    intro t ht
    obtain ⟨x, htx⟩ := slice_interior_point hconv hint hproj ht
    have hcl : IsClosed (Prod.mk t ⁻¹' A) :=
      hcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hKc : IsCompact (Prod.mk t ⁻¹' A) :=
      hSndComp.of_isClosed_subset hcl fun y hy => ⟨(t, y), hy, rfl⟩
    have hCv : Convex ℝ (Prod.mk t ⁻¹' A) := fun y₁ hy₁ y₂ hy₂ u v hu hv huv => by
      have hm := hconv hy₁ hy₂ hu hv huv
      have htEq : u * t + v * t = t := by linear_combination t * huv
      simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, htEq] using hm
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htx
    obtain ⟨r, hr, hball⟩ := htx
    have hball_sub : Metric.ball x r ⊆ Prod.mk t ⁻¹' A := fun y hy => by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simp [hr], hy⟩
    have hxint : x ∈ interior (Prod.mk t ⁻¹' A) :=
      mem_interior.mpr ⟨Metric.ball x r, hball_sub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    have hpos_enn : 0 < μ (Prod.mk t ⁻¹' A) :=
      lt_of_lt_of_le (Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hr⟩)
        (measure_mono hball_sub)
    have hlt_top : μ (Prod.mk t ⁻¹' A) < ∞ := lt_of_le_of_lt (hle t) hSndLtTop
    have hpos : 0 < (μ (Prod.mk t ⁻¹' A)).toReal := ENNReal.toReal_pos hpos_enn.ne' hlt_top.ne
    exact ⟨hKc, hCv, ⟨x, hxint⟩, hpos⟩
  refine ⟨hle, hsec, ?_⟩
  intro t ht
  apply ContinuousAt.continuousWithinAt
  obtain ⟨x, htx⟩ := slice_interior_point hconv hint hproj ht
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htx
  obtain ⟨r, hr, hball⟩ := htx
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hplus : (t + δ, x) ∈ A := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hδ]
    exact ⟨by dsimp [δ]; linarith, by simp [hr]⟩)
  have hminus : (t - δ, x) ∈ A := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_sub_cancel_left,
      abs_neg, abs_of_pos hδ]
    exact ⟨by dsimp [δ]; linarith, by simp [hr]⟩)
  let dX := Module.finrank ℝ X
  let f : ℝ → ℝ := fun s => (μ (Prod.mk s ⁻¹' A)).toReal
  let L : ℝ → ℝ := fun s => (1 - |s - t| / δ) ^ dX * f t
  let U : ℝ → ℝ := fun s => ((1 - |s - t| / δ) ^ dX)⁻¹ * f t
  have hL : Tendsto L (𝓝 t) (𝓝 (f t)) := by
    have h1 : Tendsto (fun s : ℝ => (1 - |s - t| / δ) ^ dX) (𝓝 t) (𝓝 ((1 - |t - t| / δ) ^ dX)) :=
      ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).pow dX).continuousAt
    simpa [L] using h1.mul_const (f t)
  have hU : Tendsto U (𝓝 t) (𝓝 (f t)) := by
    have h1 : Tendsto (fun s : ℝ => (1 - |s - t| / δ) ^ dX) (𝓝 t) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ => (1 - |s - t| / δ) ^ dX) t :=
        ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).pow dX).continuousAt
      simpa using hc.tendsto
    simpa [U] using (h1.inv₀ one_ne_zero).mul_const (f t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hε0 : 0 ≤ |s - t| / δ := div_nonneg (abs_nonneg _) hδ.le
    have hε1 : |s - t| / δ < 1 := (div_lt_one hδ).mpr hs
    have h1m : 0 ≤ 1 - |s - t| / δ := by linarith
    have hsub : (fun y => (1 - |s - t| / δ) • y + (|s - t| / δ) • x) '' (Prod.mk t ⁻¹' A) ⊆
        Prod.mk s ⁻¹' A := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hst : t ≤ s
      · have habs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hst)
        have hm := hconv hy hplus h1m hε0 (by ring)
        have hfst : (1 - |s - t| / δ) * t + (|s - t| / δ) * (t + δ) = s := by
          rw [habs]; field_simp [hδ.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
      · have habs : |s - t| = t - s := by
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hst))]; ring
        have hm := hconv hy hminus h1m hε0 (by ring)
        have hfst : (1 - |s - t| / δ) * t + (|s - t| / δ) * (t - δ) = s := by
          rw [habs]; field_simp [hδ.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
    have hm := measure_mono (μ := μ) hsub
    rw [addHaar_image_affine μ h1m] at hm
    have hmr := ENNReal.toReal_mono (lt_of_le_of_lt (hle s) hSndLtTop).ne hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1m dX)] at hmr
    exact hmr
  · filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hden : 0 < |s - t| + δ := by linarith [abs_nonneg (s - t)]
    let η := |s - t| / (|s - t| + δ)
    have hη0 : 0 ≤ η := div_nonneg (abs_nonneg _) hden.le
    have hη1 : η < 1 := (div_lt_one hden).mpr (by linarith)
    have h1η : 0 ≤ 1 - η := by linarith
    have hsub : (fun y => (1 - η) • y + η • x) '' (Prod.mk s ⁻¹' A) ⊆ Prod.mk t ⁻¹' A := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hst : t ≤ s
      · have habs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hst)
        have hm := hconv hy hminus h1η hη0 (by ring)
        have hfst : (1 - η) * s + η * (t - δ) = t := by
          dsimp [η]; rw [habs] at hden ⊢; field_simp [hden.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
      · have habs : |s - t| = t - s := by
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hst))]; ring
        have hm := hconv hy hplus h1η hη0 (by ring)
        have hfst : (1 - η) * s + η * (t + δ) = t := by
          dsimp [η]; rw [habs] at hden ⊢; field_simp [hden.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
    have hm := measure_mono (μ := μ) hsub
    rw [addHaar_image_affine μ h1η] at hm
    have hmr := ENNReal.toReal_mono (lt_of_le_of_lt (hle t) hSndLtTop).ne hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1η dX)] at hmr
    have hε1 : |s - t| / δ < 1 := (div_lt_one hδ).mpr hs
    have h1m_pos : 0 < 1 - |s - t| / δ := by linarith
    have hle_eta : η ≤ |s - t| / δ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hδ (by linarith [abs_nonneg (s - t)])
    have hpow_le : (1 - |s - t| / δ) ^ dX ≤ (1 - η) ^ dX :=
      pow_le_pow_left₀ h1m_pos.le (by linarith) dX
    have hfs_nn : 0 ≤ f s := ENNReal.toReal_nonneg
    have hmul : (1 - |s - t| / δ) ^ dX * f s ≤ f t :=
      le_trans (mul_le_mul_of_nonneg_right hpow_le hfs_nn) hmr
    dsimp [U]
    rw [inv_mul_eq_div, le_div_iff₀' (pow_pos h1m_pos dX)]
    exact hmul

private lemma slice_fubini {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {A : Set (ℝ × X)} (hcomp : IsCompact A) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂)
    (hproj : Prod.fst '' A = Icc a₁ a₂) :
    let f : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' A)).toReal
    Integrable f volume ∧
    ((volume.prod μ) A).toReal = ∫ t in a₁..a₂, f t ∧
    (∫ p in A, p.1 ∂(volume.prod μ)) = ∫ t in a₁..a₂, t * f t := by
  intro f
  have hAm : MeasurableSet A := hcomp.isClosed.measurableSet
  have hSndComp : IsCompact (Prod.snd '' A) := hcomp.image continuous_snd
  have hSndLtTop : μ (Prod.snd '' A) < ∞ := hSndComp.measure_lt_top
  have hle : ∀ t, μ (Prod.mk t ⁻¹' A) ≤ μ (Prod.snd '' A) := fun t =>
    measure_mono fun y hy => ⟨(t, y), hy, rfl⟩
  have hmeas_enn : Measurable (fun t => μ (Prod.mk t ⁻¹' A)) :=
    measurable_measure_prodMk_left hAm
  have hmeas_f : Measurable f := hmeas_enn.ennreal_toReal
  have hf_supp : ∀ t, t ∉ Icc a₁ a₂ → f t = 0 := by
    intro t ht
    have hemp : Prod.mk t ⁻¹' A = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hy
      exact ht (hproj ▸ ⟨(t, y), hy, rfl⟩)
    simp [f, hemp]
  have hf_bound : ∀ t, ‖f t‖ ≤ (Icc a₁ a₂).indicator (fun _ => (μ (Prod.snd '' A)).toReal) t := by
    intro t
    by_cases ht : t ∈ Icc a₁ a₂
    · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hSndLtTop.ne (hle t)
    · rw [indicator_of_notMem ht, hf_supp t ht, norm_zero]
  have hf_int : Integrable f volume := by
    refine Integrable.mono' ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)))
      hmeas_f.aestronglyMeasurable (Eventually.of_forall hf_bound)
  have hvol_eq : ((volume.prod μ) A).toReal = ∫ t in a₁..a₂, f t := by
    rw [Measure.prod_apply hAm, ← integral_toReal hmeas_enn.aemeasurable
      (Eventually.of_forall fun t => lt_of_le_of_lt (hle t) hSndLtTop)]
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
    symm
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc a₁ a₂
    · simp [indicator_of_mem ht, f]
    · simp only [indicator_of_notMem ht]
      exact (hf_supp t ht).symm
  have hcent_eq : (∫ p in A, p.1 ∂(volume.prod μ)) = ∫ t in a₁..a₂, t * f t := by
    have hint_A : Integrable (A.indicator Prod.fst) (volume.prod μ) :=
      (integrable_indicator_iff hAm).mpr (continuous_fst.continuousOn.integrableOn_compact hcomp)
    rw [← integral_indicator hAm, integral_prod _ hint_A]
    have hinner : ∀ t : ℝ, (∫ x : X, A.indicator Prod.fst (t, x) ∂μ) = t * f t := by
      intro t
      have heq : (fun x : X => A.indicator Prod.fst (t, x)) =
          (Prod.mk t ⁻¹' A).indicator (fun _ => t) := by
        ext x
        by_cases hx : (t, x) ∈ A <;> simp [indicator, hx]
      rw [heq]
      have hm : MeasurableSet (Prod.mk t ⁻¹' A) :=
        hAm.preimage (measurable_const.prodMk measurable_id)
      change (∫ x : X, (Prod.mk t ⁻¹' A).indicator (fun _ => t) x ∂μ) = t * f t
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    simp_rw [hinner]
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
    symm
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc a₁ a₂
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht, hf_supp t ht]
  exact ⟨hf_int, hvol_eq, hcent_eq⟩

private lemma bm_build_quantile {u₁ u₂ V : ℝ} {φ : ℝ → ℝ}
    (hu : u₁ < u₂) (hV : 0 < V)
    (hφ_int : Integrable φ volume) (hVeq : V = ∫ t in u₁..u₂, φ t)
    (hφ_pos : ∀ t ∈ Ioo u₁ u₂, 0 < φ t) (hφ_cont : ContinuousOn φ (Ioo u₁ u₂))
    (hφ_nn : ∀ t, 0 ≤ φ t) (hφ_bd : ∃ M : ℝ, ∀ t, φ t ≤ M) :
    ∃ (Φ ψ : ℝ → ℝ),
      (∀ t, Φ t = V⁻¹ * ∫ s in u₁..t, φ s) ∧
      StrictMonoOn Φ (Icc u₁ u₂) ∧
      (∀ t ∈ Ioo u₁ u₂, HasDerivAt Φ (V⁻¹ * φ t) t) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ψ u ∈ Ioo u₁ u₂ ∧ Φ (ψ u) = u) ∧
      (∀ t ∈ Ioo u₁ u₂, Φ t ∈ Ioo (0 : ℝ) 1 ∧ ψ (Φ t) = t) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (V / φ (ψ u)) u) ∧
      ContinuousOn ψ (Ioo (0 : ℝ) 1) := by
  classical
  obtain ⟨M, hφ_le⟩ := hφ_bd
  let Φ : ℝ → ℝ := fun t => V⁻¹ * ∫ s in u₁..t, φ s
  have hΦ_mono : StrictMonoOn Φ (Icc u₁ u₂) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp [Φ]
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hV)
    have hsub_int : ∫ s in u₁..t₂, φ s = (∫ s in u₁..t₁, φ s) + ∫ s in t₁..t₂, φ s :=
      (intervalIntegral.integral_add_adjacent_intervals (hφ_int.intervalIntegrable)
        (hφ_int.intervalIntegrable)).symm
    rw [hsub_int]
    suffices hpos : 0 < ∫ s in t₁..t₂, φ s by linarith
    let m := (t₁ + t₂) / 2
    have hm : m ∈ Ioo u₁ u₂ := ⟨by dsimp [m]; linarith [ht₁.1, hlt], by dsimp [m]; linarith [ht₂.2, hlt]⟩
    have hfm : 0 < φ m := hφ_pos m hm
    have hcont_at : ContinuousAt φ m := hφ_cont.continuousAt (Ioo_mem_nhds hm.1 hm.2)
    have hev := hcont_at.eventually_mem (Ioi_mem_nhds (half_lt_self hfm))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    let δ := min (r / 2) ((t₂ - t₁) / 4)
    have hδ : 0 < δ := lt_min (half_pos hr) (by linarith)
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδt : δ ≤ (t₂ - t₁) / 4 := min_le_right _ _
    have hle1 : t₁ ≤ m - δ := by dsimp [m]; linarith
    have hle2 : m + δ ≤ t₂ := by dsimp [m]; linarith
    have hsplit1 : ∫ s in t₁..t₂, φ s =
        (∫ s in t₁..(m - δ), φ s) + (∫ s in (m - δ)..(m + δ), φ s) +
        (∫ s in (m + δ)..t₂, φ s) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hφ_int.intervalIntegrable
          hφ_int.intervalIntegrable,
        intervalIntegral.integral_add_adjacent_intervals hφ_int.intervalIntegrable
          hφ_int.intervalIntegrable]
    rw [hsplit1]
    have hnn1 : 0 ≤ ∫ s in t₁..(m - δ), φ s :=
      intervalIntegral.integral_nonneg hle1 fun s _ => hφ_nn s
    have hnn3 : 0 ≤ ∫ s in (m + δ)..t₂, φ s :=
      intervalIntegral.integral_nonneg hle2 fun s _ => hφ_nn s
    have hmid : (m + δ - (m - δ)) * (φ m / 2) ≤ ∫ s in (m - δ)..(m + δ), φ s := by
      have hconst : ∫ _s in (m - δ)..(m + δ), (φ m / 2) = (m + δ - (m - δ)) * (φ m / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const hφ_int.intervalIntegrable fun s hs => ?_
      have hdist : s ∈ Metric.ball m r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hball hdist).le
    have hpos_mid : 0 < (m + δ - (m - δ)) * (φ m / 2) := by nlinarith
    linarith
  have hΦ_cont : ContinuousOn Φ (Icc u₁ u₂) := by
    intro t ht
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    let M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε * V / (2 * M'), by positivity, fun s _ hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have hdiff : Φ s - Φ t = V⁻¹ * ∫ x in t..s, φ x := by
      dsimp [Φ]
      rw [← mul_sub, intervalIntegral.integral_interval_sub_left
        hφ_int.intervalIntegrable hφ_int.intervalIntegrable]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hV)]
    have hint_le : |∫ x in t..s, φ x| ≤ M' * |s - t| := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M')
        (f := φ) (a := t) (b := s) fun x _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]
          exact le_trans (hφ_le x) (le_max_left _ _)
      simpa [Real.norm_eq_abs, mul_comm] using hnorm
    calc V⁻¹ * |∫ x in t..s, φ x| ≤ V⁻¹ * (M' * |s - t|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hV).le
      _ < V⁻¹ * (M' * (ε * V / (2 * M'))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs hM') (inv_pos.mpr hV)
      _ = ε / 2 := by field_simp [hV.ne', hM'.ne']
      _ < ε := half_lt_self hε
  have hΦu₁ : Φ u₁ = 0 := by simp [Φ]
  have hΦu₂ : Φ u₂ = 1 := by dsimp [Φ]; rw [← hVeq, inv_mul_cancel₀ hV.ne']
  have hΦ_Ioo : ∀ t ∈ Ioo u₁ u₂, Φ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    refine ⟨?_, ?_⟩
    · rw [← hΦu₁]; exact hΦ_mono (left_mem_Icc.mpr hu.le) (Ioo_subset_Icc_self ht) ht.1
    · rw [← hΦu₂]; exact hΦ_mono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hu.le) ht.2
  have hsurj : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo u₁ u₂, Φ t = u := by
    intro u hu01
    have hmem : u ∈ Icc (Φ u₁) (Φ u₂) := by rw [hΦu₁, hΦu₂]; exact Ioo_subset_Icc_self hu01
    obtain ⟨t, htIcc, hFt⟩ := intermediate_value_Icc hu.le hΦ_cont hmem
    refine ⟨t, ⟨?_, ?_⟩, hFt⟩
    · refine lt_of_le_of_ne htIcc.1 fun h => ?_
      rw [← h, hΦu₁] at hFt; linarith [hu01.1]
    · refine lt_of_le_of_ne htIcc.2 fun h => ?_
      rw [h, hΦu₂] at hFt; linarith [hu01.2]
  let ψ : ℝ → ℝ := fun u => if h : u ∈ Ioo (0 : ℝ) 1 then (hsurj u h).choose else u₁
  have hψ_prop : ∀ u ∈ Ioo (0 : ℝ) 1, ψ u ∈ Ioo u₁ u₂ ∧ Φ (ψ u) = u := fun u hu01 => by
    dsimp [ψ]; rw [dif_pos hu01]; exact (hsurj u hu01).choose_spec
  have hψ_left : ∀ t ∈ Ioo u₁ u₂, Φ t ∈ Ioo (0 : ℝ) 1 ∧ ψ (Φ t) = t := fun t ht => by
    have hFt := hΦ_Ioo t ht
    refine ⟨hFt, ?_⟩
    have ⟨hψt, hFψ⟩ := hψ_prop (Φ t) hFt
    exact hΦ_mono.injOn (Ioo_subset_Icc_self hψt) (Ioo_subset_Icc_self ht) hFψ
  have hΦ_deriv : ∀ t ∈ Ioo u₁ u₂, HasDerivAt Φ (V⁻¹ * φ t) t := by
    intro t ht
    have hcat : ContinuousAt φ t := hφ_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hd := intervalIntegral.integral_hasDerivAt_right (a := u₁) (b := t)
      hφ_int.intervalIntegrable (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hcat
    simpa [Φ] using hd.const_mul V⁻¹
  have hψ_contAt : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt ψ u := by
    intro u hu01
    obtain ⟨ht, hFt⟩ := hψ_prop u hu01
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    let ε' := min (ε / 2) (min (ψ u - u₁) (u₂ - ψ u) / 2)
    have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
    have hlo_mem : ψ u - ε' ∈ Ioo u₁ u₂ := ⟨by linarith [min_le_right (ε / 2) (min (ψ u - u₁) (u₂ - ψ u) / 2), min_le_left (ψ u - u₁) (u₂ - ψ u)], by linarith [ht.2]⟩
    have hhi_mem : ψ u + ε' ∈ Ioo u₁ u₂ := ⟨by linarith [ht.1], by linarith [min_le_right (ε / 2) (min (ψ u - u₁) (u₂ - ψ u) / 2), min_le_right (ψ u - u₁) (u₂ - ψ u)]⟩
    have hFlo : Φ (ψ u - ε') < u := by
      conv_rhs => rw [← hFt]
      exact hΦ_mono (Ioo_subset_Icc_self hlo_mem) (Ioo_subset_Icc_self ht) (by linarith)
    have hFhi : u < Φ (ψ u + ε') := by
      conv_lhs => rw [← hFt]
      exact hΦ_mono (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hhi_mem) (by linarith)
    let δ := min (u - Φ (ψ u - ε')) (Φ (ψ u + ε') - u)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hlo0 : 0 < Φ (ψ u - ε') := (hΦ_Ioo _ hlo_mem).1
    have hhi1 : Φ (ψ u + ε') < 1 := (hΦ_Ioo _ hhi_mem).2
    have hv_lo : Φ (ψ u - ε') < v := by linarith [(abs_lt.mp hv).1, min_le_left (u - Φ (ψ u - ε')) (Φ (ψ u + ε') - u)]
    have hv_hi : v < Φ (ψ u + ε') := by linarith [(abs_lt.mp hv).2, min_le_right (u - Φ (ψ u - ε')) (Φ (ψ u + ε') - u)]
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hlo0 hv_lo, lt_trans hv_hi hhi1⟩
    obtain ⟨hψv, hFv⟩ := hψ_prop v hv01
    have hlt1 : ψ u - ε' < ψ v := by
      by_contra hle; push Not at hle
      have := hΦ_mono.monotoneOn (Ioo_subset_Icc_self hψv) (Ioo_subset_Icc_self hlo_mem) hle
      linarith
    have hlt2 : ψ v < ψ u + ε' := by
      by_contra hle; push Not at hle
      have := hΦ_mono.monotoneOn (Ioo_subset_Icc_self hhi_mem) (Ioo_subset_Icc_self hψv) hle
      linarith
    have hε'le : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (V / φ (ψ u)) u := by
    intro u hu01
    obtain ⟨ht, hFt⟩ := hψ_prop u hu01
    have hdF := hΦ_deriv (ψ u) ht
    have hne : V⁻¹ * φ (ψ u) ≠ 0 := mul_ne_zero (inv_ne_zero hV.ne') (hφ_pos (ψ u) ht).ne'
    have hev : ∀ᶠ v in 𝓝 u, Φ (ψ v) = v := by
      filter_upwards [Ioo_mem_nhds hu01.1 hu01.2] with v hv
      exact (hψ_prop v hv).2
    have hd := hdF.of_local_left_inverse (hψ_contAt u hu01) hne hev
    have hinv : (V⁻¹ * φ (ψ u))⁻¹ = V / φ (ψ u) := by
      field_simp [hV.ne', (hφ_pos (ψ u) ht).ne']
    rwa [hinv] at hd
  exact ⟨Φ, ψ, fun _ => rfl, hΦ_mono, hΦ_deriv, hψ_prop, hψ_left, hψ_deriv,
    fun u hu => (hψ_contAt u hu).continuousWithinAt⟩

private lemma bm_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (hbmX : ∀ {U V : Set X}, IsCompact U → Convex ℝ U → (interior U).Nonempty →
      IsCompact V → Convex ℝ V → (interior V).Nonempty →
      Real.sqrt ((μ U).toReal * (μ V).toReal) ≤ (μ ((2⁻¹ : ℝ) • (U + V))).toReal)
    {A B : Set (ℝ × X)}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAi : (interior A).Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBi : (interior B).Nonempty) :
    let V_A := ((volume.prod μ) A).toReal
    let V_B := ((volume.prod μ) B).toReal
    let C := (2⁻¹ : ℝ) • (A + B)
    let V_C := ((volume.prod μ) C).toReal
    Real.sqrt (V_A * V_B) ≤ V_C ∧
    (B = -A → V_C = V_A →
      ∃ a₁ a₂ : ℝ, a₁ < a₂ ∧ Prod.fst '' A = Icc a₁ a₂ ∧
        (∫ p in A, p.1 ∂(volume.prod μ)) = ((a₁ + a₂) / 2) * V_A) := by
  classical
  intro V_A V_B C V_C
  obtain ⟨a₁, a₂, ha, hprojA⟩ := slice_interval hA hAc hAi
  obtain ⟨b₁, b₂, hb, hprojB⟩ := slice_interval hB hBc hBi
  have hCcomp : IsCompact C := (hA.add hB).image (continuous_const_smul (2⁻¹ : ℝ))
  have hCconv : Convex ℝ C := (hAc.add hBc).smul (2⁻¹ : ℝ)
  have hCint : (interior C).Nonempty := by
    obtain ⟨p, hp⟩ := hAi
    obtain ⟨q, hq⟩ := hBi
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp hq
    obtain ⟨r₁, hr₁, hb₁⟩ := hp
    obtain ⟨r₂, hr₂, hb₂⟩ := hq
    refine ⟨(2⁻¹ : ℝ) • (p + q), mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => ?_⟩)⟩
    have hzd : dist z ((2⁻¹ : ℝ) • (p + q)) < min r₁ r₂ := hz
    let d := z - (2⁻¹ : ℝ) • (p + q)
    have hdn : ‖d‖ < min r₁ r₂ := by simpa [d, dist_eq_norm] using hzd
    have hp' : p + d ∈ A := hb₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hdn (min_le_left _ _))
    have hq' : q + d ∈ B := hb₂ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hdn (min_le_right _ _))
    refine ⟨(p + d) + (q + d), Set.add_mem_add hp' hq', ?_⟩
    dsimp [d]
    rw [smul_add]
    have h2 : (2⁻¹ : ℝ) • (p + q) + (2⁻¹ : ℝ) • (p + q) = p + q := by
      rw [← add_smul]; norm_num
    module
  have hprojC : Prod.fst '' C = Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩, rfl⟩
      have hp1 : p.1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨p, hp, rfl⟩
      have hq1 : q.1 ∈ Icc b₁ b₂ := hprojB ▸ ⟨q, hq, rfl⟩
      change 2⁻¹ * (p.1 + q.1) ∈ Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
      exact ⟨by linarith [hp1.1, hq1.1], by linarith [hp1.2, hq1.2]⟩
    · intro z hz
      have hden : 0 < (a₂ - a₁) + (b₂ - b₁) := by linarith
      let t := (2 * z - (a₁ + b₁)) / ((a₂ - a₁) + (b₂ - b₁))
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hz.1]) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hz.2])
      have hxA : (1 - t) * a₁ + t * a₂ ∈ Prod.fst '' A := by
        rw [hprojA]; exact ⟨by nlinarith, by nlinarith⟩
      have hyB : (1 - t) * b₁ + t * b₂ ∈ Prod.fst '' B := by
        rw [hprojB]; exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨p, hp, hp1⟩ := hxA
      obtain ⟨q, hq, hq1⟩ := hyB
      refine ⟨(2⁻¹ : ℝ) • (p + q), ⟨p + q, Set.add_mem_add hp hq, rfl⟩, ?_⟩
      change 2⁻¹ * (p.1 + q.1) = z
      rw [hp1, hq1]
      have hsum : ((1 - t) * a₁ + t * a₂) + ((1 - t) * b₁ + t * b₂) =
          (a₁ + b₁) + t * ((a₂ - a₁) + (b₂ - b₁)) := by ring
      rw [hsum]; dsimp [t]; rw [div_mul_cancel₀ _ hden.ne']; ring
  let f : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' A)).toReal
  let g : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' B)).toReal
  let h : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' C)).toReal
  obtain ⟨hf_le, hf_sec, hf_cont⟩ := slice_section_props μ hA hAc hAi hprojA
  obtain ⟨hg_le, hg_sec, hg_cont⟩ := slice_section_props μ hB hBc hBi hprojB
  obtain ⟨hh_le, hh_sec, hh_cont⟩ := slice_section_props μ hCcomp hCconv hCint hprojC
  obtain ⟨hf_int, hVA_eq, hcentA⟩ := slice_fubini μ hA ha.le hprojA
  obtain ⟨hg_int, hVB_eq, _⟩ := slice_fubini μ hB hb.le hprojB
  obtain ⟨hh_int, hVC_eq, _⟩ := slice_fubini μ hCcomp (by linarith) hprojC
  have hVA_pos : 0 < V_A := by
    have hlt : (volume.prod μ) A < ∞ := hA.measure_lt_top
    have hpos : 0 < (volume.prod μ) A :=
      lt_of_lt_of_le (isOpen_interior.measure_pos (volume.prod μ) hAi) (measure_mono interior_subset)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hVB_pos : 0 < V_B := by
    have hlt : (volume.prod μ) B < ∞ := hB.measure_lt_top
    have hpos : 0 < (volume.prod μ) B :=
      lt_of_lt_of_le (isOpen_interior.measure_pos (volume.prod μ) hBi) (measure_mono interior_subset)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  obtain ⟨F, α, _, _, _, hα_prop, hα_left, hα_deriv, hα_cont⟩ :=
    bm_build_quantile ha hVA_pos hf_int hVA_eq (fun t ht => (hf_sec t ht).2.2.2) hf_cont
      (fun _ => ENNReal.toReal_nonneg)
      ⟨(μ (Prod.snd '' A)).toReal, fun t => ENNReal.toReal_mono (hA.image continuous_snd).measure_lt_top.ne (hf_le t)⟩
  obtain ⟨G, β, _, _, _, hβ_prop, hβ_left, hβ_deriv, hβ_cont⟩ :=
    bm_build_quantile hb hVB_pos hg_int hVB_eq (fun t ht => (hg_sec t ht).2.2.2) hg_cont
      (fun _ => ENNReal.toReal_nonneg)
      ⟨(μ (Prod.snd '' B)).toReal, fun t => ENNReal.toReal_mono (hB.image continuous_snd).measure_lt_top.ne (hg_le t)⟩
  let γ : ℝ → ℝ := fun u => (α u + β u) / 2
  let γ' : ℝ → ℝ := fun u => (V_A / f (α u) + V_B / g (β u)) / 2
  have hγ_mem : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ Ioo ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) := fun u hu => by
    have h1 := (hα_prop u hu).1
    have h2 := (hβ_prop u hu).1
    exact ⟨by dsimp [γ]; linarith [h1.1, h2.1], by dsimp [γ]; linarith [h1.2, h2.2]⟩
  have hγ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' u) u := fun u hu =>
    ((hα_deriv u hu).add (hβ_deriv u hu)).div_const 2
  have hγ'_cont : ContinuousOn γ' (Ioo (0 : ℝ) 1) := by
    have hfα : ContinuousOn (fun u => f (α u)) (Ioo (0 : ℝ) 1) :=
      hf_cont.comp hα_cont fun u hu => (hα_prop u hu).1
    have hgβ : ContinuousOn (fun u => g (β u)) (Ioo (0 : ℝ) 1) :=
      hg_cont.comp hβ_cont fun u hu => (hβ_prop u hu).1
    have h1 : ContinuousOn (fun u => V_A / f (α u)) (Ioo (0 : ℝ) 1) :=
      continuousOn_const.div hfα fun u hu => (hf_sec _ (hα_prop u hu).1).2.2.2.ne'
    have h2 : ContinuousOn (fun u => V_B / g (β u)) (Ioo (0 : ℝ) 1) :=
      continuousOn_const.div hgβ fun u hu => (hg_sec _ (hβ_prop u hu).1).2.2.2.ne'
    exact (h1.add h2).div_const 2
  have hslice_sub : ∀ u ∈ Ioo (0 : ℝ) 1,
      (2⁻¹ : ℝ) • (Prod.mk (α u) ⁻¹' A + Prod.mk (β u) ⁻¹' B) ⊆ Prod.mk (γ u) ⁻¹' C := by
    rintro u _ _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨(α u, x) + (β u, y), Set.add_mem_add hx hy, ?_⟩
    ext <;> simp [γ, div_eq_inv_mul]
  have hbm_u : ∀ u ∈ Ioo (0 : ℝ) 1, Real.sqrt (f (α u) * g (β u)) ≤ h (γ u) := by
    intro u hu
    have hAsec := hf_sec (α u) (hα_prop u hu).1
    have hBsec := hg_sec (β u) (hβ_prop u hu).1
    have h1 := hbmX hAsec.1 hAsec.2.1 hAsec.2.2.1 hBsec.1 hBsec.2.1 hBsec.2.2.1
    have h2 : (μ ((2⁻¹ : ℝ) • (Prod.mk (α u) ⁻¹' A + Prod.mk (β u) ⁻¹' B))).toReal ≤ h (γ u) :=
      ENNReal.toReal_mono (lt_of_le_of_lt (hh_le (γ u)) (hCcomp.image continuous_snd).measure_lt_top).ne
        (measure_mono (hslice_sub u hu))
    exact le_trans h1 h2
  have hamgm_u : ∀ u ∈ Ioo (0 : ℝ) 1, Real.sqrt (V_A * V_B) ≤ h (γ u) * γ' u := by
    intro u hu
    have hfpos : 0 < f (α u) := (hf_sec _ (hα_prop u hu).1).2.2.2
    have hgpos : 0 < g (β u) := (hg_sec _ (hβ_prop u hu).1).2.2.2
    have h1 := hbm_u u hu
    have h2 : Real.sqrt ((V_A / f (α u)) * (V_B / g (β u))) ≤ γ' u := by
      dsimp [γ']
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (V_A / f (α u) - V_B / g (β u))]
    have hprod : Real.sqrt (f (α u) * g (β u)) * Real.sqrt ((V_A / f (α u)) * (V_B / g (β u))) =
        Real.sqrt (V_A * V_B) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hfpos.ne', hgpos.ne']
    rw [← hprod]
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) h1)
  have hcov_eps : ∀ {ε : ℝ}, 0 < ε → ε < 2⁻¹ →
      (∫ u in ε..(1 - ε), h (γ u) * γ' u) ≤ V_C := by
    intro ε hε0 hε1
    have hsubI : uIcc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le (by linarith)]
      exact fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hch : (∫ u in ε..(1 - ε), h (γ u) * γ' u) = ∫ t in γ ε..γ (1 - ε), h t :=
      intervalIntegral.integral_comp_mul_deriv'
        (fun u hu => hγ_deriv u (hsubI hu))
        (hγ'_cont.mono hsubI)
        (hh_cont.mono (by rintro _ ⟨u, hu, rfl⟩; exact hγ_mem u (hsubI hu)))
    rw [hch]; dsimp [V_C]; rw [hVC_eq]
    have hγlo := hγ_mem ε ⟨hε0, by linarith⟩
    have hγhi := hγ_mem (1 - ε) ⟨by linarith, by linarith⟩
    have hγle : γ ε ≤ γ (1 - ε) := by
      have hmonoγ : MonotoneOn γ (Icc ε (1 - ε)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc ε (1 - ε))
          ((hα_cont.add hβ_cont).div_const 2 |>.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          (fun u hu => (hγ_deriv u (by have huI := interior_subset hu; exact ⟨by linarith [huI.1], by linarith [huI.2]⟩)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have huI := interior_subset hu
            have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [huI.1], by linarith [huI.2]⟩
            rw [(hγ_deriv u hu').deriv]
            have hfpos : 0 < f (α u) := (hf_sec _ (hα_prop u hu').1).2.2.2
            have hgpos : 0 < g (β u) := (hg_sec _ (hβ_prop u hu').1).2.2.2
            dsimp [γ']; positivity)
      exact hmonoγ (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    have hsplit : ∫ t in ((a₁ + b₁) / 2)..((a₂ + b₂) / 2), h t =
        (∫ t in ((a₁ + b₁) / 2)..(γ ε), h t) + (∫ t in (γ ε)..(γ (1 - ε)), h t) +
        (∫ t in (γ (1 - ε))..((a₂ + b₂) / 2), h t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hh_int.intervalIntegrable
          hh_int.intervalIntegrable,
        intervalIntegral.integral_add_adjacent_intervals hh_int.intervalIntegrable
          hh_int.intervalIntegrable]
    rw [hsplit]
    have hnn1 : 0 ≤ ∫ t in ((a₁ + b₁) / 2)..(γ ε), h t :=
      intervalIntegral.integral_nonneg hγlo.1.le fun _ _ => ENNReal.toReal_nonneg
    have hnn3 : 0 ≤ ∫ t in (γ (1 - ε))..((a₂ + b₂) / 2), h t :=
      intervalIntegral.integral_nonneg hγhi.2.le fun _ _ => ENNReal.toReal_nonneg
    linarith
  have hbm_main : Real.sqrt (V_A * V_B) ≤ V_C := by
    by_contra hlt
    push Not at hlt
    let gap := Real.sqrt (V_A * V_B) - V_C
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hsq : 0 < Real.sqrt (V_A * V_B) := Real.sqrt_pos.mpr (mul_pos hVA_pos hVB_pos)
    let ε := min (4⁻¹ : ℝ) (gap / (4 * Real.sqrt (V_A * V_B)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 2⁻¹ := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsubI : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcont_prod : ContinuousOn (fun u => h (γ u) * γ' u) (Icc ε (1 - ε)) :=
      ((hh_cont.comp (((hα_cont.add hβ_cont).div_const 2)) fun u hu => hγ_mem u hu).mul hγ'_cont).mono hsubI
    have hlb : (1 - 2 * ε) * Real.sqrt (V_A * V_B) ≤ ∫ u in ε..(1 - ε), h (γ u) * γ' u := by
      have hconst : ∫ _u in ε..(1 - ε), Real.sqrt (V_A * V_B) =
          (1 - 2 * ε) * Real.sqrt (V_A * V_B) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hcont_prod.intervalIntegrable_of_Icc (by linarith)) fun u hu => hamgm_u u (hsubI hu)
    have hub := hcov_eps hε0 hε1
    have h2ε : 2 * ε * Real.sqrt (V_A * V_B) ≤ gap / 2 := by
      have hle : ε ≤ gap / (4 * Real.sqrt (V_A * V_B)) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * Real.sqrt (V_A * V_B))
      have hcalc : gap / (4 * Real.sqrt (V_A * V_B)) * (2 * Real.sqrt (V_A * V_B)) = gap / 2 := by
        field_simp [hsq.ne']; ring
      linarith
    linarith
  refine ⟨hbm_main, ?_⟩
  intro hBneg hVC_eq_VA
  have hVB_eq_VA : V_B = V_A := by
    dsimp [V_B, V_A]
    rw [hBneg]
    have hneg_eq : (-A : Set (ℝ × X)) = (-1 : ℝ) • A := by ext p; simp
    rw [hneg_eq, Measure.addHaar_smul]
    simp
  have hsq_eq : Real.sqrt (V_A * V_B) = V_A := by
    rw [hVB_eq_VA, Real.sqrt_mul_self hVA_pos.le]
  have hpoint_eq : ∀ u ∈ Ioo (0 : ℝ) 1, h (γ u) * γ' u = V_A := by
    intro u₀ hu₀
    refine le_antisymm ?_ (hsq_eq ▸ hamgm_u u₀ hu₀)
    by_contra hgt
    push Not at hgt
    let η := (h (γ u₀) * γ' u₀ - V_A) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hgt)
    have hcont_at : ContinuousAt (fun u => h (γ u) * γ' u) u₀ :=
      ((hh_cont.comp (((hα_cont.add hβ_cont).div_const 2)) fun u hu => hγ_mem u hu).mul hγ'_cont).continuousAt
        (Ioo_mem_nhds hu₀.1 hu₀.2)
    have hev := hcont_at.eventually_mem (Ioi_mem_nhds (show V_A + η < h (γ u₀) * γ' u₀ by dsimp [η]; linarith))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    let δ := min (r / 2) (min u₀ (1 - u₀) / 2)
    have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (lt_min hu₀.1 (by linarith [hu₀.2])))
    have hlo0 : 0 < u₀ - δ := by
      linarith [min_le_right (r / 2) (min u₀ (1 - u₀) / 2), min_le_left u₀ (1 - u₀)]
    have hhi1 : u₀ + δ < 1 := by
      linarith [min_le_right (r / 2) (min u₀ (1 - u₀) / 2), min_le_right u₀ (1 - u₀)]
    let ε := min (min (u₀ - δ) (1 - (u₀ + δ)) / 2) (min (4⁻¹ : ℝ) (δ * η / (2 * V_A)))
    have hε0 : 0 < ε := lt_min (half_pos (lt_min hlo0 (by linarith)))
      (lt_min (by norm_num) (by positivity))
    have hε1 : ε < 2⁻¹ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    have hε_half : ε ≤ min (u₀ - δ) (1 - (u₀ + δ)) / 2 := min_le_left _ _
    have hεlo : ε ≤ u₀ - δ := by
      linarith [hε_half, min_le_left (u₀ - δ) (1 - (u₀ + δ)), hlo0]
    have hεhi : u₀ + δ ≤ 1 - ε := by
      linarith [hε_half, min_le_right (u₀ - δ) (1 - (u₀ + δ)), hhi1]
    have hsubI : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcont_all : ContinuousOn (fun u => h (γ u) * γ' u) (Icc ε (1 - ε)) :=
      ((hh_cont.comp (((hα_cont.add hβ_cont).div_const 2)) fun u hu => hγ_mem u hu).mul hγ'_cont).mono hsubI
    have hint_1 : IntervalIntegrable (fun u => h (γ u) * γ' u) volume ε (u₀ - δ) :=
      (hcont_all.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hεlo
    have hint_2 : IntervalIntegrable (fun u => h (γ u) * γ' u) volume (u₀ - δ) (u₀ + δ) :=
      (hcont_all.mono (Icc_subset_Icc hεlo hεhi)).intervalIntegrable_of_Icc (by linarith)
    have hint_3 : IntervalIntegrable (fun u => h (γ u) * γ' u) volume (u₀ + δ) (1 - ε) :=
      (hcont_all.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hεhi
    have hsplit : ∫ u in ε..(1 - ε), h (γ u) * γ' u =
        (∫ u in ε..(u₀ - δ), h (γ u) * γ' u) +
        (∫ u in (u₀ - δ)..(u₀ + δ), h (γ u) * γ' u) +
        (∫ u in (u₀ + δ)..(1 - ε), h (γ u) * γ' u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2,
        intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3]
    have hb1 : (u₀ - δ - ε) * V_A ≤ ∫ u in ε..(u₀ - δ), h (γ u) * γ' u := by
      have hc : ∫ _u in ε..(u₀ - δ), V_A = (u₀ - δ - ε) * V_A := by
        simp [intervalIntegral.integral_const]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hεlo intervalIntegrable_const hint_1
        fun u hu => hsq_eq ▸ hamgm_u u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb2 : (2 * δ) * (V_A + η) ≤ ∫ u in (u₀ - δ)..(u₀ + δ), h (γ u) * γ' u := by
      have hc : ∫ _u in (u₀ - δ)..(u₀ + δ), (V_A + η) = (2 * δ) * (V_A + η) := by
        simp [intervalIntegral.integral_const]; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_2
        fun u hu => (hball ?_).le
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb3 : (1 - ε - (u₀ + δ)) * V_A ≤ ∫ u in (u₀ + δ)..(1 - ε), h (γ u) * γ' u := by
      have hc : ∫ _u in (u₀ + δ)..(1 - ε), V_A = (1 - ε - (u₀ + δ)) * V_A := by
        simp [intervalIntegral.integral_const]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hεhi intervalIntegrable_const hint_3
        fun u hu => hsq_eq ▸ hamgm_u u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hub : (∫ u in ε..(1 - ε), h (γ u) * γ' u) ≤ V_A := hVC_eq_VA ▸ hcov_eps hε0 hε1
    have hε_small : 2 * ε * V_A ≤ δ * η := by
      have hle : ε ≤ δ * η / (2 * V_A) := le_trans (min_le_right _ _) (min_le_right _ _)
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * V_A)
      have hcalc : δ * η / (2 * V_A) * (2 * V_A) = δ * η := by field_simp [hVA_pos.ne']
      linarith
    have hsum_alg : (u₀ - δ - ε) * V_A + (2 * δ) * (V_A + η) + (1 - ε - (u₀ + δ)) * V_A =
        V_A - 2 * ε * V_A + 2 * (δ * η) := by ring
    have hδη : 0 < δ * η := mul_pos hδ hη
    linarith
  have hfg_eq : ∀ u ∈ Ioo (0 : ℝ) 1, f (α u) = g (β u) := by
    intro u hu
    have hfpos : 0 < f (α u) := (hf_sec _ (hα_prop u hu).1).2.2.2
    have hgpos : 0 < g (β u) := (hg_sec _ (hβ_prop u hu).1).2.2.2
    have hpe := hpoint_eq u hu
    have h1 := hbm_u u hu
    have h2 : V_A / Real.sqrt (f (α u) * g (β u)) ≤ γ' u := by
      have hsq' : Real.sqrt ((V_A / f (α u)) * (V_A / g (β u))) =
          V_A / Real.sqrt (f (α u) * g (β u)) := by
        rw [div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul_self hVA_pos.le]
      rw [← hsq']
      dsimp [γ']; rw [hVB_eq_VA, Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (V_A / f (α u) - V_A / g (β u))]
    have hγ'_eq : γ' u = V_A / Real.sqrt (f (α u) * g (β u)) := by
      apply le_antisymm _ h2
      by_contra hlt
      push Not at hlt
      have hmul : Real.sqrt (f (α u) * g (β u)) * (V_A / Real.sqrt (f (α u) * g (β u))) <
          h (γ u) * γ' u :=
        mul_lt_mul' h1 hlt (by positivity) (lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)) h1)
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne'] at hmul
      linarith
    have hsq_zero : (Real.sqrt (f (α u)) - Real.sqrt (g (β u))) ^ 2 = 0 := by
      have hEq : (V_A / f (α u) + V_A / g (β u)) / 2 = V_A / Real.sqrt (f (α u) * g (β u)) := by
        simpa [γ', hVB_eq_VA] using hγ'_eq
      have hEq2 : (1 / f (α u) + 1 / g (β u)) / 2 = 1 / Real.sqrt (f (α u) * g (β u)) := by
        have := congrArg (· / V_A) hEq
        field_simp [hVA_pos.ne', hfpos.ne', hgpos.ne',
          (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne'] at this ⊢
        linarith
      have h1 : (g (β u) + f (α u)) * Real.sqrt (f (α u) * g (β u)) = 2 * (f (α u) * g (β u)) := by
        have := hEq2
        field_simp [hfpos.ne', hgpos.ne', (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne'] at this
        linarith
      have hsq_prod : Real.sqrt (f (α u) * g (β u)) ^ 2 = f (α u) * g (β u) :=
        Real.sq_sqrt (mul_pos hfpos hgpos).le
      have h2 : (f (α u) + g (β u)) * Real.sqrt (f (α u) * g (β u)) =
          (2 * Real.sqrt (f (α u) * g (β u))) * Real.sqrt (f (α u) * g (β u)) := by
        linear_combination h1 - 2 * hsq_prod
      have h3 := mul_right_cancel₀ (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne' h2
      have hsr : Real.sqrt (f (α u) * g (β u)) = Real.sqrt (f (α u)) * Real.sqrt (g (β u)) :=
        Real.sqrt_mul hfpos.le _
      have hsqf : Real.sqrt (f (α u)) ^ 2 = f (α u) := Real.sq_sqrt hfpos.le
      have hsqg : Real.sqrt (g (β u)) ^ 2 = g (β u) := Real.sq_sqrt hgpos.le
      rw [hsr] at h3
      calc (Real.sqrt (f (α u)) - Real.sqrt (g (β u))) ^ 2
          = Real.sqrt (f (α u)) ^ 2 + Real.sqrt (g (β u)) ^ 2 -
            2 * (Real.sqrt (f (α u)) * Real.sqrt (g (β u))) := by ring
        _ = f (α u) + g (β u) - 2 * (Real.sqrt (f (α u)) * Real.sqrt (g (β u))) := by rw [hsqf, hsqg]
        _ = 0 := by linarith
    have hsr_eq : Real.sqrt (f (α u)) = Real.sqrt (g (β u)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    calc f (α u) = Real.sqrt (f (α u)) ^ 2 := (Real.sq_sqrt hfpos.le).symm
      _ = Real.sqrt (g (β u)) ^ 2 := by rw [hsr_eq]
      _ = g (β u) := Real.sq_sqrt hgpos.le
  have hconst_diff : ∃ c₀ : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, β u - α u = c₀ := by
    apply isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    · intro u hu
      exact ((hβ_deriv u hu).sub (hα_deriv u hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hd := (hβ_deriv u hu).sub (hα_deriv u hu)
      have hfun : (fun x => β x - α x) = β - α := rfl
      have hfg := hfg_eq u hu
      dsimp [f, g] at hfg
      rw [hfun, hd.deriv, hVB_eq_VA, hfg, sub_self]
      rfl
  obtain ⟨c₀, hc₀⟩ := hconst_diff
  have hb_eq : b₁ = -a₂ ∧ b₂ = -a₁ := by
    have hprojB' : Prod.fst '' B = Icc (-a₂) (-a₁) := by
      rw [hBneg]
      ext t
      simp only [mem_image, Set.mem_neg, mem_Icc]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hmem : (-p).1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨-p, hp, rfl⟩
        change -p.1 ∈ Icc a₁ a₂ at hmem
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      · intro ht
        have hmem : -t ∈ Prod.fst '' A := by rw [hprojA]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        obtain ⟨q, hq, hq1⟩ := hmem
        exact ⟨-q, by simpa using hq, by simp [hq1]⟩
    have hIcc : Icc b₁ b₂ = Icc (-a₂) (-a₁) := hprojB.symm.trans hprojB'
    have h1 : b₁ = -a₂ := by
      have ha1 : b₁ ∈ Icc (-a₂) (-a₁) := hIcc ▸ left_mem_Icc.mpr hb.le
      have ha2 : -a₂ ∈ Icc b₁ b₂ := hIcc.symm ▸ left_mem_Icc.mpr (by linarith)
      linarith [ha1.1, ha2.1]
    have h2 : b₂ = -a₁ := by
      have ha1 : b₂ ∈ Icc (-a₂) (-a₁) := hIcc ▸ right_mem_Icc.mpr hb.le
      have ha2 : -a₁ ∈ Icc b₁ b₂ := hIcc.symm ▸ right_mem_Icc.mpr (by linarith)
      linarith [ha1.2, ha2.2]
    exact ⟨h1, h2⟩
  have hc₀_val : c₀ = -(a₁ + a₂) := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      let ε := min ((a₂ - a₁) / 2) ((c₀ + a₁ + a₂) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      have hs : -a₂ + ε ∈ Ioo b₁ b₂ := by
        rw [hb_eq.1, hb_eq.2]
        exact ⟨by linarith, by linarith [min_le_left ((a₂ - a₁) / 2) ((c₀ + a₁ + a₂) / 2)]⟩
      have hv := (hβ_left (-a₂ + ε) hs).1
      have hβv := (hβ_left (-a₂ + ε) hs).2
      have hαv := (hα_prop (G (-a₂ + ε)) hv).1
      have hdiff := hc₀ (G (-a₂ + ε)) hv
      rw [hβv] at hdiff
      have hεle : ε ≤ (c₀ + a₁ + a₂) / 2 := min_le_right _ _
      linarith [hαv.1]
    · by_contra hlt; push Not at hlt
      let ε := min ((a₂ - a₁) / 2) ((-(a₁ + a₂) - c₀) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      have ht : a₁ + ε ∈ Ioo a₁ a₂ :=
        ⟨by linarith, by linarith [min_le_left ((a₂ - a₁) / 2) ((-(a₁ + a₂) - c₀) / 2)]⟩
      have hu := (hα_left (a₁ + ε) ht).1
      have hαu := (hα_left (a₁ + ε) ht).2
      have hβu := (hβ_prop (F (a₁ + ε)) hu).1
      have hdiff := hc₀ (F (a₁ + ε)) hu
      rw [hαu] at hdiff
      rw [hb_eq.1] at hβu
      have hεle : ε ≤ (-(a₁ + a₂) - c₀) / 2 := min_le_right _ _
      linarith [hβu.1]
  have hf_symm : ∀ t ∈ Ioo a₁ a₂, f t = f (a₁ + a₂ - t) := by
    intro t ht
    have ⟨hu, hαu⟩ := hα_left t ht
    have hdiff := hc₀ (F t) hu
    rw [hαu, hc₀_val] at hdiff
    have hβval : β (F t) = t - (a₁ + a₂) := by linarith
    have heq := hfg_eq (F t) hu
    rw [hαu, hβval] at heq
    have hg_neg : ∀ s, g s = f (-s) := by
      intro s
      dsimp [g, f]
      rw [hBneg]
      have hpre : Prod.mk s ⁻¹' (-A) = (-1 : ℝ) • (Prod.mk (-s) ⁻¹' A) := by
        ext x
        simp only [mem_preimage, Set.mem_neg, Set.mem_smul_set, neg_smul, one_smul]
        constructor
        · intro hx; exact ⟨-x, by change (-s, -x) ∈ A; exact hx, neg_neg x⟩
        · rintro ⟨y, hy, rfl⟩; change (-s, -(-y)) ∈ A; simpa using hy
      rw [hpre, Measure.addHaar_smul]
      simp
    rw [heq, hg_neg]
    congr 1; ring
  refine ⟨a₁, a₂, ha, hprojA, ?_⟩
  rw [hcentA]
  have hrefl : (∫ t in a₁..a₂, t * f t) = ∫ t in a₁..a₂, (a₁ + a₂ - t) * f t := by
    have h1 := intervalIntegral.integral_comp_sub_left (f := fun s => s * f s) (a := a₁) (b := a₂)
      (a₁ + a₂)
    have ha1 : a₁ + a₂ - a₂ = a₁ := by ring
    have ha2 : a₁ + a₂ - a₁ = a₂ := by ring
    rw [ha1, ha2] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr_ae ?_
    have hco : ∀ᵐ t ∂volume, t ∈ Ioo a₁ a₂ → (a₁ + a₂ - t) * f (a₁ + a₂ - t) = (a₁ + a₂ - t) * f t :=
      Eventually.of_forall fun t ht => by rw [← hf_symm t ht]
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc a₁ a₂ → t ∈ Ioo a₁ a₂ := by
      rw [uIoc_of_le ha.le]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a₂)] with t ht hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    filter_upwards [hae, hco] with t ht1 ht2 hmem
    exact ht2 (ht1 hmem)
  have htf_int : IntervalIntegrable (fun t => t * f t) volume a₁ a₂ :=
    hf_int.intervalIntegrable.continuousOn_mul continuousOn_id
  have hsub_eq : (∫ t in a₁..a₂, (a₁ + a₂ - t) * f t) =
      (a₁ + a₂) * (∫ t in a₁..a₂, f t) - ∫ t in a₁..a₂, t * f t := by
    have hrew : (fun t => (a₁ + a₂ - t) * f t) = (fun t => (a₁ + a₂) * f t - t * f t) := by
      ext t; ring
    rw [hrew, intervalIntegral.integral_sub (hf_int.intervalIntegrable.const_mul _) htf_int,
      intervalIntegral.integral_const_mul]
  rw [hsub_eq, ← hVA_eq] at hrefl
  linarith

private lemma bm_2d {A B : Set (ℝ × ℝ)}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAi : (interior A).Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBi : (interior B).Nonempty) :
    Real.sqrt (((volume.prod volume) A).toReal * ((volume.prod volume) B).toReal) ≤
      ((volume.prod volume) ((2⁻¹ : ℝ) • (A + B))).toReal :=
  (bm_step volume (fun hU hUc hUi hV hVc hVi => bm_1d hU hUc hUi hV hVc hVi)
    hA hAc hAi hB hBc hBi).1

private noncomputable def e3Lin : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × (ℝ × ℝ) :=
  { toFun := fun x => (x 0, (x 1, x 2))
    invFun := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
    map_add' := fun x y => by ext <;> rfl
    map_smul' := fun r x => by ext <;> rfl
    left_inv := fun x => by
      ext i; fin_cases i <;> rfl
    right_inv := fun ⟨a, b, c⟩ => rfl }

private lemma e3Lin_measurePreserving :
    MeasurePreserving e3Lin volume (volume.prod (volume.prod volume)) := by
  let m1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let m2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let m3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have hcomp : MeasurePreserving
      ((Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
      volume (volume.prod (volume.prod volume)) :=
    (m3.comp m2).comp m1
  have heq : ((Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm) = (e3Lin : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ)) := by
    funext x
    rfl
  rwa [heq] at hcomp

private lemma e3Lin_measurableEmbedding : MeasurableEmbedding (e3Lin : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ)) :=
  e3Lin.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

private lemma brunn_minkowski_3d_centSymm {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) (hint : (interior P).Nonempty)
    (hvol_le : volume ((2⁻¹ : ℝ) • (P + (-P))) ≤ volume P) :
    IsCentSymm P := by
  have hne : P.Nonempty := hint.mono interior_subset
  have hP_lt_top : volume P < ∞ := hcomp.measure_lt_top
  have hP_pos : 0 < (volume P).toReal :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_interior.measure_pos volume hint) (measure_mono interior_subset)).ne'
      hP_lt_top.ne
  let V := (volume P).toReal
  let c : EuclideanSpace ℝ (Fin 3) := V⁻¹ • ∫ x in P, x ∂volume
  rw [isCentSymm_iff_supportFn hcomp hconv hne]
  refine ⟨c, fun v => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  suffices hunit : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
      supportFn P u - ⟪u, c⟫ = supportFn P (-u) - ⟪-u, c⟫ by
    obtain ⟨u, hu, hv_eq, _⟩ := exists_unit_of_ne_zero hv0
    have hsup_smul : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)), 0 ≤ r →
        supportFn P (r • w) = r * supportFn P w := by
      intro r w hr
      obtain ⟨x, hxP, hx⟩ := supportFn_attained hcomp hne w
      apply le_antisymm
      · rw [supportFn_le_iff hcomp hne]
        intro y hy
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (inner_le_supportFn hcomp hy w) hr
      · rw [← hx, ← real_inner_smul_left]
        exact inner_le_supportFn hcomp hxP (r • w)
    have h1 := hunit u hu
    have h2 : ‖v‖ * (supportFn P u - ⟪u, c⟫) = ‖v‖ * (supportFn P (-u) - ⟪-u, c⟫) := by rw [h1]
    rw [hv_eq, hsup_smul ‖v‖ u hvn.le, ← smul_neg, hsup_smul ‖v‖ (-u) hvn.le,
      real_inner_smul_left, real_inner_smul_left]
    linarith
  intro u hu
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_with_first u hu
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := b.repr
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × (ℝ × ℝ) :=
    U.toContinuousLinearEquiv.trans e3Lin.toContinuousLinearEquiv
  let A : Set (ℝ × (ℝ × ℝ)) := L '' P
  have hLmp : MeasurePreserving L volume (volume.prod (volume.prod volume)) :=
    e3Lin_measurePreserving.comp U.measurePreserving
  have hLemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hAcomp : IsCompact A := hcomp.image L.continuous
  have hAconv : Convex ℝ A := hconv.linear_image L.toLinearMap
  have hAint : (interior A).Nonempty := by
    dsimp [A]
    change (interior (L.toHomeomorph '' P)).Nonempty
    rw [← L.toHomeomorph.image_interior]
    exact hint.image _
  have hvolA : (volume.prod (volume.prod volume)) A = volume P := by
    dsimp [A]
    rw [← hLmp.map_eq,
      Measure.map_apply hLmp.measurable (hLemb.measurableSet_image.mpr hcomp.isClosed.measurableSet),
      Set.preimage_image_eq P hLemb.injective]
  have hAC_eq : (2⁻¹ : ℝ) • (A + (-A)) = L '' ((2⁻¹ : ℝ) • (P + (-P))) := by
    ext z
    simp only [Set.mem_smul_set, Set.mem_add, Set.mem_neg, mem_image, A]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, w, ⟨y, hy, hyEq⟩, rfl⟩, rfl⟩
      have hw : w = L (-y) := by
        have h1 : -w = L y := hyEq.symm
        have h2 := congrArg Neg.neg h1
        simp only [neg_neg] at h2
        rw [h2, map_neg]
      refine ⟨(2⁻¹ : ℝ) • (x + (-y)), ⟨x + (-y), Set.add_mem_add hx (Set.neg_mem_neg.mpr hy), rfl⟩, ?_⟩
      rw [map_smul, map_add, hw]
    · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨L x + L y, ⟨L x, ⟨x, hx, rfl⟩, L y, ?_, rfl⟩, ?_⟩
      · exact ⟨-y, hy, by rw [map_neg]⟩
      · rw [map_smul, map_add]
  have hvolAC : (volume.prod (volume.prod volume)) ((2⁻¹ : ℝ) • (A + (-A))) =
      volume ((2⁻¹ : ℝ) • (P + (-P))) := by
    rw [hAC_eq]
    have hPsub_comp : IsCompact ((2⁻¹ : ℝ) • (P + (-P))) :=
      (hcomp.add hcomp.neg).image (continuous_const_smul (2⁻¹ : ℝ))
    rw [← hLmp.map_eq,
      Measure.map_apply hLmp.measurable (hLemb.measurableSet_image.mpr hPsub_comp.isClosed.measurableSet),
      Set.preimage_image_eq _ hLemb.injective]
  have hbm3 := bm_step (volume.prod volume)
    (fun hX hXc hXi hY hYc hYi => bm_2d hX hXc hXi hY hYc hYi)
    hAcomp hAconv hAint hAcomp.neg hAconv.neg (by rw [interior_neg_eq]; exact hAint.neg)
  have hvol_eq_real : ((volume.prod (volume.prod volume)) ((2⁻¹ : ℝ) • (A + (-A)))).toReal =
      ((volume.prod (volume.prod volume)) A).toReal := by
    apply le_antisymm
    · rw [hvolAC, hvolA]
      exact ENNReal.toReal_mono hP_lt_top.ne hvol_le
    · have h1 := hbm3.1
      have hnegA : (volume.prod (volume.prod volume)) (-A) =
          (volume.prod (volume.prod volume)) A := by
        have hneg_eq : -A = L '' (-P) := by
          ext z; simp only [A, Set.mem_neg, mem_image]
          constructor
          · rintro ⟨x, hx, hEq⟩
            exact ⟨-x, Set.neg_mem_neg.mpr hx, by rw [map_neg, hEq, neg_neg]⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨-x, Set.mem_neg.mp hx, by rw [map_neg]⟩
        calc (volume.prod (volume.prod volume)) (-A)
            = (volume.prod (volume.prod volume)) (L '' (-P)) := by rw [hneg_eq]
          _ = volume (-P) := by
              rw [← hLmp.map_eq,
                Measure.map_apply hLmp.measurable (hLemb.measurableSet_image.mpr hcomp.neg.isClosed.measurableSet),
                Set.preimage_image_eq _ hLemb.injective]
          _ = volume P := by
              have hnegP : -P = (-1 : ℝ) • P := by ext x; simp
              rw [hnegP, Measure.addHaar_smul]; simp
          _ = (volume.prod (volume.prod volume)) A := hvolA.symm
      rw [hnegA, Real.sqrt_mul_self ENNReal.toReal_nonneg] at h1
      exact h1
  obtain ⟨a₁, a₂, ha, hprojA, hcentA⟩ := hbm3.2 rfl hvol_eq_real
  have hLx_fst : ∀ x : EuclideanSpace ℝ (Fin 3), (L x).1 = ⟪u, x⟫ := fun x => by
    change (b.repr x) 0 = ⟪u, x⟫
    rw [b.repr_apply_apply, hb0]
  have ha₂_eq : a₂ = supportFn P u := by
    have hmax : ∀ x ∈ P, ⟪u, x⟫ ≤ a₂ := fun x hx => by
      have hmem : (L x).1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨L x, ⟨x, hx, rfl⟩, rfl⟩
      rw [hLx_fst] at hmem
      exact hmem.2
    obtain ⟨p, hpA, hp1⟩ : a₂ ∈ Prod.fst '' A := hprojA ▸ right_mem_Icc.mpr ha.le
    obtain ⟨x, hxP, rfl⟩ := hpA
    apply le_antisymm
    · rw [← hp1, hLx_fst]; exact inner_le_supportFn hcomp hxP u
    · exact (supportFn_le_iff hcomp hne u a₂).mpr hmax
  have ha₁_eq : -a₁ = supportFn P (-u) := by
    have hmax : ∀ x ∈ P, ⟪-u, x⟫ ≤ -a₁ := fun x hx => by
      have : (L x).1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨L x, ⟨x, hx, rfl⟩, rfl⟩
      rw [hLx_fst] at this
      rw [inner_neg_left]; linarith [this.1]
    obtain ⟨p, hpA, hp1⟩ : a₁ ∈ Prod.fst '' A := hprojA ▸ left_mem_Icc.mpr ha.le
    obtain ⟨x, hxP, rfl⟩ := hpA
    apply le_antisymm
    · have : ⟪-u, x⟫ = -a₁ := by rw [inner_neg_left, ← hLx_fst, hp1]
      rw [← this]; exact inner_le_supportFn hcomp hxP (-u)
    · exact (supportFn_le_iff hcomp hne (-u) (-a₁)).mpr hmax
  have hint_eq : (∫ p in A, p.1 ∂(volume.prod (volume.prod volume))) = ⟪u, ∫ x in P, x ∂volume⟫ := by
    have h1 : (∫ p in A, p.1 ∂(volume.prod (volume.prod volume))) = ∫ x in P, (L x).1 ∂volume :=
      hLmp.setIntegral_image_emb hLemb Prod.fst P
    rw [h1]
    simp_rw [hLx_fst]
    let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ u
    have hφ : ∀ x, φ x = ⟪u, x⟫ := fun _ => rfl
    simp_rw [← hφ]
    exact φ.integral_comp_comm (continuous_id.continuousOn.integrableOn_compact hcomp)
  rw [hint_eq, hvolA] at hcentA
  have huc : ⟪u, c⟫ = (a₁ + a₂) / 2 := by
    dsimp [c, V]
    rw [real_inner_smul_right, hcentA]
    field_simp [hP_pos.ne']
  rw [inner_neg_left]
  linarith [huc, ha₁_eq, ha₂_eq]

private lemma parallelohedron_isCentSymm {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsParallelohedron P) :
    IsCentSymm P := by
  obtain ⟨⟨S, rfl⟩, hint, b, hcov, hdisj⟩ := hP
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  obtain ⟨x₀, hx₀⟩ := hint
  let P₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => -x₀ + x) '' P
  have hP₀_comp : IsCompact P₀ := hcomp.image (continuous_const_add (-x₀))
  have hP₀_conv : Convex ℝ P₀ := convex_translate hconv (-x₀)
  have hP₀_int_eq : interior P₀ = (fun x => -x₀ + x) '' interior P :=
    interior_add_left_image (-x₀) P
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P₀ := by
    rw [hP₀_int_eq]
    exact ⟨x₀, hx₀, by abel⟩
  have hP₀_cov : ∀ x, ∃ v ∈ lattice b, x - v ∈ P₀ := fun x => by
    obtain ⟨v, hv, hxv⟩ := hcov (x + x₀)
    refine ⟨v, hv, x + x₀ - v, hxv, by abel⟩
  have hP₀_disj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior P₀) ((fun x => w + x) '' interior P₀) := by
    intro v hv w hw hvw
    rw [Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    rw [hP₀_int_eq] at hy₁ hy₂
    obtain ⟨a₁, ha₁, rfl⟩ := hy₁
    obtain ⟨a₂, ha₂, rfl⟩ := hy₂
    have hdis := hdisj v hv w hw hvw
    rw [Set.disjoint_left] at hdis
    refine hdis ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, ?_⟩
    have h := congrArg (· + x₀) hEq
    have h1 : w + (-x₀ + a₂) + x₀ = w + a₂ := by abel
    have h2 : v + (-x₀ + a₁) + x₀ = v + a₁ := by abel
    rw [h1, h2] at h
    exact h
  let L : AddSubgroup (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  haveI : Countable L := by
    have hinj : Function.Injective
        (fun v : L => fun i : Fin 3 => ⌊b.repr (v : EuclideanSpace ℝ (Fin 3)) i⌋) := by
      intro v₁ v₂ hEq
      apply Subtype.ext
      apply b.repr.injective
      ext i
      obtain ⟨z₁, hz₁⟩ := (b.mem_span_iff_repr_mem ℤ v₁.1).mp v₁.2 i
      obtain ⟨z₂, hz₂⟩ := (b.mem_span_iff_repr_mem ℤ v₂.1).mp v₂.2 i
      change (z₁ : ℝ) = b.repr v₁.1 i at hz₁
      change (z₂ : ℝ) = b.repr v₂.1 i at hz₂
      have hi : ⌊b.repr v₁.1 i⌋ = ⌊b.repr v₂.1 i⌋ := congrFun hEq i
      rw [← hz₁, ← hz₂, Int.floor_intCast, Int.floor_intCast] at hi
      rw [← hz₁, ← hz₂, hi]
    exact hinj.countable
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  -- Step 1: volume (ZSpan.fundamentalDomain b) ≤ volume P₀
  have hcov_vol : volume (ZSpan.fundamentalDomain b) ≤ volume P₀ := by
    have hsub : ZSpan.fundamentalDomain b ⊆ ⋃ v : L, ((v : EuclideanSpace ℝ (Fin 3)) +ᵥ P₀) ∩
        ZSpan.fundamentalDomain b := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := hP₀_cov x
      refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ⟨?_, hx⟩⟩
      exact ⟨x - v, hxv, by simp [vadd_eq_add]⟩
    calc volume (ZSpan.fundamentalDomain b)
        ≤ volume (⋃ v : L, ((v : EuclideanSpace ℝ (Fin 3)) +ᵥ P₀) ∩ ZSpan.fundamentalDomain b) :=
          measure_mono hsub
      _ ≤ ∑' v : L, volume (((v : EuclideanSpace ℝ (Fin 3)) +ᵥ P₀) ∩ ZSpan.fundamentalDomain b) :=
          measure_iUnion_le _
      _ = volume P₀ := (hfund.measure_eq_tsum P₀).symm
  -- Step 2: Minkowski on S_diff := interior P₀ - interior P₀
  let Sdiff : Set (EuclideanSpace ℝ (Fin 3)) := interior P₀ - interior P₀
  have hSdiff_symm : ∀ x ∈ Sdiff, -x ∈ Sdiff := by
    rintro _ ⟨a, ha, b', hb', rfl⟩
    exact ⟨b', hb', a, ha, by change b' - a = -(a - b'); abel⟩
  have hSdiff_conv : Convex ℝ Sdiff := hP₀_conv.interior.sub hP₀_conv.interior
  have hSdiff_no_lat : ∀ x : L, x ≠ 0 → ((x : L) : EuclideanSpace ℝ (Fin 3)) ∉ Sdiff := by
    intro v hv hmem
    obtain ⟨a, ha, c, hc, hEq⟩ := hmem
    have hne : (v : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0; exact hv (Subtype.ext h0)
    have hd := hP₀_disj (v : EuclideanSpace ℝ (Fin 3)) v.2 0 (Submodule.zero_mem _) hne
    rw [Set.disjoint_left] at hd
    have hEq' : a - c = (v : EuclideanSpace ℝ (Fin 3)) := hEq
    exact hd ⟨c, hc, by show (v : EuclideanSpace ℝ (Fin 3)) + c = a; rw [← hEq']; abel⟩ ⟨a, ha, by simp⟩
  have hSdiff_vol : volume Sdiff ≤ volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx0, hxmem⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSdiff_symm hSdiff_conv hgt
    exact hSdiff_no_lat x hx0 hxmem
  have hhalf_le : volume ((2⁻¹ : ℝ) • (P₀ + (-P₀))) ≤ volume (ZSpan.fundamentalDomain b) := by
    have hfor : ∀ r : ℝ, 0 < r → r < 1 →
        ENNReal.ofReal (r ^ 3) * volume ((2⁻¹ : ℝ) • (P₀ + (-P₀))) ≤
          volume (ZSpan.fundamentalDomain b) := by
      intro r hr0 hr1
      have hsub : r • ((2⁻¹ : ℝ) • (P₀ + (-P₀))) ⊆ (2⁻¹ : ℝ) • Sdiff := by
        rintro _ ⟨_, ⟨_, ⟨a, ha, w, hw, rfl⟩, rfl⟩, rfl⟩
        have hnw : -w ∈ P₀ := Set.mem_neg.mp hw
        refine ⟨r • a - r • (-w),
          ⟨r • a, smul_subset_interior_of_zero_mem hP₀_conv h0_mem hr0 hr1 ⟨a, ha, rfl⟩,
           r • (-w), smul_subset_interior_of_zero_mem hP₀_conv h0_mem hr0 hr1 ⟨-w, hnw, rfl⟩, rfl⟩, ?_⟩
        change (2⁻¹ : ℝ) • (r • a - r • (-w)) = r • (2⁻¹ : ℝ) • (a + w)
        rw [smul_neg, sub_neg_eq_add, ← smul_add, smul_comm]
      have h1 : volume (r • ((2⁻¹ : ℝ) • (P₀ + (-P₀)))) ≤ volume ((2⁻¹ : ℝ) • Sdiff) :=
        measure_mono hsub
      conv_lhs at h1 => rw [Measure.addHaar_smul_of_nonneg volume hr0.le]
      conv_rhs at h1 => rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
        rw [finrank_euclideanSpace, Fintype.card_fin]
      rw [hfr] at h1 hSdiff_vol
      have h2 : ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * volume Sdiff ≤ volume (ZSpan.fundamentalDomain b) := by
        calc ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * volume Sdiff
            ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * (volume (ZSpan.fundamentalDomain b) * 2 ^ 3) := by
              gcongr
          _ = volume (ZSpan.fundamentalDomain b) * (ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * 2 ^ 3) := by ring
          _ = volume (ZSpan.fundamentalDomain b) := by
              have hinv : ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * (2 : ℝ≥0∞) ^ 3 = 1 := by
                have h2eq : (2 : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((2 : ℝ) ^ 3) := by norm_num
                rw [h2eq, ← ENNReal.ofReal_mul (by positivity)]
                norm_num
              rw [hinv, mul_one]
      exact le_trans h1 h2
    have hlt_top : volume ((2⁻¹ : ℝ) • (P₀ + (-P₀))) < ∞ :=
      ((hP₀_comp.add hP₀_comp.neg).image (continuous_const_smul (2⁻¹ : ℝ))).measure_lt_top
    have hf_lt_top : volume (ZSpan.fundamentalDomain b) < ∞ :=
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
    rw [← ENNReal.toReal_le_toReal hlt_top.ne hf_lt_top.ne]
    have htend : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) ^ 3 *
        (volume ((2⁻¹ : ℝ) • (P₀ + (-P₀)))).toReal) atTop
        (𝓝 ((1 - (0 : ℝ)) ^ 3 * (volume ((2⁻¹ : ℝ) • (P₀ + (-P₀)))).toReal)) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((tendsto_const_nhds.sub h0).pow 3).mul_const _
    have hle_lim : (1 - (0 : ℝ)) ^ 3 * (volume ((2⁻¹ : ℝ) • (P₀ + (-P₀)))).toReal ≤
        (volume (ZSpan.fundamentalDomain b)).toReal := by
      refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
      have hn0 : (0 : ℝ) < 1 - ((n : ℝ) + 2)⁻¹ := by
        have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
        linarith
      have hn1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
        have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        linarith
      have hstep := ENNReal.toReal_mono hf_lt_top.ne (hfor _ hn0 hn1)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hn0.le 3)] at hstep
    simpa using hle_lim
  have hsymm0 : IsCentSymm P₀ :=
    brunn_minkowski_3d_centSymm hP₀_comp hP₀_conv ⟨0, h0_mem⟩ (le_trans hhalf_le hcov_vol)
  have hP_eq : P = (fun x => x₀ + x) '' P₀ := by
    ext x
    simp only [P₀, mem_image]
    constructor
    · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
  rw [hP_eq]
  exact isCentSymm_vadd hsymm0 x₀

/-! ### Section 4: General Peeling Lemma, 2D Edge Balance, and Facet Central Symmetry -/

private lemma mem_symm_segment_iff {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    x ∈ segment ℝ (-u) u ↔ ∃ t : ℝ, |t| ≤ 1 ∧ t • u = x := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b - a, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_smul, smul_neg]; abel
  · rintro ⟨t, ht, rfl⟩
    have h := abs_le.mp ht
    refine ⟨(1 - t) / 2, (1 + t) / 2, by linarith, by linarith, by ring, ?_⟩
    rw [smul_neg, ← sub_eq_neg_add, ← sub_smul]
    congr 1; ring

private lemma exposedFace_symm_segment_centSymm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    IsCentSymm (exposedFace (segment ℝ (-u) u) v) := by
  by_cases hpos : 0 < ⟪v, u⟫
  · have hEq : exposedFace (segment ℝ (-u) u) v = {u} := by
      ext x
      simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
        abs_of_pos hpos, mem_symm_segment_iff]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
        rw [real_inner_smul_right] at hinner
        have ht1 : t = 1 := by nlinarith
        rw [ht1, one_smul]
      · intro hx; rw [hx]
        exact ⟨⟨1, by norm_num, one_smul ℝ u⟩, rfl⟩
    rw [hEq, ← segment_same ℝ u]
    exact isCentSymm_segment u u
  · by_cases hneg : ⟪v, u⟫ < 0
    · have hEq : exposedFace (segment ℝ (-u) u) v = {-u} := by
        ext x
        simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
          abs_of_neg hneg, mem_symm_segment_iff]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
          rw [real_inner_smul_right] at hinner
          have ht1 : t = -1 := by nlinarith
          rw [ht1, neg_one_smul]
        · intro hx; rw [hx]
          exact ⟨⟨-1, by norm_num, neg_one_smul ℝ u⟩, by rw [inner_neg_right]⟩
      rw [hEq, ← segment_same ℝ (-u)]
      exact isCentSymm_segment (-u) (-u)
    · have hz : ⟪v, u⟫ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hEq : exposedFace (segment ℝ (-u) u) v = segment ℝ (-u) u := by
        ext x
        simp only [exposedFace, Set.mem_ofPred_eq, supportFn_symm_segment, hz, abs_zero]
        constructor
        · exact fun hx => hx.1
        · intro hx
          refine ⟨hx, ?_⟩
          obtain ⟨t, _, rfl⟩ := (mem_symm_segment_iff u x).mp hx
          rw [real_inner_smul_right, hz, mul_zero]
      rw [hEq]
      exact isCentSymm_segment (-u) u

private lemma extremePoints_segment_endpoints {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    a ∈ (segment ℝ a b).extremePoints ℝ ∧ b ∈ (segment ℝ a b).extremePoints ℝ := by
  have hleft : ∀ x y : EuclideanSpace ℝ (Fin d), x ∈ (segment ℝ x y).extremePoints ℝ := by
    intro x y
    rw [mem_extremePoints_iff_forall_segment]
    refine ⟨left_mem_segment ℝ x y, fun p hp q hq hseg => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      rw [segment_same] at hp hq
      exact Or.inl hp
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (segment_eq_image' ℝ x y).subset hp
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image' ℝ x y).subset hq
    obtain ⟨u, v, hu, hv, huv, hEq⟩ := hseg
    have hcomb : u • (x + s • (y - x)) + v • (x + t • (y - x)) =
        x + (u * s + v * t) • (y - x) := by
      have hx1 : (u + v) • x = x := by rw [huv, one_smul]
      rw [smul_add, smul_add, smul_smul, smul_smul]
      calc u • x + (u * s) • (y - x) + (v • x + (v * t) • (y - x))
          = (u + v) • x + (u * s + v * t) • (y - x) := by rw [add_smul, add_smul]; abel
        _ = x + (u * s + v * t) • (y - x) := by rw [hx1]
    rw [hcomb] at hEq
    have hzero : (u * s + v * t) • (y - x) = 0 := by
      have := congrArg (fun z => z - x) hEq
      simpa using this
    have hcoeff : u * s + v * t = 0 :=
      (smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (Ne.symm hxy))
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      have ht0' : t = 0 := by nlinarith
      exact Or.inr (by simp [ht0'])
    · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hs0' : s = 0 := by nlinarith
      exact Or.inl (by simp [hs0'])
  exact ⟨hleft a b, by rw [segment_symm]; exact hleft b a⟩

private lemma extremePoints_convexHull_subset_finset {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) :=
  extremePoints_convexHull_subset

private lemma image_extremePoints_add_left {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    ((fun x => a + x) '' K).extremePoints ℝ = (fun x => a + x) '' K.extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, a + x = y := ⟨-a + y, by abel⟩
  simp only [mem_extremePoints_iff_forall_segment, mem_image, add_right_inj, exists_eq_right]
  constructor
  · rintro ⟨hxK, h⟩
    refine ⟨hxK, fun p hp q hq hseg => ?_⟩
    have hseg' : a + x ∈ segment ℝ (a + p) (a + q) := by
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      refine ⟨r₁, r₂, hr₁, hr₂, hr12, ?_⟩
      have ha1 : (r₁ + r₂) • a = a := by rw [hr12, one_smul]
      rw [smul_add, smul_add]
      calc r₁ • a + r₁ • p + (r₂ • a + r₂ • q)
          = (r₁ + r₂) • a + (r₁ • p + r₂ • q) := by rw [add_smul]; abel
        _ = a + x := by rw [ha1, hEq]
    rcases h (a + p) ⟨p, hp, rfl⟩ (a + q) ⟨q, hq, rfl⟩ hseg' with h1 | h2
    · exact Or.inl (add_left_cancel h1)
    · exact Or.inr (add_left_cancel h2)
  · rintro ⟨hxK, h⟩
    refine ⟨hxK, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hseg
    have hseg' : x ∈ segment ℝ p q := by
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      refine ⟨r₁, r₂, hr₁, hr₂, hr12, ?_⟩
      have ha1 : (r₁ + r₂) • a = a := by rw [hr12, one_smul]
      have hcomb : r₁ • (a + p) + r₂ • (a + q) = a + (r₁ • p + r₂ • q) := by
        rw [smul_add, smul_add]
        calc r₁ • a + r₁ • p + (r₂ • a + r₂ • q)
            = (r₁ + r₂) • a + (r₁ • p + r₂ • q) := by rw [add_smul]; abel
          _ = a + (r₁ • p + r₂ • q) := by rw [ha1]
      rw [hcomb] at hEq
      exact add_left_cancel hEq
    rcases h p hp q hq hseg' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- General segment peeling lemma (works in any dimension d). -/
private lemma peel_segment {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0)
    (hsum : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
      {x | x + u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ∧ x - u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))} +
      segment ℝ (-u) u)
    (hface : ∃ v x', ⟪v, u⟫ = 0 ∧
      exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) v = segment ℝ (x' - u) (x' + u)) :
    let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
    let K' := {x | x + u ∈ K ∧ x - u ∈ K}
    IsCompact K' ∧ Convex ℝ K' ∧ K'.Nonempty ∧
    (∃ S' : Finset (EuclideanSpace ℝ (Fin d)), K' = convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d)))) ∧
    ((K'.extremePoints ℝ).Finite ∧ (K.extremePoints ℝ).Finite ∧
      ∀ (h1 : (K'.extremePoints ℝ).Finite) (h2 : (K.extremePoints ℝ).Finite),
        h1.toFinset.card < h2.toFinset.card) := by
  classical
  intro K K'
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hK'closed : IsClosed K' :=
    (hKcomp.isClosed.preimage (continuous_id.add continuous_const)).inter
      (hKcomp.isClosed.preimage (continuous_id.sub continuous_const))
  have hK'sub : K' ⊆ (fun y => y - u) '' K := fun x hx => ⟨x + u, hx.1, by abel⟩
  have hK'comp : IsCompact K' :=
    (hKcomp.image (continuous_id.sub continuous_const)).of_isClosed_subset hK'closed hK'sub
  have hK'conv : Convex ℝ K' := fun a ha b hb s t hs ht hst => by
    have h1 : (s • a + t • b) + u = s • (a + u) + t • (b + u) := by
      have hu1 : (s + t) • u = u := by rw [hst, one_smul]
      rw [smul_add, smul_add]
      calc s • a + t • b + u = s • a + t • b + (s + t) • u := by rw [hu1]
        _ = s • a + s • u + (t • b + t • u) := by rw [add_smul]; abel
    have h2 : (s • a + t • b) - u = s • (a - u) + t • (b - u) := by
      have hu1 : (s + t) • u = u := by rw [hst, one_smul]
      rw [smul_sub, smul_sub]
      calc s • a + t • b - u = s • a + t • b - (s + t) • u := by rw [hu1]
        _ = s • a - s • u + (t • b - t • u) := by rw [add_smul]; abel
    exact ⟨h1 ▸ hKconv ha.1 hb.1 hs ht hst, h2 ▸ hKconv ha.2 hb.2 hs ht hst⟩
  obtain ⟨v₀, x₀', hv₀u, hFv₀⟩ := hface
  have hx₀'mem : x₀' ∈ K' := by
    have h1 : x₀' + u ∈ K := (hFv₀ ▸ right_mem_segment ℝ (x₀' - u) (x₀' + u)).1
    have h2 : x₀' - u ∈ K := (hFv₀ ▸ left_mem_segment ℝ (x₀' - u) (x₀' + u)).1
    exact ⟨h1, h2⟩
  have hK'ne : K'.Nonempty := ⟨x₀', hx₀'mem⟩
  have hKext_fin : (K.extremePoints ℝ).Finite :=
    S.finite_toSet.subset (extremePoints_convexHull_subset_finset S)
  have hsumK : K = K' + segment ℝ (-u) u := hsum
  -- Every extreme point of K' lifts to an extreme point of K at +u or -u
  have hlift : ∀ y' ∈ K'.extremePoints ℝ,
      y' + u ∈ K.extremePoints ℝ ∨ y' - u ∈ K.extremePoints ℝ := by
    intro y' hy'
    by_contra hneither
    push Not at hneither
    have hpos_shift : ∃ δ₁ : ℝ, 0 < δ₁ ∧ y' + δ₁ • u ∈ K' := by
      have hnot := hneither.1
      rw [mem_extremePoints_iff_forall_segment] at hnot
      push Not at hnot
      obtain ⟨z₁, hz₁, z₂, hz₂, hseg, hne1, hne2⟩ := hnot hy'.1.1
      rw [hsumK] at hz₁ hz₂
      obtain ⟨a₁, ha₁, w₁, hw₁, rfl⟩ := hz₁
      obtain ⟨a₂, ha₂, w₂, hw₂, rfl⟩ := hz₂
      obtain ⟨t₁, ht₁, rfl⟩ := (mem_symm_segment_iff u w₁).mp hw₁
      obtain ⟨t₂, ht₂, rfl⟩ := (mem_symm_segment_iff u w₂).mp hw₂
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      have hr₁pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h => by
        subst h
        have hr₂1 : r₂ = 1 := by linarith
        subst hr₂1
        simp only [zero_smul, one_smul, zero_add] at hEq
        exact hne2 hEq
      have hr₂pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h => by
        subst h
        have hr₁1 : r₁ = 1 := by linarith
        subst hr₁1
        simp only [zero_smul, one_smul, add_zero] at hEq
        exact hne1 hEq
      have ht₁le : t₁ ≤ 1 := (abs_le.mp ht₁).2
      have ht₂le : t₂ ≤ 1 := (abs_le.mp ht₂).2
      let t := r₁ * t₁ + r₂ * t₂
      have htle : t ≤ 1 := by dsimp [t]; nlinarith
      have hlt : t < 1 := lt_of_le_of_ne htle fun ht1 => by
        have ht₁1 : t₁ = 1 := by dsimp [t] at ht1; nlinarith
        have ht₂1 : t₂ = 1 := by dsimp [t] at ht1; nlinarith
        subst ht₁1 ht₂1
        have haEq : r₁ • a₁ + r₂ • a₂ = y' := by
          have h : r₁ • (a₁ + (1 : ℝ) • u) + r₂ • (a₂ + (1 : ℝ) • u) =
              (r₁ • a₁ + r₂ • a₂) + u := by
            have hu1 : (r₁ + r₂) • u = u := by rw [hr12, one_smul]
            rw [one_smul, smul_add, smul_add]
            calc r₁ • a₁ + r₁ • u + (r₂ • a₂ + r₂ • u)
                = r₁ • a₁ + r₂ • a₂ + (r₁ + r₂) • u := by rw [add_smul]; abel
              _ = r₁ • a₁ + r₂ • a₂ + u := by rw [hu1]
          rw [h] at hEq
          exact add_right_cancel hEq
        rcases (mem_extremePoints_iff_forall_segment.mp hy').2 a₁ ha₁ a₂ ha₂
            ⟨r₁, r₂, hr₁, hr₂, hr12, haEq⟩ with h1 | h2
        · exact hne1 (by rw [h1, one_smul])
        · exact hne2 (by rw [h2, one_smul])
      refine ⟨1 - t, sub_pos.mpr hlt, ?_⟩
      have heq_y : y' + (1 - t) • u = r₁ • a₁ + r₂ • a₂ := by
        have h : r₁ • (a₁ + t₁ • u) + r₂ • (a₂ + t₂ • u) =
            (r₁ • a₁ + r₂ • a₂) + t • u := by
          dsimp [t]; rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]; abel
        rw [h] at hEq
        rw [sub_smul, one_smul]
        calc y' + (u - t • u) = (y' + u) - t • u := by abel
          _ = ((r₁ • a₁ + r₂ • a₂) + t • u) - t • u := by rw [← hEq]
          _ = r₁ • a₁ + r₂ • a₂ := by abel
      rw [heq_y]
      exact hK'conv ha₁ ha₂ hr₁ hr₂ hr12
    have hneg_shift : ∃ δ₂ : ℝ, 0 < δ₂ ∧ y' - δ₂ • u ∈ K' := by
      have hnot := hneither.2
      rw [mem_extremePoints_iff_forall_segment] at hnot
      push Not at hnot
      obtain ⟨z₁, hz₁, z₂, hz₂, hseg, hne1, hne2⟩ := hnot hy'.1.2
      rw [hsumK] at hz₁ hz₂
      obtain ⟨a₁, ha₁, w₁, hw₁, rfl⟩ := hz₁
      obtain ⟨a₂, ha₂, w₂, hw₂, rfl⟩ := hz₂
      obtain ⟨t₁, ht₁, rfl⟩ := (mem_symm_segment_iff u w₁).mp hw₁
      obtain ⟨t₂, ht₂, rfl⟩ := (mem_symm_segment_iff u w₂).mp hw₂
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      have hr₁pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h => by
        subst h
        have hr₂1 : r₂ = 1 := by linarith
        subst hr₂1
        simp only [zero_smul, one_smul, zero_add] at hEq
        exact hne2 hEq
      have hr₂pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h => by
        subst h
        have hr₁1 : r₁ = 1 := by linarith
        subst hr₁1
        simp only [zero_smul, one_smul, add_zero] at hEq
        exact hne1 hEq
      have ht₁ge : -1 ≤ t₁ := (abs_le.mp ht₁).1
      have ht₂ge : -1 ≤ t₂ := (abs_le.mp ht₂).1
      let t := r₁ * t₁ + r₂ * t₂
      have htge : -1 ≤ t := by dsimp [t]; nlinarith
      have hgt : -1 < t := lt_of_le_of_ne htge fun ht1 => by
        have ht₁1 : t₁ = -1 := by dsimp [t] at ht1; nlinarith
        have ht₂1 : t₂ = -1 := by dsimp [t] at ht1; nlinarith
        subst ht₁1 ht₂1
        have haEq : r₁ • a₁ + r₂ • a₂ = y' := by
          have h : r₁ • (a₁ + (-1 : ℝ) • u) + r₂ • (a₂ + (-1 : ℝ) • u) =
              (r₁ • a₁ + r₂ • a₂) - u := by
            have hu1 : (r₁ + r₂) • u = u := by rw [hr12, one_smul]
            rw [neg_one_smul, smul_add, smul_add, smul_neg, smul_neg]
            calc r₁ • a₁ + -(r₁ • u) + (r₂ • a₂ + -(r₂ • u))
                = r₁ • a₁ + r₂ • a₂ - (r₁ + r₂) • u := by rw [add_smul]; abel
              _ = r₁ • a₁ + r₂ • a₂ - u := by rw [hu1]
          rw [h] at hEq
          exact sub_left_inj.mp hEq
        rcases (mem_extremePoints_iff_forall_segment.mp hy').2 a₁ ha₁ a₂ ha₂
            ⟨r₁, r₂, hr₁, hr₂, hr12, haEq⟩ with h1 | h2
        · exact hne1 (by rw [h1, neg_one_smul, sub_eq_add_neg])
        · exact hne2 (by rw [h2, neg_one_smul, sub_eq_add_neg])
      refine ⟨1 + t, by linarith, ?_⟩
      have heq_y : y' - (1 + t) • u = r₁ • a₁ + r₂ • a₂ := by
        have h : r₁ • (a₁ + t₁ • u) + r₂ • (a₂ + t₂ • u) =
            (r₁ • a₁ + r₂ • a₂) + t • u := by
          dsimp [t]; rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]; abel
        rw [h] at hEq
        rw [add_smul, one_smul]
        calc y' - (u + t • u) = (y' - u) - t • u := by abel
          _ = ((r₁ • a₁ + r₂ • a₂) + t • u) - t • u := by rw [← hEq]
          _ = r₁ • a₁ + r₂ • a₂ := by abel
      rw [heq_y]
      exact hK'conv ha₁ ha₂ hr₁ hr₂ hr12
    obtain ⟨δ₁, hδ₁, hp1⟩ := hpos_shift
    obtain ⟨δ₂, hδ₂, hp2⟩ := hneg_shift
    have hden : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
    have hseg : y' ∈ segment ℝ (y' + δ₁ • u) (y' - δ₂ • u) := by
      refine ⟨δ₂ / (δ₁ + δ₂), δ₁ / (δ₁ + δ₂), by positivity, by positivity,
        by field_simp [hden.ne']; ring, ?_⟩
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have h1 : (δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂)) • y' = y' := by
        have : δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂) = 1 := by field_simp [hden.ne']; ring
        rw [this, one_smul]
      have h2 : δ₂ / (δ₁ + δ₂) * δ₁ = δ₁ / (δ₁ + δ₂) * δ₂ := by ring
      calc (δ₂ / (δ₁ + δ₂)) • y' + (δ₂ / (δ₁ + δ₂) * δ₁) • u +
            ((δ₁ / (δ₁ + δ₂)) • y' - (δ₁ / (δ₁ + δ₂) * δ₂) • u)
          = (δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂)) • y' := by rw [add_smul, h2]; abel
        _ = y' := h1
    rcases (mem_extremePoints_iff_forall_segment.mp hy').2 _ hp1 _ hp2 hseg with h1 | h2
    · exact hu ((smul_eq_zero.mp (add_eq_left.mp h1)).resolve_left hδ₁.ne')
    · exact hu ((smul_eq_zero.mp (sub_eq_self.mp h2)).resolve_left hδ₂.ne')
  -- Uniqueness: no z ∈ ext K can be both y₁ + u and y₂ - u
  have hunique : ∀ y₁ ∈ K', ∀ y₂ ∈ K', y₁ + u = y₂ - u → y₁ + u ∉ K.extremePoints ℝ := by
    intro y₁ hy₁ y₂ hy₂ hEq hext
    have h1 : y₁ - u ∈ K := hy₁.2
    have h2 : y₂ + u ∈ K := hy₂.1
    have hmid : midpoint ℝ (y₁ - u) (y₂ + u) = y₁ + u := by
      rw [midpoint_eq_smul_add]
      have hsum2 : (y₁ - u) + (y₂ + u) = (2 : ℝ) • (y₁ + u) := by
        have hy₂eq : y₂ = y₁ + (2 : ℝ) • u := by
          have := congrArg (· + u) hEq
          simp only [sub_add_cancel] at this
          rw [← this, two_smul]; abel
        rw [hy₂eq, two_smul, two_smul]; abel
      rw [hsum2, smul_smul]; norm_num
    have hseg_mid : y₁ + u ∈ segment ℝ (y₁ - u) (y₂ + u) := by
      have hm' := midpoint_mem_segment (𝕜 := ℝ) (y₁ - u) (y₂ + u)
      rwa [hmid] at hm'
    rcases (mem_extremePoints_iff_forall_segment.mp hext).2 _ h1 _ h2 hseg_mid with h | h
    · have : (2 : ℝ) • u = 0 := by
        have := congrArg (fun z => z - y₁ + u) h
        have h' : y₁ - u - y₁ + u = 0 := by abel
        have h'' : y₁ + u - y₁ + u = (2 : ℝ) • u := by rw [two_smul]; abel
        rw [h', h''] at this
        exact this.symm
      exact hu ((smul_eq_zero.mp this).resolve_left two_ne_zero)
    · have : (2 : ℝ) • u = 0 := by
        rw [hEq] at h
        have := congrArg (fun z => z - y₂ + u) h
        have h' : y₂ + u - y₂ + u = (2 : ℝ) • u := by rw [two_smul]; abel
        have h'' : y₂ - u - y₂ + u = 0 := by abel
        rw [h', h''] at this
        exact this
      exact hu ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  have hK'ext_fin : (K'.extremePoints ℝ).Finite := by
    have hsub : K'.extremePoints ℝ ⊆
        ((fun z => z - u) '' K.extremePoints ℝ) ∪ ((fun z => z + u) '' K.extremePoints ℝ) := by
      intro y' hy'
      rcases hlift y' hy' with h1 | h2
      · exact Or.inl ⟨y' + u, h1, by abel⟩
      · exact Or.inr ⟨y' - u, h2, by abel⟩
    exact ((hKext_fin.image _).union (hKext_fin.image _)).subset hsub
  have hK'poly : ∃ S' : Finset (EuclideanSpace ℝ (Fin d)), K' = convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨hK'ext_fin.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    have hcl := closure_convexHull_extremePoints hK'comp hK'conv
    rw [hK'ext_fin.isClosed_convexHull ℝ |>.closure_eq] at hcl
    exact hcl.symm
  refine ⟨hK'comp, hK'conv, hK'ne, hK'poly, hK'ext_fin, hKext_fin, fun h1 h2 => ?_⟩
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y' => if y' + u ∈ K.extremePoints ℝ then y' + u else y' - u
  have hf_maps : ∀ y' ∈ h1.toFinset, f y' ∈ h2.toFinset := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy' ⊢
    dsimp [f]
    split_ifs with h
    · exact h
    · exact (hlift y' hy').resolve_left h
  have hf_inj : Set.InjOn f (h1.toFinset : Set (EuclideanSpace ℝ (Fin d))) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hy₁ hy₂
    dsimp [f] at hEq
    split_ifs at hEq with h1' h2' h2'
    · exact add_right_cancel hEq
    · exact absurd h1' (hunique y₁ hy₁.1 y₂ hy₂.1 hEq)
    · exact absurd h2' (hunique y₂ hy₂.1 y₁ hy₁.1 hEq.symm)
    · exact sub_left_inj.mp hEq
  have hx₀p_ext : x₀' + u ∈ K.extremePoints ℝ :=
    exposedFace_extremePoints_subset hKcomp v₀ (hFv₀ ▸ (extremePoints_segment_endpoints (x₀' - u) (x₀' + u)).2)
  have hx₀m_ext : x₀' - u ∈ K.extremePoints ℝ :=
    exposedFace_extremePoints_subset hKcomp v₀ (hFv₀ ▸ (extremePoints_segment_endpoints (x₀' - u) (x₀' + u)).1)
  have hx₀m_not_img : x₀' - u ∉ h1.toFinset.image f := by
    intro hmem
    obtain ⟨y', hy', hfEq⟩ := Finset.mem_image.mp hmem
    rw [Set.Finite.mem_toFinset] at hy'
    dsimp [f] at hfEq
    split_ifs at hfEq with h
    · exact hunique y' hy'.1 x₀' hx₀'mem hfEq (hfEq ▸ hx₀m_ext)
    · have hyx : y' = x₀' := sub_left_inj.mp hfEq
      subst hyx
      exact h hx₀p_ext
  have hsub_fin : h1.toFinset.image f ⊂ h2.toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_iff.mpr hf_maps, fun heq => ?_⟩
    exact hx₀m_not_img (heq ▸ (Set.Finite.mem_toFinset h2).mpr hx₀m_ext)
  rw [← Finset.card_image_of_injOn hf_inj]
  exact Finset.card_lt_card hsub_fin

private lemma convex_compact_line_eq_segment {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact A) (hconv : Convex ℝ A)
    (hne : A.Nonempty) {p e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (hsub : ∀ x ∈ A, ∃ t : ℝ, x = p + t • e) :
    ∃ a b : ℝ, a ≤ b ∧ A = segment ℝ (p + a • e) (p + b • e) ∧ Metric.diam A = b - a := by
  let I : Set ℝ := {t | p + t • e ∈ A}
  have hIeq : (fun x => ⟪e, x - p⟫) '' A = I := by
    ext t
    simp only [mem_image, I, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := hsub x hx
      have hs : ⟪e, p + s • e - p⟫ = s := by
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
        ring
      rwa [hs]
    · intro ht
      refine ⟨p + t • e, ht, ?_⟩
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
  have hIcomp : IsCompact I := by
    rw [← hIeq]
    exact hcomp.image (continuous_const.inner (continuous_id.sub continuous_const))
  have hIne : I.Nonempty := by
    rw [← hIeq]; exact hne.image _
  have hIconv : Convex ℝ I := fun t₁ ht₁ t₂ ht₂ u v hu hv huv => by
    show p + (u * t₁ + v * t₂) • e ∈ A
    have hm := hconv ht₁ ht₂ hu hv huv
    have hp1 : (u + v) • p = p := by rw [huv, one_smul]
    have heq : u • (p + t₁ • e) + v • (p + t₂ • e) = p + (u * t₁ + v * t₂) • e := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
      calc u • p + (u * t₁) • e + (v • p + (v * t₂) • e)
          = (u + v) • p + ((u * t₁) • e + (v * t₂) • e) := by rw [add_smul]; abel
        _ = p + ((u * t₁) • e + (v * t₂) • e) := by rw [hp1]
    rwa [heq] at hm
  obtain ⟨a, haI, hmin⟩ := hIcomp.exists_isMinOn hIne continuousOn_id
  obtain ⟨b, hbI, hmax⟩ := hIcomp.exists_isMaxOn hIne continuousOn_id
  have hab : a ≤ b := hmin hbI
  have hI_Icc : I = Icc a b :=
    Subset.antisymm (fun t ht => ⟨hmin ht, hmax ht⟩)
      (fun t ht => hIconv.ordConnected.out haI hbI ht)
  have hAeq : A = segment ℝ (p + a • e) (p + b • e) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, rfl⟩ := hsub x hx
      have ht : t ∈ Icc a b := hI_Icc ▸ hx
      by_cases hEq : a = b
      · have hta : t = a := le_antisymm (hEq ▸ ht.2) ht.1
        rw [hta, hEq]; exact left_mem_segment ℝ _ _
      · have hlt : a < b := lt_of_le_of_ne hab hEq
        refine ⟨(b - t) / (b - a), (t - a) / (b - a),
          div_nonneg (by linarith [ht.2]) (by linarith),
          div_nonneg (by linarith [ht.1]) (by linarith),
          by field_simp [(sub_pos.mpr hlt).ne']; ring, ?_⟩
        rw [smul_add, smul_add, smul_smul, smul_smul]
        have hp1 : ((b - t) / (b - a) + (t - a) / (b - a)) • p = p := by
          have : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
            field_simp [(sub_pos.mpr hlt).ne']; ring
          rw [this, one_smul]
        have ht1 : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by
          field_simp [(sub_pos.mpr hlt).ne']; ring
        calc ((b - t) / (b - a)) • p + ((b - t) / (b - a) * a) • e +
              (((t - a) / (b - a)) • p + ((t - a) / (b - a) * b) • e)
            = ((b - t) / (b - a) + (t - a) / (b - a)) • p +
              ((b - t) / (b - a) * a + (t - a) / (b - a) * b) • e := by rw [add_smul, add_smul]; abel
          _ = p + t • e := by rw [hp1, ht1]
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      exact hconv haI hbI hu hv huv
  have hdiam : Metric.diam A = b - a := by
    have hbd : Bornology.IsBounded A := hcomp.isBounded
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hab) fun x hx y hy => ?_
      obtain ⟨s, rfl⟩ := hsub x hx
      obtain ⟨t, rfl⟩ := hsub y hy
      have hs : s ∈ Icc a b := hI_Icc ▸ hx
      have ht : t ∈ Icc a b := hI_Icc ▸ hy
      rw [dist_eq_norm, show p + s • e - (p + t • e) = (s - t) • e by rw [sub_smul]; abel,
        norm_smul, he, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    · calc b - a = dist (p + b • e) (p + a • e) := by
            rw [dist_eq_norm, show p + b • e - (p + a • e) = (b - a) • e by rw [sub_smul]; abel,
              norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ Metric.diam A := Metric.dist_le_diam_of_mem hbd hbI haI
  exact ⟨a, b, hab, hAeq, hdiam⟩

private lemma perp_unit_2d (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) :
    ∃ e : EuclideanSpace ℝ (Fin 2),
      ‖e‖ = 1 ∧ ⟪n, e⟫ = 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪n, x⟫ • n + ⟪e, x⟫ • e := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-n 1, n 0]
  have hn2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq n
    rw [hn, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith [sq (n 0), sq (n 1)]
  have he : ‖e‖ = 1 := by
    have h : ‖e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [e, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [sq (n 0), sq (n 1), hn2]
    nlinarith [norm_nonneg e]
  have hne : ⟪n, e⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [e, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨e, he, hne, fun x => ?_⟩
  ext i
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i
  · simp only [Fin.mk_zero, e, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(x.ofLp 0) * hn2
  · simp only [Fin.mk_one, e, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(x.ofLp 1) * hn2

private lemma interior_nonempty_of_span_top_convex {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ P)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (hspan : Submodule.span ℝ {y - x₀ | y ∈ P} = ⊤) :
    (interior P).Nonempty := by
  classical
  obtain ⟨b, hb⟩ := basis_in_spanning_set' _ hspan
  choose y hyP hyEq using hb
  let c : EuclideanSpace ℝ (Fin d) :=
    ((d + 1 : ℝ)⁻¹) • (x₀ + ∑ j : Fin d, y j)
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    b.equivFun.toContinuousLinearEquiv
  have hnhds : ∀ᶠ z in 𝓝 c,
      (∀ j : Fin d, 0 < L (z - x₀) j) ∧ (∑ j : Fin d, L (z - x₀) j) < 1 := by
    have hc_coord : ∀ j : Fin d, L (c - x₀) j = (d + 1 : ℝ)⁻¹ := by
      intro j
      have hdiff : c - x₀ = ∑ i : Fin d, (d + 1 : ℝ)⁻¹ • b i := by
        have hsum : ∑ i : Fin d, (y i - x₀) = (∑ i : Fin d, y i) - (d : ℝ) • x₀ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          congr 1; exact (Nat.cast_smul_eq_nsmul ℝ d x₀).symm
        have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
        calc c - x₀ = (d + 1 : ℝ)⁻¹ • (x₀ + ∑ i : Fin d, y i) -
              ((d + 1 : ℝ)⁻¹ * (d + 1 : ℝ)) • x₀ := by rw [inv_mul_cancel₀ hd1, one_smul]
          _ = (d + 1 : ℝ)⁻¹ • ((∑ i : Fin d, y i) - (d : ℝ) • x₀) := by
              rw [mul_smul, add_smul, one_smul, smul_add, smul_add, smul_sub]
              abel
          _ = (d + 1 : ℝ)⁻¹ • ∑ i : Fin d, (y i - x₀) := by rw [hsum]
          _ = ∑ i : Fin d, (d + 1 : ℝ)⁻¹ • b i := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hyEq i]
      rw [hdiff]
      change b.repr (∑ i : Fin d, (d + 1 : ℝ)⁻¹ • b i) j = (d + 1 : ℝ)⁻¹
      simp [Finsupp.single_apply]
    have h1 : ∀ j : Fin d, ∀ᶠ z in 𝓝 c, 0 < L (z - x₀) j := fun j => by
      have hcont : Continuous (fun z => L (z - x₀) j) :=
        (continuous_apply j).comp (L.continuous.comp (continuous_id.sub continuous_const))
      exact hcont.continuousAt.eventually_mem (Ioi_mem_nhds (by rw [hc_coord j]; positivity))
    have h2 : ∀ᶠ z in 𝓝 c, (∑ j : Fin d, L (z - x₀) j) < 1 := by
      have hcont : Continuous (fun z => ∑ j : Fin d, L (z - x₀) j) :=
        continuous_finsetSum _ fun j _ =>
          (continuous_apply j).comp (L.continuous.comp (continuous_id.sub continuous_const))
      have hval : ∑ j : Fin d, L (c - x₀) j < 1 := by
        simp_rw [hc_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd1 : (0 : ℝ) < d + 1 := by positivity
        rw [← div_eq_mul_inv, div_lt_one hd1]
        linarith
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds hval)
    exact ((Filter.eventually_all.mpr h1).and h2)
  refine ⟨c, mem_interior_iff_mem_nhds.mpr (hnhds.mono fun z hz => ?_)⟩
  let w : Fin d → ℝ := fun j => L (z - x₀) j
  let w₀ : ℝ := 1 - ∑ j : Fin d, w j
  have hw₀ : 0 ≤ w₀ := by dsimp [w₀, w]; linarith [hz.2]
  have hw : ∀ j, 0 ≤ w j := fun j => (hz.1 j).le
  have hcomb : w₀ • x₀ + ∑ j : Fin d, w j • y j = z := by
    have hz_repr : z - x₀ = ∑ j : Fin d, w j • (y j - x₀) := by
      have h := (b.sum_repr (z - x₀)).symm
      simpa [w, L, hyEq] using h
    have hsum : ∑ j : Fin d, w j • (y j - x₀) =
        (∑ j : Fin d, w j • y j) - (∑ j : Fin d, w j) • x₀ := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsum] at hz_repr
    dsimp [w₀]
    rw [sub_smul, one_smul]
    have h1 : x₀ - (∑ j, w j) • x₀ + ∑ j, w j • y j =
        (∑ j, w j • y j - (∑ j, w j) • x₀) + x₀ := by abel
    rw [h1, ← hz_repr, sub_add_cancel]
  rw [← hcomb]
  let f : Option (Fin d) → ℝ := fun o => match o with | none => w₀ | some j => w j
  let g : Option (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun o => match o with | none => x₀ | some j => y j
  have hsum_mem := hconv.sum_mem (t := Finset.univ) (w := f) (z := g)
    (fun o _ => by cases o with | none => exact hw₀ | some j => exact hw j)
    (by rw [Fintype.sum_option]; dsimp [f, w₀]; ring)
    (fun o _ => by cases o with | none => exact hx₀ | some j => exact hyP j)
  rwa [Fintype.sum_option] at hsum_mem

/-- Shared 2D slice-concavity peeling lemma: if K₀ is compact convex in ℝ² with opposite
parallel edges of equal length b - a along e, then K₀ = K₀' + [-u, u] for u = ((b - a)/2) • e. -/
private lemma peel_2d_of_eq_opp_edge
    {K₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    {w n₀ e : EuclideanSpace ℝ (Fin 2)}
    (he : ‖e‖ = 1) (hn₀_eq : n₀ = ‖w‖⁻¹ • w) (hn₀e : ⟪n₀, e⟫ = 0)
    (hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪n₀, x⟫ • n₀ + ⟪e, x⟫ • e)
    (hFw_sup : supportFn K₀ w = 1) (hβpos : 0 < supportFn K₀ (-w))
    {a b : ℝ} (hab_lt : a < b)
    (hFw_seg : exposedFace K₀ w = segment ℝ (‖w‖⁻¹ • n₀ + a • e) (‖w‖⁻¹ • n₀ + b • e))
    {p_bot_a p_bot_b : EuclideanSpace ℝ (Fin 2)}
    (hbot_a : p_bot_a ∈ exposedFace K₀ (-w)) (hbot_b : p_bot_b ∈ exposedFace K₀ (-w))
    (hbot_diff : p_bot_b - p_bot_a = (b - a) • e) :
    let u := ((b - a) / 2) • e
    K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u := by
  classical
  dsimp only
  let β := supportFn K₀ (-w)
  let ℓ := (b - a) / 2
  have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
  let u := ℓ • e
  let p_top_a := ‖w‖⁻¹ • n₀ + a • e
  let p_top_b := ‖w‖⁻¹ • n₀ + b • e
  have htop_a : p_top_a ∈ exposedFace K₀ w := hFw_seg ▸ left_mem_segment ℝ _ _
  have htop_b : p_top_b ∈ exposedFace K₀ w := hFw_seg ▸ right_mem_segment ℝ _ _
  ext x
  constructor
  · intro hx
    have hwx_le : ⟪w, x⟫ ≤ 1 := hFw_sup ▸ inner_le_supportFn hK₀_comp hx w
    have hwx_ge : -β ≤ ⟪w, x⟫ := by
      have := inner_le_supportFn hK₀_comp hx (-w)
      rw [inner_neg_left] at this; linarith
    have hden : 0 < 1 + β := by linarith
    let lam := (⟪w, x⟫ + β) / (1 + β)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    let qa := (1 - lam) • p_bot_a + lam • p_top_a
    let qb := (1 - lam) • p_bot_b + lam • p_top_b
    have hqaK : qa ∈ K₀ := hK₀_conv hbot_a.1 htop_a.1 (by linarith) hlam0 (by ring)
    have hqbK : qb ∈ K₀ := hK₀_conv hbot_b.1 htop_b.1 (by linarith) hlam0 (by ring)
    have hdiff_q : qb - qa = (2 * ℓ) • e := by
      have htop_diff : p_top_b - p_top_a = (2 * ℓ) • e := by
        dsimp [p_top_a, p_top_b, ℓ]; rw [show 2 * ((b - a) / 2) = b - a by ring, sub_smul]; abel
      have hbot_diff' : p_bot_b - p_bot_a = (2 * ℓ) • e := by
        dsimp [ℓ]; rw [show 2 * ((b - a) / 2) = b - a by ring]; exact hbot_diff
      dsimp [qa, qb]
      have h1 : (1 - lam) • p_bot_b + lam • p_top_b - ((1 - lam) • p_bot_a + lam • p_top_a) =
          (1 - lam) • (p_bot_b - p_bot_a) + lam • (p_top_b - p_top_a) := by
        rw [smul_sub, smul_sub]; abel
      rw [h1, hbot_diff', htop_diff, ← add_smul]
      simp
    have hw_qa : ⟪w, qa⟫ = ⟪w, x⟫ := by
      have h1 : ⟪w, p_top_a⟫ = 1 := hFw_sup ▸ htop_a.2
      have h2 : ⟪w, p_bot_a⟫ = -β := by have := hbot_a.2; rw [inner_neg_left] at this; linarith
      dsimp [qa]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      dsimp [lam]; field_simp [hden.ne']; ring
    have hw_qb : ⟪w, qb⟫ = ⟪w, x⟫ := by
      have h1 : ⟪w, p_top_b⟫ = 1 := hFw_sup ▸ htop_b.2
      have h2 : ⟪w, p_bot_b⟫ = -β := by have := hbot_b.2; rw [inner_neg_left] at this; linarith
      dsimp [qb]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      dsimp [lam]; field_simp [hden.ne']; ring
    let Fslice : Set (EuclideanSpace ℝ (Fin 2)) := {z ∈ K₀ | ⟪w, z⟫ = ⟪w, x⟫}
    have hFs_comp : IsCompact Fslice :=
      hK₀_comp.of_isClosed_subset
        (hK₀_comp.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
        (fun _ hz => hz.1)
    have hFs_conv : Convex ℝ Fslice := fun z₁ hz₁ z₂ hz₂ s t hs ht hst =>
      ⟨hK₀_conv hz₁.1 hz₂.1 hs ht hst, by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hz₁.2, hz₂.2]
        linear_combination ⟪w, x⟫ * hst⟩
    let base := (⟪w, x⟫ * ‖w‖⁻¹) • n₀
    have hbase : ∀ z ∈ Fslice, ∃ t : ℝ, z = base + t • e := fun z hz => by
      have hn₀z : ⟪n₀, z⟫ = ⟪w, x⟫ * ‖w‖⁻¹ := by
        rw [hn₀_eq, real_inner_smul_left, hz.2]; ring
      exact ⟨⟪e, z⟫, by dsimp [base]; rw [← hn₀z]; exact hdecomp z⟩
    obtain ⟨αs, βs, hαβs, hFs_seg, _⟩ := convex_compact_line_eq_segment hFs_comp hFs_conv
      ⟨x, hx, rfl⟩ he hbase
    have he_coord : ∀ z ∈ Fslice, ⟪e, z⟫ ∈ Icc αs βs := by
      intro z hz; rw [hFs_seg] at hz; obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hz
      have h1 : ⟪e, base + αs • e⟫ = αs := by
        dsimp [base]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he]; ring
      have h2 : ⟪e, base + βs • e⟫ = βs := by
        dsimp [base]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he]; ring
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      exact convex_comb_mem_Icc hαβs hr₁ hr₂ hr12
    have hlen_ge : 2 * ℓ ≤ βs - αs := by
      have h1 := (he_coord qa ⟨hqaK, hw_qa⟩).1
      have h2 := (he_coord qb ⟨hqbK, hw_qb⟩).2
      have hdiff_e : ⟪e, qb⟫ - ⟪e, qa⟫ = 2 * ℓ := by
        rw [← inner_sub_right, hdiff_q, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      linarith
    let sx := ⟪e, x⟫
    have hsx : sx ∈ Icc αs βs := he_coord x ⟨hx, rfl⟩
    let sx' := max (αs + ℓ) (min (βs - ℓ) sx)
    have hsx'_lo : αs + ℓ ≤ sx' := le_max_left _ _
    have hsx'_hi : sx' ≤ βs - ℓ := max_le (by linarith) (min_le_left _ _)
    have hsx_diff : |sx - sx'| ≤ ℓ := by
      rw [abs_le]; dsimp [sx']
      constructor
      · have : max (αs + ℓ) (min (βs - ℓ) sx) ≤ sx + ℓ :=
          max_le (by linarith [hsx.1]) (le_trans (min_le_right _ _) (by linarith))
        linarith
      · have : sx - ℓ ≤ max (αs + ℓ) (min (βs - ℓ) sx) :=
          le_trans (le_min (by linarith [hsx.2]) (by linarith)) (le_max_right _ _)
        linarith
    have hmem_Icc : ∀ s ∈ Icc αs βs, base + s • e ∈ K₀ := fun s hs =>
      (hFs_seg ▸ mem_segment_of_mem_Icc_line base e hαβs hs).1
    let x' := base + sx' • e
    have hx'K' : x' + u ∈ K₀ ∧ x' - u ∈ K₀ := by
      constructor
      · have : x' + u = base + (sx' + ℓ) • e := by dsimp [x', u]; rw [add_smul]; abel
        rw [this]; exact hmem_Icc (sx' + ℓ) ⟨by linarith, by linarith⟩
      · have : x' - u = base + (sx' - ℓ) • e := by dsimp [x', u]; rw [sub_smul]; abel
        rw [this]; exact hmem_Icc (sx' - ℓ) ⟨by linarith, by linarith⟩
    have hseg_w : ((sx - sx') / ℓ) • u ∈ segment ℝ (-u) u :=
      (mem_symm_segment_iff u _).mpr ⟨(sx - sx') / ℓ, by
        rw [abs_div, abs_of_pos hℓ, div_le_one hℓ]; exact hsx_diff, rfl⟩
    refine ⟨x', hx'K', ((sx - sx') / ℓ) • u, hseg_w, ?_⟩
    have hx_dec : x = base + sx • e := by
      obtain ⟨t, ht⟩ := hbase x ⟨hx, rfl⟩
      have hte : t = sx := by
        dsimp [sx]; rw [ht]; dsimp [base]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he]; ring
      rwa [hte] at ht
    rw [hx_dec]; dsimp [x', u]
    rw [smul_smul, div_mul_cancel₀ _ hℓ.ne', add_assoc, ← add_smul]; congr 2; ring
  · rintro ⟨x', hx', w', hw', rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
    have h := abs_le.mp ht
    have hmem := hK₀_conv hx'.2 hx'.1 (a := (1 - t) / 2) (b := (1 + t) / 2)
      (by linarith) (by linarith) (by ring)
    have hEq : ((1 - t) / 2) • (x' - u) + ((1 + t) / 2) • (x' + u) = x' + t • u := by
      rw [smul_sub, smul_add]
      have h1 : ((1 - t) / 2 + (1 + t) / 2) • x' = x' := by
        have : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
        rw [this, one_smul]
      have h2 : ((1 + t) / 2 - (1 - t) / 2) • u = t • u := by congr 1; ring
      calc ((1 - t) / 2) • x' - ((1 - t) / 2) • u + (((1 + t) / 2) • x' + ((1 + t) / 2) • u)
          = ((1 - t) / 2 + (1 + t) / 2) • x' + ((1 + t) / 2 - (1 - t) / 2) • u := by
            rw [add_smul, sub_smul]; abel
        _ = x' + t • u := by rw [h1, h2]
    rwa [hEq] at hmem

private lemma centSymm_of_eq_opp_diam_2d :
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 2))), S.Nonempty →
      let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (∃ hfin : (K.extremePoints ℝ).Finite, hfin.toFinset.card ≤ n) →
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        Metric.diam (exposedFace K v) = Metric.diam (exposedFace K (-v))) →
      IsCentSymm K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSne K ⟨hfin, hcard⟩ hdiam
    classical
    have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs₀K : s₀ ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.mpr hs₀)
    by_cases hint : (interior K).Nonempty
    · -- Translate K so 0 ∈ interior K₀
      obtain ⟨x₀, hx₀⟩ := hint
      let S₀ := S.image (fun x => -x₀ + x)
      have hK₀_eq : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) = (fun x => -x₀ + x) '' K := by
        dsimp [S₀, K]
        rw [Finset.coe_image]
        exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-x₀)).toAffineMap.image_convexHull _).symm
      set K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 2)))
      have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
      have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
      have h0_K₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K₀ := by
        rw [hK₀_eq, interior_add_left_image (-x₀) K]
        exact ⟨x₀, hx₀, by abel⟩
      have hexp_shift : ∀ v : EuclideanSpace ℝ (Fin 2),
          exposedFace K₀ v = (fun x => -x₀ + x) '' exposedFace K v := by
        intro v
        ext y
        simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hK₀_eq,
          supportFn_vadd hKcomp ⟨s₀, hs₀K⟩ (-x₀) v]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hEq⟩
          rw [inner_add_right] at hEq
          exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, hEq]⟩
      have hdiam₀ : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
          Metric.diam (exposedFace K₀ v) = Metric.diam (exposedFace K₀ (-v)) := by
        intro v hv
        rw [hexp_shift v, hexp_shift (-v),
          (isometry_add_left' (-x₀)).diam_image, (isometry_add_left' (-x₀)).diam_image]
        exact hdiam v hv
      have hWfin := polarBody_extremePoints_finite S₀
      let W := hWfin.toFinset
      have hW : (W : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody K₀).extremePoints ℝ := hWfin.coe_toFinset
      -- W is nonempty since K₀ is bounded
      have hWne : W.Nonempty := by
        by_contra hWe
        rw [Finset.not_nonempty_iff_eq_empty] at hWe
        obtain ⟨R, hR⟩ := hK₀_comp.isBounded.subset_closedBall 0
        let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R + 1, 0]
        have hbig_mem : big ∈ K₀ := by
          rw [mem_iff_forall_polar_extreme h0_K₀ hW]
          intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
        have hbn := hR hbig_mem
        rw [Metric.mem_closedBall, dist_zero_right] at hbn
        have hge : |big 0| ≤ ‖big‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
        have h0val : big 0 = R + 1 := rfl
        have hRnn : 0 ≤ R := by
          have := hR (interior_subset h0_K₀)
          simpa [Metric.mem_closedBall] using this
        rw [h0val, abs_of_pos (by linarith)] at hge
        linarith
      obtain ⟨w, hwW⟩ := hWne
      have hw0 : w ≠ 0 := polar_extreme_ne_zero (by omega) hW hwW
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      obtain ⟨n₀, hn₀, hw_eq, hn₀_eq⟩ := exists_unit_of_ne_zero hw0
      obtain ⟨e, he, hn₀e, hdecomp⟩ := perp_unit_2d n₀ hn₀
      have hFw_sup : supportFn K₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_K₀ hW hwW
      have hFw_line : ∀ x ∈ exposedFace K₀ w, ∃ t : ℝ, x = ‖w‖⁻¹ • n₀ + t • e := by
        intro x hx
        have hwx : ⟪w, x⟫ = 1 := hFw_sup ▸ hx.2
        have hn₀x : ⟪n₀, x⟫ = ‖w‖⁻¹ := by
          rw [hn₀_eq, real_inner_smul_left, hwx, mul_one]
        exact ⟨⟪e, x⟫, by rw [← hn₀x]; exact hdecomp x⟩
      obtain ⟨a, b, hab, hFw_seg, hFw_diam⟩ := convex_compact_line_eq_segment
        (exposedFace_isCompact hK₀_comp w) (exposedFace_convex hK₀_conv w)
        (exposedFace_nonempty hK₀_comp ⟨0, interior_subset h0_K₀⟩ w) he hFw_line
      -- facetRelint W w is open in the line, so a < b!
      have hab_lt : a < b := by
        obtain ⟨c, hc⟩ := facetRelint_nonempty (by omega) h0_K₀ hW hwW
        have hall : ∀ w' ∈ W.erase w, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪w', c + t • e⟫ < 1 := fun w' hw' => by
          have hne : w' ≠ w := (Finset.mem_erase.mp hw').1
          have hw'W : w' ∈ W := (Finset.mem_erase.mp hw').2
          have hcont : Continuous (fun t : ℝ => ⟪w', c + t • e⟫) :=
            continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
          exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hc.2 w' hw'W hne))
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
        have hwe : ⟪w, e⟫ = 0 := by
          rw [hw_eq, real_inner_smul_left, hn₀e, mul_zero]
        have hmem_p : c + (δ / 2) • e ∈ exposedFace K₀ w := by
          refine facetRelint_subset_exposedFace (by omega) h0_K₀ hW hwW ⟨?_, ?_⟩
          · rw [inner_add_right, real_inner_smul_right, hc.1, hwe, mul_zero, add_zero]
          · intro w' hw' hne
            exact hball (by
              rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
              w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)
        have hmem_c : c ∈ exposedFace K₀ w := facetRelint_subset_exposedFace (by omega) h0_K₀ hW hwW hc
        have hdist : dist (c + (δ / 2) • e) c ≤ Metric.diam (exposedFace K₀ w) :=
          Metric.dist_le_diam_of_mem (exposedFace_isCompact hK₀_comp w).isBounded hmem_p hmem_c
        rw [hFw_diam, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
          Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hdist
        linarith
      -- Opposite face exposedFace K₀ (-w) has the same length b - a
      let β := supportFn K₀ (-w)
      have hFw_opp_line : ∀ x ∈ exposedFace K₀ (-w), ∃ t : ℝ, x = (-(β * ‖w‖⁻¹)) • n₀ + t • e := by
        intro x hx
        have hwx : ⟪w, x⟫ = -β := by
          have := hx.2; rw [inner_neg_left] at this; linarith
        have hn₀x : ⟪n₀, x⟫ = -(β * ‖w‖⁻¹) := by
          rw [hn₀_eq, real_inner_smul_left, hwx]; ring
        exact ⟨⟪e, x⟫, by rw [← hn₀x]; exact hdecomp x⟩
      obtain ⟨a', b', ha'b', hFopp_seg, hFopp_diam⟩ := convex_compact_line_eq_segment
        (exposedFace_isCompact hK₀_comp (-w)) (exposedFace_convex hK₀_conv (-w))
        (exposedFace_nonempty hK₀_comp ⟨0, interior_subset h0_K₀⟩ (-w)) he hFw_opp_line
      have hlen_eq : b' - a' = b - a := by
        rw [← hFopp_diam, ← hFw_diam]
        exact (hdiam₀ w hw0).symm
      -- Peel u = ((b - a) / 2) • e!
      let ℓ := (b - a) / 2
      have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
      let u := ℓ • e
      have hu0 : u ≠ 0 := by
        intro h; have := norm_eq_zero.mpr h
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hℓ] at this
        linarith
      let K₀' := {x | x + u ∈ K₀ ∧ x - u ∈ K₀}
      have hβpos : 0 < β := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_K₀
        obtain ⟨r, hr, hball⟩ := h0_K₀
        have hm : (-(r / 2)) • n₀ ∈ K₀ := hball (by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₀, mul_one,
            Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith)
        have hle := inner_le_supportFn hK₀_comp hm (-w)
        have hval : ⟪-w, (-(r / 2)) • n₀⟫ = (r / 2) * ‖w‖ := by
          conv_lhs => rw [hw_eq]
          rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hn₀]; ring
        rw [hval] at hle
        exact lt_of_lt_of_le (by positivity) hle
      have hpeel_sum : K₀ = K₀' + segment ℝ (-u) u :=
        peel_2d_of_eq_opp_edge hK₀_comp hK₀_conv he hn₀_eq hn₀e hdecomp hFw_sup hβpos hab_lt hFw_seg
          (p_bot_a := (-(β * ‖w‖⁻¹)) • n₀ + a' • e) (p_bot_b := (-(β * ‖w‖⁻¹)) • n₀ + b' • e)
          (hFopp_seg.symm ▸ left_mem_segment ℝ _ _) (hFopp_seg.symm ▸ right_mem_segment ℝ _ _)
          (by rw [show (-(β * ‖w‖⁻¹)) • n₀ + b' • e - ((-(β * ‖w‖⁻¹)) • n₀ + a' • e) = (b' - a') • e by
                rw [sub_smul]; abel, hlen_eq])
      have hface_peel : ∃ v x', ⟪v, u⟫ = 0 ∧
          exposedFace K₀ v = segment ℝ (x' - u) (x' + u) := by
        let x' := ‖w‖⁻¹ • n₀ + ((a + b) / 2) • e
        refine ⟨w, x', ?_, ?_⟩
        · dsimp [u]; rw [hw_eq, real_inner_smul_left, real_inner_smul_right, hn₀e]; ring
        · rw [hFw_seg]
          congr 1
          · dsimp [x', u, ℓ]; rw [add_sub_assoc, ← sub_smul]; congr 2; ring
          · dsimp [x', u, ℓ]; rw [add_assoc, ← add_smul]; congr 2; ring
      obtain ⟨hK₀'_comp, hK₀'_conv, hK₀'_ne, ⟨S', hS'⟩, hfin', hfin0, hcard_lt⟩ :=
        peel_segment hu0 hpeel_sum hface_peel
      have hcard0 : hfin0.toFinset.card = hfin.toFinset.card := by
        have himg : K₀.extremePoints ℝ = (fun x => -x₀ + x) '' K.extremePoints ℝ := by
          rw [hK₀_eq]
          exact image_extremePoints_add_left (-x₀) K
        have hfin_img : hfin0.toFinset = hfin.toFinset.image (fun x => -x₀ + x) := by
          dsimp [K₀] at himg
          ext z
          simp only [Set.Finite.mem_toFinset, Finset.mem_image, himg, mem_image]
        rw [hfin_img, Finset.card_image_of_injective _ (add_right_injective (-x₀))]
      have hlt_n : hfin'.toFinset.card < n := by
        have := hcard_lt hfin' hfin0
        omega
      -- Check equal opposite face diameters for K₀'
      have hdiam' : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
          Metric.diam (exposedFace K₀' v) = Metric.diam (exposedFace K₀' (-v)) := by
        intro v hv
        have hseg_comp : IsCompact (segment ℝ (-u) u) := isCompact_segment' (-u) u
        have hseg_ne : (segment ℝ (-u) u).Nonempty := ⟨-u, left_mem_segment ℝ _ _⟩
        have hadd_v := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne v
        have hadd_mv := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne (-v)
        rw [← hpeel_sum] at hadd_v hadd_mv
        by_cases hvu : ⟪v, u⟫ = 0
        · -- v is a nonzero multiple of w, so exposedFace K₀' (±v) are both singletons
          have hve : ⟪v, e⟫ = 0 := by
            dsimp [u] at hvu; rw [real_inner_smul_right] at hvu
            exact (mul_eq_zero.mp hvu).resolve_left hℓ.ne'
          have hv_col : v = ⟪v, n₀⟫ • n₀ := by
            have := hdecomp v
            rwa [real_inner_comm v n₀, real_inner_comm v e, hve, zero_smul, add_zero] at this
          have hvn0 : ⟪v, n₀⟫ ≠ 0 := by
            intro h; apply hv; rw [hv_col, h, zero_smul]
          have hsubsingleton_pos : ∀ {z : EuclideanSpace ℝ (Fin 2)},
              (∀ y ∈ exposedFace K₀ z, ∃ t ∈ Icc a b, y = ‖w‖⁻¹ • n₀ + t • e) →
              ⟪z, u⟫ = 0 →
              (exposedFace K₀' z).Subsingleton := by
            intro z hz_line hzu y₁ hy₁ y₂ hy₂
            have h1p : y₁ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₁ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h1m : y₁ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₁ - u = y₁ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₁ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            have h2p : y₂ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₂ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h2m : y₂ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₂ - u = y₂ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₂ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            obtain ⟨t₁p, ht₁p, hEq1p⟩ := hz_line _ h1p
            obtain ⟨t₁m, ht₁m, hEq1m⟩ := hz_line _ h1m
            obtain ⟨t₂p, ht₂p, hEq2p⟩ := hz_line _ h2p
            obtain ⟨t₂m, ht₂m, hEq2m⟩ := hz_line _ h2m
            have hdiff1 : t₁p - t₁m = 2 * ℓ := by
              have hsub : (y₁ + u) - (y₁ - u) = (t₁p - t₁m) • e := by
                rw [hEq1p, hEq1m, sub_smul]; abel
              have hlhs : (y₁ + u) - (y₁ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₁p - t₁m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have hdiff2 : t₂p - t₂m = 2 * ℓ := by
              have hsub : (y₂ + u) - (y₂ - u) = (t₂p - t₂m) • e := by
                rw [hEq2p, hEq2m, sub_smul]; abel
              have hlhs : (y₂ + u) - (y₂ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₂p - t₂m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have ht₁p_eq : t₁p = b := by dsimp [ℓ] at hdiff1; linarith [ht₁p.2, ht₁m.1]
            have ht₂p_eq : t₂p = b := by dsimp [ℓ] at hdiff2; linarith [ht₂p.2, ht₂m.1]
            have hEqp : y₁ + u = y₂ + u := by rw [hEq1p, hEq2p, ht₁p_eq, ht₂p_eq]
            exact add_right_cancel hEqp
          -- Same for the opposite face (-w)
          have hsubsingleton_neg : ∀ {z : EuclideanSpace ℝ (Fin 2)},
              (∀ y ∈ exposedFace K₀ z, ∃ t ∈ Icc a' b', y = (-(β * ‖w‖⁻¹)) • n₀ + t • e) →
              ⟪z, u⟫ = 0 →
              (exposedFace K₀' z).Subsingleton := by
            intro z hz_line hzu y₁ hy₁ y₂ hy₂
            have h1p : y₁ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₁ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h1m : y₁ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₁ - u = y₁ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₁ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            have h2p : y₂ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₂ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h2m : y₂ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₂ - u = y₂ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₂ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            obtain ⟨t₁p, ht₁p, hEq1p⟩ := hz_line _ h1p
            obtain ⟨t₁m, ht₁m, hEq1m⟩ := hz_line _ h1m
            obtain ⟨t₂p, ht₂p, hEq2p⟩ := hz_line _ h2p
            obtain ⟨t₂m, ht₂m, hEq2m⟩ := hz_line _ h2m
            have hdiff1 : t₁p - t₁m = 2 * ℓ := by
              have hsub : (y₁ + u) - (y₁ - u) = (t₁p - t₁m) • e := by
                rw [hEq1p, hEq1m, sub_smul]; abel
              have hlhs : (y₁ + u) - (y₁ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₁p - t₁m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have hdiff2 : t₂p - t₂m = 2 * ℓ := by
              have hsub : (y₂ + u) - (y₂ - u) = (t₂p - t₂m) • e := by
                rw [hEq2p, hEq2m, sub_smul]; abel
              have hlhs : (y₂ + u) - (y₂ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₂p - t₂m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have ht₁p_eq : t₁p = b' := by dsimp [ℓ] at hdiff1; linarith [ht₁p.2, ht₁m.1, hlen_eq]
            have ht₂p_eq : t₂p = b' := by dsimp [ℓ] at hdiff2; linarith [ht₂p.2, ht₂m.1, hlen_eq]
            have hEqp : y₁ + u = y₂ + u := by rw [hEq1p, hEq2p, ht₁p_eq, ht₂p_eq]
            exact add_right_cancel hEqp
          have hexp_pos_smul : ∀ (r : ℝ) (z : EuclideanSpace ℝ (Fin 2)), 0 < r →
              exposedFace K₀ (r • z) = exposedFace K₀ z := by
            intro r z hr
            have hsup : supportFn K₀ (r • z) = r * supportFn K₀ z := by
              obtain ⟨x, hx, hxeq⟩ := supportFn_attained hK₀_comp ⟨0, interior_subset h0_K₀⟩ z
              apply le_antisymm
              · rw [supportFn_le_iff hK₀_comp ⟨0, interior_subset h0_K₀⟩]
                intro y hy; rw [real_inner_smul_left]
                exact mul_le_mul_of_nonneg_left (inner_le_supportFn hK₀_comp hy z) hr.le
              · rw [← hxeq, ← real_inner_smul_left]
                exact inner_le_supportFn hK₀_comp hx (r • z)
            ext y
            simp only [exposedFace, Set.mem_ofPred_eq, real_inner_smul_left, hsup,
              mul_eq_mul_left_iff, hr.ne', or_false]
          have hFw_Icc : ∀ y ∈ exposedFace K₀ w, ∃ t ∈ Icc a b, y = ‖w‖⁻¹ • n₀ + t • e := by
            intro y hy
            rw [hFw_seg] at hy
            obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hy
            exact ⟨r₁ * a + r₂ * b, convex_comb_mem_Icc hab hr₁ hr₂ hr12,
              seg_convex_comb (‖w‖⁻¹ • n₀) e hr12⟩
          have hFopp_Icc : ∀ y ∈ exposedFace K₀ (-w), ∃ t ∈ Icc a' b', y = (-(β * ‖w‖⁻¹)) • n₀ + t • e := by
            intro y hy
            rw [hFopp_seg] at hy
            obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hy
            exact ⟨r₁ * a' + r₂ * b', convex_comb_mem_Icc ha'b' hr₁ hr₂ hr12,
              seg_convex_comb ((-(β * ‖w‖⁻¹)) • n₀) e hr12⟩
          rcases lt_or_gt_of_ne hvn0 with hlt | hgt
          · have hpos_c : 0 < -(⟪v, n₀⟫) * ‖w‖⁻¹ := mul_pos (neg_pos.mpr hlt) (inv_pos.mpr hwn)
            have hv_eq : v = (-(⟪v, n₀⟫) * ‖w‖⁻¹) • (-w) := by
              rw [smul_neg, neg_mul, neg_smul, neg_neg]
              calc v = ⟪v, n₀⟫ • n₀ := hv_col
                _ = (⟪v, n₀⟫ * (‖w‖⁻¹ * ‖w‖)) • n₀ := by rw [inv_mul_cancel₀ hwn.ne', mul_one]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • (‖w‖ • n₀) := by rw [← mul_assoc, mul_smul]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • w := by rw [← hw_eq]
            have hmv_eq : -v = (-(⟪v, n₀⟫) * ‖w‖⁻¹) • w := by
              calc -v = -((-(⟪v, n₀⟫) * ‖w‖⁻¹) • (-w)) := congrArg Neg.neg hv_eq
                _ = (-(⟪v, n₀⟫) * ‖w‖⁻¹) • w := by rw [smul_neg, neg_neg]
            have hs1 : (exposedFace K₀' v).Subsingleton :=
              hsubsingleton_neg (by rw [hv_eq, hexp_pos_smul _ _ hpos_c]; exact hFopp_Icc) hvu
            have hs2 : (exposedFace K₀' (-v)).Subsingleton :=
              hsubsingleton_pos (by rw [hmv_eq, hexp_pos_smul _ _ hpos_c]; exact hFw_Icc)
                (by rw [inner_neg_left, hvu, neg_zero])
            rw [Metric.diam_subsingleton hs1, Metric.diam_subsingleton hs2]
          · have hpos_c : 0 < ⟪v, n₀⟫ * ‖w‖⁻¹ := mul_pos hgt (inv_pos.mpr hwn)
            have hv_eq : v = (⟪v, n₀⟫ * ‖w‖⁻¹) • w := by
              calc v = ⟪v, n₀⟫ • n₀ := hv_col
                _ = (⟪v, n₀⟫ * (‖w‖⁻¹ * ‖w‖)) • n₀ := by rw [inv_mul_cancel₀ hwn.ne', mul_one]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • (‖w‖ • n₀) := by rw [← mul_assoc, mul_smul]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • w := by rw [← hw_eq]
            have hmv_eq : -v = (⟪v, n₀⟫ * ‖w‖⁻¹) • (-w) := by
              calc -v = -((⟪v, n₀⟫ * ‖w‖⁻¹) • w) := congrArg Neg.neg hv_eq
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • (-w) := by rw [smul_neg]
            have hs1 : (exposedFace K₀' v).Subsingleton :=
              hsubsingleton_pos (by rw [hv_eq, hexp_pos_smul _ _ hpos_c]; exact hFw_Icc) hvu
            have hs2 : (exposedFace K₀' (-v)).Subsingleton :=
              hsubsingleton_neg (by rw [hmv_eq, hexp_pos_smul _ _ hpos_c]; exact hFopp_Icc)
                (by rw [inner_neg_left, hvu, neg_zero])
            rw [Metric.diam_subsingleton hs1, Metric.diam_subsingleton hs2]
        · -- ⟪v, u⟫ ≠ 0: segment face is a singleton ±u, so K₀' face has same diam as K₀ face!
          have hseg_single : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z, u⟫ ≠ 0 →
              ∃ c : EuclideanSpace ℝ (Fin 2), exposedFace (segment ℝ (-u) u) z = {c} := by
            intro z hz
            rcases lt_or_gt_of_ne hz with hlt | hgt
            · refine ⟨-u, ?_⟩
              ext x
              simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
                abs_of_neg hlt, mem_symm_segment_iff]
              constructor
              · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
                rw [real_inner_smul_right] at hinner
                have : t = -1 := by nlinarith
                rw [this, neg_one_smul]
              · rintro rfl; exact ⟨⟨-1, by norm_num, neg_one_smul ℝ u⟩, by rw [inner_neg_right]⟩
            · refine ⟨u, ?_⟩
              ext x
              simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
                abs_of_pos hgt, mem_symm_segment_iff]
              constructor
              · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
                rw [real_inner_smul_right] at hinner
                have : t = 1 := by nlinarith
                rw [this, one_smul]
              · intro hx; rw [hx]; exact ⟨⟨1, by norm_num, one_smul ℝ u⟩, rfl⟩
          obtain ⟨c₁, hc₁⟩ := hseg_single v hvu
          obtain ⟨c₂, hc₂⟩ := hseg_single (-v) (by rw [inner_neg_left]; exact neg_ne_zero.mpr hvu)
          have hd1 : Metric.diam (exposedFace K₀ v) = Metric.diam (exposedFace K₀' v) := by
            rw [hadd_v, hc₁]
            have : exposedFace K₀' v + ({c₁} : Set (EuclideanSpace ℝ (Fin 2))) = (fun x => c₁ + x) '' exposedFace K₀' v := by
              ext y; simp [Set.mem_add, add_comm]
            rw [this, (isometry_add_left' c₁).diam_image]
          have hd2 : Metric.diam (exposedFace K₀ (-v)) = Metric.diam (exposedFace K₀' (-v)) := by
            rw [hadd_mv, hc₂]
            have : exposedFace K₀' (-v) + ({c₂} : Set (EuclideanSpace ℝ (Fin 2))) = (fun x => c₂ + x) '' exposedFace K₀' (-v) := by
              ext y; simp [Set.mem_add, add_comm]
            rw [this, (isometry_add_left' c₂).diam_image]
          rw [← hd1, ← hd2]
          exact hdiam₀ v hv
      have hS'ne : S'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.coe_empty, convexHull_empty] at hS'
        obtain ⟨y, hy⟩ := hK₀'_ne
        rw [hS'] at hy; exact hy
      have hK₀'_symm : IsCentSymm K₀' := by
        dsimp only [K₀']
        rw [hS']
        exact ih hfin'.toFinset.card hlt_n S' hS'ne
          ⟨hS' ▸ hfin', le_of_eq (congrArg Finset.card (by ext z; simp [hS']))⟩ (hS' ▸ hdiam')
      have hK₀_symm : IsCentSymm K₀ := by
        rw [hpeel_sum]
        obtain ⟨c', hc'⟩ := hK₀'_symm
        refine ⟨c', fun x => ?_⟩
        simp only [Set.mem_add]
        constructor
        · rintro ⟨a', ha', w', hw', rfl⟩
          obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
          refine ⟨(2 : ℝ) • c' - a', (hc' a').mp ha', (-t) • u,
            (mem_symm_segment_iff u _).mpr ⟨-t, by simpa using ht, rfl⟩, ?_⟩
          rw [neg_smul]; abel
        · rintro ⟨a', ha', w', hw', hEq⟩
          obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
          refine ⟨(2 : ℝ) • c' - a', (hc' a').mp ha', (-t) • u,
            (mem_symm_segment_iff u _).mpr ⟨-t, by simpa using ht, rfl⟩, ?_⟩
          have hx : x = (2 : ℝ) • c' - (a' + t • u) := by rw [hEq]; abel
          rw [hx, neg_smul]; abel
      have hK_back : K = (fun x => x₀ + x) '' K₀ := by
        ext x
        simp only [hK₀_eq, mem_image]
        constructor
        · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
      rw [hK_back]
      exact isCentSymm_vadd hK₀_symm x₀
    · -- interior K = ∅, so K lies in a 1D line, hence is a closed segment!
      let V := Submodule.span ℝ {y - s₀ | y ∈ K}
      have hVne : V ≠ ⊤ := fun htop => hint (interior_nonempty_of_span_top_convex hKconv hs₀K htop)
      have hVorth : Vᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hVne
      obtain ⟨w, hw, hw0⟩ := (Vᗮ.ne_bot_iff).mp hVorth
      obtain ⟨n₀, hn₀, _, hn₀_eq⟩ := exists_unit_of_ne_zero hw0
      obtain ⟨e, he, _, hdecomp⟩ := perp_unit_2d n₀ hn₀
      have hK_line : ∀ x ∈ K, ∃ t : ℝ, x = s₀ + t • e := by
        intro x hx
        have horth : ⟪w, x - s₀⟫ = 0 :=
          (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span ⟨x, hx, rfl⟩)
        have hn₀d : ⟪n₀, x - s₀⟫ = 0 := by
          rw [hn₀_eq, real_inner_smul_left, horth, mul_zero]
        refine ⟨⟪e, x - s₀⟫, ?_⟩
        have hd := hdecomp (x - s₀)
        rw [hn₀d, zero_smul, zero_add] at hd
        calc x = s₀ + (x - s₀) := by abel
          _ = s₀ + ⟪e, x - s₀⟫ • e := by rw [← hd]
      obtain ⟨a, b, _, hKseg, _⟩ := convex_compact_line_eq_segment hKcomp hKconv ⟨s₀, hs₀K⟩ he hK_line
      rw [hKseg]
      exact isCentSymm_segment _ _

/-- For a nondegenerate 2D edge exposedFace K n₀ = [α • n₀ + a • e, α • n₀ + b • e] (a < b),
every relative interior point p s (s ∈ (a, b)) has a half-space neighborhood contained in interior K. -/
private lemma edge_relint_nbhd_2d
    {S W : Finset (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin 2))) =
      (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))).extremePoints ℝ)
    {n₀ e : EuclideanSpace ℝ (Fin 2)} (hn₀ : ‖n₀‖ = 1) (hn₀e : ⟪n₀, e⟫ = 0)
    (hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪n₀, x⟫ • n₀ + ⟪e, x⟫ • e)
    {a b : ℝ} (hab_lt : a < b)
    (hα_pos : 0 < supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀)
    (hE_seg : exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀ =
      segment ℝ (supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀ • n₀ + a • e)
                (supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀ • n₀ + b • e)) :
    let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
    let α := supportFn K n₀
    ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ y ∈ Metric.ball (α • n₀ + s • e) δ, ⟪n₀, y⟫ < α → y ∈ interior K := by
  classical
  dsimp only
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  let α := supportFn K n₀
  have hα_ne : α ≠ 0 := hα_pos.ne'
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => α • n₀ + s • e
  have hab : a ≤ b := hab_lt.le
  -- Helper: polar extreme point from a nondegenerate edge
  have hwn_mem : α⁻¹ • n₀ ∈ W := by
    rw [← Finset.mem_coe, hW, mem_extremePoints_iff_forall_segment]
    refine ⟨fun x hx => ?_, fun w₁ hw₁ w₂ hw₂ hseg => ?_⟩
    · rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_one hα_pos]
      exact inner_le_supportFn hKcomp hx n₀
    · obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      have hp_a : p a ∈ K := (hE_seg ▸ left_mem_segment ℝ _ _).1
      have hp_b : p b ∈ K := (hE_seg ▸ right_mem_segment ℝ _ _).1
      have hinner_p : ∀ s, ⟪α⁻¹ • n₀, p s⟫ = 1 := fun s => by
        dsimp [p]
        rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀, hn₀e]
        field_simp [hα_ne]; ring
      have hEq_at : ∀ z ∈ K, ⟪α⁻¹ • n₀, z⟫ = 1 →
          (r₁ = 0 → w₂ = α⁻¹ • n₀) ∧ (r₂ = 0 → w₁ = α⁻¹ • n₀) ∧
          (0 < r₁ → 0 < r₂ → ⟪w₁, z⟫ = 1 ∧ ⟪w₂, z⟫ = 1) := by
        intro z hz h1
        refine ⟨fun h => by
            subst h
            have hr₂1 : r₂ = 1 := by linarith
            subst hr₂1
            simpa using hEq,
          fun h => by
            subst h
            have hr₁1 : r₁ = 1 := by linarith
            subst hr₁1
            simpa using hEq,
          fun hr₁p hr₂p => ?_⟩
        have h1' := hw₁ z hz
        have h2' := hw₂ z hz
        have hsum : r₁ * ⟪w₁, z⟫ + r₂ * ⟪w₂, z⟫ = 1 := by
          rw [← h1, ← hEq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact eq_of_convex_comb_eq_max h1' h2' hr₁p hr₂p hr12 hsum
      by_cases hr₁0 : r₁ = 0
      · exact Or.inr ((hEq_at (p a) hp_a (hinner_p a)).1 hr₁0)
      · by_cases hr₂0 : r₂ = 0
        · exact Or.inl ((hEq_at (p a) hp_a (hinner_p a)).2.1 hr₂0)
        · have hr₁p : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr₁0)
          have hr₂p : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm hr₂0)
          have ha1 := ((hEq_at (p a) hp_a (hinner_p a)).2.2 hr₁p hr₂p).1
          have hb1 := ((hEq_at (p b) hp_b (hinner_p b)).2.2 hr₁p hr₂p).1
          left
          have hsub : ⟪w₁, p b - p a⟫ = 0 := by rw [inner_sub_right, hb1, ha1, sub_self]
          have hpbpa : p b - p a = (b - a) • e := by dsimp [p]; rw [sub_smul]; abel
          rw [hpbpa, real_inner_smul_right] at hsub
          have hw₁e : ⟪w₁, e⟫ = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hab_lt).ne'
          have hw₁n : ⟪w₁, n₀⟫ = α⁻¹ := by
            dsimp [p] at ha1
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hw₁e, mul_zero,
              add_zero] at ha1
            field_simp [hα_ne] at ha1 ⊢
            linarith
          have hd := hdecomp w₁
          rw [real_inner_comm w₁ n₀, real_inner_comm w₁ e, hw₁n, hw₁e, zero_smul, add_zero] at hd
          exact hd
  have hp_mem_Icc : ∀ s ∈ Icc a b, p s ∈ exposedFace K n₀ := fun s hs =>
    hE_seg.symm ▸ mem_segment_of_mem_Icc_line (α • n₀) e hab hs
  have hp_relint : ∀ s ∈ Ioo a b, p s ∈ facetRelint W (α⁻¹ • n₀) := by
    intro s hs
    refine ⟨?_, fun w' hw' hne => ?_⟩
    · dsimp [p]
      rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀, hn₀e]
      field_simp [hα_ne]; ring
    · have hle_ps := (mem_iff_forall_polar_extreme h0 hW (p s)).mp (hp_mem_Icc s (Ioo_subset_Icc_self hs)).1 w' hw'
      refine lt_of_le_of_ne hle_ps fun heq => ?_
      have hle_a := (mem_iff_forall_polar_extreme h0 hW (p a)).mp (hp_mem_Icc a (left_mem_Icc.mpr hab)).1 w' hw'
      have hle_b := (mem_iff_forall_polar_extreme h0 hW (p b)).mp (hp_mem_Icc b (right_mem_Icc.mpr hab)).1 w' hw'
      have hsum1 : (b - s) / (b - a) + (s - a) / (b - a) = 1 := by
        field_simp [(sub_pos.mpr hab_lt).ne']; ring
      have hcomb : p s = ((b - s) / (b - a)) • p a + ((s - a) / (b - a)) • p b := by
        dsimp [p]
        rw [seg_convex_comb (α • n₀) e hsum1]
        congr 2; field_simp [(sub_pos.mpr hab_lt).ne']; ring
      have h1 : (b - s) / (b - a) * ⟪w', p a⟫ + (s - a) / (b - a) * ⟪w', p b⟫ = 1 := by
        conv_rhs => rw [← heq, hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hp1 : 0 < (b - s) / (b - a) := div_pos (by linarith [hs.2]) (by linarith)
      have hp2 : 0 < (s - a) / (b - a) := div_pos (by linarith [hs.1]) (by linarith)
      have hab1 := eq_of_convex_comb_eq_max hle_a hle_b hp1 hp2 hsum1 h1
      have ha1 : ⟪w', p a⟫ = 1 := hab1.1
      have hb1 : ⟪w', p b⟫ = 1 := hab1.2
      have hsub : ⟪w', p b - p a⟫ = 0 := by rw [inner_sub_right, hb1, ha1, sub_self]
      have hpbpa : p b - p a = (b - a) • e := by dsimp [p]; rw [sub_smul]; abel
      rw [hpbpa, real_inner_smul_right] at hsub
      have hw'e : ⟪w', e⟫ = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hab_lt).ne'
      have hw'n : ⟪w', n₀⟫ = α⁻¹ := by
        dsimp [p] at ha1
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hw'e, mul_zero,
          add_zero] at ha1
        field_simp [hα_ne] at ha1 ⊢; linarith
      apply hne
      have hd := hdecomp w'
      rw [real_inner_comm w' n₀, real_inner_comm w' e, hw'n, hw'e, zero_smul, add_zero] at hd
      exact hd
  have hp_nbhd_int : ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ y ∈ Metric.ball (p s) δ, ⟪n₀, y⟫ < α → y ∈ interior K := by
    intro s hs
    obtain ⟨δ, hδ, hb_int⟩ := facetRelint_nbhd_interior (by omega) h0 hW (hp_relint s hs)
    refine ⟨δ, hδ, fun y hy hlt => hb_int y hy ?_⟩
    rw [real_inner_smul_left, ← div_eq_inv_mul, div_lt_one hα_pos]
    exact hlt
  exact hp_nbhd_int

/-- 2D periodic union edge-length balance: if U = V for a discrete subgroup L₂,
then every edge of K has opposite parallel face of equal length. -/
private lemma periodic_union_eq_opp_diam_2d
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₂ : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (hL₂_fin : ∀ R : ℝ, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ (L₂ : Set (EuclideanSpace ℝ (Fin 2)))).Finite)
    (v₂ : EuclideanSpace ℝ (Fin 2))
    (hdisj : ∀ u₁ ∈ L₂, ∀ u₂ ∈ L₂, u₁ ≠ u₂ →
      Disjoint ((fun x => u₁ + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
               ((fun x => u₂ + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))))
    (hUV : (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) =
           (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => (v₂ + u) + x) '' (-convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))) :
    ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 →
      Metric.diam (exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n) =
      Metric.diam (exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (-n)) := by
  classical
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hKne : K.Nonempty := ⟨0, interior_subset h0⟩
  have hWfin := polarBody_extremePoints_finite S
  let W := hWfin.toFinset
  have hW : (W : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody K).extremePoints ℝ := hWfin.coe_toFinset
  obtain ⟨RK, hRK⟩ := hKcomp.isBounded.subset_closedBall 0
  have hRK0 : 0 ≤ RK := by
    have := hRK (interior_subset h0); simpa [Metric.mem_closedBall] using this
  let U := ⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' K
  -- Helper: any reflection y ↦ v₂ + u - y maps U onto U!
  have hrefl_U : ∀ u ∈ L₂, ∀ y, y ∈ U ↔ v₂ + u - y ∈ U := by
    intro u hu y
    have h1 : ∀ z, z ∈ U → v₂ + u - z ∈ U := by
      intro z hz
      dsimp [U]; rw [hUV]
      obtain ⟨w, hw, x, hx, hEq⟩ := Set.mem_iUnion₂.mp hz
      dsimp only at hEq; subst hEq
      refine Set.mem_biUnion (L₂.sub_mem hu hw) ⟨-x, Set.neg_mem_neg.mpr hx, ?_⟩
      abel
    exact ⟨h1 y, fun h => by have := h1 (v₂ + u - y) h; simpa [sub_sub_cancel] using this⟩
  -- Helper: prove diam (exposedFace K n) ≤ diam (exposedFace K (-n))
  suffices hle : ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 →
      Metric.diam (exposedFace K n) ≤ Metric.diam (exposedFace K (-n)) by
    intro n hn
    apply le_antisymm (hle n hn)
    simpa only [neg_neg] using hle (-n) (neg_ne_zero.mpr hn)
  intro n hn
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn
  obtain ⟨n₀, hn₀, hn_eq, _⟩ := exists_unit_of_ne_zero hn
  have hexp_scale : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ r : ℝ, 0 < r →
      exposedFace K (r • z) = exposedFace K z := by
    intro z r hr
    have hsup : supportFn K (r • z) = r * supportFn K z := by
      obtain ⟨x, hx, hxeq⟩ := supportFn_attained hKcomp hKne z
      apply le_antisymm
      · rw [supportFn_le_iff hKcomp hKne]
        intro y hy; rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (inner_le_supportFn hKcomp hy z) hr.le
      · rw [← hxeq, ← real_inner_smul_left]
        exact inner_le_supportFn hKcomp hx (r • z)
    ext y
    simp only [exposedFace, Set.mem_ofPred_eq, real_inner_smul_left, hsup,
      mul_eq_mul_left_iff, hr.ne', or_false]
  have hEq1 : exposedFace K n = exposedFace K n₀ := by
    conv_lhs => rw [hn_eq]
    exact hexp_scale n₀ ‖n‖ hnn
  have hEq2 : exposedFace K (-n) = exposedFace K (-n₀) := by
    have hneg : -n = ‖n‖ • (-n₀) := by
      conv_lhs => rw [hn_eq]
      rw [smul_neg]
    conv_lhs => rw [hneg]
    exact hexp_scale (-n₀) ‖n‖ hnn
  rw [hEq1, hEq2]
  obtain ⟨e, he, hn₀e, hdecomp⟩ := perp_unit_2d n₀ hn₀
  let α := supportFn K n₀
  let β := supportFn K (-n₀)
  have hα_pos : 0 < α := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨r, hr, hball⟩ := h0
    have hm : (r / 2) • n₀ ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₀, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith)
    have h := inner_le_supportFn hKcomp hm n₀
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one] at h
    exact lt_of_lt_of_le (half_pos hr) h
  have hβ_pos : 0 < β := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨r, hr, hball⟩ := h0
    have hm : (-(r / 2)) • n₀ ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₀, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith)
    have h := inner_le_supportFn hKcomp hm (-n₀)
    rw [inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀] at h
    linarith [half_pos hr]
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => α • n₀ + s • e
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => (-β) • n₀ + s • e
  have hE_line : ∀ x ∈ exposedFace K n₀, ∃ s : ℝ, x = α • n₀ + s • e := fun x hx =>
    ⟨⟪e, x⟫, by dsimp [α]; rw [← hx.2]; exact hdecomp x⟩
  have hE'_line : ∀ x ∈ exposedFace K (-n₀), ∃ s : ℝ, x = (-β) • n₀ + s • e := fun x hx => by
    have h : ⟪n₀, x⟫ = -β := by have := hx.2; rw [inner_neg_left] at this; linarith
    exact ⟨⟪e, x⟫, by rw [← h]; exact hdecomp x⟩
  obtain ⟨a, b, hab, hE_seg, hE_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hKcomp n₀) (exposedFace_convex hKconv n₀)
    (exposedFace_nonempty hKcomp hKne n₀) he hE_line
  obtain ⟨a', b', ha'b', hE'_seg, hE'_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hKcomp (-n₀)) (exposedFace_convex hKconv (-n₀))
    (exposedFace_nonempty hKcomp hKne (-n₀)) he hE'_line
  rw [hE_diam, hE'_diam]
  by_cases hab_eq : a = b
  · linarith
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  have hp_mem_Icc : ∀ s ∈ Icc a b, p s ∈ exposedFace K n₀ := fun s hs =>
    hE_seg.symm ▸ mem_segment_of_mem_Icc_line (α • n₀) e hab hs
  have hp_nbhd_int : ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ y ∈ Metric.ball (p s) δ, ⟪n₀, y⟫ < α → y ∈ interior K :=
    edge_relint_nbhd_2d h0 hW hn₀ hn₀e hdecomp hab_lt hα_pos hE_seg
  -- Neighbor touching lemma for K
  have htouch : ∀ s ∈ Ioo a b, ∀ u ∈ L₂, u ≠ 0 → p s ∈ (fun x => u + x) '' K →
      ⟪n₀, u⟫ = α + β ∧ ∃ s' ∈ Icc a' b', p s = u + q s' := by
    intro s hs u hu hu0 hmem
    obtain ⟨δ, hδ, hnbhd⟩ := hp_nbhd_int s hs
    have hge_int : ∀ z ∈ (fun x => u + x) '' interior K, α ≤ ⟪n₀, z⟫ := by
      intro z hz
      by_contra hlt; push Not at hlt
      have hconv_u : Convex ℝ ((fun x => u + x) '' K) := convex_translate hKconv u
      have hint_u : interior ((fun x => u + x) '' K) = (fun x => u + x) '' interior K :=
        interior_add_left_image u K
      let M := ‖z - p s‖ + 1
      have hM : 0 < M := by positivity
      let t := min (1 : ℝ) (δ / (2 * M))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      let y := (1 - t) • p s + t • z
      have hy_u : y ∈ (fun x => u + x) '' interior K := by
        rw [← hint_u]
        exact convex_combo_mem_interior hconv_u hmem (hint_u ▸ hz) ht0 ht1
      have hy_ball : y ∈ Metric.ball (p s) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - p s = t • (z - p s) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        calc t * ‖z - p s‖ ≤ (δ / (2 * M)) * M :=
              mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [hM.ne']
          _ < δ := half_lt_self hδ
      have hy_lt : ⟪n₀, y⟫ < α := by
        have hps : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
        dsimp [y]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hps]
        have := mul_pos ht0 (sub_pos.mpr hlt); linarith
      have hy_K : y ∈ interior K := hnbhd y hy_ball hy_lt
      have hd := hdisj 0 L₂.zero_mem u hu hu0.symm
      rw [Set.disjoint_left] at hd
      exact hd ⟨y, hy_K, by simp⟩ hy_u
    have hge_all : ∀ y ∈ (fun x => u + x) '' K, α ≤ ⟪n₀, y⟫ := by
      intro y hy
      have hcl : closure ((fun x => u + x) '' interior K) = (fun x => u + x) '' K := by
        rw [← interior_add_left_image u K]
        exact closure_interior_of_convex (convex_translate hKconv u)
          (hKcomp.image (continuous_const_add u)).isClosed
          ((interior_add_left_image u K).symm ▸ ⟨u + 0, ⟨0, h0, rfl⟩⟩)
      have hsub_cl : closure ((fun x => u + x) '' interior K) ⊆ {z | α ≤ ⟪n₀, z⟫} :=
        closure_minimal hge_int (isClosed_le continuous_const (continuous_const.inner continuous_id))
      exact hsub_cl (hcl.symm ▸ hy)
    obtain ⟨x, hxK, hxEq⟩ := hmem
    dsimp only at hxEq
    have hps_n : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
    have hmin_ge : α ≤ ⟪n₀, u⟫ - β := by
      obtain ⟨y, hyK, hyEq⟩ := supportFn_attained hKcomp hKne (-n₀)
      have hyn : ⟪n₀, y⟫ = -β := by rw [inner_neg_left] at hyEq; linarith
      have := hge_all (u + y) ⟨y, hyK, rfl⟩
      rw [inner_add_right, hyn] at this; linarith
    have hx_le : -β ≤ ⟪n₀, x⟫ := by
      have := inner_le_supportFn hKcomp hxK (-n₀)
      rw [inner_neg_left] at this; linarith
    have hsum_u : ⟪n₀, u⟫ + ⟪n₀, x⟫ = α := by
      rw [← inner_add_right, hxEq, hps_n]
    have hu_val : ⟪n₀, u⟫ = α + β := by linarith
    have hx_E' : x ∈ exposedFace K (-n₀) := ⟨hxK, by rw [inner_neg_left]; linarith⟩
    rw [hE'_seg] at hx_E'
    obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hx_E'
    refine ⟨hu_val, r₁ * a' + r₂ * b', convex_comb_mem_Icc ha'b' hr₁ hr₂ hr12, ?_⟩
    rw [← hxEq]; congr 1
    dsimp [q]
    exact seg_convex_comb ((-β) • n₀) e hr12
  -- Define finite neighbor sets U_near and V_near
  have hU_fin : {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ u ≠ 0 ∧ ⟪n₀, u⟫ = α + β ∧ ‖u‖ ≤ 2 * RK}.Finite := by
    refine (hL₂_fin (2 * RK)).subset fun u hu => ?_
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2.2.2, hu.1⟩
  let U_near := hU_fin.toFinset
  have hV_fin : {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ ⟪n₀, v₂ + u⟫ = α - β ∧ ‖v₂ + u‖ ≤ 2 * RK}.Finite := by
    refine (hL₂_fin (2 * RK + ‖v₂‖)).subset fun u hu => ?_
    refine ⟨?_, hu.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖u‖ = ‖(v₂ + u) - v₂‖ := by congr 1; abel
    rw [h1]
    exact le_trans (norm_sub_le _ _) (by linarith [hu.2.2])
  let V_near := hV_fin.toFinset
  -- Define 1D open sets on (a, b) and (a', b')
  let A_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => Ioo a b ∩ Ioo (a' + ⟪e, u⟫) (b' + ⟪e, u⟫)
  let A'_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => Ioo a' b' ∩ Ioo (a - ⟪e, u⟫) (b - ⟪e, u⟫)
  let B_ext : Set ℝ := {s ∈ Ioo a b | ∃ δ > 0, ∀ y ∈ Metric.ball (p s) δ, y ∈ U → ⟪n₀, y⟫ ≤ α}
  let B'_ext : Set ℝ := {s' ∈ Ioo a' b' | ∃ δ > 0, ∀ y ∈ Metric.ball (q s') δ, y ∈ U → -β ≤ ⟪n₀, y⟫}
  let B_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => B_ext ∩ Ioo (⟪e, v₂ + u⟫ - b') (⟪e, v₂ + u⟫ - a')
  let B'_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => B'_ext ∩ Ioo (⟪e, v₂ + u⟫ - b) (⟪e, v₂ + u⟫ - a)
  have hBext_open : IsOpen B_ext := by
    rw [Metric.isOpen_iff]
    intro s ⟨hs, δ, hδ, hball⟩
    let r := min (δ / 2) (min (s - a) (b - s))
    have hr : 0 < r := lt_min (half_pos hδ) (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
    refine ⟨r, hr, fun s' hs' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have hss' : |s' - s| < min (s - a) (b - s) := lt_of_lt_of_le hs' (min_le_right _ _)
    have hs'_Ioo : s' ∈ Ioo a b :=
      ⟨by linarith [(abs_lt.mp hss').1, min_le_left (s - a) (b - s)],
       by linarith [(abs_lt.mp hss').2, min_le_right (s - a) (b - s)]⟩
    refine ⟨hs'_Ioo, δ / 2, half_pos hδ, fun y hy hyU => hball y ?_ hyU⟩
    rw [Metric.mem_ball] at hy ⊢
    have hdist_p : dist (p s') (p s) = |s' - s| := by
      dsimp [p]; rw [dist_eq_norm, show α • n₀ + s' • e - (α • n₀ + s • e) = (s' - s) • e by
        rw [sub_smul]; abel, norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 : dist (p s') (p s) < δ / 2 := by
      rw [hdist_p]; exact lt_of_lt_of_le hs' (min_le_left _ _)
    linarith [dist_triangle y (p s') (p s)]
  have hB'ext_open : IsOpen B'_ext := by
    rw [Metric.isOpen_iff]
    intro s ⟨hs, δ, hδ, hball⟩
    let r := min (δ / 2) (min (s - a') (b' - s))
    have hr : 0 < r := lt_min (half_pos hδ) (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
    refine ⟨r, hr, fun s' hs' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have hss' : |s' - s| < min (s - a') (b' - s) := lt_of_lt_of_le hs' (min_le_right _ _)
    have hs'_Ioo : s' ∈ Ioo a' b' :=
      ⟨by linarith [(abs_lt.mp hss').1, min_le_left (s - a') (b' - s)],
       by linarith [(abs_lt.mp hss').2, min_le_right (s - a') (b' - s)]⟩
    refine ⟨hs'_Ioo, δ / 2, half_pos hδ, fun y hy hyU => hball y ?_ hyU⟩
    rw [Metric.mem_ball] at hy ⊢
    have hdist_q : dist (q s') (q s) = |s' - s| := by
      dsimp [q]; rw [dist_eq_norm, show (-β) • n₀ + s' • e - ((-β) • n₀ + s • e) = (s' - s) • e by
        rw [sub_smul]; abel, norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 : dist (q s') (q s) < δ / 2 := by
      rw [hdist_q]; exact lt_of_lt_of_le hs' (min_le_left _ _)
    linarith [dist_triangle y (q s') (q s)]
  -- Volume equalities: volume (A_u u) = volume (A'_u u) and volume (B_u u) = volume (B'_u u)
  have hvol_A : ∀ u, volume (A_u u) = volume (A'_u u) := by
    intro u
    have hpre : A_u u = (fun s => s + (-⟪e, u⟫)) ⁻¹' A'_u u := by
      ext s
      simp only [A_u, A'_u, mem_inter_iff, mem_Ioo, mem_preimage]
      constructor <;> intro h <;> exact ⟨⟨by linarith [h.2.1], by linarith [h.2.2]⟩,
        ⟨by linarith [h.1.1], by linarith [h.1.2]⟩⟩
    rw [hpre, measure_preimage_add_right]
  have hvol_B : ∀ u ∈ V_near, volume (B_u u) = volume (B'_u u) := by
    intro u huV
    have hu_prop := (Set.Finite.mem_toFinset hV_fin).mp huV
    let c := ⟪e, v₂ + u⟫
    have hpre : B_u u = (fun s => c - s) ⁻¹' B'_u u := by
      ext s
      have hreflect : ∀ t, v₂ + u - p t = q (c - t) := by
        intro t
        have hdecomp_vu := hdecomp (v₂ + u)
        rw [hu_prop.2.1] at hdecomp_vu
        dsimp [p, q, c]
        conv_lhs => rw [hdecomp_vu]
        module
      simp only [B_u, B'_u, B_ext, B'_ext, mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo, mem_preimage]
      constructor
      · rintro ⟨⟨hs, δ, hδ, hball⟩, hlo, hhi⟩
        refine ⟨⟨⟨by linarith, by linarith⟩, δ, hδ, fun y hy hyU => ?_⟩,
          ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
        have hy' : v₂ + u - y ∈ Metric.ball (p s) δ := by
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          have hsub : v₂ + u - y - p s = -(y - q (c - s)) := by
            rw [← hreflect s]; abel
          rw [hsub, norm_neg]; exact hy
        have hle' := hball (v₂ + u - y) hy' ((hrefl_U u hu_prop.1 y).mp hyU)
        rw [inner_sub_right, hu_prop.2.1] at hle'
        linarith
      · rintro ⟨⟨⟨hlo, hhi⟩, δ, hδ, hball⟩, hs1, hs2⟩
        refine ⟨⟨⟨by linarith, by linarith⟩, δ, hδ, fun y hy hyU => ?_⟩,
          ⟨by linarith, by linarith⟩⟩
        have hy' : v₂ + u - y ∈ Metric.ball (q (c - s)) δ := by
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          have hsub : v₂ + u - y - q (c - s) = -(y - p s) := by
            rw [← hreflect s]; abel
          rw [hsub, norm_neg]; exact hy
        have hge' := hball (v₂ + u - y) hy' ((hrefl_U u hu_prop.1 y).mp hyU)
        rw [inner_sub_right, hu_prop.2.1] at hge'
        linarith
    have hpre2 : (fun s => c - s) ⁻¹' B'_u u = (-1 : ℝ) • ((fun s => s + c) ⁻¹' B'_u u) := by
      ext s
      simp only [mem_preimage, Set.mem_smul_set, neg_smul, one_smul]
      constructor
      · intro hs; exact ⟨-s, by simpa [sub_eq_add_neg, add_comm] using hs, neg_neg s⟩
      · rintro ⟨t, ht, rfl⟩; simpa [sub_eq_add_neg, add_comm] using ht
    rw [hpre, hpre2, Measure.addHaar_smul, measure_preimage_add_right]
    simp
  -- Disjointness on the RHS: A'_u pairwise disjoint, B'_u pairwise disjoint, and A' disjoint B'
  have hA'_disj : (U_near : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint A'_u := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 := (Set.Finite.mem_toFinset hU_fin).mp hu₁
    have h2 := (Set.Finite.mem_toFinset hU_fin).mp hu₂
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro s' hs₁ hs₂
    have hs1_Ioo : s' + ⟪e, u₁⟫ ∈ Ioo a b := ⟨by linarith [hs₁.2.1], by linarith [hs₁.2.2]⟩
    have hs2_Ioo : s' + ⟪e, u₂⟫ ∈ Ioo a b := ⟨by linarith [hs₂.2.1], by linarith [hs₂.2.2]⟩
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := hp_nbhd_int (s' + ⟪e, u₁⟫) hs1_Ioo
    obtain ⟨δ₂, hδ₂, hnb₂⟩ := hp_nbhd_int (s' + ⟪e, u₂⟫) hs2_Ioo
    let t := min δ₁ δ₂ / 2
    have ht : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have hp_eq : ∀ u, ⟪n₀, u⟫ = α + β → q s' + u = p (s' + ⟪e, u⟫) := by
      intro u hnu
      have hdu := hdecomp u
      rw [hnu] at hdu
      dsimp [p, q]
      conv_lhs => rw [hdu]
      module
    have hy1 : q s' - t • n₀ ∈ (fun x => (-u₁) + x) '' interior K := by
      refine ⟨p (s' + ⟪e, u₁⟫) - t • n₀, hnb₁ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs1_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hp_eq u₁ h1.2.2.1]; abel
    have hy2 : q s' - t • n₀ ∈ (fun x => (-u₂) + x) '' interior K := by
      refine ⟨p (s' + ⟪e, u₂⟫) - t • n₀, hnb₂ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs2_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hp_eq u₂ h2.2.2.1]; abel
    have hd := hdisj (-u₁) (L₂.neg_mem h1.1) (-u₂) (L₂.neg_mem h2.1) (neg_injective.ne hne)
    rw [Set.disjoint_left] at hd
    exact hd hy1 hy2
  have hB'_disj : (V_near : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint B'_u := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 := (Set.Finite.mem_toFinset hV_fin).mp hu₁
    have h2 := (Set.Finite.mem_toFinset hV_fin).mp hu₂
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro s' hs₁ hs₂
    have hs1_Ioo : ⟪e, v₂ + u₁⟫ - s' ∈ Ioo a b := ⟨by linarith [hs₁.2.2], by linarith [hs₁.2.1]⟩
    have hs2_Ioo : ⟪e, v₂ + u₂⟫ - s' ∈ Ioo a b := ⟨by linarith [hs₂.2.2], by linarith [hs₂.2.1]⟩
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := hp_nbhd_int (⟪e, v₂ + u₁⟫ - s') hs1_Ioo
    obtain ⟨δ₂, hδ₂, hnb₂⟩ := hp_nbhd_int (⟪e, v₂ + u₂⟫ - s') hs2_Ioo
    let t := min δ₁ δ₂ / 2
    have ht : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have hq_eq : ∀ u, ⟪n₀, v₂ + u⟫ = α - β → v₂ + u - q s' = p (⟪e, v₂ + u⟫ - s') := by
      intro u hnu
      have hdu := hdecomp (v₂ + u)
      rw [hnu] at hdu
      dsimp [p, q]
      conv_lhs => rw [hdu]
      module
    -- Wait: -(q s' + t • n₀) + v₂ + u_i = p(⟪e, v₂ + u_i⟫ - s') - t • n₀ ∈ interior K!
    -- So q s' + t • n₀ ∈ (v₂ + u_i) + (-interior K), so (-v₂ - (q s' + t • n₀)) ∈ (-u_i) + interior K!
    let z := -(q s' + t • n₀) + v₂
    have hz1 : z ∈ (fun x => (-u₁) + x) '' interior K := by
      refine ⟨p (⟪e, v₂ + u₁⟫ - s') - t • n₀, hnb₁ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs1_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hq_eq u₁ h1.2.1]; dsimp [z]; abel
    have hz2 : z ∈ (fun x => (-u₂) + x) '' interior K := by
      refine ⟨p (⟪e, v₂ + u₂⟫ - s') - t • n₀, hnb₂ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs2_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hq_eq u₂ h2.2.1]; dsimp [z]; abel
    have hd := hdisj (-u₁) (L₂.neg_mem h1.1) (-u₂) (L₂.neg_mem h2.1) (neg_injective.ne hne)
    rw [Set.disjoint_left] at hd
    exact hd hz1 hz2
  have hAB'_disj : Disjoint (⋃ u ∈ U_near, A'_u u) (⋃ u ∈ V_near, B'_u u) := by
    rw [Set.disjoint_left]
    intro s' hA' hB'
    obtain ⟨u₁, hu₁, hs₁⟩ := Set.mem_iUnion₂.mp hA'
    obtain ⟨u₂, _, hs₂⟩ := Set.mem_iUnion₂.mp hB'
    have h1 := (Set.Finite.mem_toFinset hU_fin).mp hu₁
    obtain ⟨_, δ₂, hδ₂, hball₂⟩ := hs₂.1
    have hs1_Ioo : s' + ⟪e, u₁⟫ ∈ Ioo a b := ⟨by linarith [hs₁.2.1], by linarith [hs₁.2.2]⟩
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := hp_nbhd_int (s' + ⟪e, u₁⟫) hs1_Ioo
    let t := min δ₁ δ₂ / 2
    have ht : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have hp_eq : q s' + u₁ = p (s' + ⟪e, u₁⟫) := by
      have hdu := hdecomp u₁; rw [h1.2.2.1] at hdu
      dsimp [p, q]
      conv_lhs => rw [hdu]
      rw [add_smul, add_smul, neg_smul]; abel
    have hyU : q s' - t • n₀ ∈ U := by
      refine Set.mem_biUnion (L₂.neg_mem h1.1) ⟨p (s' + ⟪e, u₁⟫) - t • n₀, interior_subset (hnb₁ _ ?_ ?_), ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs1_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hp_eq]; abel
    have hy_ball : q s' - t • n₀ ∈ Metric.ball (q s') δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
        Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
    have hge := hball₂ (q s' - t • n₀) hy_ball hyU
    have hqn : ⟪n₀, q s'⟫ = -β := by
      dsimp [q]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn₀, hn₀e]; ring
    rw [inner_sub_right, hqn, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀] at hge
    linarith
  -- Covering of Ioo a b up to a finite set of endpoints!
  let Bad : Set ℝ :=
    (⋃ u ∈ U_near, ({a' + ⟪e, u⟫, b' + ⟪e, u⟫} : Set ℝ)) ∪
    (⋃ u ∈ V_near, ({⟪e, v₂ + u⟫ - b', ⟪e, v₂ + u⟫ - a'} : Set ℝ))
  have hBad_fin : Bad.Finite :=
    (U_near.finite_toSet.biUnion fun _ _ => (Set.finite_singleton _).union (Set.finite_singleton _)).union
      (V_near.finite_toSet.biUnion fun _ _ => (Set.finite_singleton _).union (Set.finite_singleton _))
  have hcov_Ioo : Ioo a b ⊆ (⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u) ∪ Bad := by
    intro s hs
    by_cases hbad : s ∈ Bad
    · exact Or.inr hbad
    by_cases htouch_ex : ∃ u ∈ L₂, u ≠ 0 ∧ p s ∈ (fun x => u + x) '' K
    · obtain ⟨u, huL, hu0, hmem⟩ := htouch_ex
      obtain ⟨hu_n, s', hs'Icc, hEq⟩ := htouch s hs u huL hu0 hmem
      have hu_norm : ‖u‖ ≤ 2 * RK := by
        obtain ⟨x, hxK, hxEq⟩ := hmem
        dsimp only at hxEq
        have h1 : ‖p s‖ ≤ RK := by
          simpa [Metric.mem_closedBall] using hRK (hp_mem_Icc s (Ioo_subset_Icc_self hs)).1
        have h2 : ‖x‖ ≤ RK := by simpa [Metric.mem_closedBall] using hRK hxK
        have huEq : u = p s - x := by rw [← hxEq]; abel
        rw [huEq]; exact le_trans (norm_sub_le _ _) (by linarith)
      have hu_near : u ∈ U_near := (Set.Finite.mem_toFinset hU_fin).mpr ⟨huL, hu0, hu_n, hu_norm⟩
      have hs_eq : s = s' + ⟪e, u⟫ := by
        have h := congrArg (fun z => ⟪e, z⟫) hEq
        dsimp [p, q] at h
        rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he] at h
        linarith
      have hne_a' : s ≠ a' + ⟪e, u⟫ := fun heq =>
        hbad (Or.inl (Set.mem_biUnion hu_near (Or.inl heq)))
      have hne_b' : s ≠ b' + ⟪e, u⟫ := fun heq =>
        hbad (Or.inl (Set.mem_biUnion hu_near (Or.inr heq)))
      left; left
      refine Set.mem_biUnion hu_near ⟨hs, ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_ne (by linarith [hs'Icc.1]) hne_a'.symm
      · exact lt_of_le_of_ne (by linarith [hs'Icc.2]) hne_b'
    · -- p s ∉ u + K for ALL u ∈ L₂ \ {0}, so p s ∈ B_ext!
      push Not at htouch_ex
      have hps_Bext : s ∈ B_ext := by
        -- Only finitely many u ∈ L₂ have (u + K) ∩ closedBall (p s) 1 ≠ ∅
        have hnear_fin : {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ u ≠ 0 ∧ ‖u‖ ≤ ‖p s‖ + 1 + RK}.Finite :=
          (hL₂_fin (‖p s‖ + 1 + RK)).subset fun u hu =>
            ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2.2, hu.1⟩
        let F_closed : Set (EuclideanSpace ℝ (Fin 2)) :=
          ⋃ u ∈ hnear_fin.toFinset, (fun x => u + x) '' K
        have hFc : IsClosed F_closed :=
          isClosed_biUnion_finset fun u _ =>
            (hKcomp.image (continuous_const_add u)).isClosed
        have hps_not : p s ∉ F_closed := by
          intro hm
          obtain ⟨u, hu, hmem⟩ := Set.mem_iUnion₂.mp hm
          have hu' := (Set.Finite.mem_toFinset hnear_fin).mp hu
          exact htouch_ex u hu'.1 hu'.2.1 hmem
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hFc.isOpen_compl (p s) hps_not
        refine ⟨hs, min 1 δ₁, lt_min zero_lt_one hδ₁, fun y hy hyU => ?_⟩
        obtain ⟨u, huL, x, hxK, hEq⟩ := Set.mem_iUnion₂.mp hyU
        dsimp only at hEq; subst hEq
        by_cases hu0 : u = 0
        · subst hu0; simpa using inner_le_supportFn hKcomp hxK n₀
        · exfalso
          have hu_le : ‖u‖ ≤ ‖p s‖ + 1 + RK := by
            have h1 : ‖u + x - p s‖ < 1 :=
              lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (min_le_left _ _)
            have h2 : ‖x‖ ≤ RK := by simpa [Metric.mem_closedBall] using hRK hxK
            have hu_eq : u = (u + x - p s) + p s - x := by abel
            rw [hu_eq]
            have := norm_sub_le ((u + x - p s) + p s) x
            have := norm_add_le (u + x - p s) (p s)
            linarith
          have hu_in : u ∈ hnear_fin.toFinset :=
            (Set.Finite.mem_toFinset hnear_fin).mpr ⟨huL, hu0, hu_le⟩
          have hy_in : u + x ∈ F_closed := Set.mem_biUnion hu_in ⟨x, hxK, rfl⟩
          have hy_b1 : u + x ∈ Metric.ball (p s) δ₁ :=
            Metric.ball_subset_ball (min_le_right _ _) hy
          exact hball₁ hy_b1 hy_in
      -- Since p s - t • n₀ ∈ interior K ⊆ U = V for small t > 0, pick u ∈ V_near!
      obtain ⟨δ₀, hδ₀, hnb₀⟩ := hp_nbhd_int s hs
      obtain ⟨_, δB, hδB, hballB⟩ := hps_Bext
      have hseq : ∀ k : ℕ, ∃ u ∈ L₂,
          p s - (min (δ₀ / 2) 1 / ((k : ℝ) + 1)) • n₀ ∈ (fun x => (v₂ + u) + x) '' (-K) := by
        intro k
        let tk := min (δ₀ / 2) 1 / ((k : ℝ) + 1)
        have htk : 0 < tk := by positivity
        have htk_lt : tk < δ₀ := by
          have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h2 : tk ≤ min (δ₀ / 2) 1 := div_le_self (by positivity) h1
          exact lt_of_le_of_lt (le_trans h2 (min_le_left _ _)) (half_lt_self hδ₀)
        have hmem_K : p s - tk • n₀ ∈ interior K := hnb₀ _ (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
            Real.norm_eq_abs, abs_of_pos htk]; exact htk_lt) (by
          rw [inner_sub_right, (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith)
        have hmem_U : p s - tk • n₀ ∈ U :=
          Set.mem_biUnion L₂.zero_mem ⟨_, interior_subset hmem_K, by simp⟩
        dsimp [U] at hmem_U; rw [hUV] at hmem_U
        obtain ⟨u, hu, hmem⟩ := Set.mem_iUnion₂.mp hmem_U
        exact ⟨u, hu, hmem⟩
      choose u_seq hu_seq hmem_seq using hseq
      have hfin_seq : Set.Finite {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ ‖u‖ ≤ ‖p s‖ + 1 + RK + ‖v₂‖} :=
        (hL₂_fin _).subset fun u hu => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2, hu.1⟩
      have hmem_fin : ∀ k : ℕ, u_seq k ∈ hfin_seq.toFinset := by
        intro k
        rw [Set.Finite.mem_toFinset]
        refine ⟨hu_seq k, ?_⟩
        obtain ⟨y, hyneg, hyEq⟩ := hmem_seq k
        dsimp only at hyEq
        have hyn : ‖y‖ ≤ RK := by
          have : -y ∈ K := Set.mem_neg.mp hyneg
          simpa [Metric.mem_closedBall, norm_neg] using hRK this
        let tk := min (δ₀ / 2) 1 / ((k : ℝ) + 1)
        have htk1 : tk ≤ 1 := le_trans (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          (min_le_right _ _)
        have hu_eq : u_seq k = p s - tk • n₀ - y - v₂ := by rw [← hyEq]; abel
        rw [hu_eq]
        have h1 := norm_sub_le (p s - tk • n₀ - y) v₂
        have h2 := norm_sub_le (p s - tk • n₀) y
        have h3 := norm_sub_le (p s) (tk • n₀)
        have h4 : ‖tk • n₀‖ ≤ 1 := by
          rw [norm_smul, hn₀, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact htk1
        linarith
      let f_idx : ℕ → hfin_seq.toFinset := fun k => ⟨u_seq k, hmem_fin k⟩
      obtain ⟨⟨u, hu_in⟩, hinf_coe⟩ := Finite.exists_infinite_fiber f_idx
      have hinf : (f_idx ⁻¹' {⟨u, hu_in⟩}).Infinite := Set.infinite_coe_iff.mp hinf_coe
      have huL : u ∈ L₂ := ((Set.Finite.mem_toFinset hfin_seq).mp hu_in).1
      -- Since u_seq k = u for infinitely many k and (v₂ + u) + (-K) is closed, p s ∈ (v₂ + u) + (-K)
      have hps_in_V : p s ∈ (fun x => (v₂ + u) + x) '' (-K) := by
        have hcl : IsClosed ((fun x => (v₂ + u) + x) '' (-K)) :=
          (hKcomp.neg.image (continuous_const_add (v₂ + u))).isClosed
        rw [← hcl.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        -- Find k large enough in the infinite fiber!
        have hnat : ∃ k : ℕ, f_idx k = ⟨u, hu_in⟩ ∧ min (δ₀ / 2) 1 / ((k : ℝ) + 1) < ε := by
          by_contra hnone
          push Not at hnone
          obtain ⟨N, hN⟩ := exists_nat_gt (min (δ₀ / 2) 1 / ε)
          have hsub_fin : f_idx ⁻¹' {⟨u, hu_in⟩} ⊆ (Finset.range (N + 1) : Set ℕ) := by
            intro k hk
            rw [Finset.mem_coe, Finset.mem_range]
            by_contra hge; push Not at hge
            have hle' := hnone k hk
            have hk1 : min (δ₀ / 2) 1 / ε < (k : ℝ) + 1 := by
              have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
              linarith
            have hlt' : min (δ₀ / 2) 1 / ((k : ℝ) + 1) < ε := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hk1
              linarith
            linarith
          exact hinf ((Finset.range (N + 1)).finite_toSet.subset hsub_fin)
        obtain ⟨k, hkEq, hklt⟩ := hnat
        have huk : u_seq k = u := congrArg Subtype.val hkEq
        refine ⟨p s - (min (δ₀ / 2) 1 / ((k : ℝ) + 1)) • n₀, huk ▸ hmem_seq k, ?_⟩
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact hklt
      -- Every y ∈ (v₂ + u) + (-K) satisfies ⟪n₀, y⟫ ≤ α (otherwise segment enters ball(p s, δB) ∩ U with > α!)
      have hle_V : ∀ y ∈ (fun x => (v₂ + u) + x) '' (-K), ⟪n₀, y⟫ ≤ α := by
        have hle_int : ∀ z ∈ (fun x => (v₂ + u) + x) '' (-(interior K)), ⟪n₀, z⟫ ≤ α := by
          intro z hz
          by_contra hgt; push Not at hgt
          have hconv_v : Convex ℝ ((fun x => (v₂ + u) + x) '' (-K)) := convex_translate hKconv.neg (v₂ + u)
          have hint_v : interior ((fun x => (v₂ + u) + x) '' (-K)) =
              (fun x => (v₂ + u) + x) '' (-(interior K)) := by
            rw [interior_add_left_image (v₂ + u) (-K), interior_neg_eq]
          let M := ‖z - p s‖ + 1
          have hM : 0 < M := by positivity
          let t := min (1 : ℝ) (δB / (2 * M))
          have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδB (by linarith))
          have ht1 : t ≤ 1 := min_le_left _ _
          let y := (1 - t) • p s + t • z
          have hy_v : y ∈ (fun x => (v₂ + u) + x) '' (-K) :=
            interior_subset (convex_combo_mem_interior hconv_v hps_in_V (hint_v ▸ hz) ht0 ht1)
          have hy_U : y ∈ U := by dsimp [U]; rw [hUV]; exact Set.mem_biUnion huL hy_v
          have hy_ball : y ∈ Metric.ball (p s) δB := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : y - p s = t • (z - p s) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
            calc t * ‖z - p s‖ ≤ (δB / (2 * M)) * M :=
                  mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
              _ = δB / 2 := by field_simp [hM.ne']
              _ < δB := half_lt_self hδB
          have hy_le := hballB y hy_ball hy_U
          have hps_n : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
          dsimp [y] at hy_le
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hps_n] at hy_le
          have := mul_pos ht0 (sub_pos.mpr hgt); linarith
        have hcl : closure ((fun x => (v₂ + u) + x) '' (-(interior K))) =
            (fun x => (v₂ + u) + x) '' (-K) := by
          have hint_v : interior ((fun x => (v₂ + u) + x) '' (-K)) =
              (fun x => (v₂ + u) + x) '' (-(interior K)) := by
            rw [interior_add_left_image (v₂ + u) (-K), interior_neg_eq]
          rw [← hint_v]
          exact closure_interior_of_convex (convex_translate hKconv.neg (v₂ + u))
            (hKcomp.neg.image (continuous_const_add (v₂ + u))).isClosed
            (hint_v ▸ ⟨(v₂ + u) + (-0), ⟨-0, by simpa using h0, rfl⟩⟩)
        intro y hy
        have hsub_cl : closure ((fun x => (v₂ + u) + x) '' (-(interior K))) ⊆ {z | ⟪n₀, z⟫ ≤ α} :=
          closure_minimal hle_int (isClosed_le (continuous_const.inner continuous_id) continuous_const)
        exact hsub_cl (hcl.symm ▸ hy)
      obtain ⟨y, hyneg, hyEq⟩ := hps_in_V
      dsimp only at hyEq
      have hnyK : -y ∈ K := Set.mem_neg.mp hyneg
      have hmax_le : ⟪n₀, v₂ + u⟫ + β ≤ α := by
        obtain ⟨z, hzK, hzEq⟩ := supportFn_attained hKcomp hKne (-n₀)
        have h := hle_V ((v₂ + u) + (-z)) ⟨-z, Set.neg_mem_neg.mpr hzK, rfl⟩
        rw [inner_add_right, inner_neg_right] at h
        rw [inner_neg_left] at hzEq; linarith
      have hps_n : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
      have hny_ge : -β ≤ ⟪n₀, -y⟫ := by
        have := inner_le_supportFn hKcomp hnyK (-n₀)
        rw [inner_neg_left] at this; linarith
      have hsum_v : ⟪n₀, v₂ + u⟫ - ⟪n₀, -y⟫ = α := by
        rw [inner_neg_right, sub_neg_eq_add, ← inner_add_right, hyEq, hps_n]
      have hvu_n : ⟪n₀, v₂ + u⟫ = α - β := by linarith
      have hny_E' : -y ∈ exposedFace K (-n₀) := ⟨hnyK, by rw [inner_neg_left]; linarith⟩
      rw [hE'_seg] at hny_E'
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hny_eq⟩ := hny_E'
      have hvu_norm : ‖v₂ + u‖ ≤ 2 * RK := by
        have h1 : ‖p s‖ ≤ RK := by
          simpa [Metric.mem_closedBall] using hRK (hp_mem_Icc s (Ioo_subset_Icc_self hs)).1
        have h2 : ‖-y‖ ≤ RK := by simpa [Metric.mem_closedBall] using hRK hnyK
        have hvEq : v₂ + u = p s + (-y) := by rw [← hyEq]; abel
        rw [hvEq]; exact le_trans (norm_add_le _ _) (by linarith)
      have hu_vnear : u ∈ V_near := (Set.Finite.mem_toFinset hV_fin).mpr ⟨huL, hvu_n, hvu_norm⟩
      let s' := r₁ * a' + r₂ * b'
      have hs'Icc : s' ∈ Icc a' b' := convex_comb_mem_Icc ha'b' hr₁ hr₂ hr12
      have hny_q : -y = q s' := by
        rw [← hny_eq]; dsimp [q, s']
        exact seg_convex_comb ((-β) • n₀) e hr12
      have hs_eq : s = ⟪e, v₂ + u⟫ - s' := by
        have h1 : p s + (-y) = v₂ + u := by rw [← hyEq]; abel
        have h2 := congrArg (fun z => ⟪e, z⟫) h1
        rw [hny_q] at h2
        dsimp [p, q] at h2
        rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he] at h2
        linarith
      have hne1 : s ≠ ⟪e, v₂ + u⟫ - b' := fun heq =>
        hbad (Or.inr (Set.mem_biUnion hu_vnear (Or.inl heq)))
      have hne2 : s ≠ ⟪e, v₂ + u⟫ - a' := fun heq =>
        hbad (Or.inr (Set.mem_biUnion hu_vnear (Or.inr heq)))
      left; right
      refine Set.mem_biUnion hu_vnear ⟨⟨hs, δB, hδB, hballB⟩, ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_ne (by linarith [hs'Icc.2]) hne1.symm
      · exact lt_of_le_of_ne (by linarith [hs'Icc.1]) hne2
  -- Final 1D Lebesgue measure comparison!
  have hvol_le : volume (Ioo a b) ≤ volume (Ioo a' b') := by
    have hA'sub : (⋃ u ∈ U_near, A'_u u) ⊆ Ioo a' b' :=
      Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
    have hB'sub : (⋃ u ∈ V_near, B'_u u) ⊆ Ioo a' b' :=
      Set.iUnion₂_subset fun _ _ => Set.inter_subset_left.trans (fun _ h => h.1)
    have hA'meas : ∀ u ∈ U_near, MeasurableSet (A'_u u) := fun u _ =>
      (isOpen_Ioo.inter isOpen_Ioo).measurableSet
    have hB'meas : ∀ u ∈ V_near, MeasurableSet (B'_u u) := fun u _ =>
      (hB'ext_open.inter isOpen_Ioo).measurableSet
    have hA'U_meas : MeasurableSet (⋃ u ∈ U_near, A'_u u) :=
      Finset.measurableSet_biUnion U_near hA'meas
    have hB'U_meas : MeasurableSet (⋃ u ∈ V_near, B'_u u) :=
      Finset.measurableSet_biUnion V_near hB'meas
    calc volume (Ioo a b)
        ≤ volume ((⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u) ∪ Bad) := measure_mono hcov_Ioo
      _ ≤ volume ((⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u)) + volume Bad :=
          measure_union_le _ _
      _ = volume ((⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u)) := by
          rw [hBad_fin.measure_zero volume, add_zero]
      _ ≤ volume (⋃ u ∈ U_near, A_u u) + volume (⋃ u ∈ V_near, B_u u) := measure_union_le _ _
      _ ≤ (∑ u ∈ U_near, volume (A_u u)) + (∑ u ∈ V_near, volume (B_u u)) :=
          add_le_add (measure_biUnion_finset_le U_near A_u) (measure_biUnion_finset_le V_near B_u)
      _ = (∑ u ∈ U_near, volume (A'_u u)) + (∑ u ∈ V_near, volume (B'_u u)) := by
          rw [Finset.sum_congr rfl fun u _ => hvol_A u,
              Finset.sum_congr rfl fun u hu => hvol_B u hu]
      _ = volume (⋃ u ∈ U_near, A'_u u) + volume (⋃ u ∈ V_near, B'_u u) := by
          rw [measure_biUnion_finset hA'_disj hA'meas, measure_biUnion_finset hB'_disj hB'meas]
      _ = volume ((⋃ u ∈ U_near, A'_u u) ∪ (⋃ u ∈ V_near, B'_u u)) :=
          (measure_union hAB'_disj hB'U_meas).symm
      _ ≤ volume (Ioo a' b') := measure_mono (Set.union_subset hA'sub hB'sub)
  rw [Real.volume_Ioo, Real.volume_Ioo] at hvol_le
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ha'b')).mp hvol_le

/-- Each 2D facet of a centered centrally-symmetric 3D parallelohedron is centrally symmetric. -/
private lemma parallelohedron_facet_isCentSymm
    {S₀ W : Finset (EuclideanSpace ℝ (Fin 3))}
    {b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))}
    (hP₀_neg : -(convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) =
      convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))))
    (hP₀_cov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))
    (hP₀_disj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))))
               ((fun x => w + x) '' interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin 3))) =
      (polarBody (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin 3)} (hwW : w ∈ W) :
    IsCentSymm (exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) w) := by
  classical
  set P₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hP₀_comp : IsCompact P₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hP₀_conv : Convex ℝ P₀ := convex_convexHull ℝ _
  have hw0 : w ≠ 0 := polar_extreme_ne_zero (by omega) hW hwW
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hFw_sup : supportFn P₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_mem hW hwW
  let F := exposedFace P₀ w
  have hFcomp : IsCompact F := exposedFace_isCompact hP₀_comp w
  have hFconv : Convex ℝ F := exposedFace_convex hP₀_conv w
  -- Neighbor touching lemma in 3D: x ∈ facetRelint W w ∩ (v + P₀) (v ∈ L \ {0}) → ⟪w, v⟫ = 2 ∧ x ∈ v + (-F)
  have htouch3 : ∀ x ∈ facetRelint W w, ∀ v ∈ lattice b, v ≠ 0 →
      x ∈ (fun y => v + y) '' P₀ → ⟪w, v⟫ = 2 ∧ x ∈ (fun y => v + y) '' (-F) := by
    intro x hx v hv hv0 hmem
    obtain ⟨δ, hδ, hnbhd⟩ := facetRelint_nbhd_interior (by omega) h0_mem hW hx
    have hge_int : ∀ z ∈ (fun y => v + y) '' interior P₀, 1 ≤ ⟪w, z⟫ := by
      intro z hz
      by_contra hlt; push Not at hlt
      have hint_v : interior ((fun y => v + y) '' P₀) = (fun y => v + y) '' interior P₀ :=
        interior_add_left_image v P₀
      let M := ‖z - x‖ + 1
      have hM : 0 < M := by positivity
      let t := min (1 : ℝ) (δ / (2 * M))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      let y := (1 - t) • x + t • z
      have hy_v : y ∈ (fun u => v + u) '' interior P₀ := by
        rw [← hint_v]
        exact convex_combo_mem_interior (convex_translate hP₀_conv v) hmem (hint_v ▸ hz) ht0 ht1
      have hy_ball : y ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = t • (z - x) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        calc t * ‖z - x‖ ≤ (δ / (2 * M)) * M :=
              mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [hM.ne']
          _ < δ := half_lt_self hδ
      have hy_lt : ⟪w, y⟫ < 1 := by
        dsimp [y]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.1]
        have := mul_pos ht0 (sub_pos.mpr hlt); linarith
      have hy_P : y ∈ interior P₀ := hnbhd y hy_ball hy_lt
      have hd := hP₀_disj 0 (Submodule.zero_mem _) v hv hv0.symm
      rw [Set.disjoint_left] at hd
      exact hd ⟨y, hy_P, by simp⟩ hy_v
    have hge_all : ∀ y ∈ (fun u => v + u) '' P₀, 1 ≤ ⟪w, y⟫ := by
      intro y hy
      have hcl : closure ((fun u => v + u) '' interior P₀) = (fun u => v + u) '' P₀ := by
        rw [← interior_add_left_image v P₀]
        exact closure_interior_of_convex (convex_translate hP₀_conv v)
          (hP₀_comp.image (continuous_const_add v)).isClosed
          ((interior_add_left_image v P₀).symm ▸ ⟨v + 0, ⟨0, h0_mem, rfl⟩⟩)
      have hsub_cl : closure ((fun u => v + u) '' interior P₀) ⊆ {z | 1 ≤ ⟪w, z⟫} :=
        closure_minimal hge_int (isClosed_le continuous_const (continuous_const.inner continuous_id))
      exact hsub_cl (hcl.symm ▸ hy)
    obtain ⟨y, hyP₀, hyEq⟩ := hmem
    dsimp only at hyEq
    have hny : -y ∈ P₀ := hP₀_neg ▸ Set.neg_mem_neg.mpr hyP₀
    have hle_ny : ⟪w, -y⟫ ≤ 1 := hFw_sup ▸ inner_le_supportFn hP₀_comp hny w
    have hge_v : 2 ≤ ⟪w, v⟫ := by
      have hxF : x ∈ P₀ := (facetRelint_subset_exposedFace (by omega) h0_mem hW hwW hx).1
      have hnx : -x ∈ P₀ := hP₀_neg ▸ Set.neg_mem_neg.mpr hxF
      have h := hge_all (v + (-x)) ⟨-x, hnx, rfl⟩
      rw [inner_add_right, inner_neg_right, hx.1] at h; linarith
    have hsum : ⟪w, v⟫ - ⟪w, -y⟫ = 1 := by
      rw [inner_neg_right, sub_neg_eq_add, ← inner_add_right, hyEq, hx.1]
    have hwv : ⟪w, v⟫ = 2 := by linarith
    have hnyF : -y ∈ F := ⟨hny, by rw [hFw_sup]; linarith⟩
    exact ⟨hwv, ⟨y, by simpa using hnyF, hyEq⟩⟩
  -- Every x ∈ facetRelint W w is covered by some v + (-F) with v ∈ lattice b, ⟪w, v⟫ = 2
  have hcov_relint : ∀ x ∈ facetRelint W w,
      ∃ v ∈ lattice b, ⟪w, v⟫ = 2 ∧ x ∈ (fun y => v + y) '' (-F) := by
    intro x hx
    obtain ⟨RP, hRP⟩ := hP₀_comp.isBounded.subset_closedBall 0
    have hseq : ∀ k : ℕ, ∃ v ∈ lattice b, v ≠ 0 ∧
        x + (((k : ℝ) + 1)⁻¹) • w ∈ (fun y => v + y) '' P₀ := by
      intro k
      let tk := ((k : ℝ) + 1)⁻¹
      have htk : 0 < tk := by positivity
      obtain ⟨v, hv, hxv⟩ := hP₀_cov (x + tk • w)
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hmem : x + tk • w ∈ P₀ := by simpa using hxv
        have hle := hFw_sup ▸ inner_le_supportFn hP₀_comp hmem w
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx.1] at hle
        have : 0 < tk * ‖w‖ ^ 2 := by positivity
        linarith
      exact ⟨v, hv, hv0, x + tk • w - v, hxv, by dsimp [tk]; abel⟩
    choose v_seq hv_seq hv0_seq hmem_seq using hseq
    have hfin_ball : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ + ‖w‖ + RP) ∩
        (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    have hmem_fin : ∀ k : ℕ, v_seq k ∈ hfin_ball.toFinset := by
      intro k
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, hv_seq k⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨y, hyP₀, hyEq⟩ := hmem_seq k
      dsimp only at hyEq
      have hyn : ‖y‖ ≤ RP := by simpa [Metric.mem_closedBall] using hRP hyP₀
      have hvEq : v_seq k = x + (((k : ℝ) + 1)⁻¹) • w - y := by rw [← hyEq]; abel
      rw [hvEq]
      have h1 := norm_sub_le (x + (((k : ℝ) + 1)⁻¹) • w) y
      have h2 := norm_add_le x ((((k : ℝ) + 1)⁻¹) • w)
      have htk1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h3 : ‖(((k : ℝ) + 1)⁻¹) • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg w) htk1
      linarith
    let f_idx : ℕ → hfin_ball.toFinset := fun k => ⟨v_seq k, hmem_fin k⟩
    obtain ⟨⟨v, hv_in⟩, hinf_coe⟩ := Finite.exists_infinite_fiber f_idx
    have hinf : (f_idx ⁻¹' {⟨v, hv_in⟩}).Infinite := Set.infinite_coe_iff.mp hinf_coe
    have hvL : v ∈ lattice b := ((Set.Finite.mem_toFinset hfin_ball).mp hv_in).2
    have hv0 : v ≠ 0 := by
      obtain ⟨k, hk⟩ := hinf.nonempty
      have : v_seq k = v := congrArg Subtype.val hk
      exact this ▸ hv0_seq k
    have hx_in_vP : x ∈ (fun y => v + y) '' P₀ := by
      have hcl : IsClosed ((fun y => v + y) '' P₀) :=
        (hP₀_comp.image (continuous_const_add v)).isClosed
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hnat : ∃ k : ℕ, f_idx k = ⟨v, hv_in⟩ ∧ ((k : ℝ) + 1)⁻¹ * ‖w‖ < ε := by
        by_contra hnone; push Not at hnone
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / ε)
        have hsub : f_idx ⁻¹' {⟨v, hv_in⟩} ⊆ (Finset.range (N + 1) : Set ℕ) := by
          intro k hk
          rw [Finset.mem_coe, Finset.mem_range]
          by_contra hge; push Not at hge
          have hle := hnone k hk
          have hk1 : ‖w‖ / ε < (k : ℝ) + 1 := by
            have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
            linarith
          have hlt : ((k : ℝ) + 1)⁻¹ * ‖w‖ < ε := by
            rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).mp hk1
            linarith
          linarith
        exact hinf ((Finset.range (N + 1)).finite_toSet.subset hsub)
      obtain ⟨k, hkEq, hklt⟩ := hnat
      have hvk : v_seq k = v := congrArg Subtype.val hkEq
      refine ⟨x + (((k : ℝ) + 1)⁻¹) • w, hvk ▸ hmem_seq k, ?_⟩
      rw [dist_eq_norm, show x - (x + (((k : ℝ) + 1)⁻¹) • w) = -((((k : ℝ) + 1)⁻¹) • w) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hklt
    obtain ⟨hwv, hxF⟩ := htouch3 x hx v hvL hv0 hx_in_vP
    exact ⟨v, hvL, hwv, hxF⟩
  -- Pick a base point p₀ ∈ facetRelint W w and a vector v₀ ∈ lattice b with ⟪w, v₀⟫ = 2!
  obtain ⟨p₀, hp₀⟩ := facetRelint_nonempty (by omega) h0_mem hW hwW
  obtain ⟨v₀, hv₀L, hv₀_w, _⟩ := hcov_relint p₀ hp₀
  -- Define L₀ = {u ∈ lattice b | ⟪w, u⟫ = 0} and prove U = V
  let L₀ : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {u | u ∈ lattice b ∧ ⟪w, u⟫ = 0}
      zero_mem' := ⟨Submodule.zero_mem _, inner_zero_right w⟩
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by rw [inner_add_right, ha.2, hb.2, add_zero]⟩
      neg_mem' := fun ha => ⟨Submodule.neg_mem _ ha.1, by rw [inner_neg_right, ha.2, neg_zero]⟩ }
  let U₃ := ⋃ u ∈ (L₀ : Set (EuclideanSpace ℝ (Fin 3))), (fun y => u + y) '' F
  let V₃ := ⋃ u ∈ (L₀ : Set (EuclideanSpace ℝ (Fin 3))), (fun y => (v₀ + u) + y) '' (-F)
  have hV₃_closed : IsClosed V₃ := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    obtain ⟨RF, hRF⟩ := hFcomp.isBounded.subset_closedBall 0
    have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖z‖ + 1 + RF + ‖v₀‖) ∩
        (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    let G := ⋃ u ∈ hfin.toFinset.filter (fun u => u ∈ L₀), (fun y => (v₀ + u) + y) '' (-F)
    have hGc : IsClosed G :=
      isClosed_biUnion_finset fun u _ =>
        (hFcomp.neg.image (continuous_const_add (v₀ + u))).isClosed
    have hz_notG : z ∉ G := fun h => by
      obtain ⟨u, hu, hmem⟩ := Set.mem_iUnion₂.mp h
      exact hz (Set.mem_biUnion (Finset.mem_filter.mp hu).2 hmem)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hGc.isOpen_compl z hz_notG
    refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun y hy hyV => ?_⟩
    obtain ⟨u, huL₀, x, hxneg, rfl⟩ := Set.mem_iUnion₂.mp hyV
    have hxn : ‖x‖ ≤ RF := by
      have : -x ∈ F := Set.mem_neg.mp hxneg
      simpa [Metric.mem_closedBall, norm_neg] using hRF this
    have hdist1 : ‖(v₀ + u) + x - z‖ < 1 :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (min_le_left _ _)
    have hu_norm : ‖u‖ ≤ ‖z‖ + 1 + RF + ‖v₀‖ := by
      have huEq : u = ((v₀ + u) + x - z) + z - x - v₀ := by abel
      rw [huEq]
      have h1 := norm_sub_le (((v₀ + u) + x - z) + z - x) v₀
      have h2 := norm_sub_le (((v₀ + u) + x - z) + z) x
      have h3 := norm_add_le ((v₀ + u) + x - z) z
      linarith
    have hu_in : u ∈ hfin.toFinset.filter (fun u => u ∈ L₀) :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu_norm, huL₀.1⟩, huL₀⟩
    exact hball (Metric.ball_subset_ball (min_le_right _ _) hy)
      (Set.mem_biUnion hu_in ⟨x, hxneg, rfl⟩)
  have hU₃_sub_V₃ : U₃ ⊆ V₃ := by
    refine Set.iUnion₂_subset fun u huL₀ => ?_
    have hrel_sub : (fun y => u + y) '' facetRelint W w ⊆ V₃ := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hvL, hvw, y, hyneg, hyEq⟩ := hcov_relint x hx
      have hdiff_L₀ : u + v - v₀ ∈ L₀ :=
        ⟨Submodule.sub_mem _ (Submodule.add_mem _ huL₀.1 hvL) hv₀L,
         by rw [inner_sub_right, inner_add_right, huL₀.2, hvw, hv₀_w]; ring⟩
      refine Set.mem_biUnion hdiff_L₀ ⟨y, hyneg, ?_⟩
      rw [← hyEq]; abel
    have hcl_F : closure ((fun y => u + y) '' facetRelint W w) = (fun y => u + y) '' F := by
      rw [closure_add_left_image u (facetRelint W w),
        closure_facetRelint_eq_exposedFace (by omega) h0_mem hW hwW]
    rw [← hcl_F]
    exact closure_minimal hrel_sub hV₃_closed
  have hU₃_eq_V₃ : U₃ = V₃ := by
    have hrefl_img : (fun z => v₀ - z) '' U₃ = V₃ := by
      ext z
      simp only [U₃, V₃, mem_image, mem_iUnion]
      constructor
      · rintro ⟨_, ⟨u, huL₀, x, hxF, rfl⟩, rfl⟩
        refine ⟨-u, L₀.neg_mem huL₀, -x, Set.neg_mem_neg.mpr hxF, by abel⟩
      · rintro ⟨u, huL₀, x, hxneg, rfl⟩
        refine ⟨(-u) + (-x), ⟨-u, L₀.neg_mem huL₀, -x, Set.mem_neg.mp hxneg, rfl⟩, by abel⟩
    apply Subset.antisymm hU₃_sub_V₃
    intro z hz
    have h1 : v₀ - z ∈ U₃ := by
      rw [← hrefl_img] at hz
      obtain ⟨y, hyU, hyEq⟩ := hz
      dsimp only at hyEq
      have : v₀ - z = y := by rw [← hyEq]; abel
      rwa [this]
    have h2 : v₀ - z ∈ V₃ := hU₃_sub_V₃ h1
    rw [← hrefl_img] at h2
    obtain ⟨y, hyU, hyEq⟩ := h2
    have : z = y := by
      have := congrArg (fun t => v₀ - t) hyEq
      simpa [sub_sub_cancel] using this.symm
    rwa [this]
  -- Transport (F, L₀, v₀) into ℝ² using orthonormal basis with b_w 0 = ‖w‖⁻¹ • w!
  let w₀ := ‖w‖⁻¹ • w
  have hw₀_norm : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  obtain ⟨bw, hbw0⟩ := exists_orthonormalBasis_with_first w₀ hw₀_norm
  let ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bw 1 + y 1 • bw 2
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bw 1, bw 1⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 1, one_pow]
        have h22 : ⟪bw 2, bw 2⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 2, one_pow]
        have h12 : ⟪bw 1, bw 2⟫ = 0 := bw.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bw 1 + y 1 • bw 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bw 1) (bw 2)]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hι_orth : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪w, ι y⟫ = 0 := fun y => by
    have hw_eq : w = ‖w‖ • bw 0 := by
      rw [hbw0]; dsimp [w₀]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    rw [hw_eq]
    change ⟪‖w‖ • bw 0, y 0 • bw 1 + y 1 • bw 2⟫ = 0
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]
    ring
  have hι_surj : ∀ z : EuclideanSpace ℝ (Fin 3), ⟪w, z⟫ = 0 → ∃ y : EuclideanSpace ℝ (Fin 2), ι y = z := by
    intro z hzw
    refine ⟨WithLp.toLp 2 ![⟪bw 1, z⟫, ⟪bw 2, z⟫], ?_⟩
    have h0z : ⟪bw 0, z⟫ = 0 := by
      rw [hbw0]; dsimp [w₀]; rw [real_inner_smul_left, hzw, mul_zero]
    have hsum := bw.sum_repr z
    rw [Fin.sum_univ_three, bw.repr_apply_apply, bw.repr_apply_apply, bw.repr_apply_apply,
      h0z, zero_smul, zero_add] at hsum
    exact hsum
  -- K = ι⁻¹ (F - p₀) is a convexHull of a finset in ℝ² with 0 ∈ interior K!
  have hF_hull : F = convexHull ℝ ((S₀.filter (fun s => ⟪w, s⟫ = 1)) : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hneS₀ : S₀.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P₀ := interior_subset h0_mem
      dsimp [P₀] at this; rw [h, Finset.coe_empty, convexHull_empty] at this; exact this
    have h := exposedFace_convexHull_filter S₀ hneS₀ w
    change F = convexHull ℝ ((S₀.filter (fun s => ⟪w, s⟫ = supportFn P₀ w)) : Set (EuclideanSpace ℝ (Fin 3))) at h
    rwa [hFw_sup] at h
  let SF := S₀.filter (fun s => ⟪w, s⟫ = 1)
  let π_w : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bw 1, z⟫, ⟪bw 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hπ_ι : ∀ y, π_w (ι y) = y := fun y => by
    have h11 : ⟪bw 1, bw 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 1, one_pow]
    have h22 : ⟪bw 2, bw 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 2, one_pow]
    have h12 : ⟪bw 1, bw 2⟫ = 0 := bw.orthonormal.2 (by decide)
    ext i; fin_cases i
    · change ⟪bw 1, y 0 • bw 1 + y 1 • bw 2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, h12]; ring
    · change ⟪bw 2, y 0 • bw 1 + y 1 • bw 2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (bw 1) (bw 2), h12, h22]; ring
  have hι_π : ∀ z, ⟪w, z⟫ = 0 → ι (π_w z) = z := fun z hzw => by
    obtain ⟨y, rfl⟩ := hι_surj z hzw
    rw [hπ_ι]
  let SK : Finset (EuclideanSpace ℝ (Fin 2)) := SF.image (fun s => π_w (s - p₀))
  let K := convexHull ℝ (SK : Set (EuclideanSpace ℝ (Fin 2)))
  have hF_img_K : F = (fun y => p₀ + ι y) '' K := by
    have haff : (fun y => p₀ + ι y) '' K = convexHull ℝ ((fun y => p₀ + ι y) '' (SK : Set (EuclideanSpace ℝ (Fin 2)))) := by
      let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (AffineMap.const ℝ _ p₀) + ι.toLinearMap.toAffineMap
      have hA : ∀ y, Amap y = p₀ + ι y := fun _ => rfl
      simpa [hA] using Amap.image_convexHull (SK : Set (EuclideanSpace ℝ (Fin 2)))
    rw [haff, hF_hull]
    congr 1
    ext z
    simp only [SK, Finset.coe_image, mem_image, Finset.mem_coe, SF, Finset.mem_filter]
    constructor
    · rintro ⟨hzS₀, hwz⟩
      refine ⟨π_w (z - p₀), ⟨z, ⟨hzS₀, hwz⟩, rfl⟩, ?_⟩
      have h0 : ⟪w, z - p₀⟫ = 0 := by rw [inner_sub_right, hwz, hp₀.1, sub_self]
      rw [hι_π _ h0]; abel
    · rintro ⟨_, ⟨s, ⟨hsS₀, hws⟩, rfl⟩, rfl⟩
      have h0 : ⟪w, s - p₀⟫ = 0 := by rw [inner_sub_right, hws, hp₀.1, sub_self]
      rw [hι_π _ h0]
      exact ⟨by simpa using hsS₀, by simpa using hws⟩
  have hK_mem : ∀ y, y ∈ K ↔ p₀ + ι y ∈ F := fun y => by
    rw [hF_img_K]
    constructor
    · exact fun hy => ⟨y, hy, rfl⟩
    · rintro ⟨y', hy', hEq⟩
      have : y' = y := ι.injective (add_left_cancel hEq)
      rwa [← this]
  -- 0 ∈ interior K (since p₀ ∈ facetRelint W w)
  have h0_K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K := by
    have hall : ∀ w' ∈ W.erase w, ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 0, ⟪w', p₀ + ι y⟫ < 1 := by
      intro w' hw'
      have hne : w' ≠ w := (Finset.mem_erase.mp hw').1
      have hw'W : w' ∈ W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun y => ⟪w', p₀ + ι y⟫) :=
        continuous_const.inner (continuous_const.add ι.continuous)
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hp₀.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩)
    rw [hK_mem]
    refine facetRelint_subset_exposedFace (by omega) h0_mem hW hwW ⟨?_, ?_⟩
    · rw [inner_add_right, hp₀.1, hι_orth, add_zero]
    · intro w' hw' hne
      exact hball hy w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)
  -- Every y ∈ interior K maps to facetRelint W w!
  have hint_K_relint : ∀ y ∈ interior K, p₀ + ι y ∈ facetRelint W w := by
    intro y hy
    have hyF : p₀ + ι y ∈ F := (hK_mem y).mp (interior_subset hy)
    refine ⟨hFw_sup ▸ hyF.2, fun w' hw' hne => ?_⟩
    have hle := (mem_iff_forall_polar_extreme h0_mem hW _).mp hyF.1 w' hw'
    refine lt_of_le_of_ne hle fun heq => ?_
    have hπw'_ne : π_w w' ≠ 0 := by
      intro h0
      have hw'_col : w' = ⟪bw 0, w'⟫ • bw 0 := by
        have hsum := bw.sum_repr w'
        rw [Fin.sum_univ_three, bw.repr_apply_apply, bw.repr_apply_apply, bw.repr_apply_apply] at hsum
        have h1 : ⟪bw 1, w'⟫ = 0 := by simpa [π_w] using congrArg (fun z => z 0) h0
        have h2 : ⟪bw 2, w'⟫ = 0 := by simpa [π_w] using congrArg (fun z => z 1) h0
        rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hsum
        exact hsum.symm
      have hw'_mul : ∃ r : ℝ, w' = r • w := by
        refine ⟨⟪bw 0, w'⟫ * ‖w‖⁻¹, ?_⟩
        calc w' = ⟪bw 0, w'⟫ • bw 0 := hw'_col
          _ = ⟪bw 0, w'⟫ • (‖w‖⁻¹ • w) := by rw [hbw0]
          _ = (⟪bw 0, w'⟫ * ‖w‖⁻¹) • w := by rw [smul_smul]
      obtain ⟨r, rfl⟩ := hw'_mul
      have hr1 : r = 1 := by
        have hwy : ⟪w, p₀ + ι y⟫ = 1 := hFw_sup ▸ hyF.2
        rw [real_inner_smul_left, hwy, mul_one] at heq; exact heq
      exact hne (by rw [hr1, one_smul])
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨δ, hδ, hball⟩ := hy
    have hpn : 0 < ‖π_w w'‖ := norm_pos_iff.mpr hπw'_ne
    let y' := y + ((δ / 2) / ‖π_w w'‖) • π_w w'
    have hy'K : y' ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hδ) hpn), div_mul_cancel₀ _ hpn.ne']; linarith)
    have hle' := (mem_iff_forall_polar_extreme h0_mem hW _).mp ((hK_mem y').mp hy'K).1 w' hw'
    have hinner_ι : ⟪w', ι (π_w w')⟫ = ‖π_w w'‖ ^ 2 := by
      have h1 : ⟪w', ι (π_w w')⟫ = ⟪bw 1, w'⟫ ^ 2 + ⟪bw 2, w'⟫ ^ 2 := by
        change ⟪w', ⟪bw 1, w'⟫ • bw 1 + ⟪bw 2, w'⟫ • bw 2⟫ = _
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm w' (bw 1), real_inner_comm w' (bw 2)]; ring
      have h2 : ‖π_w w'‖ ^ 2 = ⟪bw 1, w'⟫ ^ 2 + ⟪bw 2, w'⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [π_w, RCLike.inner_apply, conj_trivial, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [h1, h2]
    dsimp [y'] at hle'
    rw [map_add, map_smul, ← add_assoc, inner_add_right, real_inner_smul_right, heq, hinner_ι] at hle'
    have : 0 < (δ / 2) / ‖π_w w'‖ * ‖π_w w'‖ ^ 2 := by positivity
    linarith
  -- Define L₂ and v₂ in ℝ²
  let L₂ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {u | ι u ∈ L₀}
      zero_mem' := by simp [L₀.zero_mem]
      add_mem' := fun ha hb => by simpa [map_add] using L₀.add_mem ha hb
      neg_mem' := fun ha => by simpa [map_neg] using L₀.neg_mem ha }
  have hL₂_fin : ∀ R : ℝ, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ (L₂ : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
    intro R
    have hfin3 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ∩
        (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    refine (hfin3.preimage (ι.injective.injOn)).subset fun u hu => ?_
    refine ⟨?_, hu.2.1⟩
    rw [Metric.mem_closedBall, dist_zero_right, ι.norm_map]
    simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
  obtain ⟨v₂, hv₂⟩ := hι_surj (v₀ - (2 : ℝ) • p₀) (by
    rw [inner_sub_right, real_inner_smul_right, hv₀_w, hp₀.1]; ring)
  have hdisj₂ : ∀ u₁ ∈ L₂, ∀ u₂ ∈ L₂, u₁ ≠ u₂ →
      Disjoint ((fun x => u₁ + x) '' interior K) ((fun x => u₂ + x) '' interior K) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    dsimp only at hEq
    have hr1 := hint_K_relint y₁ hy₁
    have hr2 := hint_K_relint y₂ hy₂
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := facetRelint_nbhd_interior (by omega) h0_mem hW hr1
    obtain ⟨δ₂, hδ₂, hnb₂⟩ := facetRelint_nbhd_interior (by omega) h0_mem hW hr2
    let t := min δ₁ δ₂ / (2 * ‖w‖)
    have ht : 0 < t := div_pos (lt_min hδ₁ hδ₂) (by positivity)
    have hz1 : p₀ + ι y₁ - t • w ∈ interior P₀ := hnb₁ _ (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hwn.ne']
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)) (by
      rw [inner_sub_right, hr1.1, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have : 0 < t * ‖w‖ ^ 2 := by positivity
      linarith)
    have hz2 : p₀ + ι y₂ - t • w ∈ interior P₀ := hnb₂ _ (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hwn.ne']
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)) (by
      rw [inner_sub_right, hr2.1, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have : 0 < t * ‖w‖ ^ 2 := by positivity
      linarith)
    have hd := hP₀_disj (ι u₁) hu₁.1 (ι u₂) hu₂.1 (fun h => hne (ι.injective h))
    rw [Set.disjoint_left] at hd
    refine hd ⟨_, hz1, rfl⟩ ⟨_, hz2, ?_⟩
    have hιEq : ι u₂ + ι y₂ = ι u₁ + ι y₁ := by
      rw [← map_add, ← map_add, hEq]
    calc ι u₂ + (p₀ + ι y₂ - t • w) = p₀ + (ι u₂ + ι y₂) - t • w := by abel
      _ = p₀ + (ι u₁ + ι y₁) - t • w := by rw [hιEq]
      _ = ι u₁ + (p₀ + ι y₁ - t • w) := by abel
  have hUV₂ : (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' K) =
      (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => (v₂ + u) + x) '' (-K)) := by
    ext y
    have h1 : (y ∈ ⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' K) ↔ p₀ + ι y ∈ U₃ := by
      simp only [U₃, mem_iUnion, mem_image]
      constructor
      · rintro ⟨u, huL₂, x, hxK, rfl⟩
        exact ⟨ι u, huL₂, p₀ + ι x, (hK_mem x).mp hxK, by rw [map_add]; abel⟩
      · rintro ⟨u, huL₀, x, hxF, hEq⟩
        obtain ⟨u', rfl⟩ := hι_surj u huL₀.2
        rw [hF_img_K] at hxF
        obtain ⟨x', hx'K, rfl⟩ := hxF
        have hyEq : u' + x' = y := ι.injective (by
          have : p₀ + ι (u' + x') = p₀ + ι y := by
            rw [map_add]
            calc p₀ + (ι u' + ι x') = ι u' + (p₀ + ι x') := by abel
              _ = p₀ + ι y := hEq
          exact add_left_cancel this)
        exact ⟨u', huL₀, x', hx'K, hyEq⟩
    have h2 : (y ∈ ⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => (v₂ + u) + x) '' (-K)) ↔ p₀ + ι y ∈ V₃ := by
      simp only [V₃, mem_iUnion, mem_image, Set.mem_neg]
      constructor
      · rintro ⟨u, huL₂, x, hxK, rfl⟩
        refine ⟨ι u, huL₂, -(p₀ + ι (-x)), by simpa using (hK_mem (-x)).mp hxK, ?_⟩
        rw [map_add, map_add, hv₂, map_neg, two_smul]; abel
      · rintro ⟨u, huL₀, x, hxF, hEq⟩
        obtain ⟨u', rfl⟩ := hι_surj u huL₀.2
        have hnx : -x ∈ F := hxF
        rw [hF_img_K] at hnx
        obtain ⟨x', hx'K, hx'Eq⟩ := hnx
        have hyEq : v₂ + u' + (-x') = y := ι.injective (by
          have hxEq : x = -(p₀ + ι x') := by
            have h := congrArg Neg.neg hx'Eq
            simpa using h.symm
          have : p₀ + ι (v₂ + u' + (-x')) = p₀ + ι y := by
            rw [map_add, map_add, hv₂, map_neg, ← hEq, hxEq, two_smul]; abel
          exact add_left_cancel this)
        exact ⟨u', huL₀, -x', by simpa using hx'K, hyEq⟩
    rw [h1, h2, hU₃_eq_V₃]
  have hK_diam := periodic_union_eq_opp_diam_2d h0_K L₂ hL₂_fin v₂ hdisj₂ hUV₂
  have hSK_ne : SK.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := interior_subset h0_K
    dsimp [K] at this; rw [h, Finset.coe_empty, convexHull_empty] at this; exact this
  have hK_ext_fin : (K.extremePoints ℝ).Finite :=
    SK.finite_toSet.subset (extremePoints_convexHull_subset_finset SK)
  have hK_symm : IsCentSymm K :=
    centSymm_of_eq_opp_diam_2d hK_ext_fin.toFinset.card SK hSK_ne ⟨hK_ext_fin, le_rfl⟩ hK_diam
  change IsCentSymm F
  rw [hF_img_K]
  have hF_img2 : (fun y => p₀ + ι y) '' K = (fun z => p₀ + z) '' (ι '' K) := by
    ext z; simp only [mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨ι y, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ => ⟨y, hy, h⟩⟩
  rw [hF_img2]
  exact isCentSymm_vadd (isCentSymm_linearIsometry_image ι hK_symm) p₀

/-- Every exposed face of a 3D parallelohedron is centrally symmetric! -/
private lemma parallelohedron_exposedFace_isCentSymm
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsParallelohedron P) :
    ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace P v) := by
  classical
  have hPsymm : IsCentSymm P := parallelohedron_isCentSymm hP
  obtain ⟨cP, hcP⟩ := hPsymm
  obtain ⟨⟨S, rfl⟩, hint, b, hcov, hdisj⟩ := hP
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  -- Translate P by -cP so that -P₀ = P₀ and 0 ∈ interior P₀!
  let S₀ := S.image (fun x => -cP + x)
  have hP₀_eq : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) = (fun x => -cP + x) '' P := by
    dsimp [S₀, P]
    rw [Finset.coe_image]
    exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-cP)).toAffineMap.image_convexHull _).symm
  set P₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hP₀_comp : IsCompact P₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hP₀_conv : Convex ℝ P₀ := convex_convexHull ℝ _
  have hP₀_neg : -P₀ = P₀ := by
    ext x
    simp only [Set.mem_neg, hP₀_eq, mem_image]
    constructor
    · rintro ⟨y, hy, hEq⟩
      refine ⟨(2 : ℝ) • cP - y, (hcP y).mp hy, ?_⟩
      have hx : x = -(-cP + y) := by
        have h := congrArg Neg.neg hEq
        simpa using h.symm
      rw [hx, two_smul]; abel
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(2 : ℝ) • cP - y, (hcP y).mp hy, ?_⟩
      rw [two_smul]; abel
  have hP₀_int_eq : interior P₀ = (fun x => -cP + x) '' interior P := by
    rw [hP₀_eq]; exact interior_add_left_image (-cP) P
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P₀ := by
    obtain ⟨y, hy⟩ := hint
    have hy' : -cP + y ∈ interior P₀ := hP₀_int_eq ▸ ⟨y, hy, rfl⟩
    have hny' : -(-cP + y) ∈ interior P₀ := by
      rw [← hP₀_neg, interior_neg_eq]
      exact Set.neg_mem_neg.mpr hy'
    have hmid := hP₀_conv.interior hy' hny' (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  have hP₀_cov : ∀ x, ∃ v ∈ lattice b, x - v ∈ P₀ := fun x => by
    obtain ⟨v, hv, hxv⟩ := hcov (x + cP)
    exact ⟨v, hv, hP₀_eq ▸ ⟨x + cP - v, hxv, by abel⟩⟩
  have hP₀_disj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior P₀) ((fun x => w + x) '' interior P₀) := by
    intro v hv w hw hvw
    rw [Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    rw [hP₀_int_eq] at hy₁ hy₂
    obtain ⟨a₁, ha₁, rfl⟩ := hy₁
    obtain ⟨a₂, ha₂, rfl⟩ := hy₂
    have hdis := hdisj v hv w hw hvw
    rw [Set.disjoint_left] at hdis
    refine hdis ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, ?_⟩
    have h := congrArg (· + cP) hEq
    have h1 : w + (-cP + a₂) + cP = w + a₂ := by abel
    have h2 : v + (-cP + a₁) + cP = v + a₁ := by abel
    rw [h1, h2] at h; exact h
  have hWfin := polarBody_extremePoints_finite S₀
  let W := hWfin.toFinset
  have hW : (W : Set (EuclideanSpace ℝ (Fin 3))) = (polarBody P₀).extremePoints ℝ := hWfin.coe_toFinset
  have hfacet_symm : ∀ w ∈ W, IsCentSymm (exposedFace P₀ w) := fun _ hwW =>
    parallelohedron_facet_isCentSymm hP₀_neg h0_mem hP₀_cov hP₀_disj hW hwW
  -- Now prove EVERY exposed face of P₀ is centrally symmetric!
  have hall₀ : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace P₀ v) := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      have hsup0 : supportFn P₀ 0 = 0 := by
        apply le_antisymm
        · exact (supportFn_le_iff hP₀_comp ⟨0, interior_subset h0_mem⟩ 0 0).mpr fun _ _ => by simp
        · simpa using inner_le_supportFn hP₀_comp (interior_subset h0_mem) 0
      have hEq : exposedFace P₀ 0 = P₀ := by
        ext x; simp [exposedFace, hsup0]
      rw [hEq]
      exact ⟨0, fun x => by simp only [smul_zero, zero_sub]; rw [← Set.mem_neg, hP₀_neg]⟩
    · let F := exposedFace P₀ v
      have hFcomp : IsCompact F := exposedFace_isCompact hP₀_comp v
      have hFconv : Convex ℝ F := exposedFace_convex hP₀_conv v
      have hFne : F.Nonempty := exposedFace_nonempty hP₀_comp ⟨0, interior_subset h0_mem⟩ v
      have hα_pos : 0 < supportFn P₀ v := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_mem
        obtain ⟨r, hr, hball⟩ := h0_mem
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hm : ((r / 2) / ‖v‖) • v ∈ P₀ := hball (by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (half_pos hr) hvn), div_mul_cancel₀ _ hvn.ne']; linarith)
        have h := inner_le_supportFn hP₀_comp hm v
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
        have : 0 < (r / 2) / ‖v‖ * ‖v‖ ^ 2 := by positivity
        exact lt_of_lt_of_le this h
      by_cases hspan : Submodule.span ℝ F = ⊤
      · -- Then (supportFn P₀ v)⁻¹ • v ∈ W, so F is a 2D facet!
        let w := (supportFn P₀ v)⁻¹ • v
        have hwW : w ∈ W := by
          rw [← Finset.mem_coe, hW, mem_extremePoints_iff_forall_segment]
          refine ⟨fun x hx => ?_, fun w₁ hw₁ w₂ hw₂ hseg => ?_⟩
          · dsimp [w]; rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_one hα_pos]
            exact inner_le_supportFn hP₀_comp hx v
          · obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
            by_cases hr₁0 : r₁ = 0
            · subst hr₁0
              have hr₂1 : r₂ = 1 := by linarith
              subst hr₂1
              exact Or.inr (by simpa using hEq)
            · by_cases hr₂0 : r₂ = 0
              · subst hr₂0
                have hr₁1 : r₁ = 1 := by linarith
                subst hr₁1
                exact Or.inl (by simpa using hEq)
              · left
                have hr₁p : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr₁0)
                have hr₂p : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm hr₂0)
                apply sub_eq_zero.mp
                apply inner_zero_of_spanning' hspan
                intro x hxF
                have hwx : ⟪w, x⟫ = 1 := by
                  dsimp [w]; rw [real_inner_smul_left, hxF.2, inv_mul_cancel₀ hα_pos.ne']
                have h1 := hw₁ x hxF.1
                have h2 := hw₂ x hxF.1
                have hsum : r₁ * ⟪w₁, x⟫ + r₂ * ⟪w₂, x⟫ = 1 := by
                  rw [← hwx, ← hEq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
                have hw₁x := (eq_of_convex_comb_eq_max h1 h2 hr₁p hr₂p hr12 hsum).1
                rw [inner_sub_left, hwx, hw₁x, sub_self]
        have hFeq : F = exposedFace P₀ w := by
          ext x
          have hsupw : supportFn P₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_mem hW hwW
          simp only [F, exposedFace, Set.mem_ofPred_eq, hsupw, w, real_inner_smul_left]
          constructor
          · rintro ⟨hx, hEq⟩; exact ⟨hx, by rw [hEq, inv_mul_cancel₀ hα_pos.ne']⟩
          · rintro ⟨hx, hEq⟩
            exact ⟨hx, by
              have := congrArg (supportFn P₀ v * ·) hEq
              rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul, mul_one] at this⟩
        change IsCentSymm F
        rw [hFeq]
        exact hfacet_symm w hwW
      · -- Submodule.span ℝ F ≠ ⊤, and F ⊆ {x | ⟪v, x⟫ = α}, so F lies in a 1D line, hence is a segment!
        have horth : (Submodule.span ℝ F)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hspan
        obtain ⟨z, hz, hz0⟩ := ((Submodule.span ℝ F)ᗮ.ne_bot_iff).mp horth
        have hzF : ∀ x ∈ F, ⟪z, x⟫ = 0 := fun x hx =>
          (Submodule.mem_orthogonal' _ _).mp hz x (Submodule.subset_span hx)
        obtain ⟨x₀, hx₀⟩ := hFne
        -- v and z are linearly independent since ⟪v, x₀⟫ = α > 0 and ⟪z, x₀⟫ = 0
        have hv_orth_z_dim : ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ ⟪v, e⟫ = 0 ∧ ⟪z, e⟫ = 0 ∧
            ∀ y : EuclideanSpace ℝ (Fin 3), ⟪v, y⟫ = 0 → ⟪z, y⟫ = 0 → ∃ t : ℝ, y = t • e := by
          have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let v₁ := ‖v‖⁻¹ • v
          have hv₁ : ‖v₁‖ = 1 := by
            dsimp [v₁]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
          obtain ⟨bv, hbv0⟩ := exists_orthonormalBasis_with_first v₁ hv₁
          -- Project z onto span {bv 1, bv 2}; it is nonzero since z is not parallel to v!
          let z' := ⟪bv 1, z⟫ • bv 1 + ⟪bv 2, z⟫ • bv 2
          have hz'0 : z' ≠ 0 := by
            intro h0
            have h1 : ⟪bv 1, z⟫ = 0 := by
              have := congrArg (fun u => ⟪bv 1, u⟫) h0
              simpa [z', inner_add_right, real_inner_smul_right,
                real_inner_self_eq_norm_sq, bv.orthonormal.1 1,
                bv.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)] using this
            have h2 : ⟪bv 2, z⟫ = 0 := by
              have := congrArg (fun u => ⟪bv 2, u⟫) h0
              simpa [z', inner_add_right, real_inner_smul_right,
                real_inner_self_eq_norm_sq, bv.orthonormal.1 2,
                bv.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)] using this
            have hz_col : z = ⟪bv 0, z⟫ • bv 0 := by
              have hsum := bv.sum_repr z
              rw [Fin.sum_univ_three, bv.repr_apply_apply, bv.repr_apply_apply, bv.repr_apply_apply,
                h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hsum
              exact hsum.symm
            have hzx₀ : ⟪bv 0, z⟫ * (‖v‖⁻¹ * supportFn P₀ v) = 0 := by
              calc ⟪bv 0, z⟫ * (‖v‖⁻¹ * supportFn P₀ v)
                  = ⟪bv 0, z⟫ * (‖v‖⁻¹ * ⟪v, x₀⟫) := by rw [hx₀.2]
                _ = ⟪⟪bv 0, z⟫ • (‖v‖⁻¹ • v), x₀⟫ := by
                    rw [real_inner_smul_left, real_inner_smul_left]
                _ = ⟪⟪bv 0, z⟫ • bv 0, x₀⟫ := by rw [hbv0]
                _ = ⟪z, x₀⟫ := by rw [← hz_col]
                _ = 0 := hzF x₀ hx₀
            have h0c : ⟪bv 0, z⟫ = 0 := by
              rcases mul_eq_zero.mp hzx₀ with h | h
              · exact h
              · exact absurd h (mul_ne_zero (inv_ne_zero hvn.ne') hα_pos.ne')
            apply hz0; rw [hz_col, h0c, zero_smul]
          let e0 := (-⟪bv 2, z⟫) • bv 1 + ⟪bv 1, z⟫ • bv 2
          have he0_norm_sq : ‖e0‖ ^ 2 = ‖z'‖ ^ 2 := by
            have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
            have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
            have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            dsimp [e0, z']
            simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
              h11, h22, h12, real_inner_comm (bv 1) (bv 2)]
            ring
          have he0_ne : e0 ≠ 0 := by
            intro h; rw [h, norm_zero, zero_pow two_ne_zero] at he0_norm_sq
            exact hz'0 (norm_eq_zero.mp (sq_eq_zero_iff.mp he0_norm_sq.symm))
          have he0n : 0 < ‖e0‖ := norm_pos_iff.mpr he0_ne
          let e := ‖e0‖⁻¹ • e0
          have he_norm : ‖e‖ = 1 := by
            dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he0n.ne']
          have hve : ⟪v, e⟫ = 0 := by
            have hv_eq : v = ‖v‖ • bv 0 := by
              rw [hbv0]; dsimp [v₁]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
            rw [hv_eq]; dsimp [e, e0]
            rw [real_inner_smul_left, real_inner_smul_right, inner_add_right,
              real_inner_smul_right, real_inner_smul_right,
              bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
              bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]; ring
          have hze : ⟪z, e⟫ = 0 := by
            dsimp [e, e0]
            rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_comm z (bv 1), real_inner_comm z (bv 2)]; ring
          refine ⟨e, he_norm, hve, hze, fun y hvy hzy => ?_⟩
          have hy0 : ⟪bv 0, y⟫ = 0 := by
            rw [hbv0]; dsimp [v₁]; rw [real_inner_smul_left, hvy, mul_zero]
          have hsum_y := bv.sum_repr y
          rw [Fin.sum_univ_three, bv.repr_apply_apply, bv.repr_apply_apply, bv.repr_apply_apply,
            hy0, zero_smul, zero_add] at hsum_y
          have hzy' : ⟪bv 1, z⟫ * ⟪bv 1, y⟫ + ⟪bv 2, z⟫ * ⟪bv 2, y⟫ = 0 := by
            have := hzy
            rw [← hsum_y, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_comm (bv 1) z, real_inner_comm (bv 2) z] at this
            linarith
          have hz_sq_pos : 0 < ⟪bv 1, z⟫ ^ 2 + ⟪bv 2, z⟫ ^ 2 := by
            have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
            have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
            have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
            have hnsq : ‖z'‖ ^ 2 = ⟪bv 1, z⟫ ^ 2 + ⟪bv 2, z⟫ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq]; dsimp [z']
              simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                h11, h22, h12, real_inner_comm (bv 1) (bv 2)]; ring
            rw [← hnsq]
            exact sq_pos_of_pos (norm_pos_iff.mpr hz'0)
          let c := (-⟪bv 2, z⟫ * ⟪bv 1, y⟫ + ⟪bv 1, z⟫ * ⟪bv 2, y⟫) / (⟪bv 1, z⟫ ^ 2 + ⟪bv 2, z⟫ ^ 2)
          refine ⟨c * ‖e0‖, ?_⟩
          have hc_eq : y = c • e0 := by
            rw [← hsum_y]; dsimp [e0]
            rw [smul_add, smul_smul, smul_smul]
            congr 1
            · congr 1; dsimp [c]; field_simp [hz_sq_pos.ne']; linear_combination ⟪bv 1, z⟫ * hzy'
            · congr 1; dsimp [c]; field_simp [hz_sq_pos.ne']; linear_combination ⟪bv 2, z⟫ * hzy'
          dsimp [e]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ he0n.ne', mul_one]
          exact hc_eq
        obtain ⟨e, he, _, _, hline⟩ := hv_orth_z_dim
        have hF_line : ∀ x ∈ F, ∃ t : ℝ, x = x₀ + t • e := by
          intro x hx
          have hvdiff : ⟪v, x - x₀⟫ = 0 := by rw [inner_sub_right, hx.2, hx₀.2, sub_self]
          have hzdiff : ⟪z, x - x₀⟫ = 0 := by rw [inner_sub_right, hzF x hx, hzF x₀ hx₀, sub_self]
          obtain ⟨t, ht⟩ := hline (x - x₀) hvdiff hzdiff
          exact ⟨t, by rw [← ht]; abel⟩
        obtain ⟨a, b, _, hFseg, _⟩ := convex_compact_line_eq_segment hFcomp hFconv ⟨x₀, hx₀⟩ he hF_line
        change IsCentSymm F
        rw [hFseg]
        exact isCentSymm_segment _ _
  -- Transport back from P₀ to P = cP + P₀
  intro v
  have hP_back : P = (fun x => cP + x) '' P₀ := by
    ext x; simp only [hP₀_eq, mem_image]
    constructor
    · intro hx; exact ⟨-cP + x, ⟨x, hx, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
  have hF_back : exposedFace P v = (fun x => cP + x) '' exposedFace P₀ v := by
    ext x
    simp only [exposedFace, Set.mem_ofPred_eq, mem_image]
    conv_lhs => rw [hP_back, supportFn_vadd hP₀_comp ⟨0, interior_subset h0_mem⟩ cP v]
    simp only [mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hEq⟩
      rw [inner_add_right] at hEq
      exact ⟨y, ⟨hy, by linarith⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hEq⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [inner_add_right, hEq]⟩
  rw [hF_back]
  exact isCentSymm_vadd (hall₀ v) cP

/-! ### Section 5: Pillar 3 — 2D Boundary Connectedness, 3D Zonotope Peeling, and Main Theorem -/

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α] [LinearOrder β]
    [TopologicalSpace β] [OrderTopology β]
    (s : Finset (EuclideanSpace ℝ (Fin 2))) (hs : s.Nonempty)
    (f : EuclideanSpace ℝ (Fin 2) → α → β) (hf : ∀ w ∈ s, Continuous (f w)) :
    Continuous (fun a => s.sup' hs (fun w => f w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert w t hwt ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun a => (insert w t).sup' hs (fun z => f z a)) =
          (fun a => max (f w a) (t.sup' ht (fun z => f z a))) := by
        ext a; exact Finset.sup'_insert ht (fun z => f z a)
      rw [heq]
      exact (hf w (Finset.mem_insert_self w t)).max
        (ih ht (fun z hz => hf z (Finset.mem_insert_of_mem hz)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf w (Finset.mem_singleton_self w)

private lemma boundary_connected_2d
    {S W : Finset (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))).extremePoints ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hedge : ∀ w ∈ W, ∀ p ∈ exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) w,
      ∀ q ∈ exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) w,
      p ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ →
      q ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ →
      g p = g q) :
    ∀ p ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ,
    ∀ q ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ,
    g p = g q := by
  classical
  set Q := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hQcomp : IsCompact Q := S.finite_toSet.isCompact_convexHull ℝ
  have hQconv : Convex ℝ Q := convex_convexHull ℝ _
  have hQne : Q.Nonempty := ⟨0, interior_subset h0⟩
  obtain ⟨RQ, hRQ⟩ := hQcomp.isBounded.subset_closedBall 0
  have hRQ0 : 0 ≤ RQ := by
    have := hRQ (interior_subset h0); simpa [Metric.mem_closedBall] using this
  -- W is nonempty
  have hWne : W.Nonempty := by
    by_contra hWe
    rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![RQ + 1, 0]
    have hbig : big ∈ Q := by
      rw [mem_iff_forall_polar_extreme h0 hW]
      intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
    have hbn := hRQ hbig
    rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0val : big 0 = RQ + 1 := rfl
    rw [h0val, abs_of_pos (by linarith)] at hge
    linarith
  -- Boundary bd = ⋃ w ∈ W, exposedFace Q w
  let bd : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ w ∈ W, exposedFace Q w
  have hbd_closed : IsClosed bd :=
    isClosed_biUnion_finset fun w _ => (exposedFace_isCompact hQcomp w).isClosed
  have hbd_mem : ∀ x, x ∈ bd ↔ x ∈ Q ∧ ∃ w ∈ W, ⟪w, x⟫ = 1 := by
    intro x
    simp only [bd, mem_iUnion, exposedFace, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hxQ, hEq⟩
      exact ⟨hxQ, w, hw, by rwa [polar_extreme_supportFn_eq_one (by omega) h0 hW hw] at hEq⟩
    · rintro ⟨hxQ, w, hw, hEq⟩
      exact ⟨w, hw, hxQ, by rw [polar_extreme_supportFn_eq_one (by omega) h0 hW hw]; exact hEq⟩
  -- Every extreme point of Q lies on bd
  have hext_mem_bd : ∀ p ∈ Q.extremePoints ℝ, p ∈ bd := by
    intro p hp
    rw [hbd_mem]
    refine ⟨hp.1, ?_⟩
    by_contra hnone; push Not at hnone
    have hp_int : p ∈ interior Q := by
      rw [mem_interior_iff_forall_polar_extreme (by omega) h0 hW]
      intro w hw
      exact lt_of_le_of_ne ((mem_iff_forall_polar_extreme h0 hW p).mp hp.1 w hw) (hnone w hw)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int
    obtain ⟨r, hr, hball⟩ := hp_int
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he1 : ‖e1‖ = 1 := by
      have : ‖e1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp [e1]
      nlinarith [norm_nonneg e1]
    have h1 : p + (r / 2) • e1 ∈ Q := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he1, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith)
    have h2 : p - (r / 2) • e1 ∈ Q := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he1, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith)
    have hmid : midpoint ℝ (p + (r / 2) • e1) (p - (r / 2) • e1) = p := by
      rw [midpoint_eq_smul_add,
        show (p + (r / 2) • e1) + (p - (r / 2) • e1) = (2 : ℝ) • p by rw [two_smul]; abel,
        smul_smul]; norm_num
    have hseg_mid : p ∈ segment ℝ (p + (r / 2) • e1) (p - (r / 2) • e1) := by
      have hm' := midpoint_mem_segment (𝕜 := ℝ) (p + (r / 2) • e1) (p - (r / 2) • e1)
      rwa [hmid] at hm'
    rcases (mem_extremePoints_iff_forall_segment.mp hp).2 _ h1 _ h2 hseg_mid with h | h
    · have : e1 = 0 := (smul_eq_zero.mp (add_eq_left.mp h)).resolve_left (half_pos hr).ne'
      rw [this, norm_zero] at he1; norm_num at he1
    · have : e1 = 0 := (smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left (half_pos hr).ne'
      rw [this, norm_zero] at he1; norm_num at he1
  -- bd is preconnected via continuous surjection ψ : ℝ → bd
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hφ_cont : Continuous φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  have hφ_norm : ∀ t, ‖φ t‖ = 1 := fun t => by
    have hsq : ‖φ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [φ, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [Real.cos_sq_add_sin_sq t, sq (Real.cos t), sq (Real.sin t)]
    nlinarith [norm_nonneg (φ t)]
  let M : ℝ → ℝ := fun t => W.sup' hWne (fun w => ⟪w, φ t⟫)
  have hM_cont : Continuous M :=
    continuous_finset_sup' W hWne (fun w t => ⟪w, φ t⟫) fun w _ =>
      continuous_const.inner hφ_cont
  have hM_pos : ∀ t, 0 < M t := by
    intro t
    have hnot : (RQ + 1) • φ t ∉ Q := by
      intro hm
      have hbn := hRQ hm
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hφ_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)] at hbn
      linarith
    rw [mem_iff_forall_polar_extreme h0 hW] at hnot
    push Not at hnot
    obtain ⟨w, hwW, hgt⟩ := hnot
    rw [real_inner_smul_right] at hgt
    have hw_pos : 0 < ⟪w, φ t⟫ := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ RQ + 1 by linarith) h
      linarith
    exact lt_of_lt_of_le hw_pos (Finset.le_sup' (fun z => ⟪z, φ t⟫) hwW)
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (M t)⁻¹ • φ t
  have hψ_cont : Continuous ψ := (hM_cont.inv₀ fun t => (hM_pos t).ne').smul hφ_cont
  have hψ_range : ψ '' univ = bd := by
    ext x
    simp only [mem_image, mem_univ, true_and, hbd_mem]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(mem_iff_forall_polar_extreme h0 hW _).mpr fun w hw => ?_, ?_⟩
      · dsimp [ψ]
        rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_one (hM_pos t)]
        exact Finset.le_sup' (fun z => ⟪z, φ t⟫) hw
      · obtain ⟨w, hwW, hwEq⟩ := Finset.exists_mem_eq_sup' hWne (fun z => ⟪z, φ t⟫)
        refine ⟨w, hwW, ?_⟩
        dsimp [ψ, M]; rw [real_inner_smul_right, ← hwEq, inv_mul_cancel₀ (hM_pos t).ne']
    · rintro ⟨hxQ, w₀, hw₀W, hw₀x⟩
      have hx0 : x ≠ 0 := by intro h; subst h; simp at hw₀x
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := real_inner_self_eq_norm_sq u
        rw [hu_norm, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
        simp only [RCLike.inner_apply, conj_trivial] at h
        linarith [sq (u 0), sq (u 1)]
      have hu0_le : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (u 1)]
      let t := if 0 ≤ u 1 then Real.arccos (u 0) else -Real.arccos (u 0)
      have hφt : φ t = u := by
        ext i; fin_cases i
        · simp only [Fin.mk_zero, φ, t, Matrix.cons_val_zero]
          split_ifs
          · exact Real.cos_arccos hu0_le.1 hu0_le.2
          · rw [Real.cos_neg]; exact Real.cos_arccos hu0_le.1 hu0_le.2
        · simp only [Fin.mk_one, φ, t, Matrix.cons_val_one, Matrix.cons_val_zero]
          split_ifs with h
          · rw [Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith, Real.sqrt_sq h]
          · rw [Real.sin_neg, Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith,
              Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge h), neg_neg]
      have hMt : M t = ‖x‖⁻¹ := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro w hw
          rw [hφt]; dsimp [u]; rw [real_inner_smul_right]
          have hle := (mem_iff_forall_polar_extreme h0 hW x).mp hxQ w hw
          have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hxn).le
          simpa using this
        · calc ‖x‖⁻¹ = ⟪w₀, φ t⟫ := by
                rw [hφt]; dsimp [u]; rw [real_inner_smul_right, hw₀x, mul_one]
            _ ≤ M t := Finset.le_sup' (fun z => ⟪z, φ t⟫) hw₀W
      refine ⟨t, ?_⟩
      dsimp [ψ]
      rw [hMt, hφt, inv_inv]
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  have hbd_preconn : IsPreconnected bd := by
    rw [← hψ_range]
    exact isPreconnected_univ.image ψ hψ_cont.continuousOn
  -- Now prove g is constant on Q.extremePoints ℝ
  intro p₀ hp₀ q hq
  let W₁ := W.filter (fun w => ∃ p ∈ Q.extremePoints ℝ, p ∈ exposedFace Q w ∧ g p = g p₀)
  let W₂ := W.filter (fun w => ∃ p ∈ Q.extremePoints ℝ, p ∈ exposedFace Q w ∧ g p ≠ g p₀)
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ w ∈ W₁, exposedFace Q w
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ w ∈ W₂, exposedFace Q w
  have hC₁_closed : IsClosed C₁ :=
    isClosed_biUnion_finset fun w _ => (exposedFace_isCompact hQcomp w).isClosed
  have hC₂_closed : IsClosed C₂ :=
    isClosed_biUnion_finset fun w _ => (exposedFace_isCompact hQcomp w).isClosed
  have hbd_sub : bd ⊆ C₁ ∪ C₂ := by
    intro x hx
    obtain ⟨w, hwW, hxw⟩ := Set.mem_iUnion₂.mp hx
    -- exposedFace Q w is compact convex nonempty, so it has an extreme point!
    have hFw_comp : IsCompact (exposedFace Q w) := exposedFace_isCompact hQcomp w
    have hFw_conv : Convex ℝ (exposedFace Q w) := exposedFace_convex hQconv w
    have hFw_ext_ne : ((exposedFace Q w).extremePoints ℝ).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      have hcl := closure_convexHull_extremePoints hFw_comp hFw_conv
      rw [he, convexHull_empty, closure_empty] at hcl
      have : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) := hcl ▸ hxw
      exact this
    obtain ⟨r, hr_ext⟩ := hFw_ext_ne
    have hrQ : r ∈ Q.extremePoints ℝ := exposedFace_extremePoints_subset hQcomp w hr_ext
    by_cases hgr : g r = g p₀
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hwW, r, hrQ, hr_ext.1, hgr⟩) hxw)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hwW, r, hrQ, hr_ext.1, hgr⟩) hxw)
  have hC₁C₂_disj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w₁, hw₁, hxw₁⟩ := Set.mem_iUnion₂.mp hx1
    obtain ⟨w₂, hw₂, hxw₂⟩ := Set.mem_iUnion₂.mp hx2
    obtain ⟨hw₁W, r₁, hr₁Q, hr₁F, hgr₁⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨hw₂W, r₂, hr₂Q, hr₂F, hgr₂⟩ := Finset.mem_filter.mp hw₂
    have hw_ne : w₁ ≠ w₂ := by
      intro heq; subst heq
      exact hgr₂ ((hedge w₁ hw₁W r₂ hr₂F r₁ hr₁F hr₂Q hr₁Q).trans hgr₁)
    have hwx1 : ⟪w₁, x⟫ = 1 := (polar_extreme_supportFn_eq_one (by omega) h0 hW hw₁W) ▸ hxw₁.2
    have hwx2 : ⟪w₂, x⟫ = 1 := (polar_extreme_supportFn_eq_one (by omega) h0 hW hw₂W) ▸ hxw₂.2
    -- w₁ and w₂ span ℝ² (linearly independent in ℝ²)
    have hspan12 : Submodule.span ℝ ({w₁, w₂} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
      have hli : LinearIndependent ℝ (![w₁, w₂] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        rw [Fin.sum_univ_two] at hf
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hf
        have hsum0 : f 0 + f 1 = 0 := by
          have := congrArg (fun z => ⟪z, x⟫) hf
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hwx1, hwx2,
            inner_zero_left] at this
          linarith
        have hdiff : f 0 • (w₁ - w₂) = 0 := by
          have hf1 : f 1 = -f 0 := by linarith
          rw [hf1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hf
          exact hf
        have hf0 : f 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hw_ne)
        have hf1 : f 1 = 0 := by linarith
        intro i; fin_cases i <;> assumption
      have hcard : Module.finrank ℝ (Submodule.span ℝ (range (![w₁, w₂] : Fin 2 → EuclideanSpace ℝ (Fin 2)))) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [finrank_span_eq_card hli, finrank_euclideanSpace, Fintype.card_fin]
      have htop := Submodule.eq_top_of_finrank_eq hcard
      have hrng : range (![w₁, w₂] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = {w₁, w₂} := by
        ext z
        simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
               fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
      rwa [hrng] at htop
    -- exposedFace Q (w₁ + w₂) = {x}, so x ∈ Q.extremePoints ℝ!
    have hsup12 : supportFn Q (w₁ + w₂) = 2 := by
      apply le_antisymm
      · rw [supportFn_le_iff hQcomp hQne]
        intro y hy
        rw [inner_add_left]
        linarith [(mem_iff_forall_polar_extreme h0 hW y).mp hy w₁ hw₁W,
          (mem_iff_forall_polar_extreme h0 hW y).mp hy w₂ hw₂W]
      · have : ⟪w₁ + w₂, x⟫ = 2 := by rw [inner_add_left, hwx1, hwx2]; norm_num
        rw [← this]; exact inner_le_supportFn hQcomp hxw₁.1 (w₁ + w₂)
    have hF12 : exposedFace Q (w₁ + w₂) = {x} := by
      ext y
      simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, hsup12]
      constructor
      · rintro ⟨hyQ, hsum2⟩
        have h1 := (mem_iff_forall_polar_extreme h0 hW y).mp hyQ w₁ hw₁W
        have h2 := (mem_iff_forall_polar_extreme h0 hW y).mp hyQ w₂ hw₂W
        rw [inner_add_left] at hsum2
        have hy1 : ⟪w₁, y⟫ = 1 := by linarith
        have hy2 : ⟪w₂, y⟫ = 1 := by linarith
        apply sub_eq_zero.mp
        apply inner_zero_of_spanning' hspan12
        intro z hz
        rcases hz with rfl | rfl
        · rw [real_inner_comm, inner_sub_right, hy1, hwx1, sub_self]
        · rw [real_inner_comm, inner_sub_right, hy2, hwx2, sub_self]
      · rintro rfl
        exact ⟨hxw₁.1, by rw [inner_add_left, hwx1, hwx2]; norm_num⟩
    have hx_ext : x ∈ Q.extremePoints ℝ := exposedFace_singleton_mem_extremePoints hQcomp hF12
    have hgx1 : g x = g p₀ := (hedge w₁ hw₁W x hxw₁ r₁ hr₁F hx_ext hr₁Q).trans hgr₁
    have hgx2 : g x = g r₂ := hedge w₂ hw₂W x hxw₂ r₂ hr₂F hx_ext hr₂Q
    exact hgr₂ (hgx2.symm.trans hgx1)
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hbd_closed).mp hbd_preconn
      C₁ C₂ hC₁_closed hC₂_closed hbd_sub hC₁C₂_disj with hsub1 | hsub2
  · have hqC₁ : q ∈ C₁ := hsub1 (hext_mem_bd q hq)
    obtain ⟨w, hw₁, hqw⟩ := Set.mem_iUnion₂.mp hqC₁
    obtain ⟨hwW, r, hrQ, hrF, hgr⟩ := Finset.mem_filter.mp hw₁
    exact (hgr.symm.trans (hedge w hwW r hrF q hqw hrQ hq))
  · exfalso
    have hp₀C₂ : p₀ ∈ C₂ := hsub2 (hext_mem_bd p₀ hp₀)
    obtain ⟨w, hw₂, hp₀w⟩ := Set.mem_iUnion₂.mp hp₀C₂
    obtain ⟨hwW, r, hrQ, hrF, hgr⟩ := Finset.mem_filter.mp hw₂
    exact hgr (hedge w hwW r hrF p₀ hp₀w hrQ hp₀)

/-- Zonotope presentation in ℝ³. -/
private def IsZonotope3 (K : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (m : ℕ) (c : EuclideanSpace ℝ (Fin 3)) (u : Fin m → EuclideanSpace ℝ (Fin 3)),
    K = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}

private lemma isZonotope3_singleton (c : EuclideanSpace ℝ (Fin 3)) :
    IsZonotope3 ({c} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨0, c, Fin.elim0, ?_⟩
  ext x
  simp only [mem_singleton_iff, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  constructor
  · rintro rfl; exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
  · rintro ⟨_, _, rfl⟩; rfl

private lemma isZonotope3_vadd {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsZonotope3 K) (a : EuclideanSpace ℝ (Fin 3)) :
    IsZonotope3 ((fun x => a + x) '' K) := by
  obtain ⟨m, c, u, rfl⟩ := hK
  refine ⟨m, a + c, u, ?_⟩
  ext x
  simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by abel⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨c + ∑ i, t i • u i, ⟨t, ht, rfl⟩, by abel⟩

private lemma isZonotope3_add_symm_segment {K' : Set (EuclideanSpace ℝ (Fin 3))}
    (hK' : IsZonotope3 K') (u₀ : EuclideanSpace ℝ (Fin 3)) :
    IsZonotope3 (K' + segment ℝ (-u₀) u₀) := by
  obtain ⟨m, c, u, rfl⟩ := hK'
  refine ⟨m + 1, c, Fin.snoc u u₀, ?_⟩
  ext x
  simp only [Set.mem_add, Set.mem_ofPred_eq, mem_symm_segment_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨Fin.snoc t s, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa using hs
      · intro j; simpa using ht j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      abel
  · rintro ⟨t, ht, rfl⟩
    refine ⟨c + ∑ i : Fin m, t (Fin.castSucc i) • u i,
      ⟨fun i => t (Fin.castSucc i), fun i => ht (Fin.castSucc i), rfl⟩,
      t (Fin.last m) • u₀, ⟨t (Fin.last m), ht (Fin.last m), rfl⟩, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    abel

/-- Dimension-2 peeling step for 3D centrally-symmetric-face polytopes. -/
private lemma zonotope_dim2_peel
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {s₀ : EuclideanSpace ℝ (Fin 3)}
    (hs₀K : s₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hsymm : ∀ v : EuclideanSpace ℝ (Fin 3),
      IsCentSymm (exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) v))
    (hdim2 : Module.finrank ℝ (Submodule.span ℝ {y - s₀ | y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))}) = 2) :
    ∃ (x₀ u : EuclideanSpace ℝ (Fin 3)),
      let S₀ := S.image (fun x => -x₀ + x)
      let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
      u ≠ 0 ∧
      K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u ∧
      (∃ v x', ⟪v, u⟫ = 0 ∧ exposedFace K₀ v = segment ℝ (x' - u) (x' + u)) := by
  classical
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {y - s₀ | y ∈ K}
  have hVne_top : V ≠ ⊤ := fun h => by
    change Module.finrank ℝ V = 2 at hdim2
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hdim2; omega
  obtain ⟨nv, hnv, hnv0⟩ := (Vᗮ.ne_bot_iff).mp (mt Submodule.orthogonal_eq_bot_iff.mp hVne_top)
  have hnvn : 0 < ‖nv‖ := norm_pos_iff.mpr hnv0
  let nv0 := ‖nv‖⁻¹ • nv
  have hnv0_norm : ‖nv0‖ = 1 := by
    dsimp [nv0]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnvn.ne']
  obtain ⟨bv, hbv0⟩ := exists_orthonormalBasis_with_first nv0 hnv0_norm
  let ιV : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bv 1 + y 1 • bv 2
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
        have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
        have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bv 1 + y 1 • bv 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bv 1) (bv 2)]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let πV : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bv 1, z⟫, ⟪bv 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hπV_ιV : ∀ y, πV (ιV y) = y := fun y => by
    have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
    have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
    have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
    ext i; fin_cases i
    · change ⟪bv 1, y 0 • bv 1 + y 1 • bv 2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, h12]; ring
    · change ⟪bv 2, y 0 • bv 1 + y 1 • bv 2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (bv 1) (bv 2), h12, h22]; ring
  have hιV_πV : ∀ z, ⟪nv0, z⟫ = 0 → ιV (πV z) = z := fun z h0 => by
    have hsum := bv.sum_repr z
    rw [Fin.sum_univ_three, bv.repr_apply_apply, bv.repr_apply_apply, bv.repr_apply_apply,
      hbv0, h0, zero_smul, zero_add] at hsum
    exact hsum
  have hK_in_V : ∀ x ∈ K, ⟪nv0, x - s₀⟫ = 0 := fun x hx => by
    have h1 : ⟪nv, x - s₀⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hnv _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    dsimp [nv0]; rw [real_inner_smul_left, h1, mul_zero]
  let S2 : Finset (EuclideanSpace ℝ (Fin 2)) := S.image (fun s => πV (s - s₀))
  let K2 := convexHull ℝ (S2 : Set (EuclideanSpace ℝ (Fin 2)))
  have hK_eq_ιV : K = (fun y => s₀ + ιV y) '' K2 := by
    have haff : (fun y => s₀ + ιV y) '' K2 =
        convexHull ℝ ((fun y => s₀ + ιV y) '' (S2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
      let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (AffineMap.const ℝ _ s₀) + ιV.toLinearMap.toAffineMap
      have hA : ∀ y, Amap y = s₀ + ιV y := fun _ => rfl
      simpa [hA] using Amap.image_convexHull (S2 : Set (EuclideanSpace ℝ (Fin 2)))
    rw [haff]; dsimp [K]; congr 1
    ext z
    simp only [S2, Finset.coe_image, mem_image, Finset.mem_coe]
    constructor
    · intro hz
      refine ⟨πV (z - s₀), ⟨z, hz, rfl⟩, ?_⟩
      rw [hιV_πV _ (hK_in_V z (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz)))]; abel
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rw [hιV_πV _ (hK_in_V s (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs)))]
      simpa using hs
  have h0_K2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K2 := by
    have : s₀ + ιV 0 = s₀ := by simp
    have h := hs₀K; rw [hK_eq_ιV] at h
    obtain ⟨y, hy, hEq⟩ := h
    have : y = 0 := ιV.injective (by
      have := congrArg (· - s₀) hEq; simpa using this)
    rwa [← this]
  have hK2_span : Submodule.span ℝ {y - 0 | y ∈ K2} = ⊤ := by
    by_contra hne
    obtain ⟨z, hz, hz0⟩ := ((Submodule.span ℝ {y - 0 | y ∈ K2})ᗮ.ne_bot_iff).mp
      (mt Submodule.orthogonal_eq_bot_iff.mp hne)
    have hιz_orth : ιV z ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨x, hxK, rfl⟩
        rw [hK_eq_ιV] at hxK; obtain ⟨y, hyK2, rfl⟩ := hxK
        have hzy : ⟪z, y⟫ = 0 := by
          have := (Submodule.mem_orthogonal' _ _).mp hz (y - 0) (Submodule.subset_span ⟨y, hyK2, rfl⟩)
          simpa using this
        rw [add_sub_cancel_left, ιV.inner_map_map, real_inner_comm]; exact hzy
      · exact inner_zero_left _
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    have hVorth_dim : Module.finrank ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 1 := by
      have := Submodule.finrank_add_finrank_orthogonal V
      rw [hdim2, finrank_euclideanSpace, Fintype.card_fin] at this; omega
    have hnv0_Vorth : nv0 ∈ Vᗮ := Vᗮ.smul_mem _ hnv
    have hspan_nv : Submodule.span ℝ ({nv0} : Set (EuclideanSpace ℝ (Fin 3))) = Vᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hnv0_Vorth))
        (by rw [hVorth_dim, finrank_span_singleton (fun h => by rw [h, norm_zero] at hnv0_norm; norm_num at hnv0_norm)])
    have hmem : ιV z ∈ Submodule.span ℝ ({nv0} : Set (EuclideanSpace ℝ (Fin 3))) := hspan_nv.symm ▸ hιz_orth
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have ht0 : t = 0 := by
      have h0i : ⟪nv0, ιV z⟫ = 0 := by
        rw [← hbv0]; change ⟪bv 0, z 0 • bv 1 + z 1 • bv 2⟫ = 0
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
          bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]; ring
      rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq, hnv0_norm] at h0i
      linarith
    apply hz0
    apply ιV.injective
    rw [← ht, ht0, zero_smul, map_zero]
  have hK2_int : (interior K2).Nonempty :=
    interior_nonempty_of_span_top_convex (convex_convexHull ℝ _) h0_K2 hK2_span
  obtain ⟨y₀, hy₀⟩ := hK2_int
  let x₀ := s₀ + ιV y₀
  -- Translate K2 by -y₀ so 0 ∈ interior K2₀!
  let S2₀ := S2.image (fun y => -y₀ + y)
  let K2₀ := convexHull ℝ (S2₀ : Set (EuclideanSpace ℝ (Fin 2)))
  have hK2₀_eq : K2₀ = (fun y => -y₀ + y) '' K2 := by
    dsimp [K2₀, S2₀, K2]; rw [Finset.coe_image]
    exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-y₀)).toAffineMap.image_convexHull _).symm
  have h0_K2₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K2₀ := by
    rw [hK2₀_eq, interior_add_left_image (-y₀) K2]
    exact ⟨y₀, hy₀, by abel⟩
  have hK₀_eq_ιV : (fun x => -x₀ + x) '' K = ιV '' K2₀ := by
    ext z; simp only [hK_eq_ιV, hK2₀_eq, mem_image]
    constructor
    · rintro ⟨_, ⟨y, hyK2, rfl⟩, rfl⟩
      refine ⟨-y₀ + y, ⟨y, hyK2, rfl⟩, ?_⟩
      dsimp [x₀]; rw [map_add, map_neg]; abel
    · rintro ⟨_, ⟨y, hyK2, rfl⟩, rfl⟩
      refine ⟨s₀ + ιV y, ⟨y, hyK2, rfl⟩, ?_⟩
      dsimp [x₀]; rw [map_add, map_neg]; abel
  -- Since K is centrally symmetric (hsymm 0), K2₀ is centrally symmetric!
  have hK2₀_symm : IsCentSymm K2₀ := by
    have hK_symm0 : IsCentSymm K := by
      have := hsymm 0
      have hsup0 : supportFn K 0 = 0 := by
        have hKc : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
        apply le_antisymm
        · exact (supportFn_le_iff hKc ⟨s₀, hs₀K⟩ 0 0).mpr fun _ _ => by simp
        · simpa using inner_le_supportFn hKc hs₀K 0
      have hEq : exposedFace K 0 = K := by ext x; simp [exposedFace, hsup0]
      rwa [hEq] at this
    obtain ⟨c, hc⟩ := isCentSymm_vadd hK_symm0 (-x₀)
    rw [hK₀_eq_ιV] at hc
    have h2c : (2 : ℝ) • c ∈ ιV '' K2₀ := by
      have h0i : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ιV '' K2₀ :=
        ⟨0, interior_subset h0_K2₀, map_zero ιV⟩
      simpa using (hc 0).mp h0i
    obtain ⟨c2, _, hc2Eq⟩ := h2c
    refine ⟨(2⁻¹ : ℝ) • c2, fun y => ?_⟩
    have h1 := hc (ιV y)
    have h2 : (2 : ℝ) • c - ιV y = ιV ((2 : ℝ) • ((2⁻¹ : ℝ) • c2) - y) := by
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, map_sub, hc2Eq]
    rw [h2] at h1
    simp only [mem_image, ιV.injective.eq_iff, exists_eq_right] at h1
    exact h1
  have hK2₀_comp : IsCompact K2₀ := S2₀.finite_toSet.isCompact_convexHull ℝ
  have hK2₀_conv : Convex ℝ K2₀ := convex_convexHull ℝ _
  have hW2fin := polarBody_extremePoints_finite S2₀
  let W2 := hW2fin.toFinset
  have hW2 : (W2 : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody K2₀).extremePoints ℝ := hW2fin.coe_toFinset
  obtain ⟨R2, hR2⟩ := hK2₀_comp.isBounded.subset_closedBall 0
  have hR20 : 0 ≤ R2 := by
    have := hR2 (interior_subset h0_K2₀); simpa [Metric.mem_closedBall] using this
  have hW2ne : W2.Nonempty := by
    by_contra hWe; rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R2 + 1, 0]
    have hbig : big ∈ K2₀ := by
      rw [mem_iff_forall_polar_extreme h0_K2₀ hW2]
      intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
    have hbn := hR2 hbig; rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0v : big 0 = R2 + 1 := rfl
    rw [h0v, abs_of_pos (by linarith)] at hge; linarith
  obtain ⟨w₂, hw₂W⟩ := hW2ne
  have hw₂0 : w₂ ≠ 0 := polar_extreme_ne_zero (by omega) hW2 hw₂W
  have hw₂n : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂0
  obtain ⟨n₂, hn₂, hw₂_eq, hn₂_eq⟩ := exists_unit_of_ne_zero hw₂0
  obtain ⟨e₂, he₂, hn₂e₂, hdecomp₂⟩ := perp_unit_2d n₂ hn₂
  have hFw₂_sup : supportFn K2₀ w₂ = 1 := polar_extreme_supportFn_eq_one (by omega) h0_K2₀ hW2 hw₂W
  have hFw₂_line : ∀ y ∈ exposedFace K2₀ w₂, ∃ t : ℝ, y = ‖w₂‖⁻¹ • n₂ + t • e₂ := fun y hy => by
    have hwy : ⟪w₂, y⟫ = 1 := hFw₂_sup ▸ hy.2
    have hn₂y : ⟪n₂, y⟫ = ‖w₂‖⁻¹ := by rw [hn₂_eq, real_inner_smul_left, hwy, mul_one]
    exact ⟨⟪e₂, y⟫, by rw [← hn₂y]; exact hdecomp₂ y⟩
  obtain ⟨a, b, hab, hFw₂_seg, hFw₂_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hK2₀_comp w₂) (exposedFace_convex hK2₀_conv w₂)
    (exposedFace_nonempty hK2₀_comp ⟨0, interior_subset h0_K2₀⟩ w₂) he₂ hFw₂_line
  have hab_lt : a < b := by
    obtain ⟨c, hc⟩ := facetRelint_nonempty (by omega) h0_K2₀ hW2 hw₂W
    have hall : ∀ w' ∈ W2.erase w₂, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪w', c + t • e₂⟫ < 1 := fun w' hw' => by
      have hne := (Finset.mem_erase.mp hw').1
      have hw'W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun t : ℝ => ⟪w', c + t • e₂⟫) :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hc.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    have hwe : ⟪w₂, e₂⟫ = 0 := by
      rw [hw₂_eq, real_inner_smul_left, hn₂e₂, mul_zero]
    have hp : c + (δ / 2) • e₂ ∈ exposedFace K2₀ w₂ :=
      facetRelint_subset_exposedFace (by omega) h0_K2₀ hW2 hw₂W
        ⟨by rw [inner_add_right, real_inner_smul_right, hc.1, hwe, mul_zero, add_zero],
         fun w' hw' hne => hball (by
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
          w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)⟩
    have hcF : c ∈ exposedFace K2₀ w₂ := facetRelint_subset_exposedFace (by omega) h0_K2₀ hW2 hw₂W hc
    have hdist := Metric.dist_le_diam_of_mem (exposedFace_isCompact hK2₀_comp w₂).isBounded hp hcF
    rw [hFw₂_diam, dist_eq_norm, add_sub_cancel_left, norm_smul, he₂, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hdist
    linarith
  let ℓ := (b - a) / 2
  have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
  let u₂ := ℓ • e₂
  let u := ιV u₂
  have hu0 : u ≠ 0 := by
    intro h
    have h1 : u₂ = 0 := ιV.injective (by simpa [u] using h)
    have h2 := norm_eq_zero.mpr h1
    dsimp [u₂] at h2; rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hℓ] at h2
    linarith
  -- Opposite face exposedFace K2₀ (-w₂) is reflection of exposedFace K2₀ w₂!
  obtain ⟨c₂, hc₂⟩ := hK2₀_symm
  have hFopp_eq : exposedFace K2₀ (-w₂) = (fun y => (2 : ℝ) • c₂ - y) '' exposedFace K2₀ w₂ := by
    have hsup_opp : supportFn K2₀ (-w₂) = 1 - ⟪w₂, (2 : ℝ) • c₂⟫ := by
      have hset : K2₀ = (fun y => (2 : ℝ) • c₂ + y) '' (-K2₀) := by
        ext y; simp only [mem_image, Set.mem_neg]
        constructor
        · intro hy; refine ⟨y - (2 : ℝ) • c₂, ?_, by abel⟩
          simpa [sub_eq_add_neg, neg_add, add_comm] using (hc₂ y).mp hy
        · rintro ⟨z, hz, rfl⟩; apply (hc₂ _).mpr
          have : (2 : ℝ) • c₂ - ((2 : ℝ) • c₂ + z) = -z := by abel
          rwa [this]
      have h1 := supportFn_vadd hK2₀_comp.neg ⟨0, by simpa using interior_subset h0_K2₀⟩ ((2 : ℝ) • c₂) w₂
      rw [← hset, supportFn_neg hK2₀_comp ⟨0, interior_subset h0_K2₀⟩, hFw₂_sup] at h1
      linarith
    ext y; simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hsup_opp, hFw₂_sup]
    constructor
    · rintro ⟨hyK, hEq⟩
      refine ⟨(2 : ℝ) • c₂ - y, ⟨(hc₂ y).mp hyK, ?_⟩, by abel⟩
      rw [inner_sub_right]; rw [inner_neg_left] at hEq; linarith
    · rintro ⟨z, ⟨hzK, hzEq⟩, rfl⟩
      refine ⟨(hc₂ z).mp hzK, ?_⟩
      rw [inner_neg_left, inner_sub_right, hzEq]; ring
  have hβpos : 0 < supportFn K2₀ (-w₂) := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_K2₀
    obtain ⟨r, hr, hball⟩ := h0_K2₀
    have hm : (-(r / 2)) • n₂ ∈ K2₀ := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₂, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith)
    have h := inner_le_supportFn hK2₀_comp hm (-w₂)
    have hval : ⟪-w₂, (-(r / 2)) • n₂⟫ = (r / 2) * ‖w₂‖ := by
      conv_lhs => rw [hw₂_eq]
      rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn₂]; ring
    rw [hval] at h; exact lt_of_lt_of_le (by positivity) h
  have hK2₀_peel : K2₀ = {y | y + u₂ ∈ K2₀ ∧ y - u₂ ∈ K2₀} + segment ℝ (-u₂) u₂ :=
    peel_2d_of_eq_opp_edge hK2₀_comp hK2₀_conv he₂ hn₂_eq hn₂e₂ hdecomp₂ hFw₂_sup hβpos hab_lt hFw₂_seg
      (p_bot_a := (2 : ℝ) • c₂ - (‖w₂‖⁻¹ • n₂ + b • e₂))
      (p_bot_b := (2 : ℝ) • c₂ - (‖w₂‖⁻¹ • n₂ + a • e₂))
      (hFopp_eq.symm ▸ ⟨‖w₂‖⁻¹ • n₂ + b • e₂, hFw₂_seg.symm ▸ right_mem_segment ℝ _ _, rfl⟩)
      (hFopp_eq.symm ▸ ⟨‖w₂‖⁻¹ • n₂ + a • e₂, hFw₂_seg.symm ▸ left_mem_segment ℝ _ _, rfl⟩)
      (by rw [sub_smul]; abel)
  -- Transport peeling back to K₀ = convexHull ℝ (S.image (-x₀ + ·)) = ιV '' K2₀!
  let S₀ := S.image (fun x => -x₀ + x)
  have hK₀_eq : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) = ιV '' K2₀ := by
    have h1 : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) = (fun x => -x₀ + x) '' K := by
      dsimp [S₀, K]; rw [Finset.coe_image]
      exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-x₀)).toAffineMap.image_convexHull _).symm
    exact h1.trans hK₀_eq_ιV
  have hpeel3 : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) =
      {x | x + u ∈ convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) ∧ x - u ∈ convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))} +
      segment ℝ (-u) u := by
    rw [hK₀_eq]
    ext z
    simp only [Set.mem_add, mem_image, Set.mem_ofPred_eq, mem_symm_segment_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hK2₀_peel] at hy
      obtain ⟨y', hy', w', hw', rfl⟩ := hy
      obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u₂ w').mp hw'
      refine ⟨ιV y', ⟨⟨y' + u₂, hy'.1, by simp [u, map_add]⟩,
        ⟨y' - u₂, hy'.2, by simp [u, map_sub]⟩⟩, t • u, ⟨t, ht, rfl⟩, ?_⟩
      simp [u, map_add, map_smul]
    · rintro ⟨x', ⟨⟨y₁, hy₁, hy₁Eq⟩, ⟨y₂, hy₂, hy₂Eq⟩⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      have hx'_eq : x' = ιV (y₁ - u₂) := by
        rw [map_sub, hy₁Eq]; dsimp [u]; abel
      have hy₁₂ : y₁ - u₂ - u₂ = y₂ := ιV.injective (by
        rw [map_sub, ← hx'_eq, hy₂Eq])
      have hy'_mem : y₁ - u₂ ∈ {y | y + u₂ ∈ K2₀ ∧ y - u₂ ∈ K2₀} :=
        ⟨by simpa using hy₁, hy₁₂ ▸ hy₂⟩
      refine ⟨(y₁ - u₂) + t • u₂, ?_, by rw [map_add, map_smul, ← hx'_eq]⟩
      rw [hK2₀_peel]
      exact Set.add_mem_add hy'_mem ((mem_symm_segment_iff u₂ _).mpr ⟨t, ht, rfl⟩)
  have hface3 : ∃ v x', ⟪v, u⟫ = 0 ∧
      exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v = segment ℝ (x' - u) (x' + u) := by
    let x₂' := ‖w₂‖⁻¹ • n₂ + ((a + b) / 2) • e₂
    refine ⟨ιV w₂, ιV x₂', ?_, ?_⟩
    · dsimp [u, u₂]
      rw [ιV.inner_map_map, real_inner_smul_right]
      rw [hw₂_eq, real_inner_smul_left, hn₂e₂]; ring
    · rw [hK₀_eq]
      have hsup3 : supportFn (ιV '' K2₀) (ιV w₂) = supportFn K2₀ w₂ := by
        unfold supportFn; congr 1; ext r
        simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (ιV.inner_map_map w₂ y).symm⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨ιV y, ⟨y, hy, rfl⟩, ιV.inner_map_map w₂ y⟩
      have hF3_eq : exposedFace (ιV '' K2₀) (ιV w₂) = ιV '' exposedFace K2₀ w₂ := by
        ext z; simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hsup3]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hEq⟩
          rw [ιV.inner_map_map] at hEq; exact ⟨y, ⟨hy, hEq⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hEq⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, by rw [ιV.inner_map_map, hEq]⟩
      have hseg_img : ιV '' segment ℝ (‖w₂‖⁻¹ • n₂ + a • e₂) (‖w₂‖⁻¹ • n₂ + b • e₂) =
          segment ℝ (ιV (‖w₂‖⁻¹ • n₂ + a • e₂)) (ιV (‖w₂‖⁻¹ • n₂ + b • e₂)) :=
        image_segment ℝ ιV.toLinearMap.toAffineMap _ _
      rw [hF3_eq, hFw₂_seg, hseg_img]
      congr 1
      · dsimp [x₂', u, u₂, ℓ]; rw [← map_sub]; congr 1
        rw [add_sub_assoc, ← sub_smul]; congr 2; ring
      · dsimp [x₂', u, u₂, ℓ]; rw [← map_add]; congr 1
        rw [add_assoc, ← add_smul]; congr 2; ring
  exact ⟨x₀, u, hu0, hpeel3, hface3⟩

/-- Dimension-3 edge-lifting step: pick an exposed 1D edge [a₃, b₃] of K₀ with direction d and length 2ℓ. -/
private lemma zonotope_dim3_pick_edge
    {S₀ : Finset (EuclideanSpace ℝ (Fin 3))} (hS₀_ne : S₀.Nonempty)
    (h0_K₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃ (d v₀ a₃ b₃ : EuclideanSpace ℝ (Fin 3)) (ℓ : ℝ),
      ‖d‖ = 1 ∧ 0 < ℓ ∧ ⟪v₀, d⟫ = 0 ∧ b₃ - a₃ = (2 * ℓ) • d ∧
      exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v₀ = segment ℝ a₃ b₃ := by
  classical
  set K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
  -- Step 1: Pick a 2D facet normal w ∈ W of K₀!
  have hWfin := polarBody_extremePoints_finite S₀
  let W := hWfin.toFinset
  have hW : (W : Set (EuclideanSpace ℝ (Fin 3))) = (polarBody K₀).extremePoints ℝ := hWfin.coe_toFinset
  obtain ⟨RK, hRK⟩ := hK₀_comp.isBounded.subset_closedBall 0
  have hRK0 : 0 ≤ RK := by
    have := hRK (interior_subset h0_K₀); simpa [Metric.mem_closedBall] using this
  have hWne : W.Nonempty := by
    by_contra hWe; rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![RK + 1, 0, 0]
    have hbig : big ∈ K₀ := by
      rw [mem_iff_forall_polar_extreme h0_K₀ hW]
      intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
    have hbn := hRK hbig; rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0v : big 0 = RK + 1 := rfl
    rw [h0v, abs_of_pos (by linarith)] at hge; linarith
  obtain ⟨w, hwW⟩ := hWne
  have hw0 : w ≠ 0 := polar_extreme_ne_zero (by omega) hW hwW
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hFw_sup : supportFn K₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_K₀ hW hwW
  obtain ⟨p_fac, hp_fac⟩ := facetRelint_nonempty (by omega) h0_K₀ hW hwW
  -- Step 2: Identify exposedFace K₀ w with a 2D polytope F2 ⊂ ℝ² (0 ∈ interior F2) and pick an edge!
  let w₀ := ‖w‖⁻¹ • w
  have hw₀_norm : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  obtain ⟨bw, hbw0⟩ := exists_orthonormalBasis_with_first w₀ hw₀_norm
  let ιw : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bw 1 + y 1 • bw 2
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bw 1, bw 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 1, one_pow]
        have h22 : ⟪bw 2, bw 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 2, one_pow]
        have h12 : ⟪bw 1, bw 2⟫ = 0 := bw.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bw 1 + y 1 • bw 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bw 1) (bw 2)]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let πw : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bw 1, z⟫, ⟪bw 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hιw_orth : ∀ y, ⟪w, ιw y⟫ = 0 := fun y => by
    have hw_eq : w = ‖w‖ • bw 0 := by
      rw [hbw0]; dsimp [w₀]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    rw [hw_eq]; change ⟪‖w‖ • bw 0, y 0 • bw 1 + y 1 • bw 2⟫ = 0
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]; ring
  have hιw_πw : ∀ z, ⟪w, z⟫ = 0 → ιw (πw z) = z := fun z hzw => by
    have h0z : ⟪bw 0, z⟫ = 0 := by
      rw [hbw0]; dsimp [w₀]; rw [real_inner_smul_left, hzw, mul_zero]
    have hsum := bw.sum_repr z
    rw [Fin.sum_univ_three, bw.repr_apply_apply, bw.repr_apply_apply, bw.repr_apply_apply,
      h0z, zero_smul, zero_add] at hsum
    exact hsum
  let SF := S₀.filter (fun s => ⟪w, s⟫ = 1)
  have hF_hull : exposedFace K₀ w = convexHull ℝ (SF : Set (EuclideanSpace ℝ (Fin 3))) := by
    have h := exposedFace_convexHull_filter S₀ hS₀_ne w
    change exposedFace K₀ w = convexHull ℝ ((S₀.filter (fun s => ⟪w, s⟫ = supportFn K₀ w)) : Set (EuclideanSpace ℝ (Fin 3))) at h
    rwa [hFw_sup] at h
  let SF2 : Finset (EuclideanSpace ℝ (Fin 2)) := SF.image (fun s => πw (s - p_fac))
  let F2 := convexHull ℝ (SF2 : Set (EuclideanSpace ℝ (Fin 2)))
  have hF_img : exposedFace K₀ w = (fun y => p_fac + ιw y) '' F2 := by
    have haff : (fun y => p_fac + ιw y) '' F2 =
        convexHull ℝ ((fun y => p_fac + ιw y) '' (SF2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
      let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (AffineMap.const ℝ _ p_fac) + ιw.toLinearMap.toAffineMap
      have hA : ∀ y, Amap y = p_fac + ιw y := fun _ => rfl
      simpa [hA] using Amap.image_convexHull (SF2 : Set (EuclideanSpace ℝ (Fin 2)))
    rw [haff, hF_hull]; congr 1
    ext z; simp only [SF2, Finset.coe_image, mem_image, Finset.mem_coe, SF, Finset.mem_filter]
    constructor
    · rintro ⟨hzS₀, hwz⟩
      refine ⟨πw (z - p_fac), ⟨z, ⟨hzS₀, hwz⟩, rfl⟩, ?_⟩
      rw [hιw_πw _ (by rw [inner_sub_right, hwz, hp_fac.1, sub_self])]; abel
    · rintro ⟨_, ⟨s, ⟨hsS₀, hws⟩, rfl⟩, rfl⟩
      rw [hιw_πw _ (by rw [inner_sub_right, hws, hp_fac.1, sub_self])]
      exact ⟨by simpa using hsS₀, by simpa using hws⟩
  have hF2_mem : ∀ y, y ∈ F2 ↔ p_fac + ιw y ∈ exposedFace K₀ w := fun y => by
    rw [hF_img]; constructor
    · exact fun hy => ⟨y, hy, rfl⟩
    · rintro ⟨y', hy', hEq⟩; rwa [← ιw.injective (add_left_cancel hEq)]
  have h0_F2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F2 := by
    have hall : ∀ w' ∈ W.erase w, ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 0, ⟪w', p_fac + ιw y⟫ < 1 := by
      intro w' hw'
      have hne := (Finset.mem_erase.mp hw').1
      have hw'W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun y => ⟪w', p_fac + ιw y⟫) :=
        continuous_const.inner (continuous_const.add ιw.continuous)
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hp_fac.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩)
    rw [hF2_mem]
    exact facetRelint_subset_exposedFace (by omega) h0_K₀ hW hwW
      ⟨by rw [inner_add_right, hp_fac.1, hιw_orth, add_zero],
       fun w' hw' hne => hball hy w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)⟩
  have hF2_comp : IsCompact F2 := SF2.finite_toSet.isCompact_convexHull ℝ
  have hF2_conv : Convex ℝ F2 := convex_convexHull ℝ _
  have hWF2fin := polarBody_extremePoints_finite SF2
  let WF2 := hWF2fin.toFinset
  have hWF2 : (WF2 : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody F2).extremePoints ℝ := hWF2fin.coe_toFinset
  obtain ⟨RF2, hRF2⟩ := hF2_comp.isBounded.subset_closedBall 0
  have hRF20 : 0 ≤ RF2 := by
    have := hRF2 (interior_subset h0_F2); simpa [Metric.mem_closedBall] using this
  have hWF2ne : WF2.Nonempty := by
    by_contra hWe; rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![RF2 + 1, 0]
    have hbig : big ∈ F2 := by
      rw [mem_iff_forall_polar_extreme h0_F2 hWF2]
      intro z hz; rw [hWe] at hz; exact absurd hz (Finset.notMem_empty _)
    have hbn := hRF2 hbig; rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0v : big 0 = RF2 + 1 := rfl
    rw [h0v, abs_of_pos (by linarith)] at hge; linarith
  obtain ⟨w₂, hw₂W⟩ := hWF2ne
  have hw₂0 : w₂ ≠ 0 := polar_extreme_ne_zero (by omega) hWF2 hw₂W
  have hw₂n : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂0
  obtain ⟨n₂, hn₂, hw₂_eq, hn₂_eq⟩ := exists_unit_of_ne_zero hw₂0
  obtain ⟨e₂, he₂, hn₂e₂, hdecomp₂⟩ := perp_unit_2d n₂ hn₂
  have hFw₂_sup : supportFn F2 w₂ = 1 := polar_extreme_supportFn_eq_one (by omega) h0_F2 hWF2 hw₂W
  have hFw₂_line : ∀ y ∈ exposedFace F2 w₂, ∃ t : ℝ, y = ‖w₂‖⁻¹ • n₂ + t • e₂ := fun y hy => by
    have hwy : ⟪w₂, y⟫ = 1 := hFw₂_sup ▸ hy.2
    have hn₂y : ⟪n₂, y⟫ = ‖w₂‖⁻¹ := by rw [hn₂_eq, real_inner_smul_left, hwy, mul_one]
    exact ⟨⟪e₂, y⟫, by rw [← hn₂y]; exact hdecomp₂ y⟩
  obtain ⟨a, b, hab, hFw₂_seg, hFw₂_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hF2_comp w₂) (exposedFace_convex hF2_conv w₂)
    (exposedFace_nonempty hF2_comp ⟨0, interior_subset h0_F2⟩ w₂) he₂ hFw₂_line
  have hab_lt : a < b := by
    obtain ⟨c, hc⟩ := facetRelint_nonempty (by omega) h0_F2 hWF2 hw₂W
    have hall : ∀ w' ∈ WF2.erase w₂, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪w', c + t • e₂⟫ < 1 := fun w' hw' => by
      have hne := (Finset.mem_erase.mp hw').1
      have hw'W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun t : ℝ => ⟪w', c + t • e₂⟫) :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hc.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    have hwe : ⟪w₂, e₂⟫ = 0 := by
      rw [hw₂_eq, real_inner_smul_left, hn₂e₂, mul_zero]
    have hp : c + (δ / 2) • e₂ ∈ exposedFace F2 w₂ :=
      facetRelint_subset_exposedFace (by omega) h0_F2 hWF2 hw₂W
        ⟨by rw [inner_add_right, real_inner_smul_right, hc.1, hwe, mul_zero, add_zero],
         fun w' hw' hne => hball (by
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
          w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)⟩
    have hcF : c ∈ exposedFace F2 w₂ := facetRelint_subset_exposedFace (by omega) h0_F2 hWF2 hw₂W hc
    have hdist := Metric.dist_le_diam_of_mem (exposedFace_isCompact hF2_comp w₂).isBounded hp hcF
    rw [hFw₂_diam, dist_eq_norm, add_sub_cancel_left, norm_smul, he₂, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hdist
    linarith
  -- Step 3: Lift edge [a_3, b_3] to an exposed face of K₀ via v₀ = w + t • ιw w₂!
  let a₃ := p_fac + ιw (‖w₂‖⁻¹ • n₂ + a • e₂)
  let b₃ := p_fac + ιw (‖w₂‖⁻¹ • n₂ + b • e₂)
  let ℓ := (b - a) / 2
  have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
  let d := ιw e₂
  have hd_norm : ‖d‖ = 1 := by dsimp [d]; rw [ιw.norm_map, he₂]
  let n₃ := ιw w₂
  have hdn₃ : ⟪n₃, d⟫ = 0 := by
    dsimp [n₃, d]; rw [ιw.inner_map_map, hw₂_eq, real_inner_smul_left, hn₂e₂, mul_zero]
  have hdw : ⟪w, d⟫ = 0 := hιw_orth e₂
  -- Choose small t > 0 so that v₀ = w + t • n₃ exposes segment ℝ a₃ b₃ in K₀!
  let S_off := S₀.filter (fun s => ⟪w, s⟫ ≠ 1)
  have hS_off_lt : ∀ s ∈ S_off, ⟪w, s⟫ < 1 := fun s hs => by
    have hs' := Finset.mem_filter.mp hs
    exact lt_of_le_of_ne ((mem_iff_forall_polar_extreme h0_K₀ hW s).mp
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs'.1)) w hwW) hs'.2
  let M_n := 1 + ‖n₃‖ * (RK + ‖p_fac‖ + 1) + |⟪n₃, p_fac⟫|
  have hMn : 0 < M_n := by positivity
  have hex_t : ∃ t : ℝ, 0 < t ∧ ∀ s ∈ S_off, ⟪w + t • n₃, s⟫ < 1 + t * (⟪n₃, p_fac⟫ + 1) := by
    by_cases hne_off : S_off.Nonempty
    · let gap := S_off.inf' hne_off (fun s => 1 - ⟪w, s⟫)
      have hgap : 0 < gap := by
        rw [Finset.lt_inf'_iff]
        exact fun s hs => sub_pos.mpr (hS_off_lt s hs)
      refine ⟨gap / (2 * M_n), by positivity, fun s hs => ?_⟩
      have h1 : gap ≤ 1 - ⟪w, s⟫ := Finset.inf'_le (fun z => 1 - ⟪w, z⟫) hs
      have hsn : ‖s‖ ≤ RK := by
        simpa [Metric.mem_closedBall] using hRK (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hs).1))
      have hns : ⟪n₃, s⟫ ≤ ‖n₃‖ * RK :=
        le_trans (real_inner_le_norm n₃ s) (mul_le_mul_of_nonneg_left hsn (norm_nonneg _))
      have hdiff_le : ⟪n₃, s⟫ - (⟪n₃, p_fac⟫ + 1) ≤ M_n := by
        have h2 : -⟪n₃, p_fac⟫ ≤ |⟪n₃, p_fac⟫| := neg_le_abs _
        have h3 : 0 ≤ ‖n₃‖ * (‖p_fac‖ + 1) := by positivity
        dsimp [M_n]; linarith
      rw [inner_add_left, real_inner_smul_left]
      have hmul : (gap / (2 * M_n)) * (⟪n₃, s⟫ - (⟪n₃, p_fac⟫ + 1)) ≤ gap / 2 := by
        calc (gap / (2 * M_n)) * (⟪n₃, s⟫ - (⟪n₃, p_fac⟫ + 1))
            ≤ (gap / (2 * M_n)) * M_n := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ = gap / 2 := by field_simp [hMn.ne']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_off
      exact ⟨1, zero_lt_one, fun s hs => by rw [hne_off] at hs; exact absurd hs (Finset.notMem_empty _)⟩
  obtain ⟨t₀, ht₀, ht₀_off⟩ := hex_t
  let v₀ := w + t₀ • n₃
  have hv₀d : ⟪v₀, d⟫ = 0 := by
    dsimp [v₀]; rw [inner_add_left, real_inner_smul_left, hdw, hdn₃]; ring
  have hv₀_sup : supportFn K₀ v₀ = 1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by
    have hle_S₀ : ∀ s ∈ S₀, ⟪v₀, s⟫ ≤ 1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by
      intro s hs
      by_cases hws : ⟪w, s⟫ = 1
      · have hsF : s ∈ exposedFace K₀ w :=
          ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hs), hFw_sup ▸ hws⟩
        rw [hF_img] at hsF
        obtain ⟨y, hyF2, rfl⟩ := hsF
        have hy_le : ⟪w₂, y⟫ ≤ 1 := hFw₂_sup ▸ inner_le_supportFn hF2_comp hyF2 w₂
        dsimp [v₀, n₃]
        rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
          inner_add_right, ιw.inner_map_map]
        have := mul_le_mul_of_nonneg_left hy_le ht₀.le
        linarith
      · exact (ht₀_off s (Finset.mem_filter.mpr ⟨hs, hws⟩)).le
    have ha₃_mem : a₃ ∈ K₀ := by
      have : ‖w₂‖⁻¹ • n₂ + a • e₂ ∈ F2 := (hFw₂_seg ▸ left_mem_segment ℝ _ _).1
      exact ((hF2_mem _).mp this).1
    have ha₃_val : ⟪v₀, a₃⟫ = 1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by
      have h1 : ⟪w₂, ‖w₂‖⁻¹ • n₂ + a • e₂⟫ = 1 :=
        hFw₂_sup ▸ (hFw₂_seg ▸ left_mem_segment ℝ _ _).2
      dsimp [v₀, a₃, n₃]
      rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
        inner_add_right, ιw.inner_map_map, h1]
    apply le_antisymm
    · rw [supportFn_le_iff hK₀_comp ⟨0, interior_subset h0_K₀⟩]
      have hsub : K₀ ⊆ {x | ⟪v₀, x⟫ ≤ 1 + t₀ * (⟪n₃, p_fac⟫ + 1)} :=
        convexHull_min (fun s hs => hle_S₀ s (Finset.mem_coe.mp hs))
          (fun x hx y hy r₁ r₂ hr₁ hr₂ hr12 => by
            simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
            have h1 := mul_le_mul_of_nonneg_left hx hr₁
            have h2 := mul_le_mul_of_nonneg_left hy hr₂
            have h3 : r₁ * (1 + t₀ * (⟪n₃, p_fac⟫ + 1)) + r₂ * (1 + t₀ * (⟪n₃, p_fac⟫ + 1)) =
                1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by linear_combination (1 + t₀ * (⟪n₃, p_fac⟫ + 1)) * hr12
            linarith)
      exact hsub
    · rw [← ha₃_val]; exact inner_le_supportFn hK₀_comp ha₃_mem v₀
  have hFv₀_eq : exposedFace K₀ v₀ = segment ℝ a₃ b₃ := by
    have hF_v₀_sub_F : exposedFace K₀ v₀ ⊆ exposedFace K₀ w := by
      rw [exposedFace_convexHull_filter S₀ hS₀_ne v₀]
      refine convexHull_min ?_ (exposedFace_convex hK₀_conv w)
      intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      have hws : ⟪w, s⟫ = 1 := by
        by_contra hne
        have hlt := ht₀_off s (Finset.mem_filter.mpr ⟨hs.1, hne⟩)
        linarith [hs.2, hv₀_sup]
      exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hs.1), hFw_sup ▸ hws⟩
    have himg_eq : exposedFace K₀ v₀ = (fun y => p_fac + ιw y) '' exposedFace F2 w₂ := by
      ext z
      constructor
      · intro hz
        have hzF := hF_v₀_sub_F hz
        rw [hF_img] at hzF
        obtain ⟨y, hyF2, rfl⟩ := hzF
        refine ⟨y, ⟨hyF2, ?_⟩, rfl⟩
        have hvz := hz.2
        rw [hv₀_sup] at hvz
        dsimp [v₀, n₃] at hvz
        rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
          inner_add_right, ιw.inner_map_map] at hvz
        have hdiff0 : t₀ * (⟪w₂, y⟫ - 1) = 0 := by linarith
        have hy1 := (mul_eq_zero.mp hdiff0).resolve_left ht₀.ne'
        rw [hFw₂_sup]; linarith
      · rintro ⟨y, hyE, rfl⟩
        refine ⟨((hF2_mem y).mp hyE.1).1, ?_⟩
        rw [hv₀_sup]
        have hyw : ⟪w₂, y⟫ = 1 := hFw₂_sup ▸ hyE.2
        dsimp [v₀, n₃]
        rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
          inner_add_right, ιw.inner_map_map, hyw]
    rw [himg_eq, hFw₂_seg]
    let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (AffineMap.const ℝ _ p_fac) + ιw.toLinearMap.toAffineMap
    have hA : ∀ y, Amap y = p_fac + ιw y := fun _ => rfl
    have hseg := image_segment ℝ Amap (‖w₂‖⁻¹ • n₂ + a • e₂) (‖w₂‖⁻¹ • n₂ + b • e₂)
    simpa only [hA] using hseg
  have hdiff : b₃ - a₃ = (2 * ℓ) • d := by
    dsimp [a₃, b₃, d, ℓ]
    have hsub : (‖w₂‖⁻¹ • n₂ + b • e₂) - (‖w₂‖⁻¹ • n₂ + a • e₂) = (b - a) • e₂ := by
      rw [sub_smul]; abel
    calc p_fac + ιw (‖w₂‖⁻¹ • n₂ + b • e₂) - (p_fac + ιw (‖w₂‖⁻¹ • n₂ + a • e₂))
        = ιw ((‖w₂‖⁻¹ • n₂ + b • e₂) - (‖w₂‖⁻¹ • n₂ + a • e₂)) := by rw [map_sub]; abel
      _ = ιw ((b - a) • e₂) := by rw [hsub]
      _ = (2 * ((b - a) / 2)) • ιw e₂ := by rw [map_smul]; congr 1; ring
  exact ⟨d, v₀, a₃, b₃, ℓ, hd_norm, hℓ, hv₀d, hdiff, hFv₀_eq⟩

/-- Dimension-3 shadow-peeling step: given an exposed edge [a₃, b₃] along d of length 2ℓ,
every d-fiber has length ≥ 2ℓ, so K₀ = K₀' + [-u, u] for u = ℓ • d. -/
private lemma zonotope_dim3_shadow_peel
    {S₀ : Finset (EuclideanSpace ℝ (Fin 3))}
    (h0_K₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))))
    (hsymm₀ : ∀ v : EuclideanSpace ℝ (Fin 3),
      IsCentSymm (exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v))
    {d v₀ a₃ b₃ : EuclideanSpace ℝ (Fin 3)} {ℓ : ℝ}
    (hd_norm : ‖d‖ = 1) (hℓ : 0 < ℓ) (hv₀d : ⟪v₀, d⟫ = 0)
    (hdiff : b₃ - a₃ = (2 * ℓ) • d)
    (hFv₀_eq : exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v₀ = segment ℝ a₃ b₃) :
    let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
    let u := ℓ • d
    u ≠ 0 ∧
    K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u ∧
    (∃ v x', ⟪v, u⟫ = 0 ∧ exposedFace K₀ v = segment ℝ (x' - u) (x' + u)) := by
  classical
  dsimp only
  set K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
  let u := ℓ • d
  have hu0 : u ≠ 0 := by
    intro h; have := norm_eq_zero.mpr h
    dsimp [u] at this; rw [norm_smul, hd_norm, mul_one, Real.norm_eq_abs, abs_of_pos hℓ] at this
    linarith
  have hv₀u : ⟪v₀, u⟫ = 0 := by dsimp [u]; rw [real_inner_smul_right, hv₀d, mul_zero]
  -- Step 4: Project K₀ orthogonally along d onto Q = πd '' K₀ ⊂ ℝ²!
  obtain ⟨bd, hbd0⟩ := exists_orthonormalBasis_with_first d hd_norm
  let ιd : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bd 1 + y 1 • bd 2
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bd 1, bd 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 1, one_pow]
        have h22 : ⟪bd 2, bd 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 2, one_pow]
        have h12 : ⟪bd 1, bd 2⟫ = 0 := bd.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bd 1 + y 1 • bd 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bd 1) (bd 2)]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let πd : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bd 1, z⟫, ⟪bd 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hπd_ιd : ∀ y, πd (ιd y) = y := fun y => by
    have h11 : ⟪bd 1, bd 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 1, one_pow]
    have h22 : ⟪bd 2, bd 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 2, one_pow]
    have h12 : ⟪bd 1, bd 2⟫ = 0 := bd.orthonormal.2 (by decide)
    ext i; fin_cases i
    · change ⟪bd 1, y 0 • bd 1 + y 1 • bd 2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, h12]; ring
    · change ⟪bd 2, y 0 • bd 1 + y 1 • bd 2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (bd 1) (bd 2), h12, h22]; ring
  have hπd_d : πd d = 0 := by
    rw [← hbd0]; ext i; fin_cases i <;>
      simp [πd, bd.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        bd.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)]
  have hdecomp_d : ∀ z : EuclideanSpace ℝ (Fin 3), z = ⟪d, z⟫ • d + ιd (πd z) := fun z => by
    have hsum := bd.sum_repr z
    rw [Fin.sum_univ_three, bd.repr_apply_apply, bd.repr_apply_apply, bd.repr_apply_apply,
      hbd0] at hsum
    calc z = ⟪d, z⟫ • d + ⟪bd 1, z⟫ • bd 1 + ⟪bd 2, z⟫ • bd 2 := hsum.symm
      _ = ⟪d, z⟫ • d + (⟪bd 1, z⟫ • bd 1 + ⟪bd 2, z⟫ • bd 2) := by abel
      _ = ⟪d, z⟫ • d + ιd (πd z) := rfl
  have hinner_ιd : ∀ (y : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 3)),
      ⟪ιd y, z⟫ = ⟪y, πd z⟫ := fun y z => by
    conv_lhs => rw [hdecomp_d z]
    have hdι : ⟪ιd y, d⟫ = 0 := by
      rw [← hbd0]; change ⟪y 0 • bd 1 + y 1 • bd 2, bd 0⟫ = 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        bd.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        bd.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [inner_add_right, real_inner_smul_right, hdι, mul_zero, zero_add, ιd.inner_map_map]
  let SQ := S₀.image πd
  let Q := convexHull ℝ (SQ : Set (EuclideanSpace ℝ (Fin 2)))
  have hQ_eq : Q = πd '' K₀ := by
    dsimp [Q, SQ, K₀]; rw [Finset.coe_image]
    exact (πd.toAffineMap.image_convexHull (S₀ : Set (EuclideanSpace ℝ (Fin 3)))).symm
  have hQ_comp : IsCompact Q := SQ.finite_toSet.isCompact_convexHull ℝ
  have hQ_conv : Convex ℝ Q := convex_convexHull ℝ _
  have h0_Q : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Q := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_K₀ ⊢
    obtain ⟨r, hr, hball⟩ := h0_K₀
    refine ⟨r, hr, fun y hy => ?_⟩
    rw [hQ_eq]
    refine ⟨ιd y, hball ?_, hπd_ιd y⟩
    rw [Metric.mem_ball, dist_zero_right, ιd.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  -- Define fiber length g(y) = diam {x ∈ K₀ | πd x = y}
  let fiber : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun y => {x ∈ K₀ | πd x = y}
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => Metric.diam (fiber y)
  have hfiber_seg : ∀ y ∈ Q, ∃ αy βy : ℝ, αy ≤ βy ∧
      fiber y = segment ℝ (ιd y + αy • d) (ιd y + βy • d) ∧ g y = βy - αy := by
    intro y hyQ
    rw [hQ_eq] at hyQ
    obtain ⟨x, hxK, hxπ⟩ := hyQ
    have hfc : IsCompact (fiber y) :=
      hK₀_comp.of_isClosed_subset
        (hK₀_comp.isClosed.inter (isClosed_eq πd.continuous_of_finiteDimensional continuous_const))
        (fun _ hz => hz.1)
    have hfconv : Convex ℝ (fiber y) := fun z₁ hz₁ z₂ hz₂ r₁ r₂ hr₁ hr₂ hr12 =>
      ⟨hK₀_conv hz₁.1 hz₂.1 hr₁ hr₂ hr12, by
        rw [map_add, map_smul, map_smul, hz₁.2, hz₂.2, ← add_smul, hr12, one_smul]⟩
    exact convex_compact_line_eq_segment hfc hfconv ⟨x, hxK, hxπ⟩ hd_norm
      fun z hz => ⟨⟪d, z⟫, by
        rw [← hz.2]
        calc z = ⟪d, z⟫ • d + ιd (πd z) := hdecomp_d z
          _ = ιd (πd z) + ⟪d, z⟫ • d := by abel⟩
  -- Prove g is constant on endpoints of every edge of Q!
  have hWQfin := polarBody_extremePoints_finite SQ
  let WQ := hWQfin.toFinset
  have hWQ : (WQ : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody Q).extremePoints ℝ := hWQfin.coe_toFinset
  have hedge_g : ∀ wQ ∈ WQ, ∀ p ∈ exposedFace Q wQ, ∀ q ∈ exposedFace Q wQ,
      p ∈ Q.extremePoints ℝ → q ∈ Q.extremePoints ℝ → g p = g q := by
    intro wQ hwQ p hpF q hqF hp_ext hq_ext
    by_cases hpq : p = q
    · rw [hpq]
    -- exposedFace Q wQ is a 1D segment; since p, q are distinct extreme points of it, it IS segment ℝ p q!
    have hwQ0 : wQ ≠ 0 := polar_extreme_ne_zero (by omega) hWQ hwQ
    obtain ⟨nQ, hnQ, _, hnQ_eq⟩ := exists_unit_of_ne_zero hwQ0
    obtain ⟨eQ, heQ, _, hdecQ⟩ := perp_unit_2d nQ hnQ
    have hsupQ : supportFn Q wQ = 1 := polar_extreme_supportFn_eq_one (by omega) h0_Q hWQ hwQ
    have hFQ_line : ∀ y ∈ exposedFace Q wQ, ∃ t : ℝ, y = ‖wQ‖⁻¹ • nQ + t • eQ := fun y hy => by
      have hwy : ⟪wQ, y⟫ = 1 := hsupQ ▸ hy.2
      have hnQy : ⟪nQ, y⟫ = ‖wQ‖⁻¹ := by rw [hnQ_eq, real_inner_smul_left, hwy, mul_one]
      exact ⟨⟪eQ, y⟫, by rw [← hnQy]; exact hdecQ y⟩
    obtain ⟨aQ, bQ, habQ, hFQ_seg, _⟩ := convex_compact_line_eq_segment
      (exposedFace_isCompact hQ_comp wQ) (exposedFace_convex hQ_conv wQ)
      ⟨p, hpF⟩ heQ hFQ_line
    -- Every extreme point of Q lying in segment ℝ x₁ x₂ must be x₁ or x₂!
    have hmem_end : ∀ z ∈ exposedFace Q wQ, z ∈ Q.extremePoints ℝ →
        z = ‖wQ‖⁻¹ • nQ + aQ • eQ ∨ z = ‖wQ‖⁻¹ • nQ + bQ • eQ := by
      intro z hzF hz_ext
      rw [hFQ_seg] at hzF
      exact ((mem_extremePoints_iff_forall_segment.mp hz_ext).2 _
        (hFQ_seg ▸ left_mem_segment ℝ _ _).1 _ (hFQ_seg ▸ right_mem_segment ℝ _ _).1 hzF).imp
        Eq.symm Eq.symm
    have hFQ_pq : exposedFace Q wQ = segment ℝ p q := by
      rcases hmem_end p hpF hp_ext with hp1 | hp2 <;>
      rcases hmem_end q hqF hq_ext with hq1 | hq2
      · exact absurd (hp1.trans hq1.symm) hpq
      · rw [hFQ_seg, ← hp1, ← hq2]
      · rw [hFQ_seg, segment_symm, ← hp2, ← hq1]
      · exact absurd (hp2.trans hq2.symm) hpq
    -- Lift to F_vert = exposedFace K₀ (ιd wQ), which is centrally symmetric by hsymm₀!
    have hsup_lift : supportFn K₀ (ιd wQ) = supportFn Q wQ := by
      unfold supportFn; rw [hQ_eq]; congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨πd x, ⟨x, hx, rfl⟩, (hinner_ιd wQ x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hinner_ιd wQ x⟩
    have hFvert_mem : ∀ x, x ∈ exposedFace K₀ (ιd wQ) ↔ x ∈ K₀ ∧ πd x ∈ exposedFace Q wQ := fun x => by
      simp only [exposedFace, Set.mem_ofPred_eq, hsup_lift, hinner_ιd]
      constructor
      · rintro ⟨hx, hEq⟩; exact ⟨hx, ⟨hQ_eq ▸ ⟨x, hx, rfl⟩, hEq⟩⟩
      · rintro ⟨hx, _, hEq⟩; exact ⟨hx, hEq⟩
    obtain ⟨c, hc⟩ := hsymm₀ (ιd wQ)
    -- Central reflection x ↦ 2 • c - x maps fiber p bijectively onto fiber q!
    have hdir_range : ∀ x ∈ exposedFace K₀ (ιd wQ),
        ⟪q - p, p⟫ ≤ ⟪ιd (q - p), x⟫ ∧ ⟪ιd (q - p), x⟫ ≤ ⟪q - p, q⟫ := by
      intro x hx
      have hπx : πd x ∈ segment ℝ p q := hFQ_pq ▸ ((hFvert_mem x).mp hx).2
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hπx
      rw [hinner_ιd, ← hEq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hlt : ⟪q - p, p⟫ < ⟪q - p, q⟫ := by
        have hpos : 0 < ⟪q - p, q - p⟫ := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq)))
        rw [inner_sub_right] at hpos; linarith
      exact convex_comb_mem_Icc hlt.le hr₁ hr₂ hr12
    have hdir_eq_p : ∀ x ∈ exposedFace K₀ (ιd wQ), ⟪ιd (q - p), x⟫ = ⟪q - p, p⟫ ↔ πd x = p := by
      intro x hx
      constructor
      · intro hEq
        have hπx : πd x ∈ segment ℝ p q := hFQ_pq ▸ ((hFvert_mem x).mp hx).2
        obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hsegEq⟩ := hπx
        rw [hinner_ιd, ← hsegEq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hEq
        have hlt : ⟪q - p, p⟫ < ⟪q - p, q⟫ := by
          have hpos : 0 < ⟪q - p, q - p⟫ := by
            rw [real_inner_self_eq_norm_sq]
            exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq)))
          rw [inner_sub_right] at hpos; linarith
        have hr₂0 : r₂ = 0 := by
          have h0 : r₂ * (⟪q - p, q⟫ - ⟪q - p, p⟫) = 0 := by
            linear_combination hEq - ⟪q - p, p⟫ * hr12
          exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hlt).ne'
        have hr₁1 : r₁ = 1 := by linarith
        rw [← hsegEq, hr₁1, hr₂0]; simp
      · intro hπ; rw [hinner_ιd, hπ]
    have hdir_eq_q : ∀ x ∈ exposedFace K₀ (ιd wQ), ⟪ιd (q - p), x⟫ = ⟪q - p, q⟫ ↔ πd x = q := by
      intro x hx
      constructor
      · intro hEq
        have hπx : πd x ∈ segment ℝ p q := hFQ_pq ▸ ((hFvert_mem x).mp hx).2
        obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hsegEq⟩ := hπx
        rw [hinner_ιd, ← hsegEq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hEq
        have hlt : ⟪q - p, p⟫ < ⟪q - p, q⟫ := by
          have hpos : 0 < ⟪q - p, q - p⟫ := by
            rw [real_inner_self_eq_norm_sq]
            exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq)))
          rw [inner_sub_right] at hpos; linarith
        have hr₁0 : r₁ = 0 := by
          have h0 : r₁ * (⟪q - p, q⟫ - ⟪q - p, p⟫) = 0 := by
            linear_combination -hEq + ⟪q - p, q⟫ * hr12
          exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hlt).ne'
        have hr₂1 : r₂ = 1 := by linarith
        rw [← hsegEq, hr₁0, hr₂1]; simp
      · intro hπ; rw [hinner_ιd, hπ]
    -- Compute ⟪ιd (q - p), 2 • c⟫ = ⟪q - p, p⟫ + ⟪q - p, q⟫!
    have h2c_val : ⟪ιd (q - p), (2 : ℝ) • c⟫ = ⟪q - p, p⟫ + ⟪q - p, q⟫ := by
      obtain ⟨xp, hxpK, hxpπ⟩ := hQ_eq ▸ hpF.1
      obtain ⟨xq, hxqK, hxqπ⟩ := hQ_eq ▸ hqF.1
      have hxpF : xp ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem xp).mpr ⟨hxpK, hxpπ ▸ hpF⟩
      have hxqF : xq ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem xq).mpr ⟨hxqK, hxqπ ▸ hqF⟩
      have h1 := (hdir_range _ ((hc xp).mp hxpF)).2
      have h2 := (hdir_range _ ((hc xq).mp hxqF)).1
      rw [inner_sub_right, hinner_ιd (q - p) xp, hxpπ] at h1
      rw [inner_sub_right, hinner_ιd (q - p) xq, hxqπ] at h2
      linarith
    have hfiber_img : (fun x => (2 : ℝ) • c - x) '' fiber p = fiber q := by
      ext y; simp only [mem_image, fiber, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨hxK, hxπ⟩, rfl⟩
        have hxF : x ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem x).mpr ⟨hxK, hxπ ▸ hpF⟩
        have hyF : (2 : ℝ) • c - x ∈ exposedFace K₀ (ιd wQ) := (hc x).mp hxF
        refine ⟨hyF.1, (hdir_eq_q _ hyF).mp ?_⟩
        rw [inner_sub_right, h2c_val, hinner_ιd, hxπ]; ring
      · rintro ⟨hyK, hyπ⟩
        have hyF : y ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem y).mpr ⟨hyK, hyπ ▸ hqF⟩
        have hxF : (2 : ℝ) • c - y ∈ exposedFace K₀ (ιd wQ) := (hc y).mp hyF
        refine ⟨(2 : ℝ) • c - y, ⟨hxF.1, (hdir_eq_p _ hxF).mp ?_⟩, by abel⟩
        rw [inner_sub_right, h2c_val, hinner_ιd, hyπ]; ring
    have hisom : Isometry (fun x : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • c - x) := by
      rw [isometry_iff_dist_eq]
      intro x y
      rw [dist_eq_norm, dist_eq_norm,
        show (2 : ℝ) • c - x - ((2 : ℝ) • c - y) = -(x - y) by abel, norm_neg]
    dsimp [g]
    rw [← hfiber_img, hisom.diam_image]
  -- Compute g(p₀) = 2 * ℓ at p₀ = πd a₃ ∈ Q.extremePoints ℝ!
  let p₀ := πd a₃
  have hp₀_eq_b : πd b₃ = p₀ := by
    have := congrArg πd hdiff
    rw [map_sub, map_smul, hπd_d, smul_zero] at this
    exact sub_eq_zero.mp this
  have hv₀_is_ιd : ιd (πd v₀) = v₀ := by
    have := hdecomp_d v₀
    rw [real_inner_comm v₀ d, hv₀d, zero_smul, zero_add] at this
    exact this.symm
  have hFQ_v₀ : exposedFace Q (πd v₀) = {p₀} := by
    have hsupQ_v₀ : supportFn Q (πd v₀) = supportFn K₀ v₀ := by
      unfold supportFn; rw [hQ_eq]; congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [← hinner_ιd, hv₀_is_ιd]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨πd x, ⟨x, hx, rfl⟩, by rw [← hinner_ιd, hv₀_is_ιd]⟩
    ext y
    simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, hsupQ_v₀]
    constructor
    · rintro ⟨hyQ, hEq⟩
      rw [hQ_eq] at hyQ
      obtain ⟨x, hxK, rfl⟩ := hyQ
      have hxF : x ∈ exposedFace K₀ v₀ := ⟨hxK, by rwa [← hinner_ιd, hv₀_is_ιd] at hEq⟩
      rw [hFv₀_eq] at hxF
      obtain ⟨r₁, r₂, _, _, hr12, rfl⟩ := hxF
      rw [map_add, map_smul, map_smul, hp₀_eq_b]
      show r₁ • p₀ + r₂ • p₀ = p₀
      rw [← add_smul, hr12, one_smul]
    · rintro rfl
      have ha₃F : a₃ ∈ exposedFace K₀ v₀ := hFv₀_eq ▸ left_mem_segment ℝ _ _
      exact ⟨hQ_eq ▸ ⟨a₃, ha₃F.1, rfl⟩, by rw [← hinner_ιd, hv₀_is_ιd, ha₃F.2]⟩
  have hp₀_ext : p₀ ∈ Q.extremePoints ℝ := exposedFace_singleton_mem_extremePoints hQ_comp hFQ_v₀
  have hfiber_p₀ : fiber p₀ = segment ℝ a₃ b₃ := by
    ext x
    simp only [fiber, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxK, hxπ⟩
      rw [← hFv₀_eq]
      refine ⟨hxK, ?_⟩
      have ha₃F : a₃ ∈ exposedFace K₀ v₀ := hFv₀_eq ▸ left_mem_segment ℝ _ _
      rw [← hv₀_is_ιd, hinner_ιd, hxπ, show p₀ = πd a₃ from rfl, ← hinner_ιd, hv₀_is_ιd, ha₃F.2]
    · intro hxseg
      have hxF : x ∈ exposedFace K₀ v₀ := hFv₀_eq.symm ▸ hxseg
      obtain ⟨r₁, r₂, _, _, hr12, rfl⟩ := hxseg
      refine ⟨hxF.1, ?_⟩
      rw [map_add, map_smul, map_smul, hp₀_eq_b]
      show r₁ • p₀ + r₂ • p₀ = p₀
      rw [← add_smul, hr12, one_smul]
  have hgp₀ : g p₀ = 2 * ℓ := by
    dsimp [g]; rw [hfiber_p₀]
    have hbd_seg : Bornology.IsBounded (segment ℝ a₃ b₃) := (isCompact_segment' a₃ b₃).isBounded
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (segment_eq_image' ℝ a₃ b₃).subset hx
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image' ℝ a₃ b₃).subset hy
      rw [dist_eq_norm, show a₃ + s • (b₃ - a₃) - (a₃ + t • (b₃ - a₃)) = (s - t) • (b₃ - a₃) by
        rw [sub_smul]; abel, hdiff, smul_smul, norm_smul, hd_norm, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2 * ℓ by positivity)]
      have habs : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |s - t| * (2 * ℓ) ≤ 1 * (2 * ℓ) := mul_le_mul_of_nonneg_right habs (by positivity)
        _ = 2 * ℓ := one_mul _
    · calc 2 * ℓ = dist b₃ a₃ := by
            rw [dist_eq_norm, hdiff, norm_smul, hd_norm, mul_one, Real.norm_eq_abs,
              abs_of_pos (show 0 < 2 * ℓ by positivity)]
        _ ≤ Metric.diam (segment ℝ a₃ b₃) :=
            Metric.dist_le_diam_of_mem hbd_seg (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  -- By 2D boundary connectedness, EVERY extreme point p of Q has g p = 2 * ℓ!
  have hall_g : ∀ p ∈ Q.extremePoints ℝ, g p = 2 * ℓ := fun p hp =>
    (boundary_connected_2d h0_Q hWQ g hedge_g p hp p₀ hp₀_ext).trans hgp₀
  -- Step 5: Every point x ∈ K₀ has fiber length ≥ 2 * ℓ, so K₀ = K₀' + segment ℝ (-u) u!
  have hpeel3 : K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u := by
    ext x
    constructor
    · intro hx
      have hπxQ : πd x ∈ Q := hQ_eq ▸ ⟨x, hx, rfl⟩
      have hQext_fin : (Q.extremePoints ℝ).Finite :=
        SQ.finite_toSet.subset (extremePoints_convexHull_subset_finset SQ)
      have hQ_eq_hull : Q = convexHull ℝ (Q.extremePoints ℝ) := by
        have hcl := closure_convexHull_extremePoints hQ_comp hQ_conv
        rw [(hQext_fin.isClosed_convexHull ℝ).closure_eq] at hcl
        exact hcl.symm
      rw [hQ_eq_hull, convexHull_eq] at hπxQ
      obtain ⟨ι, t, w_c, z_c, hw0_c, hw1_c, hz_ext, hcm⟩ := hπxQ
      -- For each i ∈ t, pick bottom/top endpoints of fiber (z_c i) differing by (2 * ℓ) • d!
      have hchoose_fb : ∀ i ∈ t, ∃ a_i ∈ K₀, πd a_i = z_c i ∧ a_i + (2 * ℓ) • d ∈ K₀ := by
        intro i hi
        have hzQ : z_c i ∈ Q := (hz_ext i hi).1
        obtain ⟨αi, βi, hαβi, hfi_seg, hgi⟩ := hfiber_seg (z_c i) hzQ
        have hlen : βi - αi = 2 * ℓ := hgi.symm.trans (hall_g (z_c i) (hz_ext i hi))
        refine ⟨ιd (z_c i) + αi • d, (hfi_seg ▸ left_mem_segment ℝ _ _).1, ?_, ?_⟩
        · rw [map_add, map_smul, hπd_ιd, hπd_d, smul_zero, add_zero]
        · have htop : ιd (z_c i) + βi • d ∈ K₀ := (hfi_seg ▸ right_mem_segment ℝ _ _).1
          have heq : ιd (z_c i) + αi • d + (2 * ℓ) • d = ιd (z_c i) + βi • d := by
            rw [add_assoc, ← add_smul]; congr 2; linarith
          rwa [heq]
      let a_fn : ι → EuclideanSpace ℝ (Fin 3) :=
        fun i => if hi : i ∈ t then (hchoose_fb i hi).choose else 0
      let qa : EuclideanSpace ℝ (Fin 3) := ∑ i ∈ t, w_c i • a_fn i
      have hqa_K : qa ∈ K₀ := hK₀_conv.sum_mem hw0_c hw1_c fun i hi => by
        dsimp [a_fn]; rw [dif_pos hi]; exact (hchoose_fb i hi).choose_spec.1
      have hqb_K : qa + (2 * ℓ) • d ∈ K₀ := by
        have hsum_eq : qa + (2 * ℓ) • d = ∑ i ∈ t, w_c i • (a_fn i + (2 * ℓ) • d) := by
          simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1_c, one_smul]; rfl
        rw [hsum_eq]
        exact hK₀_conv.sum_mem hw0_c hw1_c fun i hi => by
          dsimp [a_fn]; rw [dif_pos hi]; exact (hchoose_fb i hi).choose_spec.2.2
      have hqa_π : πd qa = πd x := by
        dsimp [qa]; rw [map_sum]
        calc ∑ i ∈ t, πd (w_c i • a_fn i)
            = ∑ i ∈ t, w_c i • z_c i := Finset.sum_congr rfl fun i hi => by
                rw [map_smul]; congr 1; dsimp [a_fn]; rw [dif_pos hi]
                exact (hchoose_fb i hi).choose_spec.2.1
          _ = t.centerMass w_c z_c := (t.centerMass_eq_of_sum_1 z_c hw1_c).symm
          _ = πd x := hcm
      have hqb_π : πd (qa + (2 * ℓ) • d) = πd x := by
        rw [map_add, map_smul, hqa_π, hπd_d, smul_zero, add_zero]
      obtain ⟨αx, βx, hαβx, hfx_seg, _⟩ := hfiber_seg (πd x) (hQ_eq ▸ ⟨x, hx, rfl⟩)
      have hd_coord : ∀ z ∈ fiber (πd x), ⟪d, z⟫ ∈ Icc αx βx := by
        intro z hz; rw [hfx_seg] at hz; obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hz
        have hdι : ⟪d, ιd (πd x)⟫ = 0 := by
          rw [real_inner_comm, hinner_ιd, hπd_d, inner_zero_right]
        have h1 : ⟪d, ιd (πd x) + αx • d⟫ = αx := by
          rw [inner_add_right, hdι, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm]; ring
        have h2 : ⟪d, ιd (πd x) + βx • d⟫ = βx := by
          rw [inner_add_right, hdι, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm]; ring
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
        exact convex_comb_mem_Icc hαβx hr₁ hr₂ hr12
      have hlen_ge : 2 * ℓ ≤ βx - αx := by
        have h1 := (hd_coord qa ⟨hqa_K, hqa_π⟩).1
        have h2 := (hd_coord (qa + (2 * ℓ) • d) ⟨hqb_K, hqb_π⟩).2
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm] at h2
        linarith
      let sx := ⟪d, x⟫
      have hsx : sx ∈ Icc αx βx := hd_coord x ⟨hx, rfl⟩
      let sx' := max (αx + ℓ) (min (βx - ℓ) sx)
      have hsx'_lo : αx + ℓ ≤ sx' := le_max_left _ _
      have hsx'_hi : sx' ≤ βx - ℓ := max_le (by linarith) (min_le_left _ _)
      have hsx_diff : |sx - sx'| ≤ ℓ := by
        rw [abs_le]; dsimp [sx']
        constructor
        · have : max (αx + ℓ) (min (βx - ℓ) sx) ≤ sx + ℓ :=
            max_le (by linarith [hsx.1]) (le_trans (min_le_right _ _) (by linarith))
          linarith
        · have : sx - ℓ ≤ max (αx + ℓ) (min (βx - ℓ) sx) :=
            le_trans (le_min (by linarith [hsx.2]) (by linarith)) (le_max_right _ _)
          linarith
      let base := ιd (πd x)
      have hmem_Icc : ∀ s ∈ Icc αx βx, base + s • d ∈ K₀ := fun s hs =>
        (hfx_seg ▸ mem_segment_of_mem_Icc_line base d hαβx hs).1
      let x' := base + sx' • d
      have hx'K' : x' + u ∈ K₀ ∧ x' - u ∈ K₀ := by
        constructor
        · have : x' + u = base + (sx' + ℓ) • d := by dsimp [x', u]; rw [add_smul]; abel
          rw [this]; exact hmem_Icc (sx' + ℓ) ⟨by linarith, by linarith⟩
        · have : x' - u = base + (sx' - ℓ) • d := by dsimp [x', u]; rw [sub_smul]; abel
          rw [this]; exact hmem_Icc (sx' - ℓ) ⟨by linarith, by linarith⟩
      have hseg_w : ((sx - sx') / ℓ) • u ∈ segment ℝ (-u) u :=
        (mem_symm_segment_iff u _).mpr ⟨(sx - sx') / ℓ, by
          rw [abs_div, abs_of_pos hℓ, div_le_one hℓ]; exact hsx_diff, rfl⟩
      refine ⟨x', hx'K', ((sx - sx') / ℓ) • u, hseg_w, ?_⟩
      have hx_dec : x = base + sx • d := by
        dsimp [base, sx]; rw [add_comm]; exact hdecomp_d x
      rw [hx_dec]; dsimp [x', u]
      rw [smul_smul, div_mul_cancel₀ _ hℓ.ne', add_assoc, ← add_smul]; congr 2; ring
    · rintro ⟨x', hx', w', hw', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
      have h := abs_le.mp ht
      have hmem := hK₀_conv hx'.2 hx'.1 (a := (1 - t) / 2) (b := (1 + t) / 2)
        (by linarith) (by linarith) (by ring)
      have hEq : ((1 - t) / 2) • (x' - u) + ((1 + t) / 2) • (x' + u) = x' + t • u := by
        rw [smul_sub, smul_add]
        have h1 : ((1 - t) / 2 + (1 + t) / 2) • x' = x' := by
          have : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
          rw [this, one_smul]
        have h2 : ((1 + t) / 2 - (1 - t) / 2) • u = t • u := by congr 1; ring
        calc ((1 - t) / 2) • x' - ((1 - t) / 2) • u + (((1 + t) / 2) • x' + ((1 + t) / 2) • u)
            = ((1 - t) / 2 + (1 + t) / 2) • x' + ((1 + t) / 2 - (1 - t) / 2) • u := by
              rw [add_smul, sub_smul]; abel
          _ = x' + t • u := by rw [h1, h2]
      rwa [hEq] at hmem
  have hface3 : ∃ v x', ⟪v, u⟫ = 0 ∧
      exposedFace K₀ v = segment ℝ (x' - u) (x' + u) := by
    let x' := (2⁻¹ : ℝ) • (a₃ + b₃)
    refine ⟨v₀, x', hv₀u, ?_⟩
    rw [hFv₀_eq]
    congr 1
    · dsimp [x', u]
      have h1 : (2⁻¹ : ℝ) • (b₃ - a₃) = ℓ • d := by
        rw [hdiff, smul_smul]; congr 1; ring
      rw [← h1]; module
    · dsimp [x', u]
      have h1 : (2⁻¹ : ℝ) • (b₃ - a₃) = ℓ • d := by
        rw [hdiff, smul_smul]; congr 1; ring
      rw [← h1]; module
  exact ⟨hu0, hpeel3, hface3⟩

/-- Every 3D compact convex polytope whose exposed faces are all centrally symmetric is a zonotope! -/
private lemma zonotope_of_exposedFaces_centSymm_3d :
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 3))), S.Nonempty →
      let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
      (∃ hfin : (K.extremePoints ℝ).Finite, hfin.toFinset.card ≤ n) →
      (∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K v)) →
      IsZonotope3 K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSne K ⟨hfin, hcard⟩ hsymm
    classical
    have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs₀K : s₀ ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.mpr hs₀)
    -- Helper: once we peel u ≠ 0 from K₀ = (-x₀) + K, finish by IH!
    have peel_and_finish : ∀ (x₀ u : EuclideanSpace ℝ (Fin 3)),
        let S₀ := S.image (fun x => -x₀ + x)
        let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
        u ≠ 0 →
        K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u →
        (∃ v x', ⟪v, u⟫ = 0 ∧ exposedFace K₀ v = segment ℝ (x' - u) (x' + u)) →
        IsZonotope3 K := by
      intro x₀ u S₀ K₀ hu0 hpeel_sum hface_peel
      have hK₀_eq : K₀ = (fun x => -x₀ + x) '' K := by
        dsimp [K₀, S₀, K]
        rw [Finset.coe_image]
        exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-x₀)).toAffineMap.image_convexHull _).symm
      have hexp_shift : ∀ v : EuclideanSpace ℝ (Fin 3),
          exposedFace K₀ v = (fun x => -x₀ + x) '' exposedFace K v := by
        intro v; ext y
        simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hK₀_eq,
          supportFn_vadd hKcomp ⟨s₀, hs₀K⟩ (-x₀) v]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hEq⟩; rw [inner_add_right] at hEq; exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, hEq]⟩
      have hsymm₀ : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K₀ v) := fun v => by
        rw [hexp_shift v]; exact isCentSymm_vadd (hsymm v) (-x₀)
      obtain ⟨hK₀'_comp, hK₀'_conv, hK₀'_ne, ⟨S', hS'⟩, hfin', hfin0, hcard_lt⟩ :=
        peel_segment hu0 hpeel_sum hface_peel
      let K₀' := {x | x + u ∈ K₀ ∧ x - u ∈ K₀}
      have hcard0 : hfin0.toFinset.card = hfin.toFinset.card := by
        have himg : K₀.extremePoints ℝ = (fun x => -x₀ + x) '' K.extremePoints ℝ := by
          rw [hK₀_eq]
          exact image_extremePoints_add_left (-x₀) K
        have hfin_img : hfin0.toFinset = hfin.toFinset.image (fun x => -x₀ + x) := by
          dsimp [K₀] at himg
          ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_image, himg, mem_image]
        rw [hfin_img, Finset.card_image_of_injective _ (add_right_injective (-x₀))]
      have hlt_n : hfin'.toFinset.card < n := by
        have := hcard_lt hfin' hfin0; omega
      have hsymm' : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K₀' v) := by
        intro v
        have hseg_comp : IsCompact (segment ℝ (-u) u) := isCompact_segment' (-u) u
        have hseg_conv : Convex ℝ (segment ℝ (-u) u) := convex_segment (-u) u
        have hseg_ne : (segment ℝ (-u) u).Nonempty := ⟨-u, left_mem_segment ℝ _ _⟩
        have hadd := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne v
        rw [← hpeel_sum] at hadd
        exact isCentSymm_of_add_centSymm
          (exposedFace_isCompact hK₀'_comp v) (exposedFace_convex hK₀'_conv v)
          (exposedFace_nonempty hK₀'_comp hK₀'_ne v)
          (exposedFace_isCompact hseg_comp v) (exposedFace_convex hseg_conv v)
          (exposedFace_nonempty hseg_comp hseg_ne v)
          (hadd ▸ hsymm₀ v) (exposedFace_symm_segment_centSymm u v)
      have hS'ne : S'.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.coe_empty, convexHull_empty] at hS'
        obtain ⟨y, hy⟩ := hK₀'_ne; rw [hS'] at hy; exact hy
      have hK₀'_zono : IsZonotope3 K₀' := by
        dsimp only [K₀']
        rw [hS']
        exact ih hfin'.toFinset.card hlt_n S' hS'ne
          ⟨hS' ▸ hfin', le_of_eq (congrArg Finset.card (by ext z; simp [hS']))⟩ (hS' ▸ hsymm')
      have hK₀_zono : IsZonotope3 K₀ := hpeel_sum ▸ isZonotope3_add_symm_segment hK₀'_zono u
      have hK_back : K = (fun x => x₀ + x) '' K₀ := by
        ext x; simp only [hK₀_eq, mem_image]
        constructor
        · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
      rw [hK_back]
      exact isZonotope3_vadd hK₀_zono x₀
    -- Case split on the dimension of V = span {y - s₀ | y ∈ K}
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {y - s₀ | y ∈ K}
    have hdim_le : Module.finrank ℝ V ≤ 3 := by
      have := Submodule.finrank_le V
      rwa [finrank_euclideanSpace, Fintype.card_fin] at this
    by_cases hdim0 : Module.finrank ℝ V = 0
    · -- Dimension 0: K = {s₀}
      have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      have hKeq : K = {s₀} := by
        ext x; simp only [mem_singleton_iff]
        constructor
        · intro hx
          have hmem : x - s₀ ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
          rw [hVbot, Submodule.mem_bot] at hmem
          exact sub_eq_zero.mp hmem
        · rintro rfl; exact hs₀K
      rw [hKeq]; exact isZonotope3_singleton s₀
    · by_cases hdim1 : Module.finrank ℝ V = 1
      · -- Dimension 1: K is a closed segment
        have hVne : V ≠ ⊥ := fun h => hdim0 (by rw [h, finrank_bot])
        obtain ⟨d, hdV, hd0⟩ := (V.ne_bot_iff).mp hVne
        have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
        let e := ‖d‖⁻¹ • d
        have he : ‖e‖ = 1 := by
          dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
        have heV : e ∈ V := V.smul_mem _ hdV
        have hspan_e : Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin 3))) = V := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact Submodule.span_le.mpr (singleton_subset_iff.mpr heV)
          · rw [hdim1, finrank_span_singleton (fun h => by rw [h, norm_zero] at he; norm_num at he)]
        have hK_line : ∀ x ∈ K, ∃ t : ℝ, x = s₀ + t • e := by
          intro x hx
          have hmem : x - s₀ ∈ Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin 3))) :=
            hspan_e.symm ▸ Submodule.subset_span ⟨x, hx, rfl⟩
          rw [Submodule.mem_span_singleton] at hmem
          obtain ⟨t, ht⟩ := hmem
          exact ⟨t, by rw [ht]; abel⟩
        obtain ⟨a, b, _, hKseg, _⟩ := convex_compact_line_eq_segment hKcomp hKconv ⟨s₀, hs₀K⟩ he hK_line
        let c := s₀ + ((a + b) / 2) • e
        let u := ((b - a) / 2) • e
        have hseg_eq : K = ({c} : Set (EuclideanSpace ℝ (Fin 3))) + segment ℝ (-u) u := by
          rw [hKseg]; ext x
          simp only [Set.mem_add, mem_singleton_iff, mem_symm_segment_iff]
          constructor
          · rintro ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
            refine ⟨c, rfl, (r₂ - r₁) • u, ⟨r₂ - r₁, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
            dsimp [c, u]
            have hr1 : r₁ = 1 - r₂ := by linarith
            rw [hr1]; module
          · rintro ⟨_, rfl, _, ⟨t, ht, rfl⟩, rfl⟩
            have h := abs_le.mp ht
            refine ⟨(1 - t) / 2, (1 + t) / 2, by linarith, by linarith, by ring, ?_⟩
            dsimp [c, u]; module
        rw [hseg_eq]
        exact isZonotope3_add_symm_segment (isZonotope3_singleton c) u
      · by_cases hdim2 : Module.finrank ℝ V = 2
        · obtain ⟨x₀, u, hu0, hpeel3, hface3⟩ := zonotope_dim2_peel hs₀K hsymm hdim2
          exact peel_and_finish x₀ u hu0 hpeel3 hface3
        · -- Dimension 3: (interior K).Nonempty! Full 3D shadow peeling!
          have hdim3 : Module.finrank ℝ V = 3 := by omega
          have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by
            rw [hdim3, finrank_euclideanSpace, Fintype.card_fin])
          obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_span_top_convex hKconv hs₀K hVtop
          let S₀ := S.image (fun x => -x₀ + x)
          let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
          have hK₀_eq : K₀ = (fun x => -x₀ + x) '' K := by
            dsimp [K₀, S₀, K]; rw [Finset.coe_image]
            exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-x₀)).toAffineMap.image_convexHull _).symm
          have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
          have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
          have h0_K₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K₀ := by
            rw [hK₀_eq, interior_add_left_image (-x₀) K]
            exact ⟨x₀, hx₀, by abel⟩
          have hexp_shift : ∀ v : EuclideanSpace ℝ (Fin 3),
              exposedFace K₀ v = (fun x => -x₀ + x) '' exposedFace K v := by
            intro v; ext y
            simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hK₀_eq,
              supportFn_vadd hKcomp ⟨s₀, hs₀K⟩ (-x₀) v]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hEq⟩; rw [inner_add_right] at hEq; exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
            · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, hEq]⟩
          have hsymm₀ : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K₀ v) := fun v => by
            rw [hexp_shift v]; exact isCentSymm_vadd (hsymm v) (-x₀)
          have hS₀_ne : S₀.Nonempty := ⟨-x₀ + s₀, Finset.mem_image_of_mem _ hs₀⟩
          obtain ⟨d, v₀, a₃, b₃, ℓ, hd_norm, hℓ, hv₀d, hdiff, hFv₀_eq⟩ :=
            zonotope_dim3_pick_edge hS₀_ne h0_K₀
          obtain ⟨hu0, hpeel3, hface3⟩ :=
            zonotope_dim3_shadow_peel h0_K₀ hsymm₀ hd_norm hℓ hv₀d hdiff hFv₀_eq
          exact peel_and_finish x₀ (ℓ • d) hu0 hpeel3 hface3

private lemma prove_H2 : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H2 := by
  intro P hP
  have hsymm := parallelohedron_exposedFace_isCentSymm hP
  obtain ⟨⟨S, rfl⟩, hint, _, _, _⟩ := hP
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hSne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hint
    have hxP : x ∈ P := interior_subset hx
    dsimp [P] at hxP; rw [h, Finset.coe_empty, convexHull_empty] at hxP; exact hxP
  have hfin : (P.extremePoints ℝ).Finite :=
    S.finite_toSet.subset (extremePoints_convexHull_subset_finset S)
  obtain ⟨m, c, u, hPz⟩ :=
    zonotope_of_exposedFaces_centSymm_3d hfin.toFinset.card S hSne ⟨hfin, le_rfl⟩ hsymm
  refine ⟨m, c, u, ?_, hPz⟩
  -- Nonempty interior of P implies span ℝ (range u) = ⊤!
  by_contra hne
  obtain ⟨w, hw, hw0⟩ := ((Submodule.span ℝ (range u))ᗮ.ne_bot_iff).mp
    (mt Submodule.orthogonal_eq_bot_iff.mp hne)
  have horth : ∀ i : Fin m, ⟪w, u i⟫ = 0 := fun i =>
    (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span (mem_range_self i))
  obtain ⟨x₀, hx₀⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨r, hr, hball⟩ := hx₀
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hx₀P : x₀ ∈ P := hball (Metric.mem_ball_self hr)
  have hx₁P : x₀ + ((r / 2) / ‖w‖) • w ∈ P := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hr) hwn), div_mul_cancel₀ _ hwn.ne']; linarith)
  have hconst : ∀ x ∈ P, ⟪w, x⟫ = ⟪w, c⟫ := by
    intro x hx
    dsimp only [P] at hx
    rw [hPz] at hx
    obtain ⟨t, _, rfl⟩ := hx
    rw [inner_add_right, inner_sum]
    have h0 : ∑ i, ⟪w, t i • u i⟫ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, horth i, mul_zero]
    rw [h0, add_zero]
  have h1 := hconst x₀ hx₀P
  have h2 := hconst _ hx₁P
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h1] at h2
  have hpos : 0 < (r / 2) / ‖w‖ * ‖w‖ ^ 2 := by positivity
  linarith

end OMA_Parallelohedron_H2

theorem OMA.asm_leaf3 : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H2 :=
  OMA_Parallelohedron_H2.prove_H2
end ASM3

/- ===== verbatim: proofs/wp-in-parallelohedron.R1.H1.R1.H2.R1.H3.lean (import lines dropped, final theorem renamed) ===== -/
section ASM4

-- Step wp-in-parallelohedron.R1.H1.R1.H2.R1.H3
-- Credit: @para1lel

namespace OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H3

open Set Module
open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Standard 3D cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (x y : E3) : E3 :=
  WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma inner_E3 (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_E2 (x y : E2) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma cross3_antisymm (x y : E3) : cross3 x y = -cross3 y x := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

lemma inner_cross3_left (x y : E3) : ⟪cross3 x y, x⟫ = 0 := by
  rw [inner_E3]
  simp [cross3]
  ring

lemma inner_cross3_right (x y : E3) : ⟪cross3 x y, y⟫ = 0 := by
  rw [inner_E3]
  simp [cross3]
  ring

lemma cross3_self (x : E3) : cross3 x x = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

lemma cross3_smul_right (c : ℝ) (x y : E3) : cross3 x (c • y) = c • cross3 x y := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

lemma cross3_eq_zero_iff {x y : E3} (hx : x ≠ 0) :
    cross3 x y = 0 ↔ ∃ c : ℝ, y = c • x := by
  constructor
  · intro h
    have h0 : x 1 * y 2 - x 2 * y 1 = 0 := by
      have := congrArg (fun z : E3 => z 0) h; simpa [cross3] using this
    have h1 : x 2 * y 0 - x 0 * y 2 = 0 := by
      have := congrArg (fun z : E3 => z 1) h; simpa [cross3] using this
    have h2 : x 0 * y 1 - x 1 * y 0 = 0 := by
      have := congrArg (fun z : E3 => z 2) h; simpa [cross3] using this
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      fin_cases i <;> simp [hall]
    rcases hne with hne0 | hne1 | hne2
    · refine ⟨y 0 / x 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hne0]
      · change y 1 = (y 0 / x 0) * x 1
        field_simp [hne0]; linarith
      · change y 2 = (y 0 / x 0) * x 2
        field_simp [hne0]; linarith
    · refine ⟨y 1 / x 1, ?_⟩
      ext i; fin_cases i
      · change y 0 = (y 1 / x 1) * x 0
        field_simp [hne1]; linarith
      · simp [div_mul_cancel₀ _ hne1]
      · change y 2 = (y 1 / x 1) * x 2
        field_simp [hne1]; linarith
    · refine ⟨y 2 / x 2, ?_⟩
      ext i; fin_cases i
      · change y 0 = (y 2 / x 2) * x 0
        field_simp [hne2]; linarith
      · change y 1 = (y 2 / x 2) * x 1
        field_simp [hne2]; linarith
      · simp [div_mul_cancel₀ _ hne2]
  · rintro ⟨c, rfl⟩
    rw [cross3_smul_right, cross3_self, smul_zero]

lemma inner_cross3_eq_zero_iff {x y z : E3} (hxy : cross3 x y ≠ 0) :
    ⟪cross3 x y, z⟫ = 0 ↔ ∃ a b : ℝ, z = a • x + b • y := by
  constructor
  · intro hz
    have hne : (cross3 x y) 0 ≠ 0 ∨ (cross3 x y) 1 ≠ 0 ∨ (cross3 x y) 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hxy
      ext i
      fin_cases i <;> simp [hall]
    rw [inner_E3] at hz
    have hc0 : (cross3 x y) 0 = x 1 * y 2 - x 2 * y 1 := rfl
    have hc1 : (cross3 x y) 1 = x 2 * y 0 - x 0 * y 2 := rfl
    have hc2 : (cross3 x y) 2 = x 0 * y 1 - x 1 * y 0 := rfl
    rw [hc0, hc1, hc2] at hz hne
    rcases hne with h0 | h1 | h2
    · refine ⟨(z 1 * y 2 - z 2 * y 1) / (x 1 * y 2 - x 2 * y 1),
        (x 1 * z 2 - x 2 * z 1) / (x 1 * y 2 - x 2 * y 1), ?_⟩
      ext i; fin_cases i
      · change z 0 = _ * x 0 + _ * y 0
        apply mul_left_cancel₀ h0
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0, ← mul_assoc, mul_div_cancel₀ _ h0]
        linear_combination hz
      · change z 1 = _ * x 1 + _ * y 1
        apply mul_left_cancel₀ h0
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0, ← mul_assoc, mul_div_cancel₀ _ h0]
        ring
      · change z 2 = _ * x 2 + _ * y 2
        apply mul_left_cancel₀ h0
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0, ← mul_assoc, mul_div_cancel₀ _ h0]
        ring
    · refine ⟨(z 2 * y 0 - z 0 * y 2) / (x 2 * y 0 - x 0 * y 2),
        (x 2 * z 0 - x 0 * z 2) / (x 2 * y 0 - x 0 * y 2), ?_⟩
      ext i; fin_cases i
      · change z 0 = _ * x 0 + _ * y 0
        apply mul_left_cancel₀ h1
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1, ← mul_assoc, mul_div_cancel₀ _ h1]
        ring
      · change z 1 = _ * x 1 + _ * y 1
        apply mul_left_cancel₀ h1
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1, ← mul_assoc, mul_div_cancel₀ _ h1]
        linear_combination hz
      · change z 2 = _ * x 2 + _ * y 2
        apply mul_left_cancel₀ h1
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1, ← mul_assoc, mul_div_cancel₀ _ h1]
        ring
    · refine ⟨(z 0 * y 1 - z 1 * y 0) / (x 0 * y 1 - x 1 * y 0),
        (x 0 * z 1 - x 1 * z 0) / (x 0 * y 1 - x 1 * y 0), ?_⟩
      ext i; fin_cases i
      · change z 0 = _ * x 0 + _ * y 0
        apply mul_left_cancel₀ h2
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2, ← mul_assoc, mul_div_cancel₀ _ h2]
        ring
      · change z 1 = _ * x 1 + _ * y 1
        apply mul_left_cancel₀ h2
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2, ← mul_assoc, mul_div_cancel₀ _ h2]
        ring
      · change z 2 = _ * x 2 + _ * y 2
        apply mul_left_cancel₀ h2
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2, ← mul_assoc, mul_div_cancel₀ _ h2]
        linear_combination hz
  · rintro ⟨a, b, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_cross3_left, inner_cross3_right]
    ring

lemma collin_of_orth_cross3 {x y w : E3} (hxy : cross3 x y ≠ 0)
    (hx : ⟪w, x⟫ = 0) (hy : ⟪w, y⟫ = 0) :
    ∃ c : ℝ, w = c • cross3 x y := by
  have h1 : cross3 (cross3 x y) w = 0 := by
    have hx' := hx; have hy' := hy
    rw [inner_E3] at hx' hy'
    ext i; fin_cases i
    · change (x 2 * y 0 - x 0 * y 2) * w 2 - (x 0 * y 1 - x 1 * y 0) * w 1 = 0
      linear_combination y 0 * hx' - x 0 * hy'
    · change (x 0 * y 1 - x 1 * y 0) * w 0 - (x 1 * y 2 - x 2 * y 1) * w 2 = 0
      linear_combination y 1 * hx' - x 1 * hy'
    · change (x 1 * y 2 - x 2 * y 1) * w 1 - (x 2 * y 0 - x 0 * y 2) * w 0 = 0
      linear_combination y 2 * hx' - x 2 * hy'
  exact (cross3_eq_zero_iff hxy).mp h1

/-- Centered zonotope generated by `v : Fin r → E3`. -/
def zono {r : ℕ} (v : Fin r → E3) : Set E3 :=
  {x | ∃ t : Fin r → ℝ, (∀ i, |t i| ≤ 1) ∧ ∑ i, t i • v i = x}

/-- Support function of `zono v`. -/
noncomputable def hVal {r : ℕ} (v : Fin r → E3) (n : E3) : ℝ :=
  ∑ i : Fin r, |⟪n, v i⟫|

lemma zono_compact {r : ℕ} (v : Fin r → E3) : IsCompact (zono v) := by
  have hbox : IsCompact ({t : Fin r → ℝ | ∀ i, |t i| ≤ 1}) := by
    have heq : {t : Fin r → ℝ | ∀ i, |t i| ≤ 1} = Set.univ.pi (fun _ : Fin r => Set.Icc (-1 : ℝ) 1) := by
      ext t; simp [abs_le, Pi.le_def, forall_and]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (fun t : Fin r → ℝ => ∑ i, t i • v i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  exact hbox.image hcont

lemma zono_convex {r : ℕ} (v : Fin r → E3) : Convex ℝ (zono v) := by
  rintro x ⟨t, ht, rfl⟩ y ⟨s, hs, rfl⟩ a b ha hb hab
  refine ⟨fun i => a * t i + b * s i, fun i => ?_, ?_⟩
  · calc |a * t i + b * s i|
        ≤ |a * t i| + |b * s i| := abs_add_le _ _
      _ = a * |t i| + b * |s i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith [ht i, hs i]
      _ = 1 := by linarith
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, smul_smul, smul_smul]

lemma zono_neg_mem {r : ℕ} {v : Fin r → E3} {x : E3} (hx : x ∈ zono v) : -x ∈ zono v := by
  rcases hx with ⟨t, ht, rfl⟩
  refine ⟨fun i => -t i, fun i => by simpa using ht i, ?_⟩
  simp [Finset.sum_neg_distrib]

lemma inner_le_hVal_of_mem_zono {r : ℕ} {v : Fin r → E3} {x : E3} (hx : x ∈ zono v) (n : E3) :
    ⟪n, x⟫ ≤ hVal v n := by
  rcases hx with ⟨t, ht, rfl⟩
  rw [inner_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_smul_right]
  calc t i * ⟪n, v i⟫ ≤ |t i * ⟪n, v i⟫| := le_abs_self _
    _ = |t i| * |⟪n, v i⟫| := abs_mul _ _
    _ ≤ 1 * |⟪n, v i⟫| := mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)
    _ = |⟪n, v i⟫| := one_mul _

lemma hVal_achieved {r : ℕ} (v : Fin r → E3) (n : E3) :
    ∃ x ∈ zono v, ⟪n, x⟫ = hVal v n := by
  let t : Fin r → ℝ := fun i => if 0 ≤ ⟪n, v i⟫ then 1 else -1
  refine ⟨∑ i, t i • v i, ⟨t, fun i => by dsimp [t]; split_ifs <;> norm_num, rfl⟩, ?_⟩
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right]
  dsimp [t]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

lemma hVal_smul {r : ℕ} (v : Fin r → E3) {c : ℝ} (hc : 0 ≤ c) (n : E3) :
    hVal v (c • n) = c * hVal v n := by
  simp only [hVal, real_inner_smul_left, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

/-- Candidate facet normals of `zono v`: nonzero cross products of pairs of generators. -/
noncomputable def normalSet {r : ℕ} (v : Fin r → E3) : Finset E3 :=
  open scoped Classical in
  ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin r × Fin r => cross3 (v p.1) (v p.2))).filter
    (· ≠ 0)

lemma mem_normalSet {r : ℕ} {v : Fin r → E3} {a b : Fin r} (h : cross3 (v a) (v b) ≠ 0) :
    cross3 (v a) (v b) ∈ normalSet v := by
  classical
  simp only [normalSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and]
  exact ⟨⟨(a, b), rfl⟩, h⟩

lemma inner_eq_zero_of_span {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) {w : E3}
    (hw : ∀ i, ⟪w, v i⟫ = 0) : w = 0 := by
  have hmem : w ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hker : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker (innerₗ E3 w) := by
      rw [Submodule.span_le]
      rintro - ⟨i, rfl⟩
      exact hw i
    exact hker hz
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  exact hmem

/-- Exact H-representation of a full-dimensional 3D zonotope. -/
theorem mem_zono_iff_normals {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (x : E3) :
    x ∈ zono v ↔ ∀ n ∈ normalSet v, ⟪n, x⟫ ≤ hVal v n := by
  classical
  constructor
  · intro hx n _
    exact inner_le_hVal_of_mem_zono hx n
  · intro hle
    by_contra hx
    obtain ⟨f, u, hfx, hfu⟩ :=
      geometric_hahn_banach_point_closed (zono_convex v) (zono_compact v).isClosed hx
    let w₀ : E3 := -((InnerProductSpace.toDual ℝ E3).symm f)
    have hw₀_strict : hVal v w₀ < ⟪w₀, x⟫ := by
      obtain ⟨z, hz, hzh⟩ := hVal_achieved v w₀
      have h1 : f z = -⟪w₀, z⟫ := by
        simp [w₀, inner_neg_left]
      have h2 : f x = -⟪w₀, x⟫ := by
        simp [w₀, inner_neg_left]
      have hz1 := hfu z hz
      linarith
    let rankOf : E3 → ℕ := fun w =>
      Module.finrank ℝ (Submodule.span ℝ {z : E3 | ∃ i : Fin r, v i = z ∧ ⟪w, v i⟫ = 0})
    have hgood_ne : ∃ w : E3, hVal v w < ⟪w, x⟫ := ⟨w₀, hw₀_strict⟩
    let S : Set ℕ := {k | ∃ w : E3, hVal v w < ⟪w, x⟫ ∧ rankOf w = k}
    have hSne : S.Nonempty := ⟨rankOf w₀, w₀, hw₀_strict, rfl⟩
    have hSbdd : BddAbove S := ⟨3, by
      rintro k ⟨w, _, rfl⟩
      calc rankOf w ≤ Module.finrank ℝ E3 := Submodule.finrank_le _
        _ = 3 := by simp [E3]⟩
    let kmax := sSup S
    have hkmax_mem : kmax ∈ S := Nat.sSup_mem hSne hSbdd
    obtain ⟨w, hw_strict, hw_rank⟩ := hkmax_mem
    have hw_ne : w ≠ 0 := by
      intro h0
      subst h0
      simp [hVal] at hw_strict
    let Zspan : Submodule ℝ E3 :=
      Submodule.span ℝ {z : E3 | ∃ i : Fin r, v i = z ∧ ⟪w, v i⟫ = 0}
    have hZ_lt3 : Module.finrank ℝ Zspan < 3 := by
      by_contra hge
      have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
      have htop : Zspan = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by omega))
      have hw0 : w = 0 := by
        have hmem : w ∈ Zspanᗮ := by
          rw [Submodule.mem_orthogonal']
          intro z hz
          have hle_ker : Zspan ≤ LinearMap.ker (innerₗ E3 w) := by
            rw [Submodule.span_le]
            rintro - ⟨i, rfl, hi⟩
            exact hi
          exact hle_ker hz
        rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      exact hw_ne hw0
    have hk_eq2 : Module.finrank ℝ Zspan = 2 := by
      by_contra hne2
      have hle1 : Module.finrank ℝ Zspan ≤ 1 := by omega
      have horth_dim : 2 ≤ Module.finrank ℝ Zspanᗮ := by
        have hadd := Submodule.finrank_add_finrank_orthogonal Zspan
        have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
        omega
      have hw_orth : w ∈ Zspanᗮ := by
        rw [Submodule.mem_orthogonal']
        intro z hz
        have hle_ker : Zspan ≤ LinearMap.ker (innerₗ E3 w) := by
          rw [Submodule.span_le]
          rintro - ⟨i, rfl, hi⟩
          exact hi
        exact hle_ker hz
      have hnot_sub : ¬ (Zspanᗮ ≤ Submodule.span ℝ {w}) := by
        intro hsub
        have := Submodule.finrank_mono hsub
        have h1 : Module.finrank ℝ (Submodule.span ℝ {w}) ≤ 1 := by
          rw [finrank_span_singleton hw_ne]
        omega
      rw [SetLike.not_le_iff_exists] at hnot_sub
      obtain ⟨d, hd_orth, hd_not_span⟩ := hnot_sub
      have hd_zero : ∀ i, ⟪w, v i⟫ = 0 → ⟪d, v i⟫ = 0 := by
        intro i hi
        have hv : v i ∈ Zspan := Submodule.subset_span ⟨i, rfl, hi⟩
        exact (Submodule.mem_orthogonal' Zspan d).mp hd_orth _ hv
      let I : Finset (Fin r) := Finset.univ.filter (fun i => ⟪w, v i⟫ ≠ 0)
      have hI_ne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hw_ne
        apply inner_eq_zero_of_span hspan
        intro i
        by_contra hni
        have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
        rw [hemp] at hi
        exact Finset.notMem_empty _ hi
      let ratio : Fin r → ℝ := fun i => ⟪d, v i⟫ / ⟪w, v i⟫
      obtain ⟨i1, hi1, hmin⟩ := Finset.exists_min_image I ratio hI_ne
      obtain ⟨i2, hi2, hmax⟩ := Finset.exists_max_image I ratio hI_ne
      have hr_lt : ratio i1 < ratio i2 := by
        by_contra hge
        have heq_r : ratio i1 = ratio i2 := le_antisymm (hmin i2 hi2) (not_lt.mp hge)
        have hd_eq : d = ratio i1 • w := by
          apply sub_eq_zero.mp
          apply inner_eq_zero_of_span hspan
          intro i
          rw [inner_sub_left, real_inner_smul_left]
          by_cases hi : ⟪w, v i⟫ = 0
          · rw [hd_zero i hi, hi, mul_zero, sub_zero]
          · have himem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have hri : ratio i = ratio i1 :=
              le_antisymm (heq_r ▸ hmax i himem) (hmin i himem)
            have : ⟪d, v i⟫ = ratio i1 * ⟪w, v i⟫ := by
              rw [← hri]; dsimp [ratio]; exact (div_mul_cancel₀ _ hi).symm
            linarith
        exact hd_not_span (hd_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w)))
      let w1 : E3 := d - ratio i1 • w
      let w2 : E3 := ratio i2 • w - d
      have hsum_w : w1 + w2 = (ratio i2 - ratio i1) • w := by
        dsimp [w1, w2]; rw [sub_smul]; abel
      have hsum_h : hVal v w1 + hVal v w2 = (ratio i2 - ratio i1) * hVal v w := by
        simp only [hVal, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : ⟪w, v i⟫ = 0
        · have h1 : ⟪w1, v i⟫ = 0 := by
            simp [w1, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi]
          have h2 : ⟪w2, v i⟫ = 0 := by
            simp [w2, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi]
          rw [h1, h2, hi]; simp
        · have himem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have h1 : ⟪w1, v i⟫ = (ratio i - ratio i1) * ⟪w, v i⟫ := by
            dsimp [w1, ratio]
            rw [inner_sub_left, real_inner_smul_left]
            field_simp [hi]
          have h2 : ⟪w2, v i⟫ = (ratio i2 - ratio i) * ⟪w, v i⟫ := by
            dsimp [w2, ratio]
            rw [inner_sub_left, real_inner_smul_left]
            field_simp [hi]
          have hlo : 0 ≤ ratio i - ratio i1 := sub_nonneg.mpr (hmin i himem)
          have hhi : 0 ≤ ratio i2 - ratio i := sub_nonneg.mpr (hmax i himem)
          rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg hlo, abs_of_nonneg hhi]
          ring
      have hsum_inner : ⟪w1, x⟫ + ⟪w2, x⟫ = (ratio i2 - ratio i1) * ⟪w, x⟫ := by
        rw [← inner_add_left, hsum_w, real_inner_smul_left]
      have hpos_diff : 0 < (ratio i2 - ratio i1) * (⟪w, x⟫ - hVal v w) :=
        mul_pos (sub_pos.mpr hr_lt) (sub_pos.mpr hw_strict)
      have hcases : hVal v w1 < ⟪w1, x⟫ ∨ hVal v w2 < ⟪w2, x⟫ := by
        by_contra hboth
        push Not at hboth
        linarith
      have hrank_inc : ∀ (w' : E3) (i0 : Fin r),
          (∀ i, ⟪w, v i⟫ = 0 → ⟪w', v i⟫ = 0) →
          ⟪w, v i0⟫ ≠ 0 → ⟪w', v i0⟫ = 0 →
          rankOf w < rankOf w' := by
        intro w' i0 hsub hni0 hzi0
        let Z' : Submodule ℝ E3 :=
          Submodule.span ℝ {z : E3 | ∃ i : Fin r, v i = z ∧ ⟪w', v i⟫ = 0}
        have hleZ : Zspan ≤ Z' := Submodule.span_mono fun z ⟨i, hi, hzi⟩ => ⟨i, hi, hsub i hzi⟩
        have hltZ : Zspan < Z' := lt_of_le_of_ne hleZ fun heq => by
          have hv0 : v i0 ∈ Z' := Submodule.subset_span ⟨i0, rfl, hzi0⟩
          rw [← heq] at hv0
          exact hni0 ((Submodule.mem_orthogonal' Zspan w).mp hw_orth _ hv0)
        exact Submodule.finrank_lt_finrank_of_lt hltZ
      rcases hcases with hw1 | hw2
      · have hgt : rankOf w < rankOf w1 :=
          hrank_inc w1 i1 (fun i hi => by
            simp [w1, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi])
            (Finset.mem_filter.mp hi1).2
            (by
              have hi1' := (Finset.mem_filter.mp hi1).2
              dsimp [w1, ratio]
              rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hi1', sub_self])
        have hle_max : rankOf w1 ≤ kmax := le_csSup hSbdd ⟨w1, hw1, rfl⟩
        omega
      · have hgt : rankOf w < rankOf w2 :=
          hrank_inc w2 i2 (fun i hi => by
            simp [w2, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi])
            (Finset.mem_filter.mp hi2).2
            (by
              have hi2' := (Finset.mem_filter.mp hi2).2
              dsimp [w2, ratio]
              rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hi2', sub_self])
        have hle_max : rankOf w2 ≤ kmax := le_csSup hSbdd ⟨w2, hw2, rfl⟩
        omega
    -- Now finrank Zspan = 2, so there exist two generators v a, v b in Zspan with cross3 (v a) (v b) ≠ 0
    have hex_pair : ∃ a b : Fin r, ⟪w, v a⟫ = 0 ∧ ⟪w, v b⟫ = 0 ∧ cross3 (v a) (v b) ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub1 : ∃ z0 : E3, Zspan ≤ Submodule.span ℝ {z0} := by
        by_cases hem : ∃ a : Fin r, ⟪w, v a⟫ = 0 ∧ v a ≠ 0
        · obtain ⟨a, ha0, hane⟩ := hem
          refine ⟨v a, Submodule.span_le.mpr ?_⟩
          rintro - ⟨b, rfl, hb0⟩
          obtain ⟨c, hc⟩ := (cross3_eq_zero_iff hane).mp (hno a b ha0 hb0)
          rw [hc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · push Not at hem
          refine ⟨0, Submodule.span_le.mpr ?_⟩
          rintro - ⟨b, rfl, hb0⟩
          rw [hem b hb0]
          exact Submodule.zero_mem _
      obtain ⟨z0, hz0⟩ := hsub1
      have hle1 : Module.finrank ℝ (Submodule.span ℝ {z0}) ≤ 1 := by
        by_cases hz : z0 = 0
        · subst hz
          rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
          exact zero_le_one
        · rw [finrank_span_singleton hz]
      have := (Submodule.finrank_mono hz0).trans hle1
      omega
    obtain ⟨a, b, ha0, hb0, hcr⟩ := hex_pair
    obtain ⟨c, hc⟩ := collin_of_orth_cross3 hcr ha0 hb0
    have hc_ne : c ≠ 0 := by
      rintro rfl; exact hw_ne (by simpa using hc)
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have hcr' : cross3 (v b) (v a) ≠ 0 := by
        rw [cross3_antisymm]; exact neg_ne_zero.mpr hcr
      have hw_eq : w = (-c) • cross3 (v b) (v a) := by
        rw [hc, cross3_antisymm, smul_neg, neg_smul]
      have hbad := hle (cross3 (v b) (v a)) (mem_normalSet hcr')
      rw [hw_eq, hVal_smul v (by linarith), real_inner_smul_left] at hw_strict
      nlinarith
    · have hbad := hle (cross3 (v a) (v b)) (mem_normalSet hcr)
      rw [hc, hVal_smul v hc_pos.le, real_inner_smul_left] at hw_strict
      nlinarith

theorem mem_interior_zono_iff_normals {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (x : E3) :
    x ∈ interior (zono v) ↔ ∀ n ∈ normalSet v, ⟪n, x⟫ < hVal v n := by
  constructor
  · intro hx n hn
    have hne : n ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    let δ : ℝ := ε / (2 * ‖n‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hne))
    have hmem : x + δ • n ∈ zono v := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
      dsimp [δ]
      have hnn : ‖n‖ ≠ 0 := (norm_pos_iff.mpr hne).ne'
      field_simp [hnn]
      linarith
    have hle := inner_le_hVal_of_mem_zono hmem n
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < δ * ‖n‖ ^ 2 := mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hne))
    linarith
  · intro hlt
    let U : Set E3 := ⋂ n ∈ normalSet v, {y : E3 | ⟪n, y⟫ < hVal v n}
    have hUopen : IsOpen U :=
      (normalSet v).finite_toSet.isOpen_biInter fun n _ =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hUsub : U ⊆ zono v := by
      intro y hy
      rw [mem_zono_iff_normals hspan]
      intro n hn
      have hyn : ∀ i ∈ normalSet v, ⟪i, y⟫ < hVal v i := by
        simpa [U] using hy
      exact le_of_lt (hyn n hn)
    have hxU : x ∈ U := by simpa [U] using hlt
    exact interior_maximal hUsub hUopen hxU

/-! ### Section 3: Venkov belt theorem (`s ≤ 3` planes through every generator) -/

/-- Complex representation of a 2D vector. -/
def toC (y : E2) : ℂ := ⟨y 0, y 1⟩

/-- Unit vector in `E2` at angle `ψ`. -/
noncomputable def dir (ψ : ℝ) : E2 := WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ]

lemma norm_dir (ψ : ℝ) : ‖dir ψ‖ = 1 := by
  have hsq : ‖dir ψ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_E2]
    change Real.cos ψ * Real.cos ψ + Real.sin ψ * Real.sin ψ = 1
    linarith [Real.cos_sq_add_sin_sq ψ]
  nlinarith [norm_nonneg (dir ψ)]

lemma inner_dir_dir (a b : ℝ) : ⟪dir a, dir b⟫ = Real.cos (b - a) := by
  rw [inner_E2]
  change Real.cos a * Real.cos b + Real.sin a * Real.sin b = Real.cos (b - a)
  rw [Real.cos_sub]
  ring

lemma dir_add_pi (ψ : ℝ) : dir (ψ + Real.pi) = -dir ψ := by
  ext i; fin_cases i
  · change Real.cos (ψ + Real.pi) = -Real.cos ψ; exact Real.cos_add_pi ψ
  · change Real.sin (ψ + Real.pi) = -Real.sin ψ; exact Real.sin_add_pi ψ

lemma dir_sub_pi (ψ : ℝ) : dir (ψ - Real.pi) = -dir ψ := by
  ext i; fin_cases i
  · change Real.cos (ψ - Real.pi) = -Real.cos ψ; exact Real.cos_sub_pi ψ
  · change Real.sin (ψ - Real.pi) = -Real.sin ψ; exact Real.sin_sub_pi ψ

lemma dir_add_two_pi (ψ : ℝ) : dir (ψ + 2 * Real.pi) = dir ψ := by
  ext i; fin_cases i
  · change Real.cos (ψ + 2 * Real.pi) = Real.cos ψ; exact Real.cos_add_two_pi ψ
  · change Real.sin (ψ + 2 * Real.pi) = Real.sin ψ; exact Real.sin_add_two_pi ψ

lemma norm_toC (y : E2) : ‖toC y‖ = ‖y‖ := by
  have h1 : ‖toC y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC, sq]
  have h2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_E2]
    ring
  nlinarith [norm_nonneg (toC y), norm_nonneg y]

lemma toC_ne_zero {y : E2} (hy : y ≠ 0) : toC y ≠ 0 := by
  intro h
  apply hy
  have h0 : ‖y‖ = 0 := by rw [← norm_toC, h, norm_zero]
  exact norm_eq_zero.mp h0

lemma dir_arg_of_norm_one {y : E2} (hy : ‖y‖ = 1) : dir (toC y).arg = y := by
  have hn : ‖toC y‖ = 1 := by rw [norm_toC, hy]
  ext i; fin_cases i
  · change Real.cos (toC y).arg = y 0
    have := Complex.norm_mul_cos_arg (toC y)
    rw [hn, one_mul] at this
    exact this
  · change Real.sin (toC y).arg = y 1
    have := Complex.norm_mul_sin_arg (toC y)
    rw [hn, one_mul] at this
    exact this

lemma arg_dir_of_mem_Ioc {ψ : ℝ} (hψ : ψ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (toC (dir ψ)).arg = ψ := by
  have h : toC (dir ψ) = Complex.cos ψ + Complex.sin ψ * Complex.I := by
    apply Complex.ext <;> simp [toC, dir, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h]
  exact Complex.arg_cos_add_sin_mul_I hψ

lemma dir_inj_of_mem_Ioc {a b : ℝ} (ha : a ∈ Set.Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Set.Ioc (-Real.pi) Real.pi) (h : dir a = dir b) : a = b := by
  rw [← arg_dir_of_mem_Ioc ha, ← arg_dir_of_mem_Ioc hb, h]

lemma arg_neg_of_le_zero {z : ℂ} (hz : z ≠ 0) (h : z.arg ≤ 0) :
    (-z).arg = z.arg + Real.pi := by
  by_cases him : z.im < 0
  · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg him
  · push Not at him
    have him0 : z.im = 0 := by
      by_contra hne
      have hpos : 0 < z.im := lt_of_le_of_ne him (Ne.symm hne)
      have hsin_pos : 0 < Real.sin z.arg := by
        have h1 := Complex.norm_mul_sin_arg z
        have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        nlinarith
      have hsin_nonpos : Real.sin z.arg ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg z).le
      linarith
    have hre_pos : 0 < z.re := by
      by_contra hle
      push Not at hle
      have hre_neg : z.re < 0 := lt_of_le_of_ne hle fun hr => hz (Complex.ext hr him0)
      have harg_pi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0⟩
      linarith [Real.pi_pos]
    have h0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, him0⟩
    have hneg : (-z).arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨by simp [hre_pos], by simp [him0]⟩
    linarith

lemma arg_neg_of_pos {z : ℂ} (h : 0 < z.arg) :
    (-z).arg = z.arg - Real.pi := by
  by_cases him : 0 < z.im
  · exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
  · push Not at him
    have him0 : z.im = 0 := by
      by_contra hne
      have hneg : z.im < 0 := lt_of_le_of_ne him hne
      have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr hneg
      linarith
    have hre_neg : z.re < 0 := by
      by_contra hge
      push Not at hge
      have h0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hge, him0⟩
      linarith
    have hpi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0⟩
    have hneg0 : (-z).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp [hre_neg.le], by simp [him0]⟩
    linarith

lemma mem_lattice_iff_int_coords (b₀ : Basis (Fin 3) ℝ E3) (x : E3) :
    x ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ↔ ∀ j : Fin 3, ∃ n : ℤ, b₀.repr x j = n := by
  constructor
  · intro hx
    have hx' : x ∈ Submodule.span ℤ (Set.range b₀) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, rfl⟩ := hx'
    intro j
    refine ⟨c j, ?_⟩
    simp [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply]
  · intro hx
    choose n hn using hx
    change x ∈ Submodule.span ℤ (Set.range b₀)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨n, ?_⟩
    apply b₀.repr.injective
    ext j
    simp [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply, hn j]

lemma lattice_inter_closedBall_finite (b₀ : Basis (Fin 3) ℝ E3) (R : ℝ) :
    ({x : E3 | x ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖x‖ ≤ R}).Finite := by
  let L : E3 →L[ℝ] (Fin 3 → ℝ) := b₀.equivFun.toLinearMap.toContinuousLinearMap
  let M : ℤ := Int.ceil (‖L‖ * max R 0) + 1
  let box : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-M) M)
  have hsub : {x : E3 | x ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖x‖ ≤ R} ⊆
      (fun c : Fin 3 → ℤ => ∑ j : Fin 3, c j • b₀ j) '' (box : Set (Fin 3 → ℤ)) := by
    intro x ⟨hxL, hxR⟩
    have hcoords := (mem_lattice_iff_int_coords b₀ x).mp hxL
    choose c hc using hcoords
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hnorm : |(c j : ℝ)| ≤ ‖L‖ * max R 0 := by
        have h1 : |(c j : ℝ)| = ‖L x j‖ := by
          rw [Real.norm_eq_abs]; dsimp [L]; rw [← hc j]
        have h2 : ‖L x j‖ ≤ ‖L x‖ := norm_le_pi_norm (L x) j
        have h3 : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        have h4 : ‖x‖ ≤ max R 0 := le_trans hxR (le_max_left R 0)
        calc |(c j : ℝ)| = ‖L x j‖ := h1
          _ ≤ ‖L x‖ := h2
          _ ≤ ‖L‖ * ‖x‖ := h3
          _ ≤ ‖L‖ * max R 0 := mul_le_mul_of_nonneg_left h4 (norm_nonneg L)
      have hleM : (c j : ℝ) ≤ (M : ℝ) := by
        have hceil := Int.le_ceil (‖L‖ * max R 0)
        have h1 : (c j : ℝ) ≤ |(c j : ℝ)| := le_abs_self _
        have hM : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
        linarith
      have hgeM : -(M : ℝ) ≤ (c j : ℝ) := by
        have hceil := Int.le_ceil (‖L‖ * max R 0)
        have h1 : -(c j : ℝ) ≤ |(c j : ℝ)| := neg_le_abs _
        have hM : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
        linarith
      exact ⟨by exact_mod_cast hgeM, by exact_mod_cast hleM⟩
    · apply b₀.repr.injective
      ext j
      simp [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply, hc j]
  exact (box.finite_toSet.image _).subset hsub

lemma cos_neg_of_mem_Ioo_pi_div_two {a : ℝ} (h1 : Real.pi / 2 < a) (h2 : a < 3 * Real.pi / 2) :
    Real.cos a < 0 := by
  have h : Real.cos a = -Real.cos (a - Real.pi) := by
    rw [Real.cos_sub_pi, neg_neg]
  rw [h, neg_lt_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma cos_pos_of_abs_lt_pi_div_two {a : ℝ} (h1 : -(Real.pi / 2) < a) (h2 : a < Real.pi / 2) :
    0 < Real.cos a :=
  Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

lemma eq_of_norm_one_inner_eq_one {u w : E2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ⟪u, w⟫ = 1) :
    u = w := by
  have hwu : ⟪w, u⟫ = 1 := by rw [real_inner_comm]; exact h
  have hsq : ‖u - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hw, h, hwu]
    ring
  have h0 : ‖u - w‖ = 0 := by nlinarith [norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma eq_neg_of_norm_one_inner_eq_neg_one {u w : E2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (h : ⟪u, w⟫ = -1) : u = -w := by
  apply eq_of_norm_one_inner_eq_one hu (by simpa using hw)
  rw [inner_neg_right, h, neg_neg]


/-- Orthonormal frame for the 2D orthogonal complement of a nonzero vector in `E3`. -/
lemma orth_frame_exists {v₀ : E3} (hv₀ : v₀ ≠ 0) :
    ∃ e1 e2 : E3, ⟪e1, e1⟫ = 1 ∧ ⟪e2, e2⟫ = 1 ∧ ⟪e1, e2⟫ = 0 ∧
      ⟪e1, v₀⟫ = 0 ∧ ⟪e2, v₀⟫ = 0 ∧
      ∀ z : E3, ⟪z, v₀⟫ = 0 → ⟪e1, z⟫ • e1 + ⟪e2, z⟫ • e2 = z := by
  let W : Submodule ℝ E3 := (Submodule.span ℝ {v₀})ᗮ
  have hdimW : Module.finrank ℝ W = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h1 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 := finrank_span_singleton hv₀
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    change Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = 2
    omega
  let Borth : OrthonormalBasis (Fin 2) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hdimW)
  refine ⟨(Borth 0 : E3), (Borth 1 : E3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ‖(Borth 0 : E3)‖ = 1 := Borth.orthonormal.1 0
    rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · have h1 : ‖(Borth 1 : E3)‖ = 1 := Borth.orthonormal.1 1
    rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · exact Borth.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Borth 0).2
  · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Borth 1).2
  · intro z hz
    have hzW : z ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hz
    have hrepr := Borth.sum_repr ⟨z, hzW⟩
    have hval := congrArg Subtype.val hrepr
    rw [Fin.sum_univ_two] at hval
    simpa [Submodule.coe_inner, OrthonormalBasis.repr_apply_apply] using hval

/-- Cyclic index helpers on `Fin (2 * s)` for `s ≥ 2`. -/
def cycPrev {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) : Fin (2 * s) :=
  if h : j.1 = 0 then ⟨2 * s - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩

def cycNext {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) : Fin (2 * s) :=
  if h : j.1 + 1 < 2 * s then ⟨j.1 + 1, h⟩ else ⟨0, by omega⟩

def cycOpp {s : ℕ} (_hs : 2 ≤ s) (j : Fin (2 * s)) : Fin (2 * s) :=
  if h : j.1 < s then ⟨j.1 + s, by omega⟩ else ⟨j.1 - s, by omega⟩

lemma cycPrev_val {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    (cycPrev hs j).1 = if j.1 = 0 then 2 * s - 1 else j.1 - 1 := by
  dsimp [cycPrev]; split_ifs <;> rfl

lemma cycNext_val {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    (cycNext hs j).1 = if j.1 + 1 < 2 * s then j.1 + 1 else 0 := by
  dsimp [cycNext]; split_ifs <;> rfl

lemma cycOpp_val {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    (cycOpp hs j).1 = if j.1 < s then j.1 + s else j.1 - s := by
  dsimp [cycOpp]; split_ifs <;> rfl

lemma cycPrev_cycNext {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycPrev hs (cycNext hs j) = j := by
  have := j.2; ext
  by_cases h : j.1 + 1 < 2 * s
  · simp [cycPrev_val, cycNext_val, h]
  · simp [cycPrev_val, cycNext_val, h]; omega

lemma cycNext_cycPrev {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycNext hs (cycPrev hs j) = j := by
  have := j.2; ext; rw [cycNext_val, cycPrev_val]; split_ifs <;> omega

lemma cycOpp_cycOpp {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycOpp hs (cycOpp hs j) = j := by
  have := j.2; ext; rw [cycOpp_val, cycOpp_val]; split_ifs <;> omega

lemma cycOpp_cycNext {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycOpp hs (cycNext hs j) = cycNext hs (cycOpp hs j) := by
  have := j.2; ext; rw [cycOpp_val, cycNext_val, cycNext_val, cycOpp_val]; split_ifs <;> omega

lemma cycOpp_cycPrev {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycOpp hs (cycPrev hs j) = cycPrev hs (cycOpp hs j) := by
  have := j.2; ext; rw [cycOpp_val, cycPrev_val, cycPrev_val, cycOpp_val]; split_ifs <;> omega

lemma sum_cyc_theta {s : ℕ} (hs : 2 ≤ s) (φ : Fin (2 * s) → ℝ) :
    ∑ j : Fin (2 * s),
      (if j.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
        else φ j - φ (cycPrev hs j)) = 2 * Real.pi := by
  let gφ : ℕ → ℝ := fun k => if h : k < 2 * s then φ ⟨k, h⟩ else 0
  have htele : ∑ k ∈ Finset.range (2 * s - 1), (gφ (k + 1) - gφ k) =
      gφ (2 * s - 1) - gφ 0 := Finset.sum_range_sub gφ (2 * s - 1)
  have h1 : ∑ j : Fin (2 * s),
      (if j.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
        else φ j - φ (cycPrev hs j)) =
      ∑ k ∈ Finset.range (2 * s), if h : k < 2 * s then
        (if k = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
          else φ ⟨k, h⟩ - φ (cycPrev hs ⟨k, h⟩)) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  have hrange : Finset.range (2 * s) = Finset.range ((2 * s - 1) + 1) := by congr 1; omega
  rw [h1, hrange, Finset.sum_range_succ', add_comm]
  have htail : ∑ k ∈ Finset.range (2 * s - 1),
      (if h : k + 1 < 2 * s then
        (if k + 1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
          else φ ⟨k + 1, h⟩ - φ (cycPrev hs ⟨k + 1, h⟩)) else 0) =
      ∑ k ∈ Finset.range (2 * s - 1), (gφ (k + 1) - gφ k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < 2 * s - 1 := Finset.mem_range.mp hk
    have hk1 : k + 1 < 2 * s := by omega
    have hk0 : k < 2 * s := by omega
    have hp : cycPrev hs ⟨k + 1, hk1⟩ = ⟨k, hk0⟩ := by
      ext; rw [cycPrev_val]; dsimp only; rw [if_neg (by omega)]; omega
    rw [dif_pos hk1, if_neg (by omega), hp]
    dsimp [gφ]
    rw [dif_pos hk1, dif_pos hk0]
  rw [htail, htele]
  have h0 : 0 < 2 * s := by omega
  have hlast : 2 * s - 1 < 2 * s := by omega
  dsimp [gφ]
  rw [if_pos h0, dif_pos hlast, dif_pos h0]
  ring


/-- Any nonempty set of active vertical normals at a point of `zono v` consists of either a
single normal `{k}` or a consecutive pair `{cycPrev hs k, k}`. -/
lemma active_normals_class {r s : ℕ} (hs : 2 ≤ s) {v : Fin r → E3} {i₀ : Fin r}
    {ι : E2 → E3} {π : E3 → E2}
    (hι_inner : ∀ y z, ⟪ι y, z⟫ = ⟪y, π z⟫)
    (hπ_ne : ∀ i, i ≠ i₀ → π (v i) ≠ 0)
    {φ : Fin (2 * s) → ℝ}
    (hφ_mem : ∀ j, φ j ∈ Set.Ioc (-Real.pi) Real.pi)
    (hφ_strict : StrictMono φ)
    (hφ_opp : ∀ j, φ (cycOpp hs j) = if j.1 < s then φ j + Real.pi else φ j - Real.pi)
    {θ : Fin (2 * s) → ℝ}
    (hθ_def : ∀ j, θ j = if j.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
      else φ j - φ (cycPrev hs j))
    (hθ_pos : ∀ j, 0 < θ j)
    (hdir_next : ∀ j, dir (φ j + θ (cycNext hs j)) = dir (φ (cycNext hs j)))
    (hun_orth : ∀ j, ∃ i : Fin r, i ≠ i₀ ∧ ⟪dir (φ j), π (v i)⟫ = 0)
    {z : E3} (hz : z ∈ zono v)
    (A : Finset (Fin (2 * s)))
    (hA_spec : ∀ k ∈ A, ⟪ι (dir (φ k)), z⟫ = hVal v (ι (dir (φ k))))
    (hA_ne : A.Nonempty) :
    (∃ k, A = {k}) ∨ (∃ k, A = {cycPrev hs k, k}) := by
  have hun_inj : Function.Injective (fun j => dir (φ j)) :=
    fun a b hab => hφ_strict.injective (dir_inj_of_mem_Ioc (hφ_mem a) (hφ_mem b) hab)
  have hun_opp : ∀ j, dir (φ (cycOpp hs j)) = -dir (φ j) := by
    intro j; rw [hφ_opp j]; split_ifs
    · exact dir_add_pi _
    · exact dir_sub_pi _
  obtain ⟨t, ht, htz⟩ := hz
  have hforce : ∀ k ∈ A, ∀ i : Fin r, ⟪dir (φ k), π (v i)⟫ ≠ 0 →
      t i * ⟪dir (φ k), π (v i)⟫ = |⟪dir (φ k), π (v i)⟫| := by
    intro k hk i _
    have heq : ⟪ι (dir (φ k)), ∑ m, t m • v m⟫ = hVal v (ι (dir (φ k))) := by
      rw [htz]; exact hA_spec k hk
    rw [inner_sum] at heq
    have hle_all : ∀ m ∈ (Finset.univ : Finset (Fin r)),
        ⟪ι (dir (φ k)), t m • v m⟫ ≤ |⟪ι (dir (φ k)), v m⟫| := by
      intro m _
      rw [real_inner_smul_right]
      calc t m * ⟪ι (dir (φ k)), v m⟫ ≤ |t m * ⟪ι (dir (φ k)), v m⟫| := le_abs_self _
        _ = |t m| * |⟪ι (dir (φ k)), v m⟫| := abs_mul _ _
        _ ≤ 1 * |⟪ι (dir (φ k)), v m⟫| := mul_le_mul_of_nonneg_right (ht m) (abs_nonneg _)
        _ = |⟪ι (dir (φ k)), v m⟫| := one_mul _
    have hEq := (Finset.sum_eq_sum_iff_of_le hle_all).mp heq i (Finset.mem_univ i)
    rw [real_inner_smul_right, hι_inner] at hEq
    exact hEq
  have hA_adj : ∀ a ∈ A, ∀ b ∈ A, a = b ∨ b = cycNext hs a ∨ a = cycNext hs b := by
    intro a ha b hb
    by_contra hnot
    push Not at hnot
    obtain ⟨hab, hbna, hanb⟩ := hnot
    by_cases hbopp : b = cycOpp hs a
    · obtain ⟨i, hi, hio⟩ := hun_orth (cycNext hs a)
      have hna_ne : ⟪dir (φ a), π (v i)⟫ ≠ 0 := by
        intro hz0
        have ha1 : ‖dir (φ a)‖ = 1 := norm_dir _
        have hna1 : ‖dir (φ (cycNext hs a))‖ = 1 := norm_dir _
        have h1 : (dir (φ a)) 0 * (π (v i)) 0 + (dir (φ a)) 1 * (π (v i)) 1 = 0 := by
          rwa [inner_E2] at hz0
        have h2 : (dir (φ (cycNext hs a))) 0 * (π (v i)) 0 +
            (dir (φ (cycNext hs a))) 1 * (π (v i)) 1 = 0 := by rwa [inner_E2] at hio
        have hpi_ne : (π (v i)) 0 ≠ 0 ∨ (π (v i)) 1 ≠ 0 := by
          by_contra hall; push Not at hall; apply hπ_ne i hi
          ext m; fin_cases m <;> simp [hall]
        have hdet : (dir (φ a)) 0 * (dir (φ (cycNext hs a))) 1 -
            (dir (φ a)) 1 * (dir (φ (cycNext hs a))) 0 = 0 := by
          rcases hpi_ne with h0 | h1'
          · apply mul_left_cancel₀ h0
            linear_combination (dir (φ (cycNext hs a))) 1 * h1 - (dir (φ a)) 1 * h2
          · apply mul_left_cancel₀ h1'
            linear_combination (dir (φ a)) 0 * h2 - (dir (φ (cycNext hs a))) 0 * h1
        have hsq1 : (dir (φ a)) 0 ^ 2 + (dir (φ a)) 1 ^ 2 = 1 := by
          have := congrArg (fun z => z ^ 2) ha1
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hsq2 : (dir (φ (cycNext hs a))) 0 ^ 2 + (dir (φ (cycNext hs a))) 1 ^ 2 = 1 := by
          have := congrArg (fun z => z ^ 2) hna1
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hinner_sq : ⟪dir (φ a), dir (φ (cycNext hs a))⟫ ^ 2 = 1 := by
          rw [inner_E2]; nlinarith
        rcases sq_eq_one_iff.mp hinner_sq with hpos | hneg
        · have ha2 := a.2; have heq := hun_inj (eq_of_norm_one_inner_eq_one ha1 hna1 hpos)
          have hval := congrArg Fin.val heq
          simp only [cycNext_val] at hval; split_ifs at hval <;> omega
        · have ha2 := a.2; have heq := eq_neg_of_norm_one_inner_eq_neg_one ha1 hna1 hneg
          rw [← hun_opp] at heq
          have hval := congrArg Fin.val (hun_inj heq)
          simp only [cycOpp_val, cycNext_val] at hval; split_ifs at hval <;> omega
      have hfa := hforce a ha i hna_ne
      have hfb := hforce b hb i (by rw [hbopp, hun_opp, inner_neg_left]; exact neg_ne_zero.mpr hna_ne)
      rw [hbopp, hun_opp, inner_neg_left, abs_neg] at hfb
      have hpos : 0 < |⟪dir (φ a), π (v i)⟫| := abs_pos.mpr hna_ne
      linarith
    · -- Shorter open arc `< π` contains `cycNext hs a'`
      have hex_between : ∃ a' b' c : Fin (2 * s), a' ∈ A ∧ b' ∈ A ∧
          ∃ dc db : ℝ, 0 < dc ∧ dc < db ∧ db < Real.pi ∧
            dir (φ c) = dir (φ a' + dc) ∧ dir (φ b') = dir (φ a' + db) := by
        have ha2 := a.2; have hb2 := b.2
        have hab_val : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        let dab : ℕ := if a.1 < b.1 then b.1 - a.1 else b.1 + 2 * s - a.1
        have hdab_gt1 : 1 < dab := by
          by_contra hle
          have h1 : dab = 1 := by dsimp [dab] at hle ⊢; split_ifs at hle ⊢ <;> omega
          apply hbna; ext; rw [cycNext_val]; dsimp [dab] at h1; split_ifs at h1 ⊢ <;> omega
        have hdab_lt : dab < 2 * s - 1 := by
          by_contra hge
          have h1 : dab = 2 * s - 1 := by dsimp [dab] at hge ⊢; split_ifs at hge ⊢ <;> omega
          apply hanb; ext; rw [cycNext_val]; dsimp [dab] at h1; split_ifs at h1 ⊢ <;> omega
        have hdab_nes : dab ≠ s := by
          intro hse; apply hbopp; ext; rw [cycOpp_val]; dsimp [dab] at hse; split_ifs at hse ⊢ <;> omega
        have hstep_arc : ∀ x y : Fin (2 * s), x ∈ A → y ∈ A →
            let dxy := if x.1 < y.1 then y.1 - x.1 else y.1 + 2 * s - x.1
            1 < dxy → dxy < s →
            ∃ dc db : ℝ, 0 < dc ∧ dc < db ∧ db < Real.pi ∧
              dir (φ (cycNext hs x)) = dir (φ x + dc) ∧ dir (φ y) = dir (φ x + db) := by
          intro x y _ _ dxy hd1 hds
          have hx2 := x.2; have hy2 := y.2
          refine ⟨θ (cycNext hs x),
            if x.1 < y.1 then φ y - φ x else φ y + 2 * Real.pi - φ x,
            hθ_pos (cycNext hs x), ?_, ?_, (hdir_next x).symm, ?_⟩
          · split_ifs with hlt
            · have hnx_lt : cycNext hs x < y := by
                change (cycNext hs x).1 < y.1
                rw [cycNext_val]; dsimp [dxy] at hd1 hds ⊢; split_ifs at hd1 hds ⊢ <;> omega
              have hnx_ne0 : (cycNext hs x).1 ≠ 0 := by rw [cycNext_val]; split_ifs <;> omega
              rw [hθ_def, if_neg hnx_ne0, cycPrev_cycNext]
              linarith [hφ_strict hnx_lt]
            · by_cases hnx0 : (cycNext hs x).1 = 0
              · have hx_last : x = ⟨2 * s - 1, by omega⟩ := by
                  ext; change x.1 = 2 * s - 1; rw [cycNext_val] at hnx0; by_cases h1 : x.1 + 1 < 2 * s
                  · rw [if_pos h1] at hnx0; omega
                  · omega
                have hy_pos : (⟨0, by omega⟩ : Fin (2 * s)) < y := by
                  change 0 < y.1; rw [cycNext_val] at hnx0; dsimp [dxy] at hd1; by_cases h1 : x.1 + 1 < 2 * s
                  · rw [if_pos h1] at hnx0; omega
                  · split_ifs at hd1; all_goals omega
                rw [hθ_def, if_pos hnx0, hx_last]
                linarith [hφ_strict hy_pos]
              · rw [hθ_def, if_neg hnx0, cycPrev_cycNext]
                linarith [(hφ_mem (cycNext hs x)).2, (hφ_mem y).1]
          · split_ifs with hlt
            · by_cases hx_lt_s : x.1 < s
              · have hlt_opp : y < cycOpp hs x := by
                  change y.1 < (cycOpp hs x).1
                  rw [cycOpp_val]; dsimp [dxy] at hds; simp [hlt, hx_lt_s] at hds ⊢; omega
                have := hφ_strict hlt_opp
                rw [hφ_opp x, if_pos hx_lt_s] at this
                linarith
              · have hox : cycOpp hs x < x := by
                  change (cycOpp hs x).1 < x.1
                  rw [cycOpp_val]; simp [hx_lt_s]; omega
                have hφx_pos : 0 < φ x := by
                  have h1 := (hφ_mem (cycOpp hs x)).1
                  rw [hφ_opp x, if_neg hx_lt_s] at h1
                  linarith
                linarith [(hφ_mem y).2]
            · have hx_ge_s : ¬ x.1 < s := by dsimp [dxy] at hds; simp [hlt] at hds; omega
              have hlt_opp : y < cycOpp hs x := by
                change y.1 < (cycOpp hs x).1
                rw [cycOpp_val]; dsimp [dxy] at hds; simp [hlt, hx_ge_s] at hds ⊢; omega
              have := hφ_strict hlt_opp
              rw [hφ_opp x, if_neg hx_ge_s] at this
              linarith
          · split_ifs
            · congr 1; ring
            · have : φ x + (φ y + 2 * Real.pi - φ x) = φ y + 2 * Real.pi := by ring
              rw [this, dir_add_two_pi]
        by_cases hshort : dab < s
        · exact ⟨a, b, cycNext hs a, ha, hb, hstep_arc a b ha hb hdab_gt1 hshort⟩
        · have hd1' : 1 < (if b.1 < a.1 then a.1 - b.1 else a.1 + 2 * s - b.1) := by
            dsimp [dab] at hdab_lt; split_ifs at hdab_lt ⊢ <;> omega
          have hds' : (if b.1 < a.1 then a.1 - b.1 else a.1 + 2 * s - b.1) < s := by
            dsimp [dab] at hshort hdab_nes; split_ifs at hshort hdab_nes ⊢ <;> omega
          exact ⟨b, a, cycNext hs b, hb, ha, hstep_arc b a hb ha hd1' hds'⟩
      obtain ⟨a', b', c, ha', hb', dc, db, hdc_pos, hdc_lt, hdb_lt, hunc, hunb⟩ := hex_between
      have hcomb : Real.sin db • dir (φ c) =
          Real.sin (db - dc) • dir (φ a') + Real.sin dc • dir (φ b') := by
        rw [hunc, hunb]
        ext m; fin_cases m
        · change Real.sin db * Real.cos (φ a' + dc) =
            Real.sin (db - dc) * Real.cos (φ a') + Real.sin dc * Real.cos (φ a' + db)
          rw [Real.cos_add, Real.cos_add, Real.sin_sub]; ring
        · change Real.sin db * Real.sin (φ a' + dc) =
            Real.sin (db - dc) * Real.sin (φ a') + Real.sin dc * Real.sin (φ a' + db)
          rw [Real.sin_add, Real.sin_add, Real.sin_sub]; ring
      obtain ⟨i, hi, hio⟩ := hun_orth c
      have hsin1 : 0 < Real.sin (db - dc) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsin2 : 0 < Real.sin dc := Real.sin_pos_of_pos_of_lt_pi hdc_pos (by linarith)
      have hrel : Real.sin (db - dc) * ⟪dir (φ a'), π (v i)⟫ +
          Real.sin dc * ⟪dir (φ b'), π (v i)⟫ = 0 := by
        have h1 := congrArg (fun u => ⟪u, π (v i)⟫) hcomb
        rw [real_inner_smul_left, hio, mul_zero, inner_add_left,
          real_inner_smul_left, real_inner_smul_left] at h1
        exact h1.symm
      have ha'_ne : ⟪dir (φ a'), π (v i)⟫ ≠ 0 := by
        intro hz0
        have hinner_ac : ⟪dir (φ a'), dir (φ c)⟫ = Real.cos dc := by
          rw [hunc, inner_dir_dir]; ring_nf
        have hcos_sq_lt : Real.cos dc ^ 2 < 1 := by
          nlinarith [Real.cos_sq_add_sin_sq dc, sq_pos_of_ne_zero hsin2.ne']
        have h1 : (dir (φ a')) 0 * (π (v i)) 0 + (dir (φ a')) 1 * (π (v i)) 1 = 0 := by
          rwa [inner_E2] at hz0
        have h2 : (dir (φ c)) 0 * (π (v i)) 0 + (dir (φ c)) 1 * (π (v i)) 1 = 0 := by
          rwa [inner_E2] at hio
        have hpi_ne : (π (v i)) 0 ≠ 0 ∨ (π (v i)) 1 ≠ 0 := by
          by_contra hall; push Not at hall; apply hπ_ne i hi
          ext m; fin_cases m <;> simp [hall]
        have hdet : (dir (φ a')) 0 * (dir (φ c)) 1 - (dir (φ a')) 1 * (dir (φ c)) 0 = 0 := by
          rcases hpi_ne with h0 | h1'
          · apply mul_left_cancel₀ h0; linear_combination (dir (φ c)) 1 * h1 - (dir (φ a')) 1 * h2
          · apply mul_left_cancel₀ h1'; linear_combination (dir (φ a')) 0 * h2 - (dir (φ c)) 0 * h1
        have hsq1 : (dir (φ a')) 0 ^ 2 + (dir (φ a')) 1 ^ 2 = 1 := by
          have := congrArg (fun u => u ^ 2) (norm_dir (φ a'))
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hsq2 : (dir (φ c)) 0 ^ 2 + (dir (φ c)) 1 ^ 2 = 1 := by
          have := congrArg (fun u => u ^ 2) (norm_dir (φ c))
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hsq_eq : ⟪dir (φ a'), dir (φ c)⟫ ^ 2 = 1 := by rw [inner_E2]; nlinarith
        rw [hinner_ac] at hsq_eq
        linarith
      have hb'_ne : ⟪dir (φ b'), π (v i)⟫ ≠ 0 := by
        intro hz0; rw [hz0, mul_zero, add_zero] at hrel
        exact ha'_ne ((mul_eq_zero.mp hrel).resolve_left hsin1.ne')
      have hfa' := hforce a' ha' i ha'_ne
      have hfb' := hforce b' hb' i hb'_ne
      have h1 : Real.sin (db - dc) * |⟪dir (φ a'), π (v i)⟫| +
          Real.sin dc * |⟪dir (φ b'), π (v i)⟫| = 0 := by
        rw [← hfa', ← hfb']
        linear_combination t i * hrel
      have hpos : 0 < Real.sin (db - dc) * |⟪dir (φ a'), π (v i)⟫| +
          Real.sin dc * |⟪dir (φ b'), π (v i)⟫| :=
        add_pos (mul_pos hsin1 (abs_pos.mpr ha'_ne)) (mul_pos hsin2 (abs_pos.mpr hb'_ne))
      linarith
  obtain ⟨a, ha⟩ := hA_ne
  by_cases hex : ∃ b ∈ A, b ≠ a
  · obtain ⟨b, hb, hba⟩ := hex
    have hadj := hA_adj a ha b hb
    have hnot3 : ∀ c ∈ A, c = a ∨ c = b := by
      intro c hc
      by_contra hcab; push Not at hcab
      have hca := hA_adj a ha c hc
      have hcb := hA_adj b hb c hc
      rcases hadj with rfl | hb_na | ha_nb
      · exact hba rfl
      · rcases hca with rfl | hc_na | ha_nc
        · exact hcab.1 rfl
        · exact hcab.2 (hc_na.trans hb_na.symm)
        · rcases hcb with rfl | hc_nb | hb_nc
          · exact hcab.2 rfl
          · have h1 : cycNext hs (cycNext hs (cycNext hs a)) = a := by
              rw [← hb_na, ← hc_nb, ha_nc]
            have ha2 := a.2; have hb2 := b.2; have hval := congrArg Fin.val h1
            simp only [cycNext_val] at hval; split_ifs at hval <;> omega
          · exact hba (hb_nc.trans ha_nc.symm)
      · rcases hcb with rfl | hc_nb | hb_nc
        · exact hcab.2 rfl
        · exact hcab.1 (hc_nb.trans ha_nb.symm)
        · rcases hca with rfl | hc_na | ha_nc
          · exact hcab.1 rfl
          · have h1 : cycNext hs (cycNext hs (cycNext hs b)) = b := by
              rw [← ha_nb, ← hc_na, hb_nc]
            have ha2 := a.2; have hb2 := b.2; have hval := congrArg Fin.val h1
            simp only [cycNext_val] at hval; split_ifs at hval <;> omega
          · exact hba (hb_nc.trans ha_nc.symm)
    rcases hadj with rfl | hb_na | ha_nb
    · exact absurd rfl hba
    · refine Or.inr ⟨b, ?_⟩
      ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hc => (hnot3 c hc).imp (fun h => by rw [h, hb_na, cycPrev_cycNext]) id,
        fun h => h.elim (fun h => by rw [h, hb_na, cycPrev_cycNext]; exact ha) (fun h => h ▸ hb)⟩
    · refine Or.inr ⟨a, ?_⟩
      ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hc => (hnot3 c hc).symm.imp (fun h => by rw [h, ha_nb, cycPrev_cycNext]) id,
        fun h => h.elim (fun h => by rw [h, ha_nb, cycPrev_cycNext]; exact hb) (fun h => h ▸ ha)⟩
  · push Not at hex
    refine Or.inl ⟨a, ?_⟩
    ext c; simp only [Finset.mem_singleton]
    exact ⟨fun hc => hex c hc, fun hc => hc ▸ ha⟩

/-- Pure 2D cone-tiling bound: around any vertex `j` of a symmetric `2*s`-gon (`s ≥ 2`),
three consecutive turning angles sum to at least `π`. -/
lemma cone_triple_ge_pi {s : ℕ} (hs : 2 ≤ s)
    {φ θ : Fin (2 * s) → ℝ}
    (hφ_mem : ∀ k, φ k ∈ Set.Ioc (-Real.pi) Real.pi)
    (hφ_strict : StrictMono φ)
    (hφ_opp : ∀ k, φ (cycOpp hs k) = if k.1 < s then φ k + Real.pi else φ k - Real.pi)
    (hθ_pos : ∀ k, 0 < θ k)
    (hθ_lt_pi : ∀ k, θ k < Real.pi)
    (hθ_opp : ∀ k, θ (cycOpp hs k) = θ k)
    (hcos_prev : ∀ k ψ, Real.cos (ψ - φ (cycPrev hs k)) = Real.cos (ψ - (φ k - θ k)))
    (hcos_next : ∀ k ψ, Real.cos (ψ - φ (cycNext hs k)) = Real.cos (ψ - (φ k + θ (cycNext hs k))))
    (hcos_opp : ∀ k ψ, Real.cos (ψ - φ (cycOpp hs k)) = -Real.cos (ψ - φ k))
    {Λ : Finset E3} {good : E3 → Prop} {A : E3 → Finset (Fin (2 * s))}
    (j : Fin (2 * s))
    (h0Λ : (0 : E3) ∈ Λ) (h0good : good 0) (hA0 : A 0 = {cycPrev hs j, j})
    (hA_ne : ∀ lam ∈ Λ, good lam → (A lam).Nonempty)
    (hA_class : ∀ lam ∈ Λ, good lam → (∃ k, A lam = {k}) ∨ (∃ k, A lam = {cycPrev hs k, k}))
    (hdisj : ∀ lam1 ∈ Λ, ∀ lam2 ∈ Λ, lam1 ≠ lam2 → good lam1 → good lam2 →
      ∀ ψ : ℝ, ¬ ((∀ k ∈ A lam1, Real.cos (ψ - φ k) < 0) ∧
        (∀ k ∈ A lam2, Real.cos (ψ - φ k) < 0)))
    (hex_ray : ∀ (ψ₀ sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ lam ∈ Λ, good lam ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) ≤ 0) ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) = 0 → Real.sin (ψ₀ - φ k) = sgn) ∧
        (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∀ k ∈ A lam, Real.cos (ψ₀ + sgn * ε - φ k) < 0)) :
    Real.pi ≤ θ (cycPrev hs j) + θ j + θ (cycNext hs j) := by
  have hun_inj : Function.Injective (fun k => dir (φ k)) :=
    fun a b hab => hφ_strict.injective (dir_inj_of_mem_Ioc (hφ_mem a) (hφ_mem b) hab)
  have hun_opp : ∀ k, dir (φ (cycOpp hs k)) = -dir (φ k) := by
    intro k; rw [hφ_opp k]; split_ifs
    · exact dir_add_pi _
    · exact dir_sub_pi _
  have hboundary_zero : ∀ (lam1 lam2 : E3) (ψ₀ sgn : ℝ),
      lam1 ∈ Λ → lam2 ∈ Λ → lam1 ≠ lam2 → good lam1 → good lam2 →
      (∀ k ∈ A lam1, Real.cos (ψ₀ - φ k) ≤ 0) →
      (∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε, 0 < ε → ε < ε₁ →
        ∀ k ∈ A lam2, Real.cos (ψ₀ - sgn * ε - φ k) < 0) →
      ∃ k ∈ A lam1, Real.cos (ψ₀ - φ k) = 0 := by
    intro lam1 lam2 ψ₀ sgn hlam1 hlam2 hne hg1 hg2 hle1 ⟨ε₁, hε₁, h2⟩
    by_contra hno; push Not at hno
    have hlt1 : ∀ k ∈ A lam1, Real.cos (ψ₀ - φ k) < 0 :=
      fun k hk => lt_of_le_of_ne (hle1 k hk) (hno k hk)
    have hper : ∀ k ∈ A lam1, ∃ δk : ℝ, 0 < δk ∧ ∀ ε, 0 < ε → ε < δk →
        Real.cos (ψ₀ - sgn * ε - φ k) < 0 := by
      intro k hk
      have hcont : ContinuousAt (fun ε : ℝ => Real.cos (ψ₀ - sgn * ε - φ k)) 0 :=
        Real.continuous_cos.continuousAt.comp
          (((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_const).continuousAt)
      have hnhds : {ε : ℝ | Real.cos (ψ₀ - sgn * ε - φ k) < 0} ∈ nhds (0 : ℝ) :=
        hcont.preimage_mem_nhds (isOpen_gt' 0 |>.mem_nhds (by simpa using hlt1 k hk))
      obtain ⟨δk, hδk, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δk, hδk, fun ε hε hlt => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε]; exact hlt
    choose δf hδf_pos hδf_ok using hper
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image (A lam1)
      (fun k => if h : k ∈ A lam1 then δf k h else 1) (hA_ne lam1 hlam1 hg1)
    let ε₂ := δf k0 hk0
    have hε₂ : 0 < ε₂ := hδf_pos k0 hk0
    let ε := min ε₁ ε₂ / 2
    have hε_pos : 0 < ε := by positivity
    have hεm : ε < min ε₁ ε₂ := by dsimp [ε]; linarith [lt_min hε₁ hε₂]
    have hε1 : ε < ε₁ := lt_of_lt_of_le hεm (min_le_left _ _)
    have hε2 : ε < ε₂ := lt_of_lt_of_le hεm (min_le_right _ _)
    refine hdisj lam1 hlam1 lam2 hlam2 hne hg1 hg2 (ψ₀ - sgn * ε) ⟨?_, h2 ε hε_pos hε1⟩
    intro k hk
    have hle := hmin k hk
    simp only [hk0, hk, ↓reduceDIte] at hle
    exact hδf_ok k hk ε hε_pos (lt_of_lt_of_le hε2 hle)
  -- 1. Step across left boundary `ψL = φ j + π/2` in direction `-1`
  let ψL : ℝ := φ j + Real.pi / 2
  obtain ⟨lam1, hlam1, hg1, hle1, hsin1, ε1, hε1, hopen1⟩ := hex_ray ψL (-1) (Or.inr rfl)
  have hlam1_ne0 : lam1 ≠ 0 := by
    rintro rfl
    let e := min ε1 (Real.pi / 4) / 2
    have h := hopen1 e (by positivity)
      (lt_of_lt_of_le (show e < min ε1 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1 (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
      j (by rw [hA0]; simp)
    have he_lt : e < Real.pi / 4 :=
      lt_of_lt_of_le (show e < min ε1 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1 (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
    have hrew : ψL + -1 * e - φ j = Real.pi / 2 - e := by dsimp [ψL]; ring
    rw [hrew, Real.cos_pi_div_two_sub] at h
    have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have h0_open_L : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      ∀ k ∈ A 0, Real.cos (ψL - (-1) * t - φ k) < 0 := by
    refine ⟨Real.pi - θ j, sub_pos.mpr (hθ_lt_pi j), fun t ht hlt k hk => ?_⟩
    rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk_eq
    · rw [hcos_prev]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψL]; linarith [hθ_pos j]) (by dsimp [ψL]; linarith)
    · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψL]; linarith) (by dsimp [ψL]; linarith [hθ_pos j])
  obtain ⟨k1, hk1_mem, hk1_cos⟩ :=
    hboundary_zero lam1 0 ψL (-1) hlam1 h0Λ hlam1_ne0 hg1 h0good hle1 h0_open_L
  have hk1_sin : Real.sin (ψL - φ k1) = -1 := hsin1 k1 hk1_mem hk1_cos
  have hk1_eq : k1 = cycOpp hs j := by
    have hrew : ψL - φ k1 = (φ j - φ k1) + Real.pi / 2 := by dsimp [ψL]; ring
    rw [hrew, Real.sin_add_pi_div_two] at hk1_sin
    have hinner : ⟪dir (φ k1), dir (φ j)⟫ = -1 := by rw [inner_dir_dir]; exact hk1_sin
    have heq : dir (φ k1) = dir (φ (cycOpp hs j)) := by
      rw [hun_opp]; exact eq_neg_of_norm_one_inner_eq_neg_one (norm_dir _) (norm_dir _) hinner
    exact hun_inj heq
  rw [hk1_eq] at hk1_mem
  have hA1_cases : A lam1 = {cycOpp hs j} ∨ A lam1 = {cycOpp hs j, cycNext hs (cycOpp hs j)} := by
    rcases hA_class lam1 hlam1 hg1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk] at hk1_mem ⊢; rw [Finset.mem_singleton] at hk1_mem; exact Or.inl (by rw [hk1_mem])
    · rw [hk] at hk1_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk1_mem
      rcases hk1_mem with h1 | h1
      · exact Or.inr (by rw [h1, cycNext_cycPrev])
      · exfalso
        have hle_p := hle1 (cycPrev hs (cycOpp hs j)) (by rw [hk, h1]; simp)
        have hval : Real.cos (ψL - φ (cycPrev hs (cycOpp hs j))) = Real.sin (θ j) := by
          rw [hcos_prev (cycOpp hs j), hθ_opp j]
          have : Real.cos (ψL - (φ (cycOpp hs j) - θ j)) =
              Real.cos ((ψL + θ j) - φ (cycOpp hs j)) := by congr 1; ring
          rw [this, hcos_opp]
          have h2 : ψL + θ j - φ j = θ j + Real.pi / 2 := by dsimp [ψL]; ring
          rw [h2, Real.cos_add_pi_div_two, neg_neg]
        rw [hval] at hle_p
        linarith [Real.sin_pos_of_pos_of_lt_pi (hθ_pos j) (hθ_lt_pi j)]
  rcases hA1_cases with hA1_half | hA1_vert
  · -- Subcase 1: `A lam1 = {opp j}`
    let ψL' : ℝ := φ j - Real.pi / 2
    obtain ⟨lam1', hlam1', hg1', hle1', hsin1', ε1', hε1', hopen1'⟩ := hex_ray ψL' (-1) (Or.inr rfl)
    have hlam1'_ne1 : lam1' ≠ lam1 := by
      rintro rfl
      let e := min ε1' (Real.pi / 4) / 2
      have h := hopen1' e (by positivity)
        (lt_of_lt_of_le (show e < min ε1' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1' (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
        (cycOpp hs j) (by rw [hA1_half]; simp)
      rw [hcos_opp] at h
      have hrew : ψL' + -1 * e - φ j = -(e + Real.pi / 2) := by dsimp [ψL']; ring
      rw [hrew, Real.cos_neg, Real.cos_add_pi_div_two, neg_neg] at h
      have he_lt : e < Real.pi / 4 :=
        lt_of_lt_of_le (show e < min ε1' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1' (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
      have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    have hlam1'_ne0 : lam1' ≠ 0 := by
      rintro rfl
      have h := hle1' (cycPrev hs j) (by rw [hA0]; simp)
      rw [hcos_prev] at h
      have hrew : ψL' - (φ j - θ j) = θ j - Real.pi / 2 := by dsimp [ψL']; ring
      rw [hrew] at h
      have hpos : 0 < Real.cos (θ j - Real.pi / 2) := cos_pos_of_abs_lt_pi_div_two (by linarith [hθ_pos j]) (by linarith [hθ_lt_pi j])
      linarith
    have h1_open_L' : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
        ∀ k ∈ A lam1, Real.cos (ψL' - (-1) * t - φ k) < 0 := by
      refine ⟨Real.pi, Real.pi_pos, fun t ht hlt k hk => ?_⟩
      rw [hA1_half, Finset.mem_singleton] at hk; subst hk; rw [hcos_opp]
      have hrew : ψL' - -1 * t - φ j = t - Real.pi / 2 := by dsimp [ψL']; ring
      rw [hrew]; have hpos : 0 < Real.cos (t - Real.pi / 2) := cos_pos_of_abs_lt_pi_div_two (by linarith) (by linarith); linarith
    obtain ⟨k1', hk1'_mem, hk1'_cos⟩ :=
      hboundary_zero lam1' lam1 ψL' (-1) hlam1' hlam1 hlam1'_ne1 hg1' hg1 hle1' h1_open_L'
    have hk1'_sin : Real.sin (ψL' - φ k1') = -1 := hsin1' k1' hk1'_mem hk1'_cos
    have hk1'_eq : k1' = j := by
      have hrew : ψL' - φ k1' = (φ j - φ k1') - Real.pi / 2 := by dsimp [ψL']; ring
      rw [hrew, Real.sin_sub_pi_div_two] at hk1'_sin
      have hinner : ⟪dir (φ k1'), dir (φ j)⟫ = 1 := by rw [inner_dir_dir]; linarith
      exact hun_inj (eq_of_norm_one_inner_eq_one (norm_dir _) (norm_dir _) hinner)
    rw [hk1'_eq] at hk1'_mem
    have h0_mid : ∀ k ∈ A 0, Real.cos ((φ j + Real.pi - θ j / 2) - φ k) < 0 := by
      intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk_eq]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
    have hA1'_eq : A lam1' = {j, cycNext hs j} := by
      rcases hA_class lam1' hlam1' hg1' with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso; rw [hk, Finset.mem_singleton] at hk1'_mem; rw [← hk1'_mem] at hk
        refine hdisj lam1' hlam1' 0 h0Λ hlam1'_ne0 hg1' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
        intro k' hk'; rw [hk, Finset.mem_singleton] at hk'; rw [hk']
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk] at hk1'_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk1'_mem
        rcases hk1'_mem with h1 | h1
        · rw [h1, cycNext_cycPrev]
        · exfalso; rw [← h1] at hk
          refine hdisj lam1' hlam1' 0 h0Λ hlam1'_ne0 hg1' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
          intro k' hk'; rw [hk] at hk'; exact h0_mid k' (by rw [hA0]; exact hk')
    by_contra hlt_all; push Not at hlt_all
    have hlt_pair : θ j + θ (cycNext hs j) < Real.pi := by linarith [hθ_pos (cycPrev hs j)]
    let ψstar : ℝ := φ j + Real.pi + (θ (cycNext hs j) - θ j) / 2
    refine hdisj lam1' hlam1' 0 h0Λ hlam1'_ne0 hg1' h0good ψstar ⟨?_, ?_⟩
    · intro k hk; rw [hA1'_eq, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk_eq | rfl
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j)])
          (by dsimp [ψstar]; linarith [hθ_pos j])
      · rw [hcos_next]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith)
          (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycNext hs j)])
    · intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycNext hs j)])
          (by dsimp [ψstar]; linarith)
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j)])
          (by dsimp [ψstar]; linarith [hθ_pos j])
  -- 2. Step across right boundary `ψR = φ j - θ j + 3π/2` in direction `+1`
  let ψR : ℝ := φ j - θ j + 3 * Real.pi / 2
  obtain ⟨lam2, hlam2, hg2, hle2, hsin2, ε2, hε2, hopen2⟩ := hex_ray ψR 1 (Or.inl rfl)
  have hlam2_ne0 : lam2 ≠ 0 := by
    rintro rfl
    let e := min ε2 (Real.pi / 4) / 2
    have h := hopen2 e (by positivity)
      (lt_of_lt_of_le (show e < min ε2 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2 (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
      (cycPrev hs j) (by rw [hA0]; simp)
    rw [hcos_prev] at h
    have hrew : ψR + 1 * e - (φ j - θ j) = (e + Real.pi / 2) + Real.pi := by dsimp [ψR]; ring
    rw [hrew, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg] at h
    have he_lt : e < Real.pi / 4 :=
      lt_of_lt_of_le (show e < min ε2 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2 (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
    have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have h0_open_R : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      ∀ k ∈ A 0, Real.cos (ψR - 1 * t - φ k) < 0 := by
    refine ⟨Real.pi - θ j, sub_pos.mpr (hθ_lt_pi j), fun t ht hlt k hk => ?_⟩
    rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk_eq
    · rw [hcos_prev]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψR]; linarith [hθ_pos j]) (by dsimp [ψR]; linarith)
    · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψR]; linarith) (by dsimp [ψR]; linarith [hθ_pos j])
  obtain ⟨k2, hk2_mem, hk2_cos⟩ :=
    hboundary_zero lam2 0 ψR 1 hlam2 h0Λ hlam2_ne0 hg2 h0good hle2 h0_open_R
  have hk2_sin : Real.sin (ψR - φ k2) = 1 := hsin2 k2 hk2_mem hk2_cos
  have hk2_eq : k2 = cycOpp hs (cycPrev hs j) := by
    have hsin_prev : Real.sin (ψR - φ k2) = -Real.cos (φ (cycPrev hs j) - φ k2) := by
      have h1 : Real.cos (ψR - φ k2 - Real.pi / 2) = Real.sin (ψR - φ k2) := by
        rw [Real.cos_sub_pi_div_two]
      rw [← h1]
      have h2 : Real.cos (ψR - φ k2 - Real.pi / 2) =
          Real.cos ((φ k2 + Real.pi) - (φ j - θ j)) := by
        rw [show ψR - φ k2 - Real.pi / 2 = ((φ j - θ j) - (φ k2 + Real.pi)) + 2 * Real.pi by dsimp [ψR]; ring,
          Real.cos_add_two_pi, ← Real.cos_neg]
        congr 1; ring
      rw [h2, ← hcos_prev, ← Real.cos_neg]
      have h3 : -((φ k2 + Real.pi) - φ (cycPrev hs j)) = (φ (cycPrev hs j) - φ k2) - Real.pi := by ring
      rw [h3, Real.cos_sub_pi]
    rw [hsin_prev] at hk2_sin
    have hinner : ⟪dir (φ k2), dir (φ (cycPrev hs j))⟫ = -1 := by rw [inner_dir_dir]; linarith
    have heq : dir (φ k2) = dir (φ (cycOpp hs (cycPrev hs j))) := by
      rw [hun_opp]; exact eq_neg_of_norm_one_inner_eq_neg_one (norm_dir _) (norm_dir _) hinner
    exact hun_inj heq
  rw [hk2_eq] at hk2_mem
  have hA2_cases : A lam2 = {cycOpp hs (cycPrev hs j)} ∨
      A lam2 = {cycPrev hs (cycOpp hs (cycPrev hs j)), cycOpp hs (cycPrev hs j)} := by
    rcases hA_class lam2 hlam2 hg2 with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk] at hk2_mem ⊢; rw [Finset.mem_singleton] at hk2_mem; exact Or.inl (by rw [hk2_mem])
    · rw [hk] at hk2_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk2_mem
      rcases hk2_mem with h1 | h1
      · exfalso
        have hnj : cycNext hs (cycOpp hs (cycPrev hs j)) = cycOpp hs j := by
          rw [← cycOpp_cycNext, cycNext_cycPrev]
        have hmem_oj : cycOpp hs j ∈ A lam2 := by rw [hk, ← hnj, h1, cycNext_cycPrev]; simp
        have hle_oj := hle2 (cycOpp hs j) hmem_oj
        rw [hcos_opp] at hle_oj
        have hrew : ψR - φ j = (Real.pi / 2 - θ j) + Real.pi := by dsimp [ψR]; ring
        rw [hrew, Real.cos_add_pi, Real.cos_pi_div_two_sub, neg_neg] at hle_oj
        linarith [Real.sin_pos_of_pos_of_lt_pi (hθ_pos j) (hθ_lt_pi j)]
      · exact Or.inr (by rw [h1])
  rcases hA2_cases with hA2_half | hA2_vert
  · -- Subcase 2: `A lam2 = {opp (prev j)}`
    let ψR' : ℝ := φ j - θ j + Real.pi / 2
    obtain ⟨lam2', hlam2', hg2', hle2', hsin2', ε2', hε2', hopen2'⟩ := hex_ray ψR' 1 (Or.inl rfl)
    have hlam2'_ne2 : lam2' ≠ lam2 := by
      rintro rfl
      let e := min ε2' (Real.pi / 4) / 2
      have h := hopen2' e (by positivity)
        (lt_of_lt_of_le (show e < min ε2' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2' (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
        (cycOpp hs (cycPrev hs j)) (by rw [hA2_half]; simp)
      rw [hcos_opp, hcos_prev] at h
      have hrew : ψR' + 1 * e - (φ j - θ j) = e + Real.pi / 2 := by dsimp [ψR']; ring
      rw [hrew, Real.cos_add_pi_div_two, neg_neg] at h
      have he_lt : e < Real.pi / 4 :=
        lt_of_lt_of_le (show e < min ε2' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2' (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
      have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    have hlam2'_ne0 : lam2' ≠ 0 := by
      rintro rfl
      have h := hle2' j (by rw [hA0]; simp)
      have hrew : ψR' - φ j = Real.pi / 2 - θ j := by dsimp [ψR']; ring
      rw [hrew] at h
      have hpos : 0 < Real.cos (Real.pi / 2 - θ j) := cos_pos_of_abs_lt_pi_div_two (by linarith [hθ_lt_pi j]) (by linarith [hθ_pos j])
      linarith
    have h2_open_R' : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
        ∀ k ∈ A lam2, Real.cos (ψR' - 1 * t - φ k) < 0 := by
      refine ⟨Real.pi, Real.pi_pos, fun t ht hlt k hk => ?_⟩
      rw [hA2_half, Finset.mem_singleton] at hk; subst hk; rw [hcos_opp, hcos_prev]
      have hrew : ψR' - 1 * t - (φ j - θ j) = Real.pi / 2 - t := by dsimp [ψR']; ring
      rw [hrew]; have hpos : 0 < Real.cos (Real.pi / 2 - t) := cos_pos_of_abs_lt_pi_div_two (by linarith) (by linarith); linarith
    obtain ⟨k2', hk2'_mem, hk2'_cos⟩ :=
      hboundary_zero lam2' lam2 ψR' 1 hlam2' hlam2 hlam2'_ne2 hg2' hg2 hle2' h2_open_R'
    have hk2'_sin : Real.sin (ψR' - φ k2') = 1 := hsin2' k2' hk2'_mem hk2'_cos
    have hk2'_eq : k2' = cycPrev hs j := by
      have h1 : Real.cos (ψR' - φ k2' - Real.pi / 2) = Real.sin (ψR' - φ k2') := by
        rw [Real.cos_sub_pi_div_two]
      rw [← h1] at hk2'_sin
      have h2 : Real.cos (ψR' - φ k2' - Real.pi / 2) = Real.cos (φ (cycPrev hs j) - φ k2') := by
        rw [← Real.cos_neg, ← Real.cos_neg (φ (cycPrev hs j) - φ k2'),
          show -(φ (cycPrev hs j) - φ k2') = φ k2' - φ (cycPrev hs j) by ring, hcos_prev]
        congr 1; dsimp [ψR']; ring
      rw [h2] at hk2'_sin
      have hinner : ⟪dir (φ k2'), dir (φ (cycPrev hs j))⟫ = 1 := by rw [inner_dir_dir]; exact hk2'_sin
      exact hun_inj (eq_of_norm_one_inner_eq_one (norm_dir _) (norm_dir _) hinner)
    rw [hk2'_eq] at hk2'_mem
    have h0_mid : ∀ k ∈ A 0, Real.cos ((φ j + Real.pi - θ j / 2) - φ k) < 0 := by
      intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk_eq]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
    have hA2'_eq : A lam2' = {cycPrev hs (cycPrev hs j), cycPrev hs j} := by
      rcases hA_class lam2' hlam2' hg2' with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso; rw [hk, Finset.mem_singleton] at hk2'_mem; rw [← hk2'_mem] at hk
        refine hdisj lam2' hlam2' 0 h0Λ hlam2'_ne0 hg2' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
        intro k' hk'; rw [hk, Finset.mem_singleton] at hk'; rw [hk', hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk] at hk2'_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk2'_mem
        rcases hk2'_mem with h1 | h1
        · exfalso
          have hkeq : k = j := by rw [← cycNext_cycPrev hs k, ← h1, cycNext_cycPrev]
          rw [hkeq] at hk
          refine hdisj lam2' hlam2' 0 h0Λ hlam2'_ne0 hg2' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
          intro k' hk'; rw [hk] at hk'; exact h0_mid k' (by rw [hA0]; exact hk')
        · rw [← h1]
    by_contra hlt_all; push Not at hlt_all
    have hlt_pair : θ (cycPrev hs j) + θ j < Real.pi := by linarith [hθ_pos (cycNext hs j)]
    let ψstar : ℝ := φ j + Real.pi - (θ j + θ (cycPrev hs j)) / 2
    refine hdisj lam2' hlam2' 0 h0Λ hlam2'_ne0 hg2' h0good ψstar ⟨?_, ?_⟩
    · intro k hk; rw [hA2'_eq, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [hcos_prev (cycPrev hs j)]
        have hrew : Real.cos (ψstar - (φ (cycPrev hs j) - θ (cycPrev hs j))) =
            Real.cos ((ψstar + θ (cycPrev hs j)) - φ (cycPrev hs j)) := by congr 1; ring
        rw [hrew, hcos_prev j]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j)])
          (by dsimp [ψstar]; linarith)
      · rw [hcos_prev j]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j])
          (by dsimp [ψstar]; linarith [hθ_pos (cycPrev hs j)])
    · intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev j]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j])
          (by dsimp [ψstar]; linarith [hθ_pos (cycPrev hs j)])
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith)
          (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j)])
  -- 3. Both `lam1` and `lam2` are vertex cones
  have hlam1_ne2 : lam1 ≠ lam2 := by
    intro heq
    have hmem : cycOpp hs j ∈ A lam2 := by rw [← heq, hA1_vert]; simp
    rw [hA2_vert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · have hj2 := j.2; have hval := congrArg Fin.val h1; simp only [cycOpp_val, cycPrev_val] at hval; split_ifs at hval <;> omega
    · have hj2 := j.2; have hval := congrArg Fin.val h1; simp only [cycOpp_val, cycPrev_val] at hval; split_ifs at hval <;> omega
  by_contra hlt_all; push Not at hlt_all
  let ψstar : ℝ := φ j + (θ (cycNext hs j) - θ j - θ (cycPrev hs j)) / 2
  refine hdisj lam1 hlam1 lam2 hlam2 hlam1_ne2 hg1 hg2 ψstar ⟨?_, ?_⟩
  · intro k hk; rw [hA1_vert, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hcos_opp]
      have hpos : 0 < Real.cos (ψstar - φ j) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j)])
        (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j)])
      linarith
    · rw [hcos_next (cycOpp hs j), ← cycOpp_cycNext, hθ_opp (cycNext hs j)]
      have hrew : Real.cos (ψstar - (φ (cycOpp hs j) + θ (cycNext hs j))) =
          Real.cos ((ψstar - θ (cycNext hs j)) - φ (cycOpp hs j)) := by congr 1; ring
      rw [hrew, hcos_opp]
      have hpos : 0 < Real.cos (ψstar - θ (cycNext hs j) - φ j) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith)
        (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j), hθ_pos (cycNext hs j)])
      linarith
  · intro k hk; rw [hA2_vert, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hcos_prev (cycOpp hs (cycPrev hs j)), hθ_opp (cycPrev hs j)]
      have hrew : Real.cos (ψstar - (φ (cycOpp hs (cycPrev hs j)) - θ (cycPrev hs j))) =
          Real.cos ((ψstar + θ (cycPrev hs j)) - φ (cycOpp hs (cycPrev hs j))) := by congr 1; ring
      rw [hrew, hcos_opp, hcos_prev j]
      have hpos : 0 < Real.cos (ψstar + θ (cycPrev hs j) - (φ j - θ j)) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j), hθ_pos j, hθ_pos (cycPrev hs j)])
        (by dsimp [ψstar]; linarith)
      linarith
    · rw [hcos_opp, hcos_prev j]
      have hpos : 0 < Real.cos (ψstar - (φ j - θ j)) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j), hθ_pos j])
        (by dsimp [ψstar]; linarith [hθ_pos (cycPrev hs j)])
      linarith

/-- Local cone tiling around a generic point of vertical edge `j` yields
`π ≤ θ (prev j) + θ j + θ (next j)`. -/
lemma edge_triple_ge_pi {r s : ℕ} (hs : 2 ≤ s) {v : Fin r → E3} {i₀ : Fin r}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    {b₀ : Basis (Fin 3) ℝ E3}
    (hcov : ∀ x : E3, ∃ lam ∈ OMA.S_wp_in_parallelohedron.lattice b₀, x - lam ∈ zono v)
    (hpack : ∀ lam1 ∈ OMA.S_wp_in_parallelohedron.lattice b₀,
      ∀ lam2 ∈ OMA.S_wp_in_parallelohedron.lattice b₀, lam1 ≠ lam2 →
      Disjoint ((fun x => lam1 + x) '' interior (zono v)) ((fun x => lam2 + x) '' interior (zono v)))
    {ι : E2 → E3} {π : E3 → E2}
    (hι_inner : ∀ y z, ⟪ι y, z⟫ = ⟪y, π z⟫)
    (hι_v₀ : ∀ y, ⟪ι y, v i₀⟫ = 0)
    (hι_norm : ∀ y, ‖ι y‖ = ‖y‖)
    (hπ_ι : ∀ y, π (ι y) = y)
    (hπ_ne : ∀ i, i ≠ i₀ → π (v i) ≠ 0)
    {Uvert : Finset E2}
    (hU_orth : ∀ u ∈ Uvert, ∃ i : Fin r, i ≠ i₀ ∧ ⟪u, π (v i)⟫ = 0)
    (hU_of_orth : ∀ i : Fin r, i ≠ i₀ → ∀ u : E2, ‖u‖ = 1 → ⟪u, π (v i)⟫ = 0 → u ∈ Uvert)
    (hvert_normal : ∀ n ∈ normalSet v, ⟪n, v i₀⟫ = 0 → ∃ c : ℝ, 0 < c ∧ ∃ u ∈ Uvert, n = c • ι u)
    {φ θ : Fin (2 * s) → ℝ}
    (hφ_mem : ∀ k, φ k ∈ Set.Ioc (-Real.pi) Real.pi)
    (hφ_strict : StrictMono φ)
    (hφ_opp : ∀ k, φ (cycOpp hs k) = if k.1 < s then φ k + Real.pi else φ k - Real.pi)
    (hun_mem : ∀ k, dir (φ k) ∈ Uvert)
    (hun_surj : ∀ u ∈ Uvert, ∃ k : Fin (2 * s), dir (φ k) = u)
    (hθ_def : ∀ k, θ k = if k.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
      else φ k - φ (cycPrev hs k))
    (hθ_pos : ∀ k, 0 < θ k)
    (hθ_lt_pi : ∀ k, θ k < Real.pi)
    (hθ_opp : ∀ k, θ (cycOpp hs k) = θ k)
    (hdir_prev : ∀ k, dir (φ k - θ k) = dir (φ (cycPrev hs k)))
    (hdir_next : ∀ k, dir (φ k + θ (cycNext hs k)) = dir (φ (cycNext hs k)))
    (hcos_prev : ∀ k ψ, Real.cos (ψ - φ (cycPrev hs k)) = Real.cos (ψ - (φ k - θ k)))
    (hcos_next : ∀ k ψ, Real.cos (ψ - φ (cycNext hs k)) = Real.cos (ψ - (φ k + θ (cycNext hs k))))
    (hcos_opp : ∀ k ψ, Real.cos (ψ - φ (cycOpp hs k)) = -Real.cos (ψ - φ k))
    (j : Fin (2 * s)) :
    Real.pi ≤ θ (cycPrev hs j) + θ j + θ (cycNext hs j) := by
  classical
  let v₀ : E3 := v i₀
  let un : Fin (2 * s) → E2 := fun k => dir (φ k)
  have h2s : 0 < 2 * s := by omega
  let ψmid : ℝ := φ j - θ j / 2
  have hno_zero : ∀ (i : Fin r), i ≠ i₀ → ∀ t ∈ Set.Ioo (φ j - θ j) (φ j),
      ⟪dir t, π (v i)⟫ ≠ 0 := by
    intro i hi t ht hzero
    obtain ⟨k, hk⟩ := hun_surj (dir t) (hU_of_orth i hi (dir t) (norm_dir t) hzero)
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, h2s⟩ := by ext; exact hj0
      have hθ0 : θ j = φ ⟨0, h2s⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩ := by
        rw [hθ_def j]; simp [hj0]
      rw [hθ0, hj_eq] at ht
      by_cases htlo : -Real.pi < t
      · have htk : t = φ k := dir_inj_of_mem_Ioc
          ⟨htlo, le_trans ht.2.le (hφ_mem ⟨0, h2s⟩).2⟩ (hφ_mem k) hk.symm
        have hle : φ ⟨0, h2s⟩ ≤ φ k := hφ_strict.monotone (show (⟨0, h2s⟩ : Fin (2 * s)) ≤ k from Nat.zero_le k.1)
        linarith [ht.2]
      · push Not at htlo
        have htk : t + 2 * Real.pi = φ k := dir_inj_of_mem_Ioc
          ⟨by linarith [ht.1, (hφ_mem ⟨2 * s - 1, by omega⟩).1], by linarith⟩
          (hφ_mem k) (by rw [dir_add_two_pi]; exact hk.symm)
        have hle : φ k ≤ φ ⟨2 * s - 1, by omega⟩ :=
          hφ_strict.monotone (by change k.1 ≤ 2 * s - 1; omega)
        linarith [ht.1]
    · have hθj : θ j = φ j - φ (cycPrev hs j) := by rw [hθ_def j]; simp [hj0]
      rw [hθj] at ht
      have htk : t = φ k := dir_inj_of_mem_Ioc
        ⟨lt_trans (hφ_mem (cycPrev hs j)).1 (by linarith [ht.1]), le_trans ht.2.le (hφ_mem j).2⟩
        (hφ_mem k) hk.symm
      have hlt1 : (cycPrev hs j).1 < k.1 := hφ_strict.lt_iff_lt.mp (by linarith [ht.1])
      have hlt2 : k.1 < j.1 := hφ_strict.lt_iff_lt.mp (by linarith [ht.2])
      have hpval : (cycPrev hs j).1 = j.1 - 1 := by rw [cycPrev_val]; split_ifs; all_goals omega
      omega
  have hcont_dir : Continuous dir := by
    have : dir = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] := rfl
    rw [this]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun k => by fin_cases k <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  have hsign_end : ∀ (i : Fin r), i ≠ i₀ → ∀ t0 : ℝ, (t0 = φ j ∨ t0 = φ j - θ j) →
      (if 0 ≤ ⟪dir ψmid, π (v i)⟫ then (1 : ℝ) else -1) * ⟪dir t0, π (v i)⟫ =
        |⟪dir t0, π (v i)⟫| := by
    intro i hi t0 ht0
    let g : ℝ → ℝ := fun t => ⟪dir t, π (v i)⟫
    have hg_cont : Continuous g := hcont_dir.inner continuous_const
    by_cases hz : g t0 = 0
    · change (if 0 ≤ g ψmid then (1 : ℝ) else -1) * g t0 = |g t0|; rw [hz]; simp
    · have hmid_ne : g ψmid ≠ 0 := hno_zero i hi ψmid ⟨by dsimp [ψmid]; linarith [hθ_pos j], by dsimp [ψmid]; linarith [hθ_pos j]⟩
      have hsame : (0 < g ψmid ∧ 0 < g t0) ∨ (g ψmid < 0 ∧ g t0 < 0) := by
        by_contra hdiff
        have h0in : (0 : ℝ) ∈ Set.Icc (min (g (min ψmid t0)) (g (max ψmid t0)))
            (max (g (min ψmid t0)) (g (max ψmid t0))) := by
          rcases ht0 with rfl | rfl
          · have hm1 : min ψmid (φ j) = ψmid := min_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
            have hm2 : max ψmid (φ j) = φ j := max_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
            rw [hm1, hm2]
            rcases lt_or_gt_of_ne hmid_ne with hm | hm <;> rcases lt_or_gt_of_ne hz with hr | hr
            · exact absurd (Or.inr ⟨hm, hr⟩) hdiff
            · simp [min_eq_left (by linarith : g ψmid ≤ g (φ j)), max_eq_right (by linarith : g ψmid ≤ g (φ j)), hm.le, hr.le]
            · simp [min_eq_right (by linarith : g (φ j) ≤ g ψmid), max_eq_left (by linarith : g (φ j) ≤ g ψmid), hm.le, hr.le]
            · exact absurd (Or.inl ⟨hm, hr⟩) hdiff
          · have hm1 : min ψmid (φ j - θ j) = φ j - θ j := min_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
            have hm2 : max ψmid (φ j - θ j) = ψmid := max_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
            rw [hm1, hm2]
            rcases lt_or_gt_of_ne hmid_ne with hm | hm <;> rcases lt_or_gt_of_ne hz with hl | hl
            · exact absurd (Or.inr ⟨hm, hl⟩) hdiff
            · simp [min_eq_right (by linarith : g ψmid ≤ g (φ j - θ j)), max_eq_left (by linarith : g ψmid ≤ g (φ j - θ j)), hm.le, hl.le]
            · simp [min_eq_left (by linarith : g (φ j - θ j) ≤ g ψmid), max_eq_right (by linarith : g (φ j - θ j) ≤ g ψmid), hm.le, hl.le]
            · exact absurd (Or.inl ⟨hm, hl⟩) hdiff
        have hsub : Set.Icc (min (g (min ψmid t0)) (g (max ψmid t0)))
            (max (g (min ψmid t0)) (g (max ψmid t0))) ⊆ g '' Set.Icc (min ψmid t0) (max ψmid t0) := by
          rcases le_total (g (min ψmid t0)) (g (max ψmid t0)) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
            exact intermediate_value_Icc (min_le_max) hg_cont.continuousOn
          · rw [min_eq_right hle, max_eq_left hle]
            exact intermediate_value_Icc' (min_le_max) hg_cont.continuousOn
        obtain ⟨t, ht, hgt⟩ := hsub h0in
        have hne_t0 : t ≠ t0 := fun he => hz (he ▸ hgt)
        rcases ht0 with rfl | rfl
        · have hm1 : min ψmid (φ j) = ψmid := min_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
          have hm2 : max ψmid (φ j) = φ j := max_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
          rw [hm1, hm2] at ht
          exact hno_zero i hi t ⟨by dsimp [ψmid] at ht; linarith [ht.1, hθ_pos j], lt_of_le_of_ne ht.2 hne_t0⟩ hgt
        · have hm1 : min ψmid (φ j - θ j) = φ j - θ j := min_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
          have hm2 : max ψmid (φ j - θ j) = ψmid := max_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
          rw [hm1, hm2] at ht
          exact hno_zero i hi t ⟨lt_of_le_of_ne ht.1 hne_t0.symm, by dsimp [ψmid] at ht; linarith [ht.2, hθ_pos j]⟩ hgt
      change (if 0 ≤ g ψmid then (1 : ℝ) else -1) * g t0 = |g t0|
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1.le, one_mul, abs_of_pos h2]
      · rw [if_neg (not_le.mpr h1), neg_one_mul, abs_of_neg h2]
  let σ : Fin r → ℝ := fun i => if 0 ≤ ⟪dir ψmid, π (v i)⟫ then 1 else -1
  let p_j : E3 := ∑ i ∈ Finset.univ.erase i₀, σ i • v i
  have hedge_mem : ∀ t : ℝ, |t| ≤ 1 → p_j + t • v₀ ∈ zono v := by
    intro t ht
    refine ⟨fun i => if i = i₀ then t else σ i, fun i => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact ht
      · dsimp [σ]; split_ifs <;> norm_num
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have hedge_j : ∀ t : ℝ, ⟪ι (un j), p_j + t • v₀⟫ = hVal v (ι (un j)) := by
    intro t
    rw [inner_add_right, real_inner_smul_right, hι_v₀, mul_zero, add_zero]
    dsimp [p_j, hVal]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hι_v₀, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_right, hι_inner]
    exact hsign_end i (Finset.ne_of_mem_erase hi) (φ j) (Or.inl rfl)
  have hedge_prev : ∀ t : ℝ, ⟪ι (un (cycPrev hs j)), p_j + t • v₀⟫ = hVal v (ι (un (cycPrev hs j))) := by
    intro t
    rw [inner_add_right, real_inner_smul_right, hι_v₀, mul_zero, add_zero]
    dsimp [p_j, hVal]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hι_v₀, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_right, hι_inner]; dsimp only [un]; rw [← hdir_prev j]
    exact hsign_end i (Finset.ne_of_mem_erase hi) (φ j - θ j) (Or.inr rfl)
  let R : ℝ := ‖p_j‖ + ‖v₀‖ + (∑ i : Fin r, ‖v i‖) + 2
  have hΛ_finite : ({lam : E3 | lam ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖lam‖ ≤ R}).Finite :=
    lattice_inter_closedBall_finite b₀ R
  let Λ : Finset E3 := hΛ_finite.toFinset
  have hΛ_mem : ∀ lam, lam ∈ Λ ↔ lam ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖lam‖ ≤ R := by
    intro lam; simp [Λ]
  have hzono_bound : ∀ z ∈ zono v, ‖z‖ ≤ ∑ i : Fin r, ‖v i‖ := by
    rintro z ⟨t, ht, rfl⟩
    calc ‖∑ i, t i • v i‖ ≤ ∑ i, ‖t i • v i‖ := norm_sum_le _ _
      _ = ∑ i, |t i| * ‖v i‖ := by simp [norm_smul]
      _ ≤ ∑ i, 1 * ‖v i‖ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)
      _ = ∑ i, ‖v i‖ := by simp
  let badT : Finset ℝ :=
    (Λ ×ˢ (normalSet v).filter (fun n => ⟪n, v₀⟫ ≠ 0)).image
      (fun p => (hVal v p.2 - ⟪p.2, p_j - p.1⟫) / ⟪p.2, v₀⟫)
  obtain ⟨t₀, ht₀_mem, ht₀_good⟩ : ∃ t₀ ∈ Set.Ioo (-1 : ℝ) 1, t₀ ∉ (badT : Set ℝ) :=
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff badT.finite_toSet).nonempty
  let x : E3 := p_j + t₀ • v₀
  have hx_mem : x ∈ zono v := hedge_mem t₀ (abs_le.mpr ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩)
  have hnonvert_strict : ∀ lam ∈ Λ, x - lam ∈ zono v →
      ∀ n ∈ normalSet v, ⟪n, v₀⟫ ≠ 0 → ⟪n, x - lam⟫ < hVal v n := by
    intro lam hlam hxsub n hn hnv
    refine lt_of_le_of_ne (inner_le_hVal_of_mem_zono hxsub n) fun heq => ht₀_good ?_
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨(lam, n), Finset.mem_product.mpr
      ⟨hlam, Finset.mem_filter.mpr ⟨hn, hnv⟩⟩, ?_⟩
    have hxsplit : x - lam = (p_j - lam) + t₀ • v₀ := by dsimp [x]; abel
    rw [hxsplit, inner_add_right, real_inner_smul_right] at heq
    have : t₀ * ⟪n, v₀⟫ = hVal v n - ⟪n, p_j - lam⟫ := by linarith
    rw [← this, mul_div_cancel_right₀ _ hnv]
  let A : E3 → Finset (Fin (2 * s)) := fun lam =>
    Finset.univ.filter (fun k => ⟪ι (un k), x - lam⟫ = hVal v (ι (un k)))
  have hA_class_raw : ∀ lam, x - lam ∈ zono v → (A lam).Nonempty →
      (∃ k, A lam = {k}) ∨ (∃ k, A lam = {cycPrev hs k, k}) := fun lam hxsub hne =>
    active_normals_class hs hι_inner hπ_ne hφ_mem hφ_strict hφ_opp
      hθ_def hθ_pos hdir_next (fun k => hU_orth (un k) (hun_mem k))
      hxsub (A lam) (fun k hk => (Finset.mem_filter.mp hk).2) hne
  have hA0 : A 0 = {cycPrev hs j, j} := by
    have hsub : {cycPrev hs j, j} ⊆ A 0 := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero]
      rcases hk with rfl | rfl
      · exact hedge_prev t₀
      · exact hedge_j t₀
    have hne_pj : cycPrev hs j ≠ j := by
      have hj2 := j.2; intro heq; have hval := congrArg Fin.val heq; simp only [cycPrev_val] at hval; split_ifs at hval <;> omega
    rcases hA_class_raw 0 (by simpa using hx_mem) ⟨j, hsub (by simp)⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 := hsub (by simp : cycPrev hs j ∈ ({cycPrev hs j, j} : Finset _))
      have h2 := hsub (by simp : j ∈ ({cycPrev hs j, j} : Finset _))
      rw [hk, Finset.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne_pj
    · rw [hk] at hsub ⊢
      have h1 := hsub (by simp : cycPrev hs j ∈ ({cycPrev hs j, j} : Finset _))
      have h2 := hsub (by simp : j ∈ ({cycPrev hs j, j} : Finset _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h2 with rfl | rfl
      · rcases h1 with h1 | h1
        · exact absurd h1 hne_pj
        · have h2step : k = cycNext hs (cycNext hs k) := by
            have := congrArg (cycNext hs) (congrArg (cycNext hs) h1)
            rwa [cycNext_cycPrev, cycNext_cycPrev] at this
          have hk2 := k.2
          have hval := congrArg Fin.val h2step; simp only [cycNext_val] at hval; split_ifs at hval <;> omega
      · rfl
  have hlocal_int : ∀ lam ∈ Λ, x - lam ∈ zono v →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y : E2, ‖y‖ < δ →
        (∀ k ∈ A lam, ⟪un k, y⟫ < 0) → (x + ι y) - lam ∈ interior (zono v) := by
    intro lam hlam hxsub
    let Nslack : Finset E3 := (normalSet v).filter (fun n => ⟪n, x - lam⟫ < hVal v n)
    have hother : ∀ n ∈ normalSet v, n ∉ Nslack → ∃ c : ℝ, 0 < c ∧ ∃ k ∈ A lam, n = c • ι (un k) := by
      intro n hn hns
      have hge : hVal v n ≤ ⟪n, x - lam⟫ := by
        by_contra hlt; exact hns (Finset.mem_filter.mpr ⟨hn, not_le.mp hlt⟩)
      have heq : ⟪n, x - lam⟫ = hVal v n := le_antisymm (inner_le_hVal_of_mem_zono hxsub n) hge
      have hnv₀ : ⟪n, v₀⟫ = 0 := by
        by_contra hne; exact (hnonvert_strict lam hlam hxsub n hn hne).ne heq
      obtain ⟨c, hc, u, huU, hnu⟩ := hvert_normal n hn hnv₀
      obtain ⟨k, rfl⟩ := hun_surj u huU
      refine ⟨c, hc, k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnu⟩
      rw [hnu, real_inner_smul_left, hVal_smul v hc.le] at heq; exact mul_left_cancel₀ hc.ne' heq
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ n ∈ Nslack, ∀ y : E2, ‖y‖ < δ →
        ⟪n, (x + ι y) - lam⟫ < hVal v n := by
      by_cases hemp : Nslack = ∅
      · exact ⟨1, one_pos, fun n hn => by rw [hemp] at hn; exact absurd hn (Finset.notMem_empty _)⟩
      · let margin : E3 → ℝ := fun n => (hVal v n - ⟪n, x - lam⟫) / (‖n‖ + 1)
        obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image Nslack margin
          (Finset.nonempty_iff_ne_empty.mpr hemp)
        refine ⟨margin n₀, div_pos (sub_pos.mpr (Finset.mem_filter.mp hn₀).2) (by positivity),
          fun n hn y hy => ?_⟩
        have hsplit : (x + ι y) - lam = (x - lam) + ι y := by abel
        rw [hsplit, inner_add_right]
        have hcs : ⟪n, ι y⟫ ≤ ‖n‖ * ‖y‖ := by
          calc ⟪n, ι y⟫ ≤ |⟪n, ι y⟫| := le_abs_self _
            _ ≤ ‖n‖ * ‖ι y‖ := abs_real_inner_le_norm n (ι y)
            _ = ‖n‖ * ‖y‖ := by rw [hι_norm]
        have h1 : ‖y‖ < margin n := lt_of_lt_of_le hy (hmin n hn)
        have hn1 : 0 < ‖n‖ + 1 := by positivity
        have hm : (‖n‖ + 1) * ‖y‖ < hVal v n - ⟪n, x - lam⟫ := by
          have := mul_lt_mul_of_pos_left h1 hn1
          dsimp [margin] at this; rwa [mul_div_cancel₀ _ hn1.ne'] at this
        nlinarith [norm_nonneg y]
    obtain ⟨δ, hδ, hslack⟩ := hex_δ
    refine ⟨δ, hδ, fun y hy hcone => ?_⟩
    rw [mem_interior_zono_iff_normals hspan]
    intro n hn
    by_cases hns : n ∈ Nslack
    · exact hslack n hns y hy
    · obtain ⟨c, hc, k, hk, rfl⟩ := hother n hn hns
      have hsplit : (x + ι y) - lam = (x - lam) + ι y := by abel
      rw [hsplit, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        (Finset.mem_filter.mp hk).2, hVal_smul v hc.le, hι_inner, hπ_ι]
      nlinarith [hcone k hk]
  have hdisj_cones : ∀ lam1 ∈ Λ, ∀ lam2 ∈ Λ, lam1 ≠ lam2 →
      x - lam1 ∈ zono v → x - lam2 ∈ zono v →
      ∀ ψ : ℝ, ¬ ((∀ k ∈ A lam1, Real.cos (ψ - φ k) < 0) ∧
        (∀ k ∈ A lam2, Real.cos (ψ - φ k) < 0)) := by
    intro lam1 hlam1 lam2 hlam2 hne hx1 hx2 ψ ⟨h1, h2⟩
    obtain ⟨δ1, hδ1, hloc1⟩ := hlocal_int lam1 hlam1 hx1
    obtain ⟨δ2, hδ2, hloc2⟩ := hlocal_int lam2 hlam2 hx2
    let ε : ℝ := min δ1 δ2 / 2
    have hε : 0 < ε := by positivity
    let y : E2 := ε • dir ψ
    have hy1 : ‖y‖ < δ1 := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg hε.le, norm_dir, mul_one]
      exact lt_of_lt_of_le (show ε < min δ1 δ2 by dsimp [ε]; linarith [lt_min hδ1 hδ2]) (min_le_left _ _)
    have hy2 : ‖y‖ < δ2 := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg hε.le, norm_dir, mul_one]
      exact lt_of_lt_of_le (show ε < min δ1 δ2 by dsimp [ε]; linarith [lt_min hδ1 hδ2]) (min_le_right _ _)
    have hm1 : (x + ι y) - lam1 ∈ interior (zono v) := hloc1 y hy1 fun k hk => by
      dsimp [y]; rw [real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hε (by simpa [un, inner_dir_dir] using h1 k hk)
    have hm2 : (x + ι y) - lam2 ∈ interior (zono v) := hloc2 y hy2 fun k hk => by
      dsimp [y]; rw [real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hε (by simpa [un, inner_dir_dir] using h2 k hk)
    have hdisj := hpack lam1 ((hΛ_mem lam1).mp hlam1).1 lam2 ((hΛ_mem lam2).mp hlam2).1 hne
    exact Set.disjoint_left.mp hdisj
      ⟨(x + ι y) - lam1, hm1, add_sub_cancel _ _⟩ ⟨(x + ι y) - lam2, hm2, add_sub_cancel _ _⟩
  have h0Λ : (0 : E3) ∈ Λ := by
    rw [hΛ_mem]; refine ⟨Submodule.zero_mem _, ?_⟩; rw [norm_zero]
    have hsum_nn : 0 ≤ ∑ i : Fin r, ‖v i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    dsimp [R]; linarith [norm_nonneg p_j, norm_nonneg v₀]
  have hA_ne : ∀ lam ∈ Λ, x - lam ∈ zono v → (A lam).Nonempty := by
    intro lam hlam hxsub
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    by_cases hl0 : lam = 0
    · subst hl0; rw [hA0] at hemp; exact Finset.insert_ne_empty _ _ hemp
    · refine hdisj_cones lam hlam 0 h0Λ hl0 hxsub (by simpa using hx_mem)
        (φ j + Real.pi - θ j / 2) ⟨fun k hk => by rw [hemp] at hk; exact absurd hk (Finset.notMem_empty _), ?_⟩
      intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
  have hcov_dir : ∀ ψ : ℝ, ∃ lam ∈ Λ, x - lam ∈ zono v ∧
      ∀ k ∈ A lam, Real.cos (ψ - φ k) ≤ 0 := by
    intro ψ
    let seq : ℕ → E3 := fun m => x + ((m + 1 : ℝ)⁻¹) • ι (dir ψ)
    have hex_lam : ∀ m : ℕ, ∃ lam ∈ Λ, seq m - lam ∈ zono v := by
      intro m
      obtain ⟨lam, hlamL, hmem⟩ := hcov (seq m)
      refine ⟨lam, (hΛ_mem lam).mpr ⟨hlamL, ?_⟩, hmem⟩
      have hseq_norm : ‖seq m‖ ≤ ‖p_j‖ + ‖v₀‖ + 1 := by
        dsimp [seq, x]
        have ht0_le : |t₀| ≤ 1 := abs_le.mpr ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩
        have hinv_le : ((m + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        calc ‖p_j + t₀ • v₀ + ((m + 1 : ℝ)⁻¹) • ι (dir ψ)‖
            ≤ ‖p_j + t₀ • v₀‖ + ‖((m + 1 : ℝ)⁻¹) • ι (dir ψ)‖ := norm_add_le _ _
          _ ≤ (‖p_j‖ + ‖t₀ • v₀‖) + ((m + 1 : ℝ)⁻¹) * ‖ι (dir ψ)‖ := by
              gcongr
              · exact norm_add_le _ _
              · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ ‖p_j‖ + 1 * ‖v₀‖ + 1 * 1 := by
              rw [norm_smul, Real.norm_eq_abs, hι_norm, norm_dir]; nlinarith [norm_nonneg v₀]
          _ = ‖p_j‖ + ‖v₀‖ + 1 := by ring
      have hlam_eq : lam = seq m - (seq m - lam) := by abel
      rw [hlam_eq]
      calc ‖seq m - (seq m - lam)‖ ≤ ‖seq m‖ + ‖seq m - lam‖ := norm_sub_le _ _
        _ ≤ (‖p_j‖ + ‖v₀‖ + 1) + ∑ i : Fin r, ‖v i‖ := add_le_add hseq_norm (hzono_bound _ hmem)
        _ ≤ R := by dsimp [R]; linarith
    choose lamSeq hlamSeq_mem hlamSeq_zono using hex_lam
    obtain ⟨⟨lam, hlam⟩, hinf_sub⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}))
    have hinf : {m : ℕ | lamSeq m = lam}.Infinite := (Set.infinite_coe_iff.mp hinf_sub).mono fun m (hm : (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}) = ⟨lam, hlam⟩) => congrArg Subtype.val hm
    have hxsub : x - lam ∈ zono v := by
      have htend : Filter.Tendsto (fun m : ℕ => seq m - lam) Filter.atTop (nhds (x - lam)) := by
        have h0 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := h0.smul_const (ι (dir ψ)); rw [zero_smul] at h1
        have h2 := h1.const_add (x - lam); rw [add_zero] at h2
        exact h2.congr fun m => by dsimp [seq]; abel
      have hfreq : ∃ᶠ m in Filter.atTop, seq m - lam ∈ zono v := by
        rw [Filter.frequently_atTop]; intro N
        obtain ⟨m, hmS, hge⟩ := hinf.exists_gt N
        exact ⟨m, hge.le, (show lamSeq m = lam from hmS) ▸ hlamSeq_zono m⟩
      exact (zono_compact v).isClosed.mem_of_frequently_of_tendsto hfreq htend
    refine ⟨lam, hlam, hxsub, fun k hk => ?_⟩
    obtain ⟨m, hmS, _⟩ := hinf.exists_gt 0
    have hzm : seq m - lam ∈ zono v := (show lamSeq m = lam from hmS) ▸ hlamSeq_zono m
    have hle := inner_le_hVal_of_mem_zono hzm (ι (un k))
    have hsplit : seq m - lam = (x - lam) + ((m + 1 : ℝ)⁻¹) • ι (dir ψ) := by dsimp [seq]; abel
    rw [hsplit, inner_add_right, (Finset.mem_filter.mp hk).2, real_inner_smul_right,
      hι_inner, hπ_ι] at hle
    have hcos : ⟪un k, dir ψ⟫ = Real.cos (ψ - φ k) := inner_dir_dir _ _
    rw [hcos] at hle
    have hpos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
    nlinarith
  have hex_cone_at_ray : ∀ (ψ₀ sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ lam ∈ Λ, x - lam ∈ zono v ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) ≤ 0) ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) = 0 → Real.sin (ψ₀ - φ k) = sgn) ∧
        (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∀ k ∈ A lam, Real.cos (ψ₀ + sgn * ε - φ k) < 0) := by
    intro ψ₀ sgn hsgn
    choose lamSeq hlamSeq_mem hlamSeq_zono hlamSeq_cos using
      fun m : ℕ => hcov_dir (ψ₀ + sgn / (m + 1 : ℝ))
    obtain ⟨⟨lam, hlam⟩, hinf_sub⟩ :=
      Finite.exists_infinite_fiber (fun m : ℕ => (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}))
    have hinf : {m : ℕ | lamSeq m = lam}.Infinite := (Set.infinite_coe_iff.mp hinf_sub).mono fun m (hm : (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}) = ⟨lam, hlam⟩) => congrArg Subtype.val hm
    obtain ⟨m0, hm0, _⟩ := hinf.exists_gt 0
    have hxsub : x - lam ∈ zono v := (show lamSeq m0 = lam from hm0) ▸ hlamSeq_zono m0
    have hle0 : ∀ k ∈ A lam, Real.cos (ψ₀ - φ k) ≤ 0 := by
      intro k hk
      have htend : Filter.Tendsto (fun m : ℕ => Real.cos (ψ₀ + sgn / (m + 1 : ℝ) - φ k))
          Filter.atTop (nhds (Real.cos (ψ₀ - φ k))) := by
        have h0 : Filter.Tendsto (fun m : ℕ => sgn / (m + 1 : ℝ)) Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul sgn
        have h1 := ((h0.const_add ψ₀).sub (tendsto_const_nhds (x := φ k))); rw [add_zero] at h1
        exact Real.continuous_cos.continuousAt.tendsto.comp h1
      have hfreq : ∃ᶠ m : ℕ in Filter.atTop, Real.cos (ψ₀ + sgn / ((m : ℝ) + 1) - φ k) ≤ 0 := by
        rw [Filter.frequently_atTop]; intro N
        obtain ⟨m, hmS, hge⟩ := hinf.exists_gt N
        have hm_eq : lamSeq m = lam := hmS
        refine ⟨m, hge.le, ?_⟩
        rw [← hm_eq] at hk
        exact hlamSeq_cos m k hk
      exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq htend
    have hsin0 : ∀ k ∈ A lam, Real.cos (ψ₀ - φ k) = 0 → Real.sin (ψ₀ - φ k) = sgn := by
      intro k hk hcz
      obtain ⟨m, hmS, hm_gt⟩ := hinf.exists_gt 2
      have hm_eq : lamSeq m = lam := hmS
      have hcm : Real.cos (ψ₀ + sgn / (m + 1 : ℝ) - φ k) ≤ 0 := by
        rw [← hm_eq] at hk; exact hlamSeq_cos m k hk
      have hrew : ψ₀ + sgn / (m + 1 : ℝ) - φ k = (ψ₀ - φ k) + sgn / (m + 1 : ℝ) := by ring
      rw [hrew, Real.cos_add, hcz, zero_mul, zero_sub] at hcm
      have hsin_sq : Real.sin (ψ₀ - φ k) ^ 2 = 1 := by
        nlinarith [Real.cos_sq_add_sin_sq (ψ₀ - φ k), hcz]
      have hlt_pi : (m + 1 : ℝ)⁻¹ < Real.pi := by
        have hm3 : (3 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (show 3 ≤ m + 1 by omega)
        have hinv : (m + 1 : ℝ)⁻¹ ≤ 1 / 3 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm3
        linarith [Real.pi_gt_three]
      have hsin_pos : 0 < Real.sin ((m + 1 : ℝ)⁻¹) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi
      rcases hsgn with rfl | rfl
      · rw [one_div] at hcm
        rcases sq_eq_one_iff.mp hsin_sq with h1 | h1 <;> nlinarith
      · have hsm : Real.sin (-1 / (m + 1 : ℝ)) = -Real.sin ((m + 1 : ℝ)⁻¹) := by
          rw [neg_div, one_div, Real.sin_neg]
        rw [hsm] at hcm
        rcases sq_eq_one_iff.mp hsin_sq with h1 | h1 <;> nlinarith
    have hper : ∀ k ∈ A lam, ∃ δk : ℝ, 0 < δk ∧ ∀ ε : ℝ, 0 < ε → ε < δk →
        Real.cos (ψ₀ + sgn * ε - φ k) < 0 := by
      intro k hk
      by_cases hcz : Real.cos (ψ₀ - φ k) = 0
      · have hsz := hsin0 k hk hcz
        refine ⟨Real.pi / 2, by positivity, fun ε hε hlt => ?_⟩
        have hrew : ψ₀ + sgn * ε - φ k = (ψ₀ - φ k) + sgn * ε := by ring
        rw [hrew, Real.cos_add, hcz, zero_mul, zero_sub, hsz]
        have hsp : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
        rcases hsgn with rfl | rfl
        · rw [one_mul, one_mul]; linarith
        · rw [neg_one_mul, neg_one_mul, Real.sin_neg]; linarith
      · have hlt0 : Real.cos (ψ₀ - φ k) < 0 := lt_of_le_of_ne (hle0 k hk) hcz
        have hcont : ContinuousAt (fun ε : ℝ => Real.cos (ψ₀ + sgn * ε - φ k)) 0 :=
          Real.continuous_cos.continuousAt.comp
            (((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).continuousAt)
        have hnhds : {ε : ℝ | Real.cos (ψ₀ + sgn * ε - φ k) < 0} ∈ nhds (0 : ℝ) :=
          hcont.preimage_mem_nhds (isOpen_gt' 0 |>.mem_nhds (by simpa using hlt0))
        obtain ⟨δk, hδk, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        refine ⟨δk, hδk, fun ε hε hlt => hball ?_⟩
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε]; exact hlt
    choose δf hδf_pos hδf_ok using hper
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image (A lam)
      (fun k => if h : k ∈ A lam then δf k h else 1) (hA_ne lam hlam hxsub)
    refine ⟨lam, hlam, hxsub, hle0, hsin0, δf k0 hk0, hδf_pos k0 hk0, fun ε hε hlt k hk => ?_⟩
    have hle := hmin k hk; simp only [hk0, hk, ↓reduceDIte] at hle
    exact hδf_ok k hk ε hε (lt_of_lt_of_le hlt hle)
  exact cone_triple_ge_pi hs hφ_mem hφ_strict hφ_opp hθ_pos hθ_lt_pi hθ_opp
    hcos_prev hcos_next hcos_opp j h0Λ (by simpa using hx_mem) hA0 hA_ne
    (fun lam hlam hxsub => hA_class_raw lam hxsub (hA_ne lam hlam hxsub))
    hdisj_cones hex_cone_at_ray

/-- Venkov belt theorem in dimension 3: through any generator `v i₀` of a lattice-tiling
zonotope with pairwise non-parallel nonzero generators, at most 3 distinct planes are spanned
by `v i₀` and another generator. -/
theorem belt_le_three {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hpar : OMA.S_wp_in_parallelohedron.IsParallelohedron (zono v))
    (i₀ : Fin r) :
    ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0 := by
  classical
  obtain ⟨_, _, b₀, hcov, hpack⟩ := hpar
  let v₀ : E3 := v i₀
  have hv₀ : v₀ ≠ 0 := hv_ne i₀
  obtain ⟨e1, e2, he11, he22, he12, he1v₀, he2v₀, hframe⟩ := orth_frame_exists hv₀
  let ι : E2 → E3 := fun y => y 0 • e1 + y 1 • e2
  let π : E3 → E2 := fun z => WithLp.toLp 2 ![⟪e1, z⟫, ⟪e2, z⟫]
  have hι_inner : ∀ (y : E2) (z : E3), ⟪ι y, z⟫ = ⟪y, π z⟫ := by
    intro y z; rw [inner_E2]
    change ⟪y 0 • e1 + y 1 • e2, z⟫ = y 0 * ⟪e1, z⟫ + y 1 * ⟪e2, z⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hι_v₀ : ∀ y : E2, ⟪ι y, v₀⟫ = 0 := by
    intro y; change ⟪y 0 • e1 + y 1 • e2, v₀⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he1v₀, he2v₀]; ring
  have hι_norm : ∀ y : E2, ‖ι y‖ = ‖y‖ := by
    intro y
    have he21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact he12
    have hsq : ‖ι y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_E2]
      change ⟪y 0 • e1 + y 1 • e2, y 0 • e1 + y 1 • e2⟫ = y 0 * y 0 + y 1 * y 1
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        he11, he22, he12, he21]; ring
    nlinarith [norm_nonneg (ι y), norm_nonneg y]
  have hπ_ι : ∀ y : E2, π (ι y) = y := by
    intro y; ext m; fin_cases m
    · change ⟪e1, y 0 • e1 + y 1 • e2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he11, he12]; ring
    · change ⟪e2, y 0 • e1 + y 1 • e2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm e1 e2, he12, he22]; ring
  have hι_π_of_orth : ∀ z : E3, ⟪z, v₀⟫ = 0 → ι (π z) = z := fun z hz => hframe z hz
  have hι_smul : ∀ (c : ℝ) (y : E2), ι (c • y) = c • ι y := by
    intro c y; dsimp [ι]; rw [smul_add, smul_smul, smul_smul]
  have hπ_ne : ∀ i : Fin r, i ≠ i₀ → π (v i) ≠ 0 := by
    intro i hi h0
    have he1z : ⟪e1, v i⟫ = 0 := by have := congrArg (fun z : E2 => z 0) h0; simpa [π] using this
    have he2z : ⟪e2, v i⟫ = 0 := by have := congrArg (fun z : E2 => z 1) h0; simpa [π] using this
    have hWorth : v i ∈ (Submodule.span ℝ {v₀})ᗮᗮ := by
      rw [Submodule.mem_orthogonal']
      intro w hw
      have hwrepr := hframe w (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw)
      rw [← hwrepr, real_inner_comm, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        he1z, he2z]; ring
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hWorth
    obtain ⟨c, hc⟩ := hWorth
    exact hv_nonpar i₀ i hi.symm ((cross3_eq_zero_iff hv₀).mpr ⟨c, hc.symm⟩)
  -- Unit vertical normals in `E2`
  let rot90 : E2 → E2 := fun y => WithLp.toLp 2 ![-y 1, y 0]
  have hrot90_orth : ∀ y : E2, ⟪rot90 y, y⟫ = 0 := by
    intro y; rw [inner_E2]; change (-y 1) * y 0 + y 0 * y 1 = 0; ring
  have hrot90_norm : ∀ y : E2, ‖rot90 y‖ = ‖y‖ := by
    intro y
    have hsq : ‖rot90 y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_E2, inner_E2]
      change (-y 1) * (-y 1) + y 0 * y 0 = y 0 * y 0 + y 1 * y 1; ring
    nlinarith [norm_nonneg (rot90 y), norm_nonneg y]
  let uOf : Fin r → E2 := fun i => (‖π (v i)‖⁻¹) • rot90 (π (v i))
  let Uvert : Finset E2 :=
    ((Finset.univ.erase i₀).image uOf) ∪ ((Finset.univ.erase i₀).image (fun i => -uOf i))
  have hU_norm : ∀ u ∈ Uvert, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      have hne : ‖π (v i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hπ_ne i (Finset.ne_of_mem_erase hi))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hrot90_norm]
      exact inv_mul_cancel₀ hne
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
      have hne : ‖π (v i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hπ_ne i (Finset.ne_of_mem_erase hi))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hrot90_norm]
      exact inv_mul_cancel₀ hne
  have hU_neg : ∀ u ∈ Uvert, -u ∈ Uvert := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hU_orth : ∀ u ∈ Uvert, ∃ i : Fin r, i ≠ i₀ ∧ ⟪u, π (v i)⟫ = 0 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨i, Finset.ne_of_mem_erase hi, by dsimp [uOf]; rw [real_inner_smul_left, hrot90_orth, mul_zero]⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨i, Finset.ne_of_mem_erase hi, by
        dsimp [uOf]; rw [inner_neg_left, real_inner_smul_left, hrot90_orth, mul_zero, neg_zero]⟩
  have hU_of_orth : ∀ (i : Fin r), i ≠ i₀ → ∀ u : E2, ‖u‖ = 1 → ⟪u, π (v i)⟫ = 0 → u ∈ Uvert := by
    intro i hi u hu1 huo
    have hne : π (v i) ≠ 0 := hπ_ne i hi
    have h1 : u 0 * (π (v i)) 0 + u 1 * (π (v i)) 1 = 0 := by rwa [inner_E2] at huo
    have h2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := congrArg (fun x => x ^ 2) hu1; rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
    have h3 : (π (v i)) 0 ^ 2 + (π (v i)) 1 ^ 2 = ‖π (v i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_E2]; ring
    have hsq : (u 0 * (π (v i)) 1 - u 1 * (π (v i)) 0) ^ 2 = ‖π (v i)‖ ^ 2 := by nlinarith
    have hpm : u 0 * (π (v i)) 1 - u 1 * (π (v i)) 0 = ‖π (v i)‖ ∨
        u 0 * (π (v i)) 1 - u 1 * (π (v i)) 0 = -‖π (v i)‖ := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hn0 : ‖π (v i)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hmem_erase : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    rcases hpm with hp | hm
    · have heq : u = -uOf i := by
        ext k; fin_cases k
        · change u 0 = -(‖π (v i)‖⁻¹ * -(π (v i)) 1)
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * -(‖π (v i)‖⁻¹ * -(π (v i)) 1) = ‖π (v i)‖ * (π (v i)) 1 := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 0 * h1 + (π (v i)) 1 * hp
        · change u 1 = -(‖π (v i)‖⁻¹ * (π (v i)) 0)
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * -(‖π (v i)‖⁻¹ * (π (v i)) 0) = -(‖π (v i)‖ * (π (v i)) 0) := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 1 * h1 - (π (v i)) 0 * hp
      rw [heq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hmem_erase, rfl⟩)
    · have heq : u = uOf i := by
        ext k; fin_cases k
        · change u 0 = ‖π (v i)‖⁻¹ * -(π (v i)) 1
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * (‖π (v i)‖⁻¹ * -(π (v i)) 1) = -(‖π (v i)‖ * (π (v i)) 1) := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 0 * h1 + (π (v i)) 1 * hm
        · change u 1 = ‖π (v i)‖⁻¹ * (π (v i)) 0
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * (‖π (v i)‖⁻¹ * (π (v i)) 0) = ‖π (v i)‖ * (π (v i)) 0 := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 1 * h1 - (π (v i)) 0 * hm
      rw [heq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hmem_erase, rfl⟩)
  have hvert_normal : ∀ n ∈ normalSet v, ⟪n, v₀⟫ = 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ u ∈ Uvert, n = c • ι u := by
    intro n hn hnv₀
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hn
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hmem
    have hπn_ne : π (cross3 (v a) (v b)) ≠ 0 := by
      intro h0; apply hne
      have := hι_π_of_orth (cross3 (v a) (v b)) hnv₀
      rw [h0] at this; simpa [ι] using this.symm
    have hab : a ≠ b := by rintro rfl; exact hne (cross3_self _)
    have hex_ne : ∃ k : Fin r, k ≠ i₀ ∧ ⟪cross3 (v a) (v b), v k⟫ = 0 := by
      by_cases ha : a = i₀
      · exact ⟨b, fun hb => hab (ha.trans hb.symm), inner_cross3_right _ _⟩
      · exact ⟨a, ha, inner_cross3_left _ _⟩
    obtain ⟨k, hk, hko⟩ := hex_ne
    let c : ℝ := ‖π (cross3 (v a) (v b))‖
    have hc : 0 < c := norm_pos_iff.mpr hπn_ne
    let u : E2 := c⁻¹ • π (cross3 (v a) (v b))
    have hu1 : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      exact inv_mul_cancel₀ hc.ne'
    have huo : ⟪u, π (v k)⟫ = 0 := by
      dsimp [u]; rw [real_inner_smul_left, ← hι_inner, hι_π_of_orth _ hnv₀, hko, mul_zero]
    refine ⟨c, hc, u, hU_of_orth k hk u hu1 huo, ?_⟩
    rw [← hι_smul]
    have hcu : c • u = π (cross3 (v a) (v b)) := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [hcu, hι_π_of_orth _ hnv₀]
  let Ulo : Finset E2 := Uvert.filter (fun u => (toC u).arg ≤ 0)
  let s : ℕ := Ulo.card
  have hUlo_neg : ∀ u ∈ Uvert, (toC u).arg ≤ 0 ↔ 0 < (toC (-u)).arg := by
    intro u hu
    have hne : toC u ≠ 0 := toC_ne_zero (norm_ne_zero_iff.mp (by rw [hU_norm u hu]; norm_num))
    have htoCneg : toC (-u) = -(toC u) := by apply Complex.ext <;> simp [toC]
    rw [htoCneg]
    constructor
    · intro hle; rw [arg_neg_of_le_zero hne hle]; linarith [Complex.neg_pi_lt_arg (toC u)]
    · intro hpos; by_contra hgt; push Not at hgt; rw [arg_neg_of_pos hgt] at hpos
      linarith [Complex.arg_le_pi (toC u)]
  rintro ⟨f, hf_ne, hf_noncop⟩
  have hs_ge4 : 4 ≤ s := by
    let g : Fin 4 → E2 := fun a => if (toC (uOf (f a))).arg ≤ 0 then uOf (f a) else -uOf (f a)
    have hg_mem : ∀ a : Fin 4, g a ∈ Ulo := by
      intro a
      have hfa : f a ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hf_ne a, Finset.mem_univ _⟩
      have huU : uOf (f a) ∈ Uvert := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f a, hfa, rfl⟩)
      dsimp [g]; split_ifs with h
      · exact Finset.mem_filter.mpr ⟨huU, h⟩
      · exact Finset.mem_filter.mpr ⟨hU_neg _ huU,
          (hUlo_neg (-uOf (f a)) (hU_neg _ huU)).mpr (by simpa using lt_of_not_ge h)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab; by_contra hne
      have hga : ⟪g a, π (v (f a))⟫ = 0 := by
        dsimp [g]; split_ifs
        · dsimp [uOf]; rw [real_inner_smul_left, hrot90_orth, mul_zero]
        · dsimp [uOf]; rw [inner_neg_left, real_inner_smul_left, hrot90_orth, mul_zero, neg_zero]
      have hgb : ⟪g b, π (v (f b))⟫ = 0 := by
        dsimp [g]; split_ifs
        · dsimp [uOf]; rw [real_inner_smul_left, hrot90_orth, mul_zero]
        · dsimp [uOf]; rw [inner_neg_left, real_inner_smul_left, hrot90_orth, mul_zero, neg_zero]
      rw [← hab] at hgb
      have hga1 : ‖g a‖ = 1 := hU_norm _ (Finset.mem_filter.mp (hg_mem a)).1
      have hιg_ne : ι (g a) ≠ 0 := by
        intro h0; have := hι_norm (g a); rw [h0, norm_zero, hga1] at this; norm_num at this
      have hcr : cross3 (v i₀) (v (f a)) ≠ 0 := hv_nonpar i₀ (f a) (hf_ne a).symm
      obtain ⟨c, hc⟩ := collin_of_orth_cross3 hcr (hι_v₀ (g a)) (by rw [hι_inner]; exact hga)
      have hc0 : c ≠ 0 := by rintro rfl; exact hιg_ne (by simpa using hc)
      have hzb : ⟪ι (g a), v (f b)⟫ = 0 := by rw [hι_inner]; exact hgb
      rw [hc, real_inner_smul_left] at hzb
      exact hf_noncop a b hne ((mul_eq_zero.mp hzb).resolve_left hc0)
    have hcard : 4 = (Finset.univ.image g).card := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    have hsub : Finset.univ.image g ⊆ Ulo := by
      intro u hu; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu; exact hg_mem a
    have := Finset.card_le_card hsub; omega
  have hs_ge2 : 2 ≤ s := by omega
  have h2s_pos : 0 < 2 * s := by omega
  let alo : Finset ℝ := Ulo.image (fun u => (toC u).arg)
  have halo_card : alo.card = s := by
    apply Finset.card_image_of_injOn
    intro u₁ hu₁ u₂ hu₂ harg
    have h1 := dir_arg_of_norm_one (hU_norm u₁ (Finset.mem_filter.mp hu₁).1)
    have h2 := dir_arg_of_norm_one (hU_norm u₂ (Finset.mem_filter.mp hu₂).1)
    dsimp at harg; rw [← h1, ← h2, harg]
  let φlo : Fin s ↪o ℝ := alo.orderEmbOfFin halo_card
  have hφlo_mem : ∀ k : Fin s, φlo k ∈ Set.Ioc (-Real.pi) 0 := by
    intro k
    obtain ⟨u, hu, harg⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem alo halo_card k)
    rw [← harg]; exact ⟨Complex.neg_pi_lt_arg _, (Finset.mem_filter.mp hu).2⟩
  have hφlo_dir : ∀ k : Fin s, dir (φlo k) ∈ Ulo := by
    intro k
    obtain ⟨u, hu, harg⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem alo halo_card k)
    rw [← harg, dir_arg_of_norm_one (hU_norm u (Finset.mem_filter.mp hu).1)]; exact hu
  let φ : Fin (2 * s) → ℝ := fun j =>
    if h : j.1 < s then φlo ⟨j.1, h⟩ else φlo ⟨j.1 - s, by omega⟩ + Real.pi
  let un : Fin (2 * s) → E2 := fun j => dir (φ j)
  have hφ_mem : ∀ j, φ j ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro j; dsimp [φ]; split_ifs with h
    · have := hφlo_mem ⟨j.1, h⟩; exact ⟨this.1, le_trans this.2 Real.pi_pos.le⟩
    · have := hφlo_mem ⟨j.1 - s, by omega⟩; exact ⟨by linarith [this.1, Real.pi_pos], by linarith [this.2]⟩
  have hφ_strict : StrictMono φ := by
    intro a b hab; dsimp [φ]; split_ifs with ha hb hb
    · exact φlo.strictMono hab
    · linarith [(hφlo_mem ⟨a.1, ha⟩).2, (hφlo_mem ⟨b.1 - s, by omega⟩).1]
    · omega
    · linarith [φlo.strictMono (show (⟨a.1 - s, by omega⟩ : Fin s) < ⟨b.1 - s, by omega⟩ from
        by change a.1 - s < b.1 - s; omega)]
  have hφ_opp : ∀ j : Fin (2 * s),
      φ (cycOpp hs_ge2 j) = if j.1 < s then φ j + Real.pi else φ j - Real.pi := by
    intro ⟨j, hj⟩
    by_cases h : j < s
    · have ho : (cycOpp hs_ge2 ⟨j, hj⟩).1 = j + s := by rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
      simp only [φ, h, ↓reduceDIte, ↓reduceIte, ho, show ¬ j + s < s by omega, add_tsub_cancel_right]
    · have ho : (cycOpp hs_ge2 ⟨j, hj⟩).1 = j - s := by rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
      simp only [φ, h, ↓reduceDIte, ↓reduceIte, ho, show j - s < s by omega, add_sub_cancel_right]
  have hun_opp : ∀ j, un (cycOpp hs_ge2 j) = -un j := by
    intro j; dsimp [un]; rw [hφ_opp j]; split_ifs
    · exact dir_add_pi _
    · exact dir_sub_pi _
  have hun_mem : ∀ j, un j ∈ Uvert := by
    intro j; dsimp [un, φ]; split_ifs with h
    · exact (Finset.mem_filter.mp (hφlo_dir ⟨j.1, h⟩)).1
    · rw [dir_add_pi]; exact hU_neg _ (Finset.mem_filter.mp (hφlo_dir ⟨j.1 - s, by omega⟩)).1
  have hun_surj : ∀ u ∈ Uvert, ∃ j : Fin (2 * s), un j = u := by
    intro u hu
    by_cases hle : (toC u).arg ≤ 0
    · have hmem : (toC u).arg ∈ alo :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hle⟩, rfl⟩
      have hmem' : (toC u).arg ∈ (alo : Set ℝ) := hmem
      rw [← Finset.range_orderEmbOfFin alo halo_card] at hmem'
      obtain ⟨k, hk⟩ := hmem'
      refine ⟨⟨k.1, by omega⟩, ?_⟩
      change dir (if h : k.1 < s then φlo ⟨k.1, h⟩ else φlo ⟨k.1 - s, _⟩ + Real.pi) = u
      rw [dif_pos k.2, Fin.eta, hk]
      exact dir_arg_of_norm_one (hU_norm u hu)
    · have hneg_lo : -u ∈ Ulo := Finset.mem_filter.mpr
        ⟨hU_neg u hu, (hUlo_neg (-u) (hU_neg u hu)).mpr (by simpa using lt_of_not_ge hle)⟩
      have hmem : (toC (-u)).arg ∈ (alo : Set ℝ) := Finset.mem_image.mpr ⟨-u, hneg_lo, rfl⟩
      rw [← Finset.range_orderEmbOfFin alo halo_card] at hmem
      obtain ⟨k, hk⟩ := hmem
      refine ⟨⟨k.1 + s, by omega⟩, ?_⟩
      change dir (if h : k.1 + s < s then φlo ⟨k.1 + s, h⟩ else φlo ⟨k.1 + s - s, _⟩ + Real.pi) = u
      rw [dif_neg (by omega), show (⟨k.1 + s - s, by omega⟩ : Fin s) = k from by ext; dsimp only; omega, hk,
        dir_add_pi, dir_arg_of_norm_one (hU_norm (-u) (hU_neg u hu)), neg_neg]
  let θ : Fin (2 * s) → ℝ := fun j =>
    if j.1 = 0 then φ ⟨0, h2s_pos⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
    else φ j - φ (cycPrev hs_ge2 j)
  have hθ_pos : ∀ j, 0 < θ j := by
    intro j; dsimp [θ]; split_ifs with h0
    · linarith [(hφ_mem ⟨0, h2s_pos⟩).1, (hφ_mem ⟨2 * s - 1, by omega⟩).2]
    · have hlt : cycPrev hs_ge2 j < j := by
        change (cycPrev hs_ge2 j).1 < j.1; rw [cycPrev_val]; split_ifs; all_goals omega
      linarith [hφ_strict hlt]
  have hθ_lt_pi : ∀ j, θ j < Real.pi := by
    intro j; dsimp [θ]; split_ifs with h0
    · have hlast : φ ⟨2 * s - 1, by omega⟩ = φ ⟨s - 1, by omega⟩ + Real.pi := by
        have := hφ_opp ⟨s - 1, by omega⟩
        have ho : cycOpp hs_ge2 ⟨s - 1, by omega⟩ = ⟨2 * s - 1, by omega⟩ := by
          ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        rw [ho] at this; simpa [show s - 1 < s by omega] using this
      linarith [hφ_strict (show (⟨0, h2s_pos⟩ : Fin (2 * s)) < ⟨s - 1, by omega⟩ from by change 0 < s - 1; omega)]
    · by_cases hjs : j.1 < s
      · have h1 := (hφ_mem (cycPrev hs_ge2 j)).1
        have h2 : φ j ≤ 0 := by dsimp [φ]; simp only [hjs, ↓reduceDIte]; exact (hφlo_mem ⟨j.1, hjs⟩).2
        linarith
      · by_cases hjeq : j.1 = s
        · have hp : cycPrev hs_ge2 j = ⟨s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
          have hj_eq : j = cycOpp hs_ge2 ⟨0, h2s_pos⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
          have hφj : φ j = φ ⟨0, h2s_pos⟩ + Real.pi := by rw [hj_eq, hφ_opp]; simp only [show 0 < s by omega, ↓reduceIte]
          rw [hp, hφj]
          linarith [hφ_strict (show (⟨0, h2s_pos⟩ : Fin (2 * s)) < ⟨s - 1, by omega⟩ from by change 0 < s - 1; omega)]
        · have hp : cycPrev hs_ge2 j = ⟨j.1 - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
          rw [hp]; dsimp [φ]
          simp only [show ¬ j.1 < s by omega, show ¬ j.1 - 1 < s by omega, ↓reduceDIte]
          linarith [(hφlo_mem ⟨j.1 - 1 - s, by omega⟩).1, (hφlo_mem ⟨j.1 - s, by omega⟩).2]
  have hθ_opp : ∀ j, θ (cycOpp hs_ge2 j) = θ j := by
    intro ⟨j, hj⟩
    by_cases h0 : j = 0
    · subst h0
      have ho : cycOpp hs_ge2 ⟨0, hj⟩ = ⟨s, by omega⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
      have hpo : cycPrev hs_ge2 ⟨s, by omega⟩ = ⟨s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
      have hlast : φ ⟨2 * s - 1, by omega⟩ = φ ⟨s - 1, by omega⟩ + Real.pi := by
        have := hφ_opp ⟨s - 1, by omega⟩
        have h' : cycOpp hs_ge2 ⟨s - 1, by omega⟩ = ⟨2 * s - 1, by omega⟩ := by
          ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        rw [h'] at this; simpa [show s - 1 < s by omega] using this
      have hs_val : φ ⟨s, by omega⟩ = φ ⟨0, hj⟩ + Real.pi := by
        have := hφ_opp ⟨0, hj⟩; rw [ho] at this; simpa [show 0 < s by omega] using this
      dsimp [θ]; simp only [ho, show s ≠ 0 by omega, ↓reduceIte, hpo, hs_val, hlast]; ring
    · by_cases hjs : j = s
      · subst hjs
        have ho : cycOpp hs_ge2 ⟨s, hj⟩ = ⟨0, h2s_pos⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        have hp : cycPrev hs_ge2 ⟨s, hj⟩ = ⟨s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
        have hlast : φ ⟨2 * s - 1, by omega⟩ = φ ⟨s - 1, by omega⟩ + Real.pi := by
          have := hφ_opp ⟨s - 1, by omega⟩
          have h' : cycOpp hs_ge2 ⟨s - 1, by omega⟩ = ⟨2 * s - 1, by omega⟩ := by
            ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
          rw [h'] at this; simpa [show s - 1 < s by omega] using this
        have hs_val : φ ⟨s, hj⟩ = φ ⟨0, h2s_pos⟩ + Real.pi := by
          have := hφ_opp ⟨0, h2s_pos⟩
          have h' : cycOpp hs_ge2 ⟨0, h2s_pos⟩ = ⟨s, hj⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
          rw [h'] at this; simpa [show 0 < s by omega] using this
        dsimp [θ]; simp only [ho, ↓reduceIte, show s ≠ 0 by omega, hp, hs_val, hlast]; ring
      · have hone : (cycOpp hs_ge2 ⟨j, hj⟩).1 ≠ 0 := by rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        have hprev_lt : (cycPrev hs_ge2 ⟨j, hj⟩).1 < s ↔ j < s := by rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
        dsimp [θ]; simp only [hone, h0, ↓reduceIte, ← cycOpp_cycPrev, hφ_opp, hprev_lt]
        split_ifs <;> ring
  have hθ_sum : ∑ j : Fin (2 * s), θ j = 2 * Real.pi := sum_cyc_theta hs_ge2 φ
  have hdir_prev : ∀ k, dir (φ k - θ k) = un (cycPrev hs_ge2 k) := by
    intro k; dsimp [θ, un]; split_ifs with h0
    · have hk0 : k = ⟨0, h2s_pos⟩ := by ext; exact h0
      have hp0 : cycPrev hs_ge2 k = ⟨2 * s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
      rw [hp0, hk0]
      have : φ ⟨0, h2s_pos⟩ - (φ ⟨0, h2s_pos⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩) +
          2 * Real.pi = φ ⟨2 * s - 1, by omega⟩ := by ring
      rw [← dir_add_two_pi, this]
    · simp
  have hdir_next : ∀ k, dir (φ k + θ (cycNext hs_ge2 k)) = un (cycNext hs_ge2 k) := by
    intro k
    have hdiff : φ (cycNext hs_ge2 k) - θ (cycNext hs_ge2 k) = φ k ∨
        φ (cycNext hs_ge2 k) - θ (cycNext hs_ge2 k) = φ k - 2 * Real.pi := by
      dsimp [θ]; split_ifs with h0
      · have hnk : cycNext hs_ge2 k = ⟨0, h2s_pos⟩ := by ext; exact h0
        have hk : k = ⟨2 * s - 1, by omega⟩ := by
          have := cycPrev_cycNext hs_ge2 k; rw [hnk] at this
          rw [← this]; ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
        rw [hnk, hk]; right; ring
      · rw [cycPrev_cycNext]; left; ring
    rcases hdiff with h | h
    · dsimp [un]; congr 1; linarith
    · dsimp [un]; have : φ k + θ (cycNext hs_ge2 k) = φ (cycNext hs_ge2 k) + 2 * Real.pi := by linarith
      rw [this, dir_add_two_pi]
  have hcos_prev : ∀ k ψ, Real.cos (ψ - φ (cycPrev hs_ge2 k)) = Real.cos (ψ - (φ k - θ k)) := by
    intro k ψ; rw [← inner_dir_dir, ← inner_dir_dir, hdir_prev]
  have hcos_next : ∀ k ψ, Real.cos (ψ - φ (cycNext hs_ge2 k)) = Real.cos (ψ - (φ k + θ (cycNext hs_ge2 k))) := by
    intro k ψ; rw [← inner_dir_dir, ← inner_dir_dir, hdir_next]
  have hcos_opp : ∀ k ψ, Real.cos (ψ - φ (cycOpp hs_ge2 k)) = -Real.cos (ψ - φ k) := by
    intro k ψ; rw [← inner_dir_dir, ← inner_dir_dir]; change ⟪un (cycOpp hs_ge2 k), dir ψ⟫ = -⟪un k, dir ψ⟫
    rw [hun_opp, inner_neg_left]
  -- Apply `edge_triple_ge_pi` at every vertical edge `j`
  have htriple : ∀ j : Fin (2 * s), Real.pi ≤ θ (cycPrev hs_ge2 j) + θ j + θ (cycNext hs_ge2 j) :=
    fun j => edge_triple_ge_pi hs_ge2 hspan hcov hpack hι_inner hι_v₀ hι_norm hπ_ι hπ_ne
      hU_orth hU_of_orth hvert_normal hφ_mem hφ_strict hφ_opp hun_mem hun_surj
      (fun k => rfl) hθ_pos hθ_lt_pi hθ_opp hdir_prev hdir_next hcos_prev hcos_next hcos_opp j
  have hsum3 : (2 * s : ℝ) * Real.pi ≤ 3 * ∑ j : Fin (2 * s), θ j := by
    have h1 : ∑ j : Fin (2 * s), Real.pi ≤
        ∑ j : Fin (2 * s), (θ (cycPrev hs_ge2 j) + θ j + θ (cycNext hs_ge2 j)) :=
      Finset.sum_le_sum fun j _ => htriple j
    have hprev_sum : ∑ j : Fin (2 * s), θ (cycPrev hs_ge2 j) = ∑ j : Fin (2 * s), θ j :=
      Fintype.sum_equiv ⟨cycPrev hs_ge2, cycNext hs_ge2, cycNext_cycPrev hs_ge2, cycPrev_cycNext hs_ge2⟩ _ _ fun _ => rfl
    have hnext_sum : ∑ j : Fin (2 * s), θ (cycNext hs_ge2 j) = ∑ j : Fin (2 * s), θ j :=
      Fintype.sum_equiv ⟨cycNext hs_ge2, cycPrev hs_ge2, cycPrev_cycNext hs_ge2, cycNext_cycPrev hs_ge2⟩ _ _ fun _ => rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, hprev_sum, hnext_sum] at h1
    push_cast at h1 ⊢
    linarith
  rw [hθ_sum] at hsum3
  have hs_le3 : (2 * s : ℝ) ≤ 6 := by nlinarith [Real.pi_pos]
  have hs_nat : 2 * s ≤ 6 := by exact_mod_cast (show (2 * s : ℝ) ≤ ((6 : ℕ) : ℝ) by simpa using hs_le3)
  omega


/-! ### Section 4: Projective classification (`r ≤ 6`) and `K4` unimodular scaling -/

/-- The 6-vector `K4` incidence matrix in `ℤ³`, whose every `3 × 3` minor is in `{-1, 0, 1}`. -/
def K4 (i : Fin 6) (k : Fin 3) : ℤ :=
  match i.1, k.1 with
  | 0, 0 => 1 | 0, 1 => 0  | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 0
  | 4, 0 => 1 | 4, 1 => 0  | 4, 2 => -1
  | 5, 0 => 0 | 5, 1 => 1  | 5, 2 => -1
  | _, _ => 0

/-- Explicit `3 × 3` integer determinant for three rows of `K4`. -/
def det3Z_K4 (a b c : Fin 6) : ℤ :=
  K4 a 0 * (K4 b 1 * K4 c 2 - K4 b 2 * K4 c 1) -
  K4 a 1 * (K4 b 0 * K4 c 2 - K4 b 2 * K4 c 0) +
  K4 a 2 * (K4 b 0 * K4 c 1 - K4 b 1 * K4 c 0)

lemma K4_det3Z_mem : ∀ a b c : Fin 6,
    det3Z_K4 a b c = -1 ∨ det3Z_K4 a b c = 0 ∨ det3Z_K4 a b c = 1 := by
  decide

lemma K4_sum_val (B : Basis (Fin 3) ℝ E3) (k : Fin 6) (s : ℤ) :
    ∑ j : Fin 3, ((s * K4 k j : ℤ) : ℝ) • B j =
      match k with
      | 0 => (s : ℝ) • B 0
      | 1 => (s : ℝ) • B 1
      | 2 => (s : ℝ) • B 2
      | 3 => (s : ℝ) • (B 0 - B 1)
      | 4 => (s : ℝ) • (B 0 - B 2)
      | 5 => (s : ℝ) • (B 1 - B 2) := by
  fin_cases k <;> (rw [Fin.sum_univ_three]; simp [K4, sub_eq_add_neg, smul_add])

lemma inner_cross3_cyc (x y z : E3) : ⟪cross3 x y, z⟫ = ⟪cross3 y z, x⟫ := by
  rw [inner_E3, inner_E3]
  change (x 1 * y 2 - x 2 * y 1) * z 0 + (x 2 * y 0 - x 0 * y 2) * z 1 +
      (x 0 * y 1 - x 1 * y 0) * z 2 =
    (y 1 * z 2 - y 2 * z 1) * x 0 + (y 2 * z 0 - y 0 * z 2) * x 1 +
      (y 0 * z 1 - y 1 * z 0) * x 2
  ring

lemma inner_cross3_swap (x y z : E3) : ⟪cross3 x y, z⟫ = -⟪cross3 y x, z⟫ := by
  rw [cross3_antisymm, inner_neg_left]

lemma basis_of_not_cop {x y z : E3} (h : ⟪cross3 x y, z⟫ ≠ 0) :
    ∃ B : Basis (Fin 3) ℝ E3, B 0 = x ∧ B 1 = y ∧ B 2 = z := by
  have hli : LinearIndependent ℝ ![x, y, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hc
    have hc2 : c 2 = 0 := by
      have h0 := congrArg (fun w => ⟪cross3 x y, w⟫) hc
      rw [inner_zero_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_cross3_left, inner_cross3_right] at h0
      have : c 2 * ⟪cross3 x y, z⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun w => ⟪cross3 y z, w⟫) hc
      rw [inner_zero_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_cross3_left, inner_cross3_right, ← inner_cross3_cyc] at h0
      have : c 0 * ⟪cross3 x y, z⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h
    have hc1 : c 1 = 0 := by
      have h0 := congrArg (fun w => ⟪cross3 z x, w⟫) hc
      rw [inner_zero_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_cross3_left, inner_cross3_right, ← inner_cross3_cyc, ← inner_cross3_cyc] at h0
      have : c 1 * ⟪cross3 x y, z⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h
    intro i; fin_cases i <;> assumption
  let B : Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E3])
  exact ⟨B, by simp [B], by simp [B], by simp [B]⟩

lemma basis_smul (B : Basis (Fin 3) ℝ E3) (c : Fin 3 → ℝ) (hc : ∀ i, c i ≠ 0) :
    ∃ B' : Basis (Fin 3) ℝ E3, ∀ i, B' i = c i • B i :=
  ⟨B.unitsSMul (fun i => Units.mk0 (c i) (hc i)), fun i => by simp [Basis.unitsSMul]⟩

lemma basis_K4_4b (B : Basis (Fin 3) ℝ E3) :
    ∃ B' : Basis (Fin 3) ℝ E3, B' 0 = B 0 + B 1 + B 2 ∧ B' 1 = B 1 + B 2 ∧ B' 2 = B 2 := by
  have hli : LinearIndependent ℝ ![B 0 + B 1 + B 2, B 1 + B 2, B 2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hc
    have h0 := congrArg (fun w => B.repr w 0) hc
    have h1 := congrArg (fun w => B.repr w 1) hc
    have h2 := congrArg (fun w => B.repr w 2) hc
    simp at h0 h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  let B' : Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E3])
  exact ⟨B', by simp [B'], by simp [B'], by simp [B']⟩

/-- Any embedding of scaled generators into `± K4` yields unimodularity for all bases. -/
lemma unimodular_of_K4_embed {r : ℕ} {v : Fin r → E3}
    (B : Basis (Fin 3) ℝ E3) (α : Fin r → ℝ) (idx : Fin r → Fin 6) (sgn : Fin r → ℤ)
    (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hrep : ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k) :
    ∀ (I : Fin 3 → Fin r) (b : Basis (Fin 3) ℝ E3),
      (∀ j, b j = (α (I j))⁻¹ • v (I j)) →
      ∀ i j, ∃ n : ℤ, b.repr ((α i)⁻¹ • v i) j = n := by
  intro I b hb i
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun k j => sgn (I j) * K4 (idx (I j)) k)
  let Mr : Matrix (Fin 3) (Fin 3) ℝ := M.map (Int.castRingHom ℝ)
  have hMdet_mem : M.det = -1 ∨ M.det = 0 ∨ M.det = 1 := by
    have hdet : M.det = (sgn (I 0) * sgn (I 1) * sgn (I 2)) *
        det3Z_K4 (idx (I 0)) (idx (I 1)) (idx (I 2)) := by
      rw [Matrix.det_fin_three]
      dsimp [M, det3Z_K4]
      ring
    rw [hdet]
    have hk := K4_det3Z_mem (idx (I 0)) (idx (I 1)) (idx (I 2))
    rcases hsgn (I 0) with h0 | h0 <;> rcases hsgn (I 1) with h1 | h1 <;>
      rcases hsgn (I 2) with h2 | h2 <;> rcases hk with hd | hd | hd <;>
      simp [h0, h1, h2, hd]
  have hB_repr_sum : ∀ (f : Fin 3 → ℝ) (k : Fin 3),
      B.repr (∑ x : Fin 3, f x • B x) k = f k := by
    intro f k
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun j k => b.repr (B k) j)
  have hMN : Mr * N = 1 := by
    ext k1 k2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : B k2 = ∑ j : Fin 3, b.repr (B k2) j • b j := (b.sum_repr (B k2)).symm
    have hcoord := congrArg (fun w => B.repr w k1) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at hcoord
    rw [show (if k1 = k2 then (1 : ℝ) else 0) = if k2 = k1 then 1 else 0 by simp [eq_comm], hcoord]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : B.repr (b j) k1 = Mr k1 j := by
      rw [hb j, hrep (I j), hB_repr_sum]
      rfl
    rw [hbj, mul_comm]; rfl
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    have hMr0 : Mr.det = 0 := by
      have : Mr.det = ((M.det : ℤ) : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) M).symm
      rw [this, h0]; simp
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, hMr0, zero_mul, Matrix.det_one] at h1
    norm_num at h1
  have hMdet_unit : M.det = 1 ∨ M.det = -1 := by
    rcases hMdet_mem with h | h | h
    · exact Or.inr h
    · exact absurd h hMdet_ne
    · exact Or.inl h
  let c : Fin 3 → ℝ := fun j => b.repr ((α i)⁻¹ • v i) j
  let y : Fin 3 → ℤ := fun k => sgn i * K4 (idx i) k
  have hMc : ∀ k : Fin 3, ∑ j : Fin 3, (M k j : ℝ) * c j = (y k : ℝ) := by
    intro k
    have hsum : (α i)⁻¹ • v i = ∑ j : Fin 3, c j • b j := (b.sum_repr _).symm
    have h1 := congrArg (fun w => B.repr w k) hsum
    have h2 : B.repr ((α i)⁻¹ • v i) k = (y k : ℝ) := by
      rw [hrep i, hB_repr_sum]
    rw [h2] at h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : B.repr (b j) k = (M k j : ℝ) := by
      rw [hb j, hrep (I j), hB_repr_sum]; rfl
    rw [hbj, mul_comm]
  have hadj := Matrix.adjugate_mul M
  intro j0
  refine ⟨M.det * ∑ k : Fin 3, M.adjugate j0 k * y k, ?_⟩
  have hprod : ((M.det : ℤ) : ℝ) * c j0 = ((∑ k : Fin 3, M.adjugate j0 k * y k : ℤ) : ℝ) := by
    have hsum_eq : ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (y k : ℝ) =
        ∑ j : Fin 3, (∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ)) * c j := by
      calc ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (y k : ℝ)
          = ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (∑ j : Fin 3, (M k j : ℝ) * c j) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hMc k]
        _ = ∑ k : Fin 3, ∑ j : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ) * c j := by
            refine Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 3, ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ) * c j :=
            Finset.sum_comm
        _ = ∑ j : Fin 3, (∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ)) * c j := by
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    have hdiag : ∀ j : Fin 3,
        ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ) = if j0 = j then (M.det : ℝ) else 0 := by
      intro j
      have hent := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A j0 j) hadj
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hent
      have hent' := congrArg (Int.cast (R := ℝ)) hent
      simp only [Int.cast_sum, Int.cast_mul, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Int.cast_ite, Int.cast_zero] at hent'
      exact hent'
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum_eq
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    exact hsum_eq.symm
  rw [Int.cast_mul]
  change c j0 = ((M.det : ℤ) : ℝ) * ((∑ k : Fin 3, M.adjugate j0 k * y k : ℤ) : ℝ)
  rcases hMdet_unit with h1 | h1
  · rw [h1] at hprod ⊢; simp at hprod ⊢; exact hprod
  · rw [h1] at hprod ⊢; simp at hprod ⊢; linarith

/-- Helper: write a vector in terms of a positive scale and sign `±1` times a target vector. -/
lemma scale_sign_of_nonzero {c : ℝ} (hc : c ≠ 0) (w : E3) :
    ∃ (α : ℝ) (s : ℤ), 0 < α ∧ (s = 1 ∨ s = -1) ∧ α⁻¹ • (c • w) = (s : ℝ) • w := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · refine ⟨-c, -1, by linarith, Or.inr rfl, ?_⟩
    rw [smul_smul]; congr 1
    have : (-c)⁻¹ * c = -1 := by field_simp [hc]
    simpa using this
  · refine ⟨c, 1, hpos, Or.inl rfl, ?_⟩
    rw [smul_smul]; congr 1
    have : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
    simpa using this

/-- Coplanarity predicate for three indexed vectors in `ℝ³`. -/
def cop {r : ℕ} (v : Fin r → E3) (a b c : Fin r) : Prop :=
  ⟪cross3 (v a) (v b), v c⟫ = 0

lemma cop_sym12 {r : ℕ} {v : Fin r → E3} {a b c : Fin r} (h : cop v a b c) : cop v b a c := by
  dsimp [cop] at h ⊢; rw [inner_cross3_swap]; linarith

lemma cop_cyc {r : ℕ} {v : Fin r → E3} {a b c : Fin r} (h : cop v a b c) : cop v b c a := by
  dsimp [cop] at h ⊢; rw [← inner_cross3_cyc]; exact h

lemma cop_sym23 {r : ℕ} {v : Fin r → E3} {a b c : Fin r} (h : cop v a b c) : cop v a c b :=
  cop_cyc (cop_sym12 h)

lemma cop_self_right {r : ℕ} {v : Fin r → E3} (a b : Fin r) : cop v a b b := by
  dsimp [cop]; rw [inner_cross3_right]

lemma cop_self_13 {r : ℕ} {v : Fin r → E3} (a b : Fin r) : cop v a b a := by
  dsimp [cop]; rw [inner_cross3_left]

lemma cop_self_12 {r : ℕ} {v : Fin r → E3} (a b : Fin r) : cop v a a b := by
  dsimp [cop]; rw [cross3_self, inner_zero_left]

lemma cop_iff_span {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    {a b c : Fin r} (hab : a ≠ b) :
    cop v a b c ↔ v c ∈ Submodule.span ℝ ({v a, v b} : Set E3) := by
  rw [show cop v a b c ↔ ⟪cross3 (v a) (v b), v c⟫ = 0 from Iff.rfl,
    inner_cross3_eq_zero_iff (hv_nonpar a b hab), Submodule.mem_span_pair]
  simp only [eq_comm]

lemma finrank_span_pair_of_cross3_ne {x y : E3} (hxy : cross3 x y ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E3)) = 2 := by
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf; rw [Fin.sum_univ_two] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have hne_y : y ≠ 0 := by rintro rfl; exact hxy (by ext i; fin_cases i <;> simp [cross3])
    have hfx : f 0 = 0 := by
      by_contra h0
      have hx_eq : x = (-f 1 / f 0) • y := by
        have : f 0 • x = (-f 1) • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hf
        calc x = (f 0)⁻¹ • (f 0 • x) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (f 0)⁻¹ • ((-f 1) • y) := by rw [this]
          _ = (-f 1 / f 0) • y := by rw [smul_smul]; congr 1; ring
      exact hxy (by rw [cross3_antisymm, neg_eq_zero]; exact (cross3_eq_zero_iff hne_y).mpr ⟨_, hx_eq⟩)
    have hfy : f 1 = 0 := by
      rw [hfx, zero_smul, zero_add] at hf
      exact (smul_eq_zero.mp hf).resolve_right hne_y
    intro i; fin_cases i <;> assumption
  have hrg : Set.range ![x, y] = {x, y} := by ext w; simp [or_comm]
  rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin]

lemma cop_trans {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    {p a b c : Fin r} (hpa : p ≠ a) (hpb : p ≠ b)
    (hab : cop v p a b) (hac : cop v p a c) : cop v p b c := by
  have hspa : Submodule.span ℝ ({v p, v b} : Set E3) = Submodule.span ℝ ({v p, v a} : Set E3) := by
    have hle : Submodule.span ℝ ({v p, v b} : Set E3) ≤ Submodule.span ℝ ({v p, v a} : Set E3) := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact (cop_iff_span hv_nonpar hpa).mp hab
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_pair_of_cross3_ne (hv_nonpar p b hpb),
              finrank_span_pair_of_cross3_ne (hv_nonpar p a hpa)])
  rw [cop_iff_span hv_nonpar hpb, hspa]
  exact (cop_iff_span hv_nonpar hpa).mp hac

lemma exists_off_plane {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    {a b : Fin r} (hab : a ≠ b) : ∃ e : Fin r, ¬ cop v a b e := by
  classical
  by_contra hall; push Not at hall
  have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ ({v a, v b} : Set E3) := by
    rw [Submodule.span_le]
    rintro - ⟨e, rfl⟩
    exact (cop_iff_span hv_nonpar hab).mp (hall e)
  rw [hspan] at hle
  have h3 : Module.finrank ℝ E3 ≤ Module.finrank ℝ (Submodule.span ℝ ({v a, v b} : Set E3)) := by
    have := Submodule.finrank_mono hle
    rwa [finrank_top] at this
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({v a, v b} : Set E3)) = 2 :=
    finrank_span_pair_of_cross3_ne (hv_nonpar a b hab)
  have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
  omega

lemma no_four_coplanar {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {a b c d : Fin r} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hc : cop v a b c) (hd : cop v a b d) : False := by
  classical
  obtain ⟨e, he⟩ := exists_off_plane hv_nonpar hspan hab
  have hne_e : ∀ x ∈ ({a, b, c, d} : Finset (Fin r)), x ≠ e := by
    intro x hx hxe
    rw [hxe] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · rw [h] at he; exact he (cop_self_13 a b)
    · rw [h] at he; exact he (cop_self_right a b)
    · rw [h] at he; exact he hc
    · rw [h] at he; exact he hd
  have hspan_pair : ∀ x ∈ ({a, b, c, d} : Finset (Fin r)),
      ∀ y ∈ ({a, b, c, d} : Finset (Fin r)), x ≠ y → ¬ cop v e x y := by
    intro x hx y hy hxy hcop
    have hxin : v x ∈ Submodule.span ℝ ({v a, v b} : Set E3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact (cop_iff_span hv_nonpar hab).mp hc
      · exact (cop_iff_span hv_nonpar hab).mp hd
    have hyin : v y ∈ Submodule.span ℝ ({v a, v b} : Set E3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact (cop_iff_span hv_nonpar hab).mp hc
      · exact (cop_iff_span hv_nonpar hab).mp hd
    have he_in : v e ∈ Submodule.span ℝ ({v x, v y} : Set E3) :=
      (cop_iff_span hv_nonpar hxy).mp (cop_cyc hcop)
    have hsub : Submodule.span ℝ ({v x, v y} : Set E3) ≤ Submodule.span ℝ ({v a, v b} : Set E3) := by
      rw [Submodule.span_le]; rintro w (rfl | rfl) <;> assumption
    exact he ((cop_iff_span hv_nonpar hab).mpr (hsub he_in))
  let f : Fin 4 → Fin r := ![a, b, c, d]
  have hf_mem : ∀ k : Fin 4, f k ∈ ({a, b, c, d} : Finset (Fin r)) := by
    intro k; fin_cases k <;> simp [f]
  have hf_inj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first | exact hab hij | exact hac hij | exact had hij | exact hbc hij | exact hbd hij |
        exact hcd hij | exact hab hij.symm | exact hac hij.symm | exact had hij.symm |
        exact hbc hij.symm | exact hbd hij.symm | exact hcd hij.symm
  exact hbelt e ⟨f, fun k => hne_e (f k) (hf_mem k),
    fun i j hij => hspan_pair (f i) (hf_mem i) (f j) (hf_mem j) (fun heq => hij (hf_inj heq))⟩

lemma card_ge_three_of_span {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) : 3 ≤ r := by
  classical
  by_contra hlt
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ r := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range v))
        ≤ (Set.range v).toFinset.card := by simpa using finrank_span_le_card (Set.range v)
      _ ≤ r := by
        have : (Set.range v).toFinset = Finset.univ.image v := by ext; simp
        rw [this]; exact Finset.card_image_le.trans (by simp)
  rw [hspan, finrank_top] at hle
  have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  omega

lemma four_has_cop_pair {r : ℕ} {v : Fin r → E3}
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p a b c d : Fin r} (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c) (hpd : p ≠ d) :
    cop v p a b ∨ cop v p a c ∨ cop v p a d ∨ cop v p b c ∨ cop v p b d ∨ cop v p c d := by
  by_contra hnone; push Not at hnone
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnone
  let f : Fin 4 → Fin r := ![a, b, c, d]
  refine hbelt p ⟨f, fun k => by fin_cases k <;> simp [f, hpa.symm, hpb.symm, hpc.symm, hpd.symm], ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  · exact h1
  · exact h2
  · exact h3
  · exact fun h => h1 (cop_sym23 h)
  · exact h4
  · exact h5
  · exact fun h => h2 (cop_sym23 h)
  · exact fun h => h4 (cop_sym23 h)
  · exact h6
  · exact fun h => h3 (cop_sym23 h)
  · exact fun h => h5 (cop_sym23 h)
  · exact fun h => h6 (cop_sym23 h)

lemma not_on_line_of_cop {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    {p0 x a b : Fin r} (hab : a ≠ b) (hpa : p0 ≠ a)
    (hcop_ab : cop v p0 a b) (hnc_ax : ¬ cop v p0 a x) : ¬ cop v x a b := by
  intro hxab
  have hxin : v x ∈ Submodule.span ℝ ({v a, v b} : Set E3) :=
    (cop_iff_span hv_nonpar hab).mp (cop_cyc hxab)
  have hsub : Submodule.span ℝ ({v a, v b} : Set E3) ≤ Submodule.span ℝ ({v p0, v a} : Set E3) := by
    rw [Submodule.span_le]; rintro w (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact (cop_iff_span hv_nonpar hpa).mp hcop_ab
  exact hnc_ax ((cop_iff_span hv_nonpar hpa).mpr (hsub hxin))

/-- Fano plane impossibility in `ℝ³`: seven vectors forming a Fano configuration cannot exist. -/
lemma fano_contradiction {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p0 p1 q1 p2 q2 r3 s3 : Fin r}
    (hp0p1 : p0 ≠ p1) (hp0q1 : p0 ≠ q1) (hp0p2 : p0 ≠ p2) (_hp0q2 : p0 ≠ q2)
    (hp0r3 : p0 ≠ r3) (hp0s3 : p0 ≠ s3)
    (hq1_ne : q1 ≠ p1) (hq2_ne : q2 ≠ p2) (hr3s3 : r3 ≠ s3)
    (hcop1 : cop v p0 p1 q1) (hcop2 : cop v p0 p2 q2) (hcop3 : cop v p0 r3 s3)
    (hnc12 : ¬ cop v p0 p1 p2) (hnc_p1_q2 : ¬ cop v p0 p1 q2)
    (hnc_q1_p2 : ¬ cop v p0 q1 p2) (hnc_q1_q2 : ¬ cop v p0 q1 q2)
    (hnc1r : ¬ cop v p0 p1 r3) (hnc1s : ¬ cop v p0 p1 s3)
    (hnc2r : ¬ cop v p0 p2 r3) (hnc2s : ¬ cop v p0 p2 s3)
    (hncq1r : ¬ cop v p0 q1 r3) (hncq1s : ¬ cop v p0 q1 s3)
    (hncq2r : ¬ cop v p0 q2 r3) (hncq2s : ¬ cop v p0 q2 s3)
    (hp1p2r3 : cop v p1 p2 r3) : False := by
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hp1p2 : p1 ≠ p2 := hne_nc hnc12
  have hp1_q2_s3 : cop v p1 q2 s3 := by
    have h := four_has_cop_pair hbelt hp0p1.symm (hne_nc hnc_p1_q2) (hne_nc hnc1r) (hne_nc hnc1s)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc_p1_q2
    · exact absurd (cop_sym12 h) hnc1r
    · exact absurd (cop_sym12 h) hnc1s
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt hp1p2 (hne_nc hnc1r) (hne_nc hnc_p1_q2)
          (hne_nc hnc2r) hq2_ne.symm (hne_nc hncq2r).symm hp1p2r3
          (cop_trans hv_nonpar (hne_nc hnc1r) hp1p2 (cop_sym23 hp1p2r3) (cop_sym23 hc)))
    · exact h
    · exact absurd h (not_on_line_of_cop hv_nonpar hr3s3 hp0r3 hcop3 (fun hc => hnc1r (cop_sym23 hc)))
  have hq1_p2_s3 : cop v q1 p2 s3 := by
    have h := four_has_cop_pair hbelt hp0q1.symm (hne_nc hnc_q1_p2) (hne_nc hncq1r) (hne_nc hncq1s)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc_q1_p2
    · exact absurd (cop_sym12 h) hncq1r
    · exact absurd (cop_sym12 h) hncq1s
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt (hne_nc hnc2r) hp1p2.symm (hne_nc hnc_q1_p2).symm
          (hne_nc hnc1r).symm (hne_nc hncq1r).symm hq1_ne.symm
          (cop_cyc hp1p2r3) (cop_cyc hc))
    · exact h
    · exact absurd h (not_on_line_of_cop hv_nonpar hr3s3 hp0r3 hcop3 (fun hc => hncq1r (cop_sym23 hc)))
  have hq1_q2_r3 : cop v q1 q2 r3 := by
    have h := four_has_cop_pair hbelt hp0q1.symm (hne_nc hnc_q1_q2) (hne_nc hncq1r) (hne_nc hncq1s)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc_q1_q2
    · exact absurd (cop_sym12 h) hncq1r
    · exact absurd (cop_sym12 h) hncq1s
    · exact h
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt (hne_nc hncq2s) (hne_nc hnc_p1_q2).symm
          (hne_nc hnc_q1_q2).symm (hne_nc hnc1s).symm (hne_nc hncq1s).symm hq1_ne.symm
          (cop_cyc hp1_q2_s3) (cop_cyc hc))
    · exact absurd h (not_on_line_of_cop hv_nonpar hr3s3 hp0r3 hcop3 (fun hc => hncq1r (cop_sym23 hc)))
  obtain ⟨B, hB0, hB1, hB2⟩ := basis_of_not_cop hnc12
  let c0 := B.repr (v s3) 0
  let c1 := B.repr (v s3) 1
  let c2 := B.repr (v s3) 2
  have hs3_eq : v s3 = c0 • v p0 + c1 • v p1 + c2 • v p2 := by
    have := (B.sum_repr (v s3)).symm
    rw [Fin.sum_univ_three, hB0, hB1, hB2] at this
    simpa [c0, c1, c2, add_assoc] using this
  have hc0_ne : c0 ≠ 0 := by
    intro hc0; apply (no_four_coplanar hv_nonpar hspan hbelt hp1p2 (hne_nc hnc1r) (hne_nc hnc1s)
      (hne_nc hnc2r) (hne_nc hnc2s) hr3s3 hp1p2r3)
    rw [cop_iff_span hv_nonpar hp1p2, hs3_eq, hc0, zero_smul, zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hc1_ne : c1 ≠ 0 := by
    intro hc1; apply hnc2s
    rw [cop_iff_span hv_nonpar hp0p2, hs3_eq, hc1, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hc2_ne : c2 ≠ 0 := by
    intro hc2; apply hnc1s
    rw [cop_iff_span hv_nonpar hp0p1, hs3_eq, hc2, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  obtain ⟨E, hE⟩ := basis_smul B ![c0, c1, c2] (fun k => by fin_cases k <;> assumption)
  have hE0 : E 0 = c0 • v p0 := by simpa [hB0] using hE 0
  have hE1 : E 1 = c1 • v p1 := by simpa [hB1] using hE 1
  have hE2 : E 2 = c2 • v p2 := by simpa [hB2] using hE 2
  have hs3E : v s3 = E 0 + E 1 + E 2 := by rw [hE0, hE1, hE2]; exact hs3_eq
  have hq1E : ∃ t1 : ℝ, t1 ≠ 0 ∧ v q1 = t1 • (E 0 + E 1) := by
    obtain ⟨a1, b1, h1⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p1 hp0p1)).mp hcop1
    obtain ⟨a2, b2, h2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p2 s3 (hne_nc hnc2s))).mp
      (cop_cyc hq1_p2_s3)
    have h1' : v q1 = (a1 / c0) • E 0 + (b1 / c1) • E 1 := by
      rw [h1, hE0, hE1, smul_smul, smul_smul, div_mul_cancel₀ _ hc0_ne, div_mul_cancel₀ _ hc1_ne]
    have h2' : v q1 = b2 • E 0 + b2 • E 1 + (a2 / c2 + b2) • E 2 := by
      rw [h2, hs3E, smul_add, smul_add, add_smul,
        show a2 • v p2 = (a2 / c2) • E 2 by rw [hE2, smul_smul, div_mul_cancel₀ _ hc2_ne]]
      abel
    have heq0 := congrArg (fun w => E.repr w 0) (h1'.symm.trans h2')
    have heq1 := congrArg (fun w => E.repr w 1) (h1'.symm.trans h2')
    simp at heq0 heq1
    refine ⟨b2, ?_, ?_⟩
    · rintro rfl; apply hv_ne q1; rw [h1', heq0, heq1, zero_smul, zero_smul, add_zero]
    · rw [h1', heq0, heq1, smul_add]
  have hq2E : ∃ t2 : ℝ, t2 ≠ 0 ∧ v q2 = t2 • (E 0 + E 2) := by
    obtain ⟨a1, b1, h1⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p2 hp0p2)).mp hcop2
    obtain ⟨a2, b2, h2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p1 s3 (hne_nc hnc1s))).mp
      (cop_sym23 hp1_q2_s3)
    have h1' : v q2 = (a1 / c0) • E 0 + (b1 / c2) • E 2 := by
      rw [h1, hE0, hE2, smul_smul, smul_smul, div_mul_cancel₀ _ hc0_ne, div_mul_cancel₀ _ hc2_ne]
    have h2' : v q2 = b2 • E 0 + (a2 / c1 + b2) • E 1 + b2 • E 2 := by
      rw [h2, hs3E, smul_add, smul_add, add_smul,
        show a2 • v p1 = (a2 / c1) • E 1 by rw [hE1, smul_smul, div_mul_cancel₀ _ hc1_ne]]
      abel
    have heq0 := congrArg (fun w => E.repr w 0) (h1'.symm.trans h2')
    have heq2 := congrArg (fun w => E.repr w 2) (h1'.symm.trans h2')
    simp at heq0 heq2
    refine ⟨b2, ?_, ?_⟩
    · rintro rfl; apply hv_ne q2; rw [h1', heq0, heq2, zero_smul, zero_smul, add_zero]
    · rw [h1', heq0, heq2, smul_add]
  have hr3E : ∃ t3 : ℝ, t3 ≠ 0 ∧ v r3 = t3 • (E 1 + E 2) := by
    obtain ⟨a1, b1, h1⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p1 p2 hp1p2)).mp hp1p2r3
    obtain ⟨a2, b2, h2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 s3 hp0s3)).mp (cop_sym23 hcop3)
    have h1' : v r3 = (a1 / c1) • E 1 + (b1 / c2) • E 2 := by
      rw [h1, hE1, hE2, smul_smul, smul_smul, div_mul_cancel₀ _ hc1_ne, div_mul_cancel₀ _ hc2_ne]
    have h2' : v r3 = (a2 / c0 + b2) • E 0 + b2 • E 1 + b2 • E 2 := by
      rw [h2, hs3E, smul_add, smul_add, add_smul,
        show a2 • v p0 = (a2 / c0) • E 0 by rw [hE0, smul_smul, div_mul_cancel₀ _ hc0_ne]]
      abel
    have heq1 := congrArg (fun w => E.repr w 1) (h1'.symm.trans h2')
    have heq2 := congrArg (fun w => E.repr w 2) (h1'.symm.trans h2')
    simp at heq1 heq2
    refine ⟨b2, ?_, ?_⟩
    · rintro rfl; apply hv_ne r3; rw [h1', heq1, heq2, zero_smul, zero_smul, add_zero]
    · rw [h1', heq1, heq2, smul_add]
  obtain ⟨t1, _, hq1_val⟩ := hq1E
  obtain ⟨t2, _, hq2_val⟩ := hq2E
  obtain ⟨t3, ht3, hr3_val⟩ := hr3E
  obtain ⟨a, b, hab⟩ := (inner_cross3_eq_zero_iff (hv_nonpar q1 q2 (hne_nc hnc_q1_q2))).mp hq1_q2_r3
  rw [hr3_val, hq1_val, hq2_val, smul_smul, smul_smul] at hab
  have heq0 := congrArg (fun w => E.repr w 0) hab
  have heq1 := congrArg (fun w => E.repr w 1) hab
  have heq2 := congrArg (fun w => E.repr w 2) hab
  simp at heq0 heq1 heq2
  exact ht3 (by linarith)

/-- Lemma 4.2: at most 6 pairwise non-parallel vectors in `ℝ³` satisfy the belt-size ≤ 3 condition. -/
lemma card_le_six_of_belt_le_three {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) : r ≤ 6 := by
  classical
  by_contra hge7
  push Not at hge7
  let p0 : Fin r := ⟨0, by omega⟩
  let S : Finset (Fin r) := Finset.univ.erase p0
  have hS_card : 6 ≤ S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  let cl : Fin r → Finset (Fin r) := fun x => S.filter (fun y => cop v p0 x y)
  have hcl_le2 : ∀ x ∈ S, (cl x).card ≤ 2 := by
    intro x hx; by_contra hgt2
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ (cl x).card by omega)
    rw [Finset.card_eq_three] at ht_card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht_card
    have ha := ht_sub (by simp : a ∈ ({a, b, c} : Finset _))
    have hb := ht_sub (by simp : b ∈ ({a, b, c} : Finset _))
    have hc := ht_sub (by simp : c ∈ ({a, b, c} : Finset _))
    have hpa : p0 ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1).symm
    have hpb : p0 ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
    have hpc : p0 ≠ c := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hc).1).symm
    have hpx : p0 ≠ x := (Finset.ne_of_mem_erase hx).symm
    exact no_four_coplanar hv_nonpar hspan hbelt hpa hpb hpc hab hac hbc
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2)
  obtain ⟨p1, hp1⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let S1 : Finset (Fin r) := S \ cl p1
  have hS1_card : 4 ≤ S1.card := by
    have h1 : (cl p1).card ≤ 2 := hcl_le2 p1 hp1
    have h2 := Finset.card_sdiff_add_card_inter S (cl p1)
    have h3 : (S ∩ cl p1).card ≤ (cl p1).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S1]; omega
  obtain ⟨p2, hp2⟩ : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hp2S : p2 ∈ S := (Finset.mem_sdiff.mp hp2).1
  let S2 : Finset (Fin r) := S1 \ cl p2
  have hS2_card : 2 ≤ S2.card := by
    have h1 : (cl p2).card ≤ 2 := hcl_le2 p2 hp2S
    have h2 := Finset.card_sdiff_add_card_inter S1 (cl p2)
    have h3 : (S1 ∩ cl p2).card ≤ (cl p2).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S2]; omega
  obtain ⟨p3, hp3⟩ : S2.Nonempty := Finset.card_pos.mp (by omega)
  have hp3S1 : p3 ∈ S1 := (Finset.mem_sdiff.mp hp3).1
  have hp3S : p3 ∈ S := (Finset.mem_sdiff.mp hp3S1).1
  have hnc12 : ¬ cop v p0 p1 p2 := fun h => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨hp2S, h⟩)
  have hnc13 : ¬ cop v p0 p1 p3 := fun h => (Finset.mem_sdiff.mp hp3S1).2 (Finset.mem_filter.mpr ⟨hp3S, h⟩)
  have hnc23 : ¬ cop v p0 p2 p3 := fun h => (Finset.mem_sdiff.mp hp3).2 (Finset.mem_filter.mpr ⟨hp3S, h⟩)
  have hcover_S : S ⊆ cl p1 ∪ cl p2 ∪ cl p3 := by
    intro x hx; by_contra hnot; simp only [Finset.mem_union, not_or] at hnot
    have hx1 : ¬ cop v p0 p1 x := fun h => hnot.1.1 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx2 : ¬ cop v p0 p2 x := fun h => hnot.1.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx3 : ¬ cop v p0 p3 x := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    let f : Fin 4 → Fin r := ![p1, p2, p3, x]
    refine hbelt p0 ⟨f, fun k => by
      fin_cases k <;> simp [f, Finset.ne_of_mem_erase hp1, Finset.ne_of_mem_erase hp2S,
        Finset.ne_of_mem_erase hp3S, Finset.ne_of_mem_erase hx], ?_⟩
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact hnc12
    · exact hnc13
    · exact hx1
    · exact fun h => hnc12 (cop_sym23 h)
    · exact hnc23
    · exact hx2
    · exact fun h => hnc13 (cop_sym23 h)
    · exact fun h => hnc23 (cop_sym23 h)
    · exact hx3
    · exact fun h => hx1 (cop_sym23 h)
    · exact fun h => hx2 (cop_sym23 h)
    · exact fun h => hx3 (cop_sym23 h)
  have hcards_eq2 : (cl p1).card = 2 ∧ (cl p2).card = 2 ∧ (cl p3).card = 2 := by
    have h1 := hcl_le2 p1 hp1
    have h2 := hcl_le2 p2 hp2S
    have h3 := hcl_le2 p3 hp3S
    have hu := Finset.card_le_card hcover_S
    have hu1 := Finset.card_union_le (cl p1 ∪ cl p2) (cl p3)
    have hu2 := Finset.card_union_le (cl p1) (cl p2)
    omega
  have hex_mate : ∀ x ∈ S, (cl x).card = 2 → ∃ y ∈ S, y ≠ x ∧ cop v p0 x y := by
    intro x hx hcard
    have hx_in : x ∈ cl x := Finset.mem_filter.mpr ⟨hx, cop_self_right p0 x⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((cl x).erase x).card by
      rw [Finset.card_erase_of_mem hx_in, hcard]; norm_num)
    exact ⟨y, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1,
      Finset.ne_of_mem_erase hy, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2⟩
  obtain ⟨q1, hq1S, hq1_ne, hcop1⟩ := hex_mate p1 hp1 hcards_eq2.1
  obtain ⟨q2, hq2S, hq2_ne, hcop2⟩ := hex_mate p2 hp2S hcards_eq2.2.1
  obtain ⟨q3, hq3S, hq3_ne, hcop3⟩ := hex_mate p3 hp3S hcards_eq2.2.2
  have hne_p0 : ∀ x ∈ S, p0 ≠ x := fun x hx => (Finset.ne_of_mem_erase hx).symm
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hnc_cls : ∀ {a b x y}, a ∈ S → b ∈ S → x ∈ S → y ∈ S →
      ¬ cop v p0 a b → cop v p0 a x → cop v p0 b y → ¬ cop v p0 x y := by
    intro a b x y ha hb hx hy hnab hax hby hxy
    have h1 : cop v p0 a y := cop_trans hv_nonpar (hne_p0 x hx) (hne_p0 a ha) (cop_sym23 hax) hxy
    exact hnab (cop_sym23 (cop_trans hv_nonpar (hne_p0 y hy) (hne_p0 b hb) (cop_sym23 hby) (cop_sym23 h1)))
  have hnc_q1_p2 := hnc_cls hp1 hp2S hq1S hp2S hnc12 hcop1 (cop_self_right p0 p2)
  have hnc_q1_q2 := hnc_cls hp1 hp2S hq1S hq2S hnc12 hcop1 hcop2
  have hnc_q1_p3 := hnc_cls hp1 hp3S hq1S hp3S hnc13 hcop1 (cop_self_right p0 p3)
  have hnc_q1_q3 := hnc_cls hp1 hp3S hq1S hq3S hnc13 hcop1 hcop3
  have hnc_p1_q2 := hnc_cls hp1 hp2S hp1 hq2S hnc12 (cop_self_right p0 p1) hcop2
  have hnc_p1_q3 := hnc_cls hp1 hp3S hp1 hq3S hnc13 (cop_self_right p0 p1) hcop3
  have hnc_p2_q3 := hnc_cls hp2S hp3S hp2S hq3S hnc23 (cop_self_right p0 p2) hcop3
  have hnc_q2_p3 := hnc_cls hp2S hp3S hq2S hp3S hnc23 hcop2 (cop_self_right p0 p3)
  have hnc_q2_q3 := hnc_cls hp2S hp3S hq2S hq3S hnc23 hcop2 hcop3
  have hp1_pair_p2 : cop v p1 p2 p3 ∨ cop v p1 p2 q3 := by
    have h := four_has_cop_pair hbelt (hne_p0 p1 hp1).symm (hne_nc hnc12) (hne_nc hnc13) (hne_nc hnc_p1_q3)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc12
    · exact absurd (cop_sym12 h) hnc13
    · exact absurd (cop_sym12 h) hnc_p1_q3
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_on_line_of_cop hv_nonpar hq3_ne.symm (hne_p0 p3 hp3S) hcop3
        (fun hc => hnc13 (cop_sym23 hc)))
  rcases hp1_pair_p2 with h | h
  · exact fano_contradiction hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 p2 hp2S) (hne_p0 q2 hq2S)
      (hne_p0 p3 hp3S) (hne_p0 q3 hq3S) hq1_ne hq2_ne hq3_ne.symm
      hcop1 hcop2 hcop3 hnc12 hnc_p1_q2 hnc_q1_p2 hnc_q1_q2
      hnc13 hnc_p1_q3 hnc23 hnc_p2_q3 hnc_q1_p3 hnc_q1_q3 hnc_q2_p3 hnc_q2_q3 h
  · exact fano_contradiction hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 p2 hp2S) (hne_p0 q2 hq2S)
      (hne_p0 q3 hq3S) (hne_p0 p3 hp3S) hq1_ne hq2_ne hq3_ne
      hcop1 hcop2 (cop_sym23 hcop3) hnc12 hnc_p1_q2 hnc_q1_p2 hnc_q1_q2
      hnc_p1_q3 hnc13 hnc_p2_q3 hnc23 hnc_q1_q3 hnc_q1_p3 hnc_q2_q3 hnc_q2_p3 h

lemma embed_K4_r3 {v : Fin 3 → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 3 → ℝ) (idx : Fin 3 → Fin 6) (sgn : Fin 3 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  have hnc : ¬ cop v 0 1 2 := by
    obtain ⟨e, he⟩ := exists_off_plane hv_nonpar hspan (by decide : (0 : Fin 3) ≠ 1)
    fin_cases e
    · exact absurd (cop_self_13 0 1) he
    · exact absurd (cop_self_right 0 1) he
    · exact he
  obtain ⟨B, hB0, hB1, hB2⟩ := basis_of_not_cop hnc
  refine ⟨B, fun _ => 1, ![0, 1, 2], fun _ => 1, fun _ => one_pos, fun _ => Or.inl rfl, ?_⟩
  intro i; fin_cases i
  · rw [inv_one, one_smul, K4_sum_val]; simp [hB0]
  · rw [inv_one, one_smul, K4_sum_val]; simp [hB1]
  · rw [inv_one, one_smul, K4_sum_val]; simp [hB2]

lemma embed_K4_r4 {v : Fin 4 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 4 → ℝ) (idx : Fin 4 → Fin 6) (sgn : Fin 4 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  obtain ⟨e, he⟩ := exists_off_plane hv_nonpar hspan (by decide : (0 : Fin 4) ≠ 1)
  have hex_3 : ∃ a b c d : Fin 4,
      ¬ cop v a b c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d := by
    fin_cases e
    · exact absurd (cop_self_13 0 1) he
    · exact absurd (cop_self_right 0 1) he
    · exact ⟨0, 1, 2, 3, he, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, 3, 2, he, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
  obtain ⟨a, b, c, d, hnc, had, hbd, hcd, hall⟩ := hex_3
  have hab : a ≠ b := by rintro rfl; exact hnc (cop_self_12 a c)
  have hac : a ≠ c := by rintro rfl; exact hnc (cop_self_13 a b)
  have hbc : b ≠ c := by rintro rfl; exact hnc (cop_self_right a b)
  obtain ⟨B0, hB0a, hB0b, hB0c⟩ := basis_of_not_cop hnc
  let c0 := B0.repr (v d) 0
  let c1 := B0.repr (v d) 1
  let c2 := B0.repr (v d) 2
  have hvd : v d = c0 • v a + c1 • v b + c2 • v c := by
    have := (B0.sum_repr (v d)).symm
    rw [Fin.sum_univ_three, hB0a, hB0b, hB0c] at this
    simpa [c0, c1, c2, add_assoc] using this
  have h4_planar : ∀ {x y z : Fin 4} {cx cy : ℝ},
      ¬ cop v x y z → x ≠ d → y ≠ d → z ≠ d → (∀ i : Fin 4, i = x ∨ i = y ∨ i = z ∨ i = d) →
      cx ≠ 0 → cy ≠ 0 → v d = cx • v x + cy • v y →
      ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 4 → ℝ) (idx : Fin 4 → Fin 6) (sgn : Fin 4 → ℤ),
        (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
        ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
    intro x y z cx cy hnc' hxd hyd hzd hall' hcx hcy hvd'
    have hxy : x ≠ y := by rintro rfl; exact hnc' (cop_self_12 x z)
    have hxz : x ≠ z := by rintro rfl; exact hnc' (cop_self_13 x y)
    have hyz : y ≠ z := by rintro rfl; exact hnc' (cop_self_right x y)
    obtain ⟨B1, hB1x, hB1y, hB1z⟩ := basis_of_not_cop hnc'
    obtain ⟨B, hB⟩ := basis_smul B1 ![cx, -cy, 1] (by intro k; fin_cases k <;> simp [hcx, hcy])
    have hB0 : B 0 = cx • v x := by simpa [hB1x] using hB 0
    have hB1 : B 1 = (-cy) • v y := by simpa [hB1y] using hB 1
    have hB2 : B 2 = v z := by simpa [hB1z] using hB 2
    obtain ⟨αx, sx, hαx, hsx, hvx⟩ := scale_sign_of_nonzero (inv_ne_zero hcx) (B 0)
    obtain ⟨αy, sy, hαy, hsy, hvy⟩ := scale_sign_of_nonzero (inv_ne_zero (neg_ne_zero.mpr hcy)) (B 1)
    refine ⟨B,
      fun i => if i = x then αx else if i = y then αy else 1,
      fun i => if i = x then 0 else if i = y then 1 else if i = z then 2 else 3,
      fun i => if i = x then sx else if i = y then sy else 1,
      fun i => by dsimp only; split_ifs <;> first | exact hαx | exact hαy | exact one_pos,
      fun i => by dsimp only; split_ifs <;> first | exact hsx | exact hsy | exact Or.inl rfl, ?_⟩
    intro i
    rcases hall' i with hi | hi | hi | hi
    · rw [hi]; simp only [↓reduceIte, K4_sum_val]
      have : v x = cx⁻¹ • B 0 := by rw [hB0, smul_smul, inv_mul_cancel₀ hcx, one_smul]
      rw [this]; exact hvx
    · rw [hi]; simp only [hxy.symm, ↓reduceIte, K4_sum_val]
      have : v y = (-cy)⁻¹ • B 1 := by rw [hB1, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hcy), one_smul]
      rw [this]; exact hvy
    · rw [hi]; simp only [hxz.symm, hyz.symm, ↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one, hB2]
    · rw [hi]; simp only [hxd.symm, hyd.symm, hzd.symm, ↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one]
      rw [hvd', hB0, hB1, neg_smul, sub_neg_eq_add]
  by_cases hc2 : c2 = 0
  · have hc0 : c0 ≠ 0 := by
      intro h0; rw [h0, hc2, zero_smul, zero_smul, zero_add, add_zero] at hvd
      exact hv_nonpar b d hbd ((cross3_eq_zero_iff (hv_ne b)).mpr ⟨c1, hvd⟩)
    have hc1 : c1 ≠ 0 := by
      intro h1; rw [h1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hvd
      exact hv_nonpar a d had ((cross3_eq_zero_iff (hv_ne a)).mpr ⟨c0, hvd⟩)
    exact h4_planar hnc had hbd hcd hall hc0 hc1 (by rw [hvd, hc2, zero_smul, add_zero])
  · by_cases hc1 : c1 = 0
    · have hc0 : c0 ≠ 0 := by
        intro h0; rw [h0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hvd
        exact hv_nonpar c d hcd ((cross3_eq_zero_iff (hv_ne c)).mpr ⟨c2, hvd⟩)
      exact h4_planar (fun h => hnc (cop_sym23 h)) had hcd hbd
        (fun i => by rcases hall i with rfl | rfl | rfl | rfl <;> tauto) hc0 hc2
        (by rw [hvd, hc1, zero_smul, add_zero])
    · by_cases hc0 : c0 = 0
      · exact h4_planar (fun h => hnc (cop_cyc (cop_cyc h))) hbd hcd had
          (fun i => by rcases hall i with rfl | rfl | rfl | rfl <;> tauto) hc1 hc2
          (by rw [hvd, hc0, zero_smul, zero_add])
      · obtain ⟨E, hE⟩ := basis_smul B0 ![c0, c1, c2] (by intro k; fin_cases k <;> assumption)
        obtain ⟨B, hB0, hB1, hB2⟩ := basis_K4_4b E
        have hEa : E 0 = c0 • v a := by simpa [hB0a] using hE 0
        have hEb : E 1 = c1 • v b := by simpa [hB0b] using hE 1
        have hEc : E 2 = c2 • v c := by simpa [hB0c] using hE 2
        have he0_eq : E 0 = B 0 - B 1 := by rw [hB0, hB1]; abel
        have he1_eq : E 1 = B 1 - B 2 := by rw [hB1, hB2]; abel
        have he2_eq : E 2 = B 2 := hB2.symm
        have hvd_eq : v d = B 0 := by rw [hvd, ← hEa, ← hEb, ← hEc, hB0]
        obtain ⟨αa, sa, hαa, hsa, hva⟩ := scale_sign_of_nonzero (inv_ne_zero hc0) (B 0 - B 1)
        obtain ⟨αb, sb, hαb, hsb, hvb⟩ := scale_sign_of_nonzero (inv_ne_zero hc1) (B 1 - B 2)
        obtain ⟨αc, sc, hαc, hsc, hvc⟩ := scale_sign_of_nonzero (inv_ne_zero hc2) (B 2)
        refine ⟨B,
          fun i => if i = a then αa else if i = b then αb else if i = c then αc else 1,
          fun i => if i = a then 3 else if i = b then 5 else if i = c then 2 else 0,
          fun i => if i = a then sa else if i = b then sb else if i = c then sc else 1,
          fun i => by dsimp only; split_ifs <;> first | exact hαa | exact hαb | exact hαc | exact one_pos,
          fun i => by dsimp only; split_ifs <;> first | exact hsa | exact hsb | exact hsc | exact Or.inl rfl, ?_⟩
        intro i
        rcases hall i with hi | hi | hi | hi
        · rw [hi]; simp only [↓reduceIte, K4_sum_val]
          have : v a = c0⁻¹ • (B 0 - B 1) := by rw [← he0_eq, hEa, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          rw [this]; exact hva
        · rw [hi]; simp only [hab.symm, ↓reduceIte, K4_sum_val]
          have : v b = c1⁻¹ • (B 1 - B 2) := by rw [← he1_eq, hEb, smul_smul, inv_mul_cancel₀ hc1, one_smul]
          rw [this]; exact hvb
        · rw [hi]; simp only [hac.symm, hbc.symm, ↓reduceIte, K4_sum_val]
          have : v c = c2⁻¹ • B 2 := by rw [← he2_eq, hEc, smul_smul, inv_mul_cancel₀ hc2, one_smul]
          rw [this]; exact hvc
        · rw [hi]; simp only [had.symm, hbd.symm, hcd.symm, ↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one, hvd_eq]

lemma embed_K4_r5 {v : Fin 5 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 5, ¬ ∃ f : Fin 4 → Fin 5, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 5 → ℝ) (idx : Fin 5 → Fin 6) (sgn : Fin 5 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  have hex_triple : ∃ a b c d e : Fin 5,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      cop v a b c ∧ ∀ i : Fin 5, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
    have h := four_has_cop_pair hbelt (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2)
      (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
    rcases h with h | h | h | h | h | h
    · exact ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 2, 3, 1, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 2, 4, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 3, 4, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
  obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hcab, hall⟩ := hex_triple
  have hd_off : ¬ cop v a b d := fun h => no_four_coplanar hv_nonpar hspan hbelt hab hac had hbc hbd hcd hcab h
  have hnot_d_pair : ∀ x y : Fin 5, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → x ≠ y →
      ¬ cop v d x y := by
    intro x y hx hy hxy hcop
    have hdx : v d ∈ Submodule.span ℝ ({v x, v y} : Set E3) := (cop_iff_span hv_nonpar hxy).mp (cop_cyc hcop)
    have hsub : Submodule.span ℝ ({v x, v y} : Set E3) ≤ Submodule.span ℝ ({v a, v b} : Set E3) := by
      rw [Submodule.span_le]; rintro w (rfl | rfl)
      · rcases hx with rfl | rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact (cop_iff_span hv_nonpar hab).mp hcab
      · rcases hy with rfl | rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact (cop_iff_span hv_nonpar hab).mp hcab
    exact hd_off ((cop_iff_span hv_nonpar hab).mpr (hsub hdx))
  have h5_build : ∀ {p0 p1 p2 p3 p4 : Fin 5},
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p0 ≠ p4 → p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 →
      p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      cop v p0 p1 p2 → cop v p0 p3 p4 → ¬ cop v p0 p1 p3 →
      (∀ i : Fin 5, i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3 ∨ i = p4) →
      ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 5 → ℝ) (idx : Fin 5 → Fin 6) (sgn : Fin 5 → ℤ),
        (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
        ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
    intro p0 p1 p2 p3 p4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hc12 hc34 hnc13 hall5
    obtain ⟨a1, b1, hp2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p1 h01)).mp hc12
    obtain ⟨a2, b2, hp4⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p3 h03)).mp hc34
    have ha1 : a1 ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hp2
      exact hv_nonpar p1 p2 h12 ((cross3_eq_zero_iff (hv_ne p1)).mpr ⟨b1, hp2⟩)
    have hb1 : b1 ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hp2
      exact hv_nonpar p0 p2 h02 ((cross3_eq_zero_iff (hv_ne p0)).mpr ⟨a1, hp2⟩)
    have ha2 : a2 ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hp4
      exact hv_nonpar p3 p4 h34 ((cross3_eq_zero_iff (hv_ne p3)).mpr ⟨b2, hp4⟩)
    have hb2 : b2 ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hp4
      exact hv_nonpar p0 p4 h04 ((cross3_eq_zero_iff (hv_ne p0)).mpr ⟨a2, hp4⟩)
    obtain ⟨B0, hB00, hB01, hB02⟩ := basis_of_not_cop hnc13
    have hc1_ne : -(b1 / a1) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb1 ha1)
    have hc2_ne : -(b2 / a2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb2 ha2)
    obtain ⟨B, hB⟩ := basis_smul B0 ![1, -(b1 / a1), -(b2 / a2)]
      (by intro k; fin_cases k <;> simp [hc1_ne, hc2_ne])
    have hB0 : B 0 = v p0 := by simpa [hB00] using hB 0
    have hB1 : B 1 = (-(b1 / a1)) • v p1 := by simpa [hB01] using hB 1
    have hB2 : B 2 = (-(b2 / a2)) • v p3 := by simpa [hB02] using hB 2
    obtain ⟨α1, s1, hα1, hs1, hv1⟩ := scale_sign_of_nonzero (inv_ne_zero hc1_ne) (B 1)
    obtain ⟨α2, s2, hα2, hs2, hv2⟩ := scale_sign_of_nonzero ha1 (B 0 - B 1)
    obtain ⟨α3, s3, hα3, hs3, hv3⟩ := scale_sign_of_nonzero (inv_ne_zero hc2_ne) (B 2)
    obtain ⟨α4, s4, hα4, hs4, hv4⟩ := scale_sign_of_nonzero ha2 (B 0 - B 2)
    refine ⟨B,
      fun i => if i = p0 then 1 else if i = p1 then α1 else if i = p2 then α2 else if i = p3 then α3 else α4,
      fun i => if i = p0 then 0 else if i = p1 then 1 else if i = p2 then 3 else if i = p3 then 2 else 4,
      fun i => if i = p0 then 1 else if i = p1 then s1 else if i = p2 then s2 else if i = p3 then s3 else s4,
      fun i => by dsimp only; split_ifs <;> first | exact one_pos | exact hα1 | exact hα2 | exact hα3 | exact hα4,
      fun i => by dsimp only; split_ifs <;> first | exact Or.inl rfl | exact hs1 | exact hs2 | exact hs3 | exact hs4, ?_⟩
    intro i
    rcases hall5 i with hi | hi | hi | hi | hi
    · rw [hi]; simp only [↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one, hB0]
    · rw [hi]; simp only [h01.symm, ↓reduceIte, K4_sum_val]
      have : v p1 = (-(b1 / a1))⁻¹ • B 1 := by rw [hB1, smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
      rw [this]; exact hv1
    · rw [hi]; simp only [h02.symm, h12.symm, ↓reduceIte, K4_sum_val]
      have : v p2 = a1 • (B 0 - B 1) := by
        rw [hp2, hB0, hB1, neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_div_cancel₀ _ ha1]
      rw [this]; exact hv2
    · rw [hi]; simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte, K4_sum_val]
      have : v p3 = (-(b2 / a2))⁻¹ • B 2 := by rw [hB2, smul_smul, inv_mul_cancel₀ hc2_ne, one_smul]
      rw [this]; exact hv3
    · rw [hi]; simp only [h04.symm, h14.symm, h24.symm, h34.symm, ↓reduceIte, K4_sum_val]
      have : v p4 = a2 • (B 0 - B 2) := by
        rw [hp4, hB0, hB2, neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_div_cancel₀ _ ha2]
      rw [this]; exact hv4
  have hd4 := four_has_cop_pair hbelt had.symm hbd.symm hcd.symm hde
  rcases hd4 with h | h | h | h | h | h
  · exact absurd h (hnot_d_pair a b (Or.inl rfl) (Or.inr (Or.inl rfl)) hab)
  · exact absurd h (hnot_d_pair a c (Or.inl rfl) (Or.inr (Or.inr rfl)) hac)
  · exact h5_build hab hac had hae hbc hbd hbe hcd hce hde hcab (cop_sym12 h) hd_off hall
  · exact absurd h (hnot_d_pair b c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc)
  · exact h5_build hab.symm hbc hbd hbe hac had hae hcd hce hde
      (cop_sym12 hcab) (cop_sym12 h) (fun hc => hd_off (cop_sym12 hc))
      (fun i => by rcases hall i with rfl | rfl | rfl | rfl | rfl <;> tauto)
  · exact h5_build hac.symm hbc.symm hcd hce hab had hae hbd hbe hde
      (cop_cyc (cop_cyc hcab)) (cop_sym12 h)
      (fun hc => hnot_d_pair c a (Or.inr (Or.inr rfl)) (Or.inl rfl) hac.symm (cop_cyc (cop_cyc hc)))
      (fun i => by rcases hall i with rfl | rfl | rfl | rfl | rfl <;> tauto)

lemma embed_K4_r6_finish {v : Fin 6 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 6, ¬ ∃ f : Fin 4 → Fin 6, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p0 p1 q1 r2 s2 p3 : Fin 6}
    (hp0p1 : p0 ≠ p1) (hp0q1 : p0 ≠ q1) (hp0r2 : p0 ≠ r2) (hp0s2 : p0 ≠ s2) (hp0p3 : p0 ≠ p3)
    (hq1_ne : q1 ≠ p1) (hr2s2 : r2 ≠ s2)
    (hcop1 : cop v p0 p1 q1) (hcop2 : cop v p0 r2 s2)
    (hnc1r : ¬ cop v p0 p1 r2) (hnc1s : ¬ cop v p0 p1 s2)
    (hncq1r : ¬ cop v p0 q1 r2) (hncq1s : ¬ cop v p0 q1 s2)
    (hnc13 : ¬ cop v p0 p1 p3) (hncq13 : ¬ cop v p0 q1 p3)
    (hncr3 : ¬ cop v p0 r2 p3) (hncs3 : ¬ cop v p0 s2 p3)
    (hp3p1r2 : cop v p3 p1 r2)
    (hall6 : ∀ i : Fin 6, i = p0 ∨ i = p1 ∨ i = q1 ∨ i = r2 ∨ i = s2 ∨ i = p3) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 6 → ℝ) (idx : Fin 6 → Fin 6) (sgn : Fin 6 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hp1r2 : p1 ≠ r2 := hne_nc hnc1r
  have hp1s2 : p1 ≠ s2 := hne_nc hnc1s
  have hp1p3 : p1 ≠ p3 := hne_nc hnc13
  have hq1r2 : q1 ≠ r2 := hne_nc hncq1r
  have hq1s2 : q1 ≠ s2 := hne_nc hncq1s
  have hq1p3 : q1 ≠ p3 := hne_nc hncq13
  have hr2p3 : r2 ≠ p3 := hne_nc hncr3
  have hs2p3 : s2 ≠ p3 := hne_nc hncs3
  have hp3q1s2 : cop v p3 q1 s2 := by
    have h := four_has_cop_pair hbelt hp0p3.symm hq1p3.symm hr2p3.symm hs2p3.symm
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) (fun hc => hncq13 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hncr3 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hncs3 (cop_sym23 hc))
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt hp1p3.symm hr2p3.symm hq1p3.symm
          hp1r2 hq1_ne.symm hq1r2.symm hp3p1r2
          (cop_trans hv_nonpar hr2p3.symm hp1p3.symm (cop_sym23 hp3p1r2) (cop_sym23 hc)))
    · exact h
    · exact absurd h (not_on_line_of_cop hv_nonpar hr2s2 hp0r2 hcop2 hncr3)
  obtain ⟨a1, a2, hp3_eq⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p1 r2 hp1r2)).mp (cop_cyc hp3p1r2)
  obtain ⟨b0, b1, hq1_eq⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p1 hp0p1)).mp hcop1
  obtain ⟨c0, c2, hs2_eq⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 r2 hp0r2)).mp hcop2
  have ha1 : a1 ≠ 0 := by rintro rfl; rw [zero_smul, zero_add] at hp3_eq
                          exact hv_nonpar r2 p3 hr2p3 ((cross3_eq_zero_iff (hv_ne r2)).mpr ⟨a2, hp3_eq⟩)
  have ha2 : a2 ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hp3_eq
                          exact hv_nonpar p1 p3 hp1p3 ((cross3_eq_zero_iff (hv_ne p1)).mpr ⟨a1, hp3_eq⟩)
  have hb0 : b0 ≠ 0 := by rintro rfl; rw [zero_smul, zero_add] at hq1_eq
                          exact hv_nonpar p1 q1 hq1_ne.symm ((cross3_eq_zero_iff (hv_ne p1)).mpr ⟨b1, hq1_eq⟩)
  have hb1 : b1 ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hq1_eq
                          exact hv_nonpar p0 q1 hp0q1 ((cross3_eq_zero_iff (hv_ne p0)).mpr ⟨b0, hq1_eq⟩)
  obtain ⟨B0, hB00, hB01, hB02⟩ := basis_of_not_cop hnc1r
  let d0 : ℝ := -(b0 / b1) * a1
  have hd0 : d0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb0 hb1)) ha1
  obtain ⟨B, hB⟩ := basis_smul B0 ![d0, a1, -a2] (by intro k; fin_cases k <;> simp [hd0, ha1, ha2])
  have hB0 : B 0 = d0 • v p0 := by simpa [hB00] using hB 0
  have hB1 : B 1 = a1 • v p1 := by simpa [hB01] using hB 1
  have hB2 : B 2 = (-a2) • v r2 := by simpa [hB02] using hB 2
  have hp3B : v p3 = B 1 - B 2 := by rw [hp3_eq, hB1, hB2, neg_smul, sub_neg_eq_add]
  have hq1B : v q1 = (-(b1 / a1)) • (B 0 - B 1) := by
    rw [hq1_eq, hB0, hB1, smul_sub, smul_smul, smul_smul]
    have h1 : -(b1 / a1) * d0 = b0 := by dsimp [d0]; field_simp [hb1, ha1]
    have h2 : -(b1 / a1) * a1 = -b1 := by field_simp [ha1]
    rw [h1, h2, neg_smul, sub_neg_eq_add]
  have hs2B : ∃ w : ℝ, w ≠ 0 ∧ v s2 = w • (B 0 - B 2) := by
    obtain ⟨u, t, hut⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p3 q1 hq1p3.symm)).mp hp3q1s2
    have h1 : v s2 = (c0 / d0) • B 0 + (-c2 / a2) • B 2 := by
      rw [hs2_eq, hB0, hB2, smul_smul, smul_smul, div_mul_cancel₀ _ hd0]
      congr 1; congr 1; field_simp [ha2]
    have h2 : v s2 = (t * (-(b1 / a1))) • B 0 + (u - t * (-(b1 / a1))) • B 1 + (-u) • B 2 := by
      rw [hut, hp3B, hq1B, smul_smul, smul_sub, smul_sub, sub_smul, neg_smul]; abel
    have heq0 := congrArg (fun z => B.repr z 0) (h1.symm.trans h2)
    have heq1 := congrArg (fun z => B.repr z 1) (h1.symm.trans h2)
    have heq2 := congrArg (fun z => B.repr z 2) (h1.symm.trans h2)
    simp at heq0 heq1 heq2
    refine ⟨u, ?_, ?_⟩
    · rintro rfl
      have ht0 : -(t * (b1 / a1)) = 0 := by linarith
      apply hv_ne s2; rw [h1, heq0, heq2, ht0]; simp
    · rw [h1, heq0, heq2, show -(t * (b1 / a1)) = u by linarith, smul_sub, sub_eq_add_neg, neg_smul]
  obtain ⟨w, hw, hs2_val⟩ := hs2B
  obtain ⟨α0, s0, hα0, hs0, hv0⟩ := scale_sign_of_nonzero (inv_ne_zero hd0) (B 0)
  obtain ⟨α1, s1, hα1, hs1, hv1⟩ := scale_sign_of_nonzero (inv_ne_zero ha1) (B 1)
  obtain ⟨αq1, sq1, hαq1, hsq1, hvq1⟩ :=
    scale_sign_of_nonzero (neg_ne_zero.mpr (div_ne_zero hb1 ha1)) (B 0 - B 1)
  obtain ⟨αr2, sr2, hαr2, hsr2, hvr2⟩ :=
    scale_sign_of_nonzero (inv_ne_zero (neg_ne_zero.mpr ha2)) (B 2)
  obtain ⟨αs2, ss2, hαs2, hss2, hvs2⟩ := scale_sign_of_nonzero hw (B 0 - B 2)
  refine ⟨B,
    fun i => if i = p0 then α0 else if i = p1 then α1 else if i = q1 then αq1
      else if i = r2 then αr2 else if i = s2 then αs2 else 1,
    fun i => if i = p0 then 0 else if i = p1 then 1 else if i = q1 then 3
      else if i = r2 then 2 else if i = s2 then 4 else 5,
    fun i => if i = p0 then s0 else if i = p1 then s1 else if i = q1 then sq1
      else if i = r2 then sr2 else if i = s2 then ss2 else 1,
    fun i => by dsimp only; split_ifs <;> first | exact hα0 | exact hα1 | exact hαq1 | exact hαr2 | exact hαs2 | exact one_pos,
    fun i => by dsimp only; split_ifs <;> first | exact hs0 | exact hs1 | exact hsq1 | exact hsr2 | exact hss2 | exact Or.inl rfl, ?_⟩
  intro i
  rcases hall6 i with hi | hi | hi | hi | hi | hi
  · rw [hi]; simp only [↓reduceIte, K4_sum_val]
    have : v p0 = d0⁻¹ • B 0 := by rw [hB0, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    rw [this]; exact hv0
  · rw [hi]; simp only [hp0p1.symm, ↓reduceIte, K4_sum_val]
    have : v p1 = a1⁻¹ • B 1 := by rw [hB1, smul_smul, inv_mul_cancel₀ ha1, one_smul]
    rw [this]; exact hv1
  · rw [hi]; simp only [hp0q1.symm, hq1_ne, ↓reduceIte, K4_sum_val]
    rw [hq1B]; exact hvq1
  · rw [hi]; simp only [hp0r2.symm, hp1r2.symm, hq1r2.symm, ↓reduceIte, K4_sum_val]
    have : v r2 = (-a2)⁻¹ • B 2 := by rw [hB2, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr ha2), one_smul]
    rw [this]; exact hvr2
  · rw [hi]; simp only [hp0s2.symm, hp1s2.symm, hq1s2.symm, hr2s2.symm, ↓reduceIte, K4_sum_val]
    rw [hs2_val]; exact hvs2
  · rw [hi]; simp only [hp0p3.symm, hp1p3.symm, hq1p3.symm, hr2p3.symm, hs2p3.symm, ↓reduceIte,
      K4_sum_val, inv_one, one_smul, Int.cast_one, hp3B]

lemma embed_K4_r6_build {v : Fin 6 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 6, ¬ ∃ f : Fin 4 → Fin 6, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p0 : Fin 6} {S : Finset (Fin 6)} (hS_def : S = Finset.univ.erase p0)
    {cl : Fin 6 → Finset (Fin 6)} (hcl_mem : ∀ x y, y ∈ cl x ↔ y ∈ S ∧ cop v p0 x y)
    (p1 p2 p3 : Fin 6) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (hnc_12 : ¬ cop v p0 p1 p2) (hnc_13 : ¬ cop v p0 p1 p3) (hnc_23 : ¬ cop v p0 p2 p3)
    (hc1 : (cl p1).card = 2) (hc2 : (cl p2).card = 2) (hc3 : (cl p3).card = 1)
    (hunion : cl p1 ∪ cl p2 ∪ cl p3 = S) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 6 → ℝ) (idx : Fin 6 → Fin 6) (sgn : Fin 6 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  classical
  have hex_mate : ∀ x ∈ S, (cl x).card = 2 → ∃ y ∈ S, y ≠ x ∧ cop v p0 x y := by
    intro x hx hc
    have hx_in : x ∈ cl x := (hcl_mem x x).mpr ⟨hx, cop_self_right p0 x⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((cl x).erase x).card by
      rw [Finset.card_erase_of_mem hx_in, hc]; norm_num)
    have hy_cl := (hcl_mem x y).mp (Finset.mem_of_mem_erase hy)
    exact ⟨y, hy_cl.1, Finset.ne_of_mem_erase hy, hy_cl.2⟩
  obtain ⟨q1, hq1S, hq1_ne, hcop1⟩ := hex_mate p1 hp1 hc1
  obtain ⟨q2, hq2S, hq2_ne, hcop2⟩ := hex_mate p2 hp2 hc2
  have hne_p0 : ∀ x ∈ S, p0 ≠ x := fun x hx => by
    rw [hS_def] at hx; exact (Finset.ne_of_mem_erase hx).symm
  have hcl1_eq : cl p1 = {p1, q1} := (Finset.eq_of_subset_of_card_le (by
    intro z hz; rw [hcl_mem]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> rw [hz]
    · exact ⟨hp1, cop_self_right p0 p1⟩
    · exact ⟨hq1S, hcop1⟩) (by rw [hc1, Finset.card_pair hq1_ne.symm])).symm
  have hcl2_eq : cl p2 = {p2, q2} := (Finset.eq_of_subset_of_card_le (by
    intro z hz; rw [hcl_mem]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> rw [hz]
    · exact ⟨hp2, cop_self_right p0 p2⟩
    · exact ⟨hq2S, hcop2⟩) (by rw [hc2, Finset.card_pair hq2_ne.symm])).symm
  have hcl3_eq : cl p3 = {p3} := (Finset.eq_of_subset_of_card_le (by
    intro z hz; rw [hcl_mem]; rw [Finset.mem_singleton] at hz; rw [hz]
    exact ⟨hp3, cop_self_right p0 p3⟩) (by rw [hc3, Finset.card_singleton])).symm
  have hall6 : ∀ i : Fin 6, i = p0 ∨ i = p1 ∨ i = q1 ∨ i = p2 ∨ i = q2 ∨ i = p3 := by
    intro i
    by_cases hi0 : i = p0
    · exact Or.inl hi0
    · have hiS : i ∈ S := by rw [hS_def]; exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩
      rw [← hunion, hcl1_eq, hcl2_eq, hcl3_eq] at hiS
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hiS
      rcases hiS with ((h | h) | (h | h)) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hnc_cls : ∀ {a b x y}, a ∈ S → b ∈ S → x ∈ S → y ∈ S →
      ¬ cop v p0 a b → cop v p0 a x → cop v p0 b y → ¬ cop v p0 x y := by
    intro a b x y ha hb hx hy hnab hax hby hxy
    have h1 : cop v p0 a y := cop_trans hv_nonpar (hne_p0 x hx) (hne_p0 a ha) (cop_sym23 hax) hxy
    exact hnab (cop_sym23 (cop_trans hv_nonpar (hne_p0 y hy) (hne_p0 b hb) (cop_sym23 hby) (cop_sym23 h1)))
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hnc_q1_p2 := hnc_cls hp1 hp2 hq1S hp2 hnc_12 hcop1 (cop_self_right p0 p2)
  have hnc_q1_q2 := hnc_cls hp1 hp2 hq1S hq2S hnc_12 hcop1 hcop2
  have hnc_p1_q2 := hnc_cls hp1 hp2 hp1 hq2S hnc_12 (cop_self_right p0 p1) hcop2
  have hnc_q1_p3 := hnc_cls hp1 hp3 hq1S hp3 hnc_13 hcop1 (cop_self_right p0 p3)
  have hnc_q2_p3 := hnc_cls hp2 hp3 hq2S hp3 hnc_23 hcop2 (cop_self_right p0 p3)
  have hp3_p1 : cop v p3 p1 p2 ∨ cop v p3 p1 q2 := by
    have h := four_has_cop_pair hbelt (hne_p0 p3 hp3).symm (hne_nc hnc_13).symm
      (hne_nc hnc_23).symm (hne_nc hnc_q2_p3).symm
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) (fun hc => hnc_13 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hnc_23 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hnc_q2_p3 (cop_sym23 hc))
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_on_line_of_cop hv_nonpar hq2_ne.symm (hne_p0 p2 hp2) hcop2 hnc_23)
  rcases hp3_p1 with h | h
  · exact embed_K4_r6_finish hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 p2 hp2) (hne_p0 q2 hq2S) (hne_p0 p3 hp3)
      hq1_ne hq2_ne.symm hcop1 hcop2 hnc_12 hnc_p1_q2 hnc_q1_p2 hnc_q1_q2
      hnc_13 hnc_q1_p3 hnc_23 hnc_q2_p3 h hall6
  · exact embed_K4_r6_finish hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 q2 hq2S) (hne_p0 p2 hp2) (hne_p0 p3 hp3)
      hq1_ne hq2_ne hcop1 (cop_sym23 hcop2) hnc_p1_q2 hnc_12 hnc_q1_q2 hnc_q1_p2
      hnc_13 hnc_q1_p3 hnc_q2_p3 hnc_23 h
      (fun i => by
        rcases hall6 i with h' | h' | h' | h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))

lemma embed_K4_r6 {v : Fin 6 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 6, ¬ ∃ f : Fin 4 → Fin 6, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 6 → ℝ) (idx : Fin 6 → Fin 6) (sgn : Fin 6 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  classical
  let p0 : Fin 6 := 0
  let S : Finset (Fin 6) := Finset.univ.erase p0
  let cl : Fin 6 → Finset (Fin 6) := fun x => S.filter (fun y => cop v p0 x y)
  have hcl_le2 : ∀ x ∈ S, (cl x).card ≤ 2 := by
    intro x hx; by_contra hgt2
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ (cl x).card by omega)
    rw [Finset.card_eq_three] at ht_card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht_card
    have ha := ht_sub (by simp : a ∈ ({a, b, c} : Finset _))
    have hb := ht_sub (by simp : b ∈ ({a, b, c} : Finset _))
    have hc := ht_sub (by simp : c ∈ ({a, b, c} : Finset _))
    have hpa : p0 ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1).symm
    have hpb : p0 ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
    have hpc : p0 ≠ c := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hc).1).symm
    have hpx : p0 ≠ x := (Finset.ne_of_mem_erase hx).symm
    exact no_four_coplanar hv_nonpar hspan hbelt hpa hpb hpc hab hac hbc
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2)
  have hS_card : S.card = 5 := by decide
  obtain ⟨u1, hu1⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let S1 := S \ cl u1
  have hS1_card : 3 ≤ S1.card := by
    have h1 := hcl_le2 u1 hu1
    have h2 := Finset.card_sdiff_add_card_inter S (cl u1)
    have h3 : (S ∩ cl u1).card ≤ (cl u1).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S1]; omega
  obtain ⟨u2, hu2⟩ : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hu2S : u2 ∈ S := (Finset.mem_sdiff.mp hu2).1
  let S2 := S1 \ cl u2
  have hS2_card : 1 ≤ S2.card := by
    have h1 := hcl_le2 u2 hu2S
    have h2 := Finset.card_sdiff_add_card_inter S1 (cl u2)
    have h3 : (S1 ∩ cl u2).card ≤ (cl u2).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S2]; omega
  obtain ⟨u3, hu3⟩ : S2.Nonempty := Finset.card_pos.mp (by omega)
  have hu3S1 : u3 ∈ S1 := (Finset.mem_sdiff.mp hu3).1
  have hu3S : u3 ∈ S := (Finset.mem_sdiff.mp hu3S1).1
  have hnc12 : ¬ cop v p0 u1 u2 := fun h => (Finset.mem_sdiff.mp hu2).2 (Finset.mem_filter.mpr ⟨hu2S, h⟩)
  have hnc13 : ¬ cop v p0 u1 u3 := fun h => (Finset.mem_sdiff.mp hu3S1).2 (Finset.mem_filter.mpr ⟨hu3S, h⟩)
  have hnc23 : ¬ cop v p0 u2 u3 := fun h => (Finset.mem_sdiff.mp hu3).2 (Finset.mem_filter.mpr ⟨hu3S, h⟩)
  have hcover_S : S ⊆ cl u1 ∪ cl u2 ∪ cl u3 := by
    intro x hx; by_contra hnot; simp only [Finset.mem_union, not_or] at hnot
    have hx1 : ¬ cop v p0 u1 x := fun h => hnot.1.1 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx2 : ¬ cop v p0 u2 x := fun h => hnot.1.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx3 : ¬ cop v p0 u3 x := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    let f : Fin 4 → Fin 6 := ![u1, u2, u3, x]
    refine hbelt p0 ⟨f, fun k => by
      fin_cases k <;> simp [f, Finset.ne_of_mem_erase hu1, Finset.ne_of_mem_erase hu2S,
        Finset.ne_of_mem_erase hu3S, Finset.ne_of_mem_erase hx], ?_⟩
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact hnc12
    · exact hnc13
    · exact hx1
    · exact fun h => hnc12 (cop_sym23 h)
    · exact hnc23
    · exact hx2
    · exact fun h => hnc13 (cop_sym23 h)
    · exact fun h => hnc23 (cop_sym23 h)
    · exact hx3
    · exact fun h => hx1 (cop_sym23 h)
    · exact fun h => hx2 (cop_sym23 h)
    · exact fun h => hx3 (cop_sym23 h)
  have hdisj_cl : ∀ a b, a ∈ S → b ∈ S → ¬ cop v p0 a b → Disjoint (cl a) (cl b) := by
    intro a b ha hb hnab
    rw [Finset.disjoint_left]; intro z hza hzb
    have hpa : p0 ≠ a := (Finset.ne_of_mem_erase ha).symm
    have hpz : p0 ≠ z := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hza).1).symm
    exact hnab (cop_trans hv_nonpar hpz hpa (cop_sym23 (Finset.mem_filter.mp hza).2)
      (cop_sym23 (Finset.mem_filter.mp hzb).2))
  have hunion_eq : cl u1 ∪ cl u2 ∪ cl u3 = S := Finset.Subset.antisymm (by
    intro x hx; simp only [Finset.mem_union] at hx
    rcases hx with (h | h) | h <;> exact (Finset.mem_filter.mp h).1) hcover_S
  have hcl_sum5 : (cl u1).card + (cl u2).card + (cl u3).card = 5 := by
    have hdisj12 := hdisj_cl u1 u2 hu1 hu2S hnc12
    have hdisj13 := hdisj_cl u1 u3 hu1 hu3S hnc13
    have hdisj23 := hdisj_cl u2 u3 hu2S hu3S hnc23
    have hc := congrArg Finset.card hunion_eq
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12, hS_card] at hc
    exact hc
  have hcl_pos : ∀ x ∈ S, 1 ≤ (cl x).card := fun x hx =>
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, cop_self_right p0 x⟩⟩
  have hc1_le := hcl_le2 u1 hu1
  have hc2_le := hcl_le2 u2 hu2S
  have hc3_le := hcl_le2 u3 hu3S
  have hc1_ge := hcl_pos u1 hu1
  have hc2_ge := hcl_pos u2 hu2S
  have hc3_ge := hcl_pos u3 hu3S
  by_cases h1 : (cl u3).card = 1
  · have hc1 : (cl u1).card = 2 := by omega
    have hc2 : (cl u2).card = 2 := by omega
    exact embed_K4_r6_build (S := S) (cl := cl) hv_ne hv_nonpar hspan hbelt rfl
      (fun _ _ => Finset.mem_filter) u1 u2 u3 hu1 hu2S hu3S hnc12 hnc13 hnc23 hc1 hc2 h1 hunion_eq
  · by_cases h2 : (cl u2).card = 1
    · have hc1 : (cl u1).card = 2 := by omega
      have hc3 : (cl u3).card = 2 := by omega
      have hu' : cl u1 ∪ cl u3 ∪ cl u2 = S := by
        rw [← hunion_eq]; ext x; simp only [Finset.mem_union]; tauto
      exact embed_K4_r6_build (S := S) (cl := cl) hv_ne hv_nonpar hspan hbelt rfl
        (fun _ _ => Finset.mem_filter) u1 u3 u2 hu1 hu3S hu2S hnc13 hnc12
        (fun h => hnc23 (cop_sym23 h)) hc1 hc3 h2 hu'
    · have hc2 : (cl u2).card = 2 := by omega
      have hc3 : (cl u3).card = 2 := by omega
      have hc1 : (cl u1).card = 1 := by omega
      have hu' : cl u2 ∪ cl u3 ∪ cl u1 = S := by
        rw [← hunion_eq]; ext x; simp only [Finset.mem_union]; tauto
      exact embed_K4_r6_build (S := S) (cl := cl) hv_ne hv_nonpar hspan hbelt rfl
        (fun _ _ => Finset.mem_filter) u2 u3 u1 hu2S hu3S hu1 hnc23
        (fun h => hnc12 (cop_sym23 h)) (fun h => hnc13 (cop_sym23 h)) hc2 hc3 hc1 hu'

/-- Projective classification of `r` pairwise non-parallel nonzero vectors in `ℝ³` spanning `ℝ³`
such that every vector lies in at most 3 spanned planes: they rescale to a unimodular system. -/
theorem unimodular_of_belt_le_three {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) :
    ∃ α : Fin r → ℝ, (∀ i, 0 < α i) ∧
      ∀ (I : Fin 3 → Fin r) (b : Basis (Fin 3) ℝ E3),
        (∀ j, b j = (α (I j))⁻¹ • v (I j)) →
        ∀ i j, ∃ n : ℤ, b.repr ((α i)⁻¹ • v i) j = n := by
  have hr_ge3 : 3 ≤ r := card_ge_three_of_span hspan
  have hr_le6 : r ≤ 6 := card_le_six_of_belt_le_three hv_ne hv_nonpar hspan hbelt
  have hex_embed : ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin r → ℝ) (idx : Fin r → Fin 6) (sgn : Fin r → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
    have hr_cases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · exact embed_K4_r3 hv_nonpar hspan
    · exact embed_K4_r4 hv_ne hv_nonpar hspan
    · exact embed_K4_r5 hv_ne hv_nonpar hspan hbelt
    · exact embed_K4_r6 hv_ne hv_nonpar hspan hbelt
  obtain ⟨B, α, idx, sgn, hα, hsgn, hrep⟩ := hex_embed
  exact ⟨α, hα, unimodular_of_K4_embed B α idx sgn hsgn hrep⟩


/-! ### Section 5: Shift removal, parallel/zero collapse, and final theorem -/

lemma isParallelohedron_shift {m : ℕ} (c : E3) (u : Fin m → E3)
    (hP : OMA.S_wp_in_parallelohedron.IsParallelohedron
      {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}) :
    OMA.S_wp_in_parallelohedron.IsParallelohedron (zono u) := by
  classical
  let Q : Set E3 := {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}
  have hZeq : zono u = (fun x => -c + x) '' Q := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨c + ∑ i, t i • u i, ⟨t, ht, rfl⟩, neg_add_cancel_left c _⟩
    · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (neg_add_cancel_left c _).symm⟩
  obtain ⟨⟨S, hSQ⟩, hIntQ, b, hcov, hpack⟩ := hP
  have hIntEq : interior (zono u) = (fun x => -c + x) '' interior Q := by
    rw [hZeq]
    simpa [Homeomorph.addLeft] using ((Homeomorph.addLeft (-c)).image_interior Q).symm
  refine ⟨⟨S.image (fun x => -c + x), ?_⟩, ?_, b, ?_, ?_⟩
  · have haff := AffineMap.image_convexHull (AffineEquiv.constVAdd ℝ E3 (-c)).toAffineMap (S : Set E3)
    have hcoe : ((S.image (fun x => -c + x) : Finset E3) : Set E3) =
        (AffineEquiv.constVAdd ℝ E3 (-c)).toAffineMap '' (S : Set E3) := by
      ext y; simp [AffineEquiv.constVAdd_apply, vadd_eq_add]
    rw [hcoe, ← haff, ← hSQ, hZeq]
    rfl
  · rw [hIntEq]
    exact hIntQ.image _
  · intro x
    obtain ⟨v, hv, hxv⟩ := hcov (x + c)
    refine ⟨v, hv, ?_⟩
    rw [hZeq]
    exact ⟨x + c - v, hxv, by
      dsimp only
      rw [sub_eq_add_neg, add_comm x c, add_assoc, ← add_assoc (-c), neg_add_cancel, zero_add,
        ← sub_eq_add_neg]⟩
  · intro v hv w hw hvw
    rw [Set.disjoint_left]
    rintro y ⟨z1, hz1, rfl⟩ ⟨z2, hz2, hEq⟩
    rw [hIntEq] at hz1 hz2
    obtain ⟨q1, hq1, rfl⟩ := hz1
    obtain ⟨q2, hq2, rfl⟩ := hz2
    dsimp only at hEq
    have hqeq : v + q1 = w + q2 := by
      calc v + q1 = (v + (-c + q1)) + c := by rw [add_assoc, add_comm (-c) q1, add_assoc, neg_add_cancel, add_zero]
        _ = (w + (-c + q2)) + c := by rw [← hEq]
        _ = w + q2 := by rw [add_assoc, add_comm (-c) q2, add_assoc, neg_add_cancel, add_zero]
    exact Set.disjoint_left.mp (hpack v hv w hw hvw) ⟨q1, hq1, rfl⟩ ⟨q2, hq2, hqeq.symm⟩

/-- Lexicographic positivity in `ℝ³`, selecting a canonical representative for each line. -/
def isLexPos (x : E3) : Prop :=
  0 < x 0 ∨ (x 0 = 0 ∧ 0 < x 1) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ 0 < x 2)

lemma isLexPos_or_neg {x : E3} (hx : x ≠ 0) : isLexPos x ∨ isLexPos (-x) := by
  by_cases h0 : x 0 = 0
  · by_cases h1 : x 1 = 0
    · have h2 : x 2 ≠ 0 := by
        intro h2; apply hx; ext i; fin_cases i <;> assumption
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact Or.inr (Or.inr (Or.inr ⟨by simp [h0], by simp [h1], by simp [hlt]⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨h0, h1, hgt⟩))
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [h0], by simp [hlt]⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨h0, hgt⟩))
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact Or.inr (Or.inl (by simp [hlt]))
    · exact Or.inl (Or.inl hgt)

lemma not_isLexPos_and_neg {x : E3} (h1 : isLexPos x) (h2 : isLexPos (-x)) : False := by
  rcases h1 with h | ⟨h0, h⟩ | ⟨h0, h1', h⟩ <;>
    rcases h2 with g | ⟨g0, g⟩ | ⟨g0, g1', g⟩ <;>
    simp only [PiLp.neg_apply] at * <;> linarith

lemma isLexPos_smul {t : ℝ} {x : E3} (ht : 0 < t) (hx : isLexPos x) : isLexPos (t • x) := by
  rcases hx with h | ⟨h0, h⟩ | ⟨h0, h1, h⟩
  · exact Or.inl (by simp [mul_pos ht h])
  · exact Or.inr (Or.inl ⟨by simp [h0], by simp [mul_pos ht h]⟩)
  · exact Or.inr (Or.inr ⟨by simp [h0], by simp [h1], by simp [mul_pos ht h]⟩)

/-- Canonical lexicographically-positive unit direction vector for any nonzero vector in `ℝ³`. -/
noncomputable def canonDir (x : E3) : E3 :=
  by classical exact if isLexPos x then ‖x‖⁻¹ • x else (-‖x‖⁻¹) • x

lemma canonDir_norm {x : E3} (hx : x ≠ 0) : ‖canonDir x‖ = 1 := by
  classical
  dsimp [canonDir]
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma canonDir_lexPos {x : E3} (hx : x ≠ 0) : isLexPos (canonDir x) := by
  classical
  dsimp [canonDir]
  split_ifs with h
  · exact isLexPos_smul (inv_pos.mpr (norm_pos_iff.mpr hx)) h
  · have hneg : isLexPos (-x) := (isLexPos_or_neg hx).resolve_left h
    rw [show (-‖x‖⁻¹) • x = ‖x‖⁻¹ • (-x) by rw [neg_smul, smul_neg]]
    exact isLexPos_smul (inv_pos.mpr (norm_pos_iff.mpr hx)) hneg

/-- Canonical sign `±1` such that `x = (canonSign x * ‖x‖) • canonDir x` for `x ≠ 0`. -/
noncomputable def canonSign (x : E3) : ℝ :=
  by classical exact if isLexPos x then 1 else -1

lemma canonSign_cases (x : E3) : canonSign x = 1 ∨ canonSign x = -1 := by
  classical dsimp [canonSign]; split_ifs <;> simp

lemma eq_canonSign_norm_smul_canonDir {x : E3} (hx : x ≠ 0) :
    x = (canonSign x * ‖x‖) • canonDir x := by
  classical
  dsimp [canonSign, canonDir]
  split_ifs
  · rw [one_mul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  · rw [smul_smul]; simp [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma cross3_eq_zero_of_canonDir_eq {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : canonDir x = canonDir y) : cross3 x y = 0 := by
  rw [eq_canonSign_norm_smul_canonDir hx, eq_canonSign_norm_smul_canonDir hy, h]
  rw [cross3_smul_right, cross3_antisymm, cross3_smul_right, cross3_self, smul_zero, neg_zero, smul_zero]

lemma canonDir_eq_of_cross3_eq_zero {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : cross3 x y = 0) : canonDir x = canonDir y := by
  obtain ⟨c, rfl⟩ := (cross3_eq_zero_iff hx).mp h
  have hc : c ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
  have hdx : canonDir x ≠ 0 := fun h0 => by have := canonDir_norm hx; rw [h0, norm_zero] at this; norm_num at this
  have hpar : canonDir (c • x) = (c * canonSign x * ‖x‖ / (canonSign (c • x) * ‖c • x‖)) • canonDir x := by
    have h1 := eq_canonSign_norm_smul_canonDir hx
    have h2 := eq_canonSign_norm_smul_canonDir hy
    have hs : canonSign (c • x) * ‖c • x‖ ≠ 0 := by
      rcases canonSign_cases (c • x) with hs1 | hs1 <;>
        simp [hs1, norm_ne_zero_iff.mpr hy]
    calc canonDir (c • x)
        = (canonSign (c • x) * ‖c • x‖)⁻¹ • (c • x) := by
          rw [← one_smul ℝ (canonDir (c • x)), ← inv_mul_cancel₀ hs, mul_smul, ← h2]
      _ = (canonSign (c • x) * ‖c • x‖)⁻¹ • (c • ((canonSign x * ‖x‖) • canonDir x)) := by rw [← h1]
      _ = (c * canonSign x * ‖x‖ / (canonSign (c • x) * ‖c • x‖)) • canonDir x := by
          rw [smul_smul, smul_smul]; congr 1; ring
  set t := c * canonSign x * ‖x‖ / (canonSign (c • x) * ‖c • x‖)
  have htn : |t| = 1 := by
    have := congrArg norm hpar
    rw [canonDir_norm hy, norm_smul, Real.norm_eq_abs, canonDir_norm hx, mul_one] at this
    exact this.symm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp htn with ht1 | ht1
  · rw [ht1, one_smul] at hpar; exact hpar.symm
  · rw [ht1, neg_one_smul] at hpar
    exact False.elim (not_isLexPos_and_neg (canonDir_lexPos hx) (hpar ▸ canonDir_lexPos hy))

/-- Main theorem for `wp-in-parallelohedron.R1.H1.R1.H2.R1.H3`: McMullen's unimodular scaling
criterion for 3D space-tiling zonotopes. -/
theorem unimodular_scaling_3d : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H3 := by
  classical
  intro m c u hspan hP_shift
  have hP : OMA.S_wp_in_parallelohedron.IsParallelohedron (zono u) :=
    isParallelohedron_shift c u hP_shift
  -- Collapse nonzero generators by canonical direction `canonDir`
  let nz : Finset (Fin m) := Finset.univ.filter (fun i => u i ≠ 0)
  let D : Finset E3 := nz.image (fun i => canonDir (u i))
  let r : ℕ := D.card
  let eD : Fin r ≃ D := D.equivFin.symm
  let dir : Fin r → E3 := fun k => (eD k : E3)
  let cls : Fin r → Finset (Fin m) := fun k => nz.filter (fun i => canonDir (u i) = dir k)
  let S : Fin r → ℝ := fun k => ∑ i ∈ cls k, ‖u i‖
  let v : Fin r → E3 := fun k => S k • dir k
  have hdir_prop : ∀ k : Fin r, ∃ i ∈ nz, canonDir (u i) = dir k := by
    intro k
    have hk : dir k ∈ D := (eD k).2
    simpa [D] using hk
  have hdir_norm : ∀ k : Fin r, ‖dir k‖ = 1 := by
    intro k; obtain ⟨i, hi, heq⟩ := hdir_prop k
    rw [← heq]; exact canonDir_norm (Finset.mem_filter.mp hi).2
  have hdir_lex : ∀ k : Fin r, isLexPos (dir k) := by
    intro k; obtain ⟨i, hi, heq⟩ := hdir_prop k
    rw [← heq]; exact canonDir_lexPos (Finset.mem_filter.mp hi).2
  have hS_pos : ∀ k : Fin r, 0 < S k := by
    intro k
    obtain ⟨i0, hi0, heq0⟩ := hdir_prop k
    have hi0_cls : i0 ∈ cls k := Finset.mem_filter.mpr ⟨hi0, heq0⟩
    have hpos0 : 0 < ‖u i0‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hi0).2
    exact Finset.sum_pos (fun i hi => norm_pos_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
      ⟨i0, hi0_cls⟩
  have hv_ne : ∀ k : Fin r, v k ≠ 0 := by
    intro k h0
    have := congrArg norm h0
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (hS_pos k), hdir_norm k, mul_one] at this
    linarith [hS_pos k]
  have hv_nonpar : ∀ k1 k2 : Fin r, k1 ≠ k2 → cross3 (v k1) (v k2) ≠ 0 := by
    intro k1 k2 hne h0
    have hdir_cross : cross3 (dir k1) (dir k2) = 0 := by
      have : cross3 (v k1) (v k2) = (S k1 * S k2) • cross3 (dir k1) (dir k2) := by
        dsimp [v]
        ext i; fin_cases i <;> simp [cross3] <;> ring
      rw [this] at h0
      exact (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (hS_pos k1).ne' (hS_pos k2).ne')
    have hd1 : dir k1 ≠ 0 := fun h => by have := hdir_norm k1; rw [h, norm_zero] at this; norm_num at this
    have hd2 : dir k2 ≠ 0 := fun h => by have := hdir_norm k2; rw [h, norm_zero] at this; norm_num at this
    obtain ⟨t, ht⟩ := (cross3_eq_zero_iff hd1).mp hdir_cross
    have htn : |t| = 1 := by
      have := congrArg norm ht
      rw [hdir_norm k2, norm_smul, Real.norm_eq_abs, hdir_norm k1, mul_one] at this
      exact this.symm
    have hdeq : dir k1 = dir k2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp htn with rfl | rfl
      · rw [one_smul] at ht; exact ht.symm
      · rw [neg_one_smul] at ht
        exact False.elim (not_isLexPos_and_neg (hdir_lex k1) (ht ▸ hdir_lex k2))
    exact hne (eD.injective (Subtype.ext hdeq))
  -- Map each nonzero `i` to its direction index `kOf i hi`
  let kOf : ∀ i : Fin m, u i ≠ 0 → Fin r := fun i hi =>
    eD.symm ⟨canonDir (u i), Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
  have hdir_kOf : ∀ (i : Fin m) (hi : u i ≠ 0), dir (kOf i hi) = canonDir (u i) := by
    intro i hi; dsimp [dir, kOf]; simp
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [← top_le_iff, ← hspan, Submodule.span_le]
    rintro - ⟨i, rfl⟩
    by_cases hi : u i = 0
    · rw [hi]; exact Submodule.zero_mem _
    · let k := kOf i hi
      have heq : u i = (canonSign (u i) * ‖u i‖ / S k) • v k := by
        dsimp [v]
        rw [smul_smul, div_mul_cancel₀ _ (hS_pos k).ne', hdir_kOf i hi]
        exact eq_canonSign_norm_smul_canonDir hi
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Partition sum helper: `∑ i : Fin m, f i = ∑ k : Fin r, ∑ i ∈ cls k, f i` when `f i = 0` for `u i = 0`
  have hsum_part : ∀ (f : Fin m → E3), (∀ i, u i = 0 → f i = 0) →
      ∑ i : Fin m, f i = ∑ k : Fin r, ∑ i ∈ cls k, f i := by
    intro f hf0
    have h1 : ∑ i : Fin m, f i = ∑ i ∈ nz, f i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : u i = 0 <;> simp [hi, hf0]
    rw [h1]
    have hbij : ∑ k : Fin r, ∑ i ∈ cls k, f i =
        ∑ d ∈ D, ∑ i ∈ nz.filter (fun i => canonDir (u i) = d), f i := by
      refine Finset.sum_bij (fun k _ => dir k) (fun k _ => (eD k).2)
        (fun k1 _ k2 _ h => eD.injective (Subtype.ext h))
        (fun d hd => ⟨eD.symm ⟨d, hd⟩, Finset.mem_univ _, by simp [dir]⟩)
        (fun _ _ => rfl)
    rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := fun i => canonDir (u i))
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
  -- Show `zono v = zono u`
  have hzono_eq : zono v = zono u := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      let s : Fin m → ℝ := fun i =>
        if hi : u i = 0 then 0 else canonSign (u i) * t (kOf i hi)
      refine ⟨s, fun i => ?_, ?_⟩
      · dsimp [s]; split_ifs with hi
        · simp
        · rw [abs_mul]
          have hs1 : |canonSign (u i)| = 1 := by rcases canonSign_cases (u i) with h | h <;> simp [h]
          rw [hs1, one_mul]; exact ht _
      · rw [hsum_part (fun i => s i • u i) (fun i hi => by rw [hi, smul_zero])]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hterm : ∀ i ∈ cls k, s i • u i = (t k * ‖u i‖) • dir k := by
          intro i hi
          have hi_nz : u i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hdi : canonDir (u i) = dir k := (Finset.mem_filter.mp hi).2
          have hk_eq : kOf i hi_nz = k := by
            apply eD.injective; apply Subtype.ext; simpa [dir, kOf] using hdi
          have hsq : canonSign (u i) * canonSign (u i) = 1 := by
            rcases canonSign_cases (u i) with h | h <;> simp [h]
          dsimp [s]; simp only [hi_nz, ↓reduceDIte, hk_eq]
          conv_lhs => arg 2; rw [eq_canonSign_norm_smul_canonDir hi_nz, hdi]
          rw [smul_smul]; congr 1
          calc canonSign (u i) * t k * (canonSign (u i) * ‖u i‖)
              = (canonSign (u i) * canonSign (u i)) * (t k * ‖u i‖) := by ring
            _ = t k * ‖u i‖ := by rw [hsq, one_mul]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.mul_sum]
        dsimp [v, S]; rw [smul_smul]
    · rintro ⟨s, hs, rfl⟩
      let t : Fin r → ℝ := fun k => (∑ i ∈ cls k, s i * canonSign (u i) * ‖u i‖) / S k
      refine ⟨t, fun k => ?_, ?_⟩
      · dsimp [t]
        rw [abs_div, abs_of_pos (hS_pos k), div_le_one (hS_pos k)]
        calc |∑ i ∈ cls k, s i * canonSign (u i) * ‖u i‖|
            ≤ ∑ i ∈ cls k, |s i * canonSign (u i) * ‖u i‖| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ cls k, ‖u i‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hsg : |canonSign (u i)| = 1 := by rcases canonSign_cases (u i) with h | h <;> simp [h]
              rw [abs_mul, abs_mul, hsg, mul_one, abs_of_nonneg (norm_nonneg _)]
              simpa using mul_le_mul_of_nonneg_right (hs i) (norm_nonneg (u i))
      · rw [hsum_part (fun i => s i • u i) (fun i hi => by rw [hi, smul_zero])]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hterm : ∀ i ∈ cls k, s i • u i = (s i * canonSign (u i) * ‖u i‖) • dir k := by
          intro i hi
          have hi_nz : u i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hdi : canonDir (u i) = dir k := (Finset.mem_filter.mp hi).2
          conv_lhs => rw [eq_canonSign_norm_smul_canonDir hi_nz, hdi]
          rw [smul_smul]; congr 1; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
        dsimp [t, v]
        rw [smul_smul, div_mul_cancel₀ _ (hS_pos k).ne']
  -- Apply Venkov's belt theorem (`belt_le_three`) and projective classification (`unimodular_of_belt_le_three`)
  have hbelt := belt_le_three hv_ne hv_nonpar hv_span (hzono_eq.symm ▸ hP)
  obtain ⟨α, hα, huni⟩ := unimodular_of_belt_le_three hv_ne hv_nonpar hv_span hbelt
  -- Lift positive scalings `α : Fin r → ℝ` back to `a : Fin m → ℝ`
  let a : Fin m → ℝ := fun i =>
    if hi : u i = 0 then 1 else (‖u i‖ / S (kOf i hi)) * α (kOf i hi)
  have ha_pos : ∀ i : Fin m, 0 < a i := by
    intro i; dsimp [a]; split_ifs with hi
    · exact one_pos
    · exact mul_pos (div_pos (norm_pos_iff.mpr hi) (hS_pos _)) (hα _)
  have ha_rel : ∀ (i : Fin m) (hi : u i ≠ 0),
      (a i)⁻¹ • u i = canonSign (u i) • ((α (kOf i hi))⁻¹ • v (kOf i hi)) := by
    intro i hi
    let k := kOf i hi
    have hnorm : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr hi
    have hSk : S k ≠ 0 := (hS_pos k).ne'
    have hαk : α k ≠ 0 := (hα k).ne'
    dsimp [a, v]
    simp only [hi, ↓reduceDIte]
    conv_lhs => arg 2; rw [eq_canonSign_norm_smul_canonDir hi, ← hdir_kOf i hi]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hnorm, hSk, hαk]
  refine ⟨a, ha_pos, ?_⟩
  intro I b hb i j
  have hI_ne : ∀ l : Fin 3, u (I l) ≠ 0 := by
    intro l h0
    have hbl : b l = 0 := by rw [hb l, h0, smul_zero]
    exact b.ne_zero l hbl
  let J : Fin 3 → Fin r := fun l => kOf (I l) (hI_ne l)
  let σj : Fin 3 → ℝ := fun l => canonSign (u (I l))
  have hσj_sq : ∀ l : Fin 3, σj l * σj l = 1 := by
    intro l; rcases canonSign_cases (u (I l)) with h | h <;> simp [σj, h]
  have hσj_ne : ∀ l : Fin 3, σj l ≠ 0 := by
    intro l; rcases canonSign_cases (u (I l)) with h | h <;> simp [σj, h]
  let b' : Basis (Fin 3) ℝ E3 := b.unitsSMul (fun l => Units.mk0 (σj l) (hσj_ne l))
  have hb'_eq : ∀ l : Fin 3, b' l = (α (J l))⁻¹ • v (J l) := by
    intro l
    have : b' l = σj l • b l := by simp [b', Basis.unitsSMul]
    rw [this, hb l, ha_rel (I l) (hI_ne l), smul_smul, hσj_sq l, one_smul]
  have hrepr_rel : ∀ w : E3, b.repr w j = σj j * b'.repr w j := by
    intro w
    have h1 : w = ∑ l : Fin 3, (b'.repr w l * σj l) • b l := by
      calc w = ∑ l : Fin 3, b'.repr w l • b' l := (b'.sum_repr w).symm
        _ = ∑ l : Fin 3, (b'.repr w l * σj l) • b l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have : b' l = σj l • b l := by simp [b', Basis.unitsSMul]
            rw [this, smul_smul]
    have h2 := congrArg (fun z => b.repr z j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
    linarith
  by_cases hi : u i = 0
  · refine ⟨0, ?_⟩
    rw [hi, smul_zero, map_zero]; simp
  · obtain ⟨n, hn⟩ := huni J b' hb'_eq (kOf i hi) j
    have hval : b.repr ((a i)⁻¹ • u i) j = σj j * (canonSign (u i) * (n : ℝ)) := by
      rw [hrepr_rel, ha_rel i hi, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hn]
    rcases canonSign_cases (u (I j)) with h1 | h1 <;> rcases canonSign_cases (u i) with h2 | h2
    · exact ⟨n, by rw [hval]; simp [σj, h1, h2]⟩
    · exact ⟨-n, by rw [hval]; simp [σj, h1, h2]⟩
    · exact ⟨-n, by rw [hval]; simp [σj, h1, h2]⟩
    · exact ⟨n, by rw [hval]; simp [σj, h1, h2]⟩

end OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H3

theorem OMA.asm_leaf4 : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H3 :=
  OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H3.unimodular_scaling_3d
end ASM4

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1.H2 :=
  OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.main OMA.asm_leaf2 OMA.asm_leaf3 OMA.asm_leaf4
