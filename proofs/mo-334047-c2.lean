import OMAStatements.S_mo_334047_c2

open Filter Topology Matrix Finset ComplexConjugate
open scoped Matrix.Norms.Operator
open OMA.S_mo_334047_c2

namespace VandermondeSpectrum

private lemma unit_node (t : ℝ) : ‖node t‖ = 1 := by
  simp [node, Complex.norm_exp]

private noncomputable def gram (z : ℂ) (n : ℕ) := (vand z n)ᴴ * vand z n

private lemma herm (z : ℂ) (n : ℕ) : (gram z n).IsHermitian :=
  isHermitian_conjTranspose_mul_self _

private lemma gram_entry {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (hn : z ^ n = 1)
    (i j : Fin n) :
    gram z n i j = if z ^ i.val = z ^ j.val then (n : ℂ) else 0 := by
  let w := conj (z ^ i.val) * z ^ j.val
  have hu : conj (z ^ i.val) * z ^ i.val = 1 := by
    rw [Complex.conj_mul', norm_pow, hz]
    simp
  have eq : gram z n i j = ∑ l ∈ range n, w ^ l := by
    rw [← Fin.sum_univ_eq_sum_range, gram, Matrix.mul_apply]
    refine sum_congr rfl fun l _ => ?_
    simp only [vand, conjTranspose_apply, of_apply, Complex.star_def, w,
      mul_pow, ← map_pow, ← pow_mul, Nat.mul_comm l.val]
  rw [eq]
  split_ifs with h
  · have hw : w = 1 := by unfold w; rw [← h, hu]
    simp [hw]
  · have hw : w ≠ 1 := by
      intro he
      apply h
      have hc : conj (z ^ i.val) ≠ 0 := left_ne_zero_of_mul_eq_one hu
      exact mul_left_cancel₀ hc (hu.trans he.symm)
    have hp : w ^ n = 1 := by
      unfold w
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i.val,
        Nat.mul_comm j.val, pow_mul, pow_mul, hn]
      simp
    exact (mul_eq_zero.mp ((geom_sum_mul w n).trans (by rw [hp, sub_self]))).resolve_right
      (sub_ne_zero.mpr hw)

private lemma repeats {z : ℂ} {q : ℕ} (hq : 0 < q) (hz : IsPrimitiveRoot z q)
    (k i : ℕ) : (∑ l ∈ range (k * q), if z ^ l = z ^ i then (1 : ℂ) else 0) = k := by
  have eq : ∀ l : ℕ, z ^ l = z ^ i ↔ l % q = i % q := by
    intro l
    rw [(hz.isOfFinOrder hq.ne').pow_eq_pow_iff_modEq, ← hz.eq_orderOf]
    rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ]
    congr 1
    have base : (∑ l ∈ range q, if l = i % q then (1 : ℂ) else 0) = 1 := by
      simp [Nat.mod_lt i hq]
    refine Eq.trans (sum_congr rfl ?_) base
    intro l hl
    simp only [eq, Nat.mul_comm k q, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hl)]

private lemma gram_square {z : ℂ} {q : ℕ} (hq : 0 < q) (hz : IsPrimitiveRoot z q)
    (k : ℕ) :
    gram z (k*q) * gram z (k*q) =
      ((k : ℝ) * (↑(k*q) : ℝ)) • gram z (k*q) := by
  let n := k*q
  have hn : z ^ n = 1 := by rw [show n = q*k from Nat.mul_comm _ _, pow_mul, hz.pow_eq_one, one_pow]
  have he := gram_entry (hz.norm'_eq_one hq.ne') hn
  ext i j
  change (gram z n * gram z n) i j = (((k : ℝ) * n) • gram z n) i j
  rw [Matrix.mul_apply, Matrix.smul_apply]
  have hc : (∑ l : Fin n, if z ^ l.val = z ^ i.val then (1 : ℂ) else 0) = k := by
    rw [Fin.sum_univ_eq_sum_range (fun l => if z ^ l = z ^ i.val then (1 : ℂ) else 0)]
    exact repeats hq hz k i.val
  calc
    _ = ∑ l : Fin n, (if z ^ l.val = z ^ i.val then (1 : ℂ) else 0) *
        ((n : ℂ) * gram z n i j) := by
      refine sum_congr rfl fun l _ => ?_
      rw [he, he, he]
      by_cases h : z ^ l.val = z ^ i.val
      · simp [h]
      · simp [h, Ne.symm h]
    _ = _ := by
      rw [← Finset.sum_mul, hc, Complex.real_smul]
      push_cast
      ring

private lemma special_spectrum {z : ℂ} {q : ℕ} (hq : 0 < q) (hz : IsPrimitiveRoot z q)
    (k : ℕ) {x : ℝ} (hx : x ∈ spectrum ℝ (gram z (k*q))) :
    x = 0 ∨ x = k * (↑(k*q) : ℝ) := by
  rw [(herm z (k*q)).spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  let H := herm z (k*q)
  let v := (H.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    simpa only [v, ne_eq, WithLp.ofLp_eq_zero] using H.eigenvectorBasis.orthonormal.ne_zero i
  have h := congrArg (fun A : Matrix (Fin (k*q)) (Fin (k*q)) ℂ => A *ᵥ v)
    (gram_square hq hz k)
  have he : gram z (k*q) *ᵥ v = H.eigenvalues i • v := H.mulVec_eigenvectorBasis i
  rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, Matrix.smul_mulVec, he,
    smul_smul, smul_smul] at h
  have e := smul_left_injective ℝ hv h
  exact or_iff_not_imp_left.mpr fun hne => mul_right_cancel₀ hne e

private lemma trace_sum {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (∑ i, (herm z n).eigenvalues i) = (n : ℝ) * n := by
  have hd : ∀ i, gram z n i i = (n : ℂ) := by
    intro i
    simp only [gram, Matrix.mul_apply, vand, conjTranspose_apply, of_apply, Complex.star_def,
      Complex.conj_mul', norm_pow, hz]
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  refine (herm z n).trace_eq_sum_eigenvalues.symm.trans ?_
  simp [Matrix.trace, hd, Matrix.diag_apply]

/- 迹为 n²。把每项舍入到 0 或 kn 后，总误差小于 n，
   而改变一个大特征值的计数会使舍入和至少改变 n。 -/
private lemma count_large {k q n : ℕ} (hk : 0 < k) (hn : 0 < n) (he : n = k*q)
    (a : Fin n → ℝ) (s : Finset (Fin n)) (hsum : ∑ i, a i = (n : ℝ) * n)
    (hs : ∀ i, |a i - (if i ∈ s then (k : ℝ)*n else 0)| < 1) :
    s.card = q := by
  have h : |(n : ℝ) * n - s.card * ((k : ℝ) * n)| < n := by
    have heq : (∑ i : Fin n, if i ∈ s then (k : ℝ)*n else 0) =
        s.card * ((k : ℝ) * n) := by
      rw [← sum_filter]
      simp
    rw [← hsum, ← heq, ← sum_sub_distrib]
    have : NeZero n := ⟨hn.ne'⟩
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    simpa using sum_lt_sum_of_nonempty (univ_nonempty (α := Fin n)) (fun i _ => hs i)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos hn'] at h
  have h1 : |(n : ℝ) - s.card * k| < 1 := by
    apply lt_of_mul_lt_mul_right _ hn'.le
    rwa [one_mul]
  obtain ⟨hl, hu⟩ := abs_lt.mp h1
  have hl' : s.card * k < n + 1 := by
    exact_mod_cast (show (s.card : ℝ) * k < (n : ℝ) + 1 by linarith)
  have hu' : n < s.card * k + 1 := by
    exact_mod_cast (show (n : ℝ) < (s.card : ℝ) * k + 1 by linarith)
  apply Nat.eq_of_mul_eq_mul_right hk
  rw [Nat.mul_comm q, ← he]
  omega

private def bands (b ε : ℝ) : Set ℝ :=
  {x | (|x| < 1 ∧ Real.sqrt x < ε) ∨
    (|x - b| < 1 ∧ |Real.sqrt x - Real.sqrt b| < ε)}

private lemma bands_open (b ε : ℝ) : IsOpen (bands b ε) := by
  change IsOpen (({x : ℝ | |x| < 1} ∩ {x | Real.sqrt x < ε}) ∪
    ({x : ℝ | |x - b| < 1} ∩ {x | |Real.sqrt x - Real.sqrt b| < ε}))
  apply IsOpen.union <;> apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

private lemma bands_clustered {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (t ε : ℝ) (h : spectrum ℝ (gram (node t) (k*q)) ⊆
      bands ((k : ℝ) * (↑(k*q) : ℝ)) ε) : clustered (node t) k q ε := by
  classical
  let n := k*q
  let b : ℝ := (k : ℝ) * n
  let a := (herm (node t) n).eigenvalues
  let s := univ.filter fun i => |a i - b| < 1 ∧ |Real.sqrt (a i) - Real.sqrt b| < ε
  have mem : ∀ i, i ∈ s ↔ |a i - b| < 1 ∧ |Real.sqrt (a i) - Real.sqrt b| < ε := by
    simp [s]
  have small (i) (hi : i ∉ s) : |a i| < 1 ∧ Real.sqrt (a i) < ε :=
    (h ((herm (node t) n).eigenvalues_mem_spectrum_real i)).resolve_right
      (mt (mem i).mpr hi)
  refine ⟨s, count_large hk (Nat.mul_pos hk hq) rfl a s (trace_sum (unit_node t) n) ?_,
    fun i hi => ((mem i).mp hi).2, fun i hi => (small i hi).2⟩
  intro i
  split_ifs with hi
  · exact ((mem i).mp hi).1
  · rw [sub_zero]
    exact (small i hi).1

private lemma near_rat (r : ℚ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (r : ℝ), clustered (node t) k r.den ε := by
  let n := k * r.den
  let b : ℝ := (k : ℝ) * n
  have hroot : IsPrimitiveRoot (node r) r.den := by
    simpa only [node, Complex.ofReal_ratCast] using Complex.isPrimitiveRoot_exp_rat r
  have hsub : spectrum ℝ (gram (node r) n) ⊆ bands b ε := by
    intro x hx
    rcases special_spectrum r.den_pos hroot k hx with h | h
    · left
      simp [h, hε]
    · right
      change x = b at h
      simp [h, hε]
  have hv : Continuous (fun t : ℝ => vand (node t) n) := by
    apply continuous_matrix
    intro i j
    simp only [vand, of_apply, node]
    fun_prop
  have hc : Continuous (fun t : ℝ => gram (node t) n) :=
    hv.matrix_conjTranspose.matrix_mul hv
  have hu := (upperHemicontinuous_spectrum ℝ (Matrix (Fin n) (Fin n) ℂ)).forall_isOpen
    (gram (node r) n) (bands b ε) (bands_open b ε) hsub
  exact ((hc.tendsto (r : ℝ)).eventually hu).mono fun t ht =>
    bands_clustered hk r.den_pos t ε ht

/- 分母有下界的有理数仍然稠密。先在无理点附近排除小分母。 -/
private lemma generic_cluster {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ t in residual ℝ, ∃ q > m, clustered (node t) k q ε := by
  let S := {t : ℝ | ∃ q > m, clustered (node t) k q ε}
  have hd : Dense (interior S) := by
    apply Dense.of_closure
    apply dense_irrational.mono
    intro x hx
    change Irrational x at hx
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ r : ℚ, r.den ≤ m → a ≤ dist x r :=
      (hx.eventually_forall_le_dist_cast_rat_of_den_le m).filter_mono nhdsWithin_le_nhds
    obtain ⟨a, ha, ha0⟩ := (he.and self_mem_nhdsWithin).exists
    change 0 < a at ha0
    obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_dist_lt x (lt_min hδ ha0)
    have hm : m < r.den := lt_of_not_ge fun h => (not_lt_of_ge (ha r h)) (lt_min_iff.mp hr).2
    refine ⟨r, mem_interior_iff_mem_nhds.mpr ?_, (lt_min_iff.mp hr).1⟩
    exact (near_rat r hk hε).mono fun t ht => ⟨r.den, hm, ht⟩
  exact mem_of_superset (residual_of_dense_open isOpen_interior hd) interior_subset

end VandermondeSpectrum

open VandermondeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_334047_c2.main := by
  have all : ∀ᶠ t in residual ℝ, ∀ k l m : ℕ,
      ∃ q > m, clustered (node t) (k+1) q (1 / ((l : ℝ) + 1)) := by
    apply eventually_countable_forall.mpr
    intro k
    apply eventually_countable_forall.mpr
    intro l
    apply eventually_countable_forall.mpr
    intro m
    exact generic_cluster (Nat.succ_pos k) (by positivity) m
  filter_upwards [eventually_residual_irrational, all] with t ht h
  refine ⟨ht, unit_node t, ?_⟩
  intro k hk ε hε m
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨q, hq, s, hs, hbig, hsmall⟩ := h k l m
  exact ⟨q, hq, s, hs, fun i hi => (hbig i hi).trans hl, fun i hi => (hsmall i hi).trans hl⟩
