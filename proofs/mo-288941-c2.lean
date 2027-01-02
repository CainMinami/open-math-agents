import OMAStatements.S_mo_288941_c2

noncomputable section
open scoped Topology InnerProductSpace lp
open Filter ContinuousLinearMapWOT
open OMA.S_mo_288941_c2

namespace TreeShift

variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/- 在基上算出伴随，再由稠密性得到余等距关系。 -/
lemma double (b : HilbertBasis V ℂ H) (S : H →L[ℂ] H) (c : V → V)
    (hc : ∀ w, ∃ a d, a ≠ d ∧ ∀ v, c v = w ↔ v = a ∨ v = d)
    (hs : ∀ v, S (b v) = b (c v)) :
    S * star S = (2 : ℂ) • (1 : H →L[ℂ] H) := by
  classical
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, d, had, h⟩ := hc w
  have ha := (h a).mpr (Or.inl rfl)
  have hd := (h d).mpr (Or.inr rfl)
  have hadj : star S (b w) = b a + b d := by
    apply b.repr.injective
    apply lp.ext
    funext v
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hs, inner_add_right]
    have ho := orthonormal_iff_ite.mp b.orthonormal
    by_cases hva : v = a
    · subst v
      simp [ha, ho, had, b.orthonormal.norm_eq_one]
    by_cases hvd : v = d
    · subst v
      simp [hd, ho, Ne.symm had, b.orthonormal.norm_eq_one]
    simp [ho, h, hva, hvd]
  change S (star S (b w)) = (2 : ℂ) • b w
  rw [hadj, map_add, hs, hs, ha, hd, two_smul]

/- 归一化的反向移位的伴随幂在所有向量上趋于零。 -/
lemma pureShift [Nontrivial H] (b : HilbertBasis V ℂ H) (U : H →L[ℂ] H)
    (hu : star U * U = 1) (c : V → V) (r : ℂ) (hr : ‖r‖ < 1)
    (hs : ∀ v, star U (b v) = r • b (c v)) :
    Tendsto (fun n : ℕ => ofCLM (U ^ n * star U ^ n)) atTop (𝓝 0) := by
  have hn : ‖U‖ = 1 := by
    have e := CStarRing.norm_star_mul_self (x := U)
    rw [hu, norm_one] at e
    nlinarith [norm_nonneg U]
  have hp (n : ℕ) : ‖star U ^ n‖ ≤ 1 := by
    simpa [hn] using norm_pow_le (star U) n
  have he : Equicontinuous (fun n : ℕ => ⇑(star U ^ n)) := by
    refine (LipschitzWith.uniformEquicontinuous _ 1 fun n => ?_).equicontinuous
    exact (star U ^ n).lipschitz.weaken (by exact_mod_cast hp n)
  have hb (n : ℕ) (v : V) : ‖(star U ^ n) (b v)‖ = ‖r‖ ^ n := by
    induction n generalizing v with
    | zero => simp [b.orthonormal.norm_eq_one]
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, hs, map_smul, norm_smul, ih, pow_succ']
  have ht (x : H) : Tendsto (fun n : ℕ => (star U ^ n) x) atTop (𝓝 0) := by
    have hx : x ∈ closure (↑(Submodule.span ℂ (Set.range b)) : Set H) :=
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) x
    refine closure_minimal ?_ (he.isClosed_setOfPred_tendsto
      (l := atTop) (continuous_const (y := (0 : H)))) hx
    intro y hy
    change y ∈ Submodule.span ℂ (Set.range b) at hy
    change Tendsto (fun n : ℕ => (star U ^ n) y) atTop (𝓝 0)
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, rfl⟩ := hz
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hb]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr
    | zero => simp
    | add z w _ _ hz hw => simpa only [map_add, add_zero] using hz.add hw
    | smul a z _ hz => simpa only [map_smul, smul_zero] using hz.const_smul a
  apply tendsto_iff_forall_inner_apply_tendsto.mpr
  intro x y
  have htx : Tendsto (fun n : ℕ => (U ^ n) ((star U ^ n) x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (ht x))
    apply ((U ^ n).le_of_opNorm_le (show ‖U ^ n‖ ≤ 1 by simpa [hn] using norm_pow_le U n) _).trans
    rw [one_mul]
  exact (tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) htx

section Algebraic

variable {R : Type} [Ring R] [StarRing R]

def defect (U : R) := 1 - U * star U
def col (U : R) (i : ℕ) := U ^ i * defect U
def mat (U : R) (i j : ℕ) := col U i * star (col U j)

@[simp] lemma defect_star (U : R) : star (defect U) = defect U := by
  simp [defect]

lemma kill {U : R} (hu : star U * U = 1) : defect U * U = 0 := by
  rw [defect, sub_mul, mul_assoc, hu, one_mul, mul_one, sub_self]

lemma kill' {U : R} (hu : star U * U = 1) : star U * defect U = 0 := by
  simpa using congrArg star (kill hu)

lemma idem {U : R} (hu : star U * U = 1) : defect U * defect U = defect U := by
  calc
    _ = defect U * (1 - U * star U) := rfl
    _ = _ := by rw [mul_sub, mul_one, ← mul_assoc, kill hu, zero_mul, sub_zero]

@[simp] lemma col_zero (U : R) : col U 0 = defect U := by simp [col]
lemma col_succ (U : R) (i : ℕ) : col U (i+1) = U * col U i := by
  rw [col, col, pow_succ', mul_assoc]

lemma col_idem {U : R} (hu : star U * U = 1) (i : ℕ) :
    col U i * defect U = col U i := by rw [col, mul_assoc, idem hu]

lemma col_prod {U : R} (hu : star U * U = 1) (i j : ℕ) :
    star (col U i) * col U j = if i = j then defect U else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [idem hu]
    | succ j => rw [col_zero, defect_star, col_succ, ← mul_assoc, kill hu]; simp
  | succ i ih =>
    cases j with
    | zero => rw [col_succ, star_mul, col_zero, mul_assoc, kill' hu]; simp
    | succ j =>
      rw [col_succ, col_succ, star_mul, mul_assoc, ← mul_assoc (star U), hu, one_mul, ih]
      simp

lemma mat_star (U : R) (i j : ℕ) : star (mat U i j) = mat U j i := by
  simp [mat]

lemma mat_mul {U : R} (hu : star U * U = 1) (i j k l : ℕ) :
    mat U i j * mat U k l = if j = k then mat U i l else 0 := by
  unfold mat
  rw [mul_assoc, ← mul_assoc (star (col U j)), col_prod hu]
  split
  · rw [← mul_assoc, col_idem hu]
  · simp

lemma mat_zero {U : R} (hu : star U * U = 1) : mat U 0 0 = defect U := by
  simp [mat, idem hu]

lemma mat_formula {U : R} (hu : star U * U = 1) (i j : ℕ) :
    mat U i j = U ^ i * defect U * star U ^ j := by
  rw [mat, col, col, star_mul, defect_star, star_pow, ← mul_assoc, mul_assoc (U ^ i), idem hu]

lemma partialSum {U : R} (hu : star U * U = 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, mat U i i = 1 - U ^ n * star U ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, mat_formula hu, defect, pow_succ U, pow_succ' (star U)]
    simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    abel

/- 一个生成字作用在缺陷投影上，只可能留下一个列算子或零。 -/
lemma word_col {U : R} (hu : star U * U = 1) {T : R}
    (hT : T ∈ Submonoid.closure ({U} ∪ star ({U} : Set R))) :
    T * defect U = 0 ∨ ∃ i, T * defect U = col U i := by
  induction hT using Submonoid.closure_induction_left with
  | one => exact Or.inr ⟨0, by simp⟩
  | mul_left x hx y _ ih =>
    rw [mul_assoc]
    rcases ih with h | ⟨i, h⟩
    · exact Or.inl (by rw [h, mul_zero])
    rw [h]
    rcases hx with hx | hx
    · have : x = U := hx
      exact Or.inr ⟨i+1, by rw [this, col_succ]⟩
    · have : star x = U := hx
      rw [show x = star U by rw [← this, star_star]]
      cases i with
      | zero => exact Or.inl (by rw [col_zero, kill' hu])
      | succ i => exact Or.inr ⟨i, by rw [col_succ, ← mul_assoc, hu, one_mul]⟩

variable [Algebra ℂ R] [StarModule ℂ R]

lemma poly_corner {U : R} (hu : star U * U = 1) {T : R}
    (hT : T ∈ StarAlgebra.adjoin ℂ {U}) :
    defect U * T * defect U ∈ Submodule.span ℂ {defect U} := by
  change T ∈ (StarAlgebra.adjoin ℂ {U}).toSubalgebra.toSubmodule at hT
  rw [StarAlgebra.adjoin_eq_span] at hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rw [mul_assoc]
    rcases word_col hu hx with h | ⟨i, h⟩
    · rw [h, mul_zero]; exact Submodule.zero_mem _
    rw [h]
    cases i with
    | zero => rw [col_zero, idem hu]; exact Submodule.subset_span (Set.mem_singleton _)
    | succ i =>
      rw [col_succ, ← mul_assoc, kill hu, zero_mul]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

end Algebraic

section Blocks

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

def block (U : R) (n : ℕ) : Set R :=
  {X | ∃ i < n, ∃ j < n, X = mat U i j}

def stage (U : R) (n : ℕ) := StarAlgebra.adjoin ℂ (block U n)

lemma in_stage (U : R) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    mat U i j ∈ stage U n :=
  StarAlgebra.subset_adjoin ℂ (block U n) ⟨i, hi, j, hj, rfl⟩

lemma increasing (U : R) : Monotone (stage U) := by
  intro n m h
  apply StarAlgebra.adjoin_mono
  rintro X ⟨i, hi, j, hj, rfl⟩
  exact ⟨i, hi.trans_le h, j, hj.trans_le h, rfl⟩

lemma mat_mem (U : R) (i j : ℕ) : mat U i j ∈ StarAlgebra.adjoin ℂ {U} := by
  have h : U ∈ StarAlgebra.adjoin ℂ {U} := StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton U)
  have hp : defect U ∈ StarAlgebra.adjoin ℂ {U} :=
    sub_mem (one_mem _) (mul_mem h (star_mem h))
  exact mul_mem (mul_mem (pow_mem h i) hp) (star_mem (mul_mem (pow_mem h j) hp))

lemma stage_le (U : R) (n : ℕ) : stage U n ≤ StarAlgebra.adjoin ℂ {U} := by
  apply StarAlgebra.adjoin_le
  rintro _ ⟨i, _, j, _, rfl⟩
  exact mat_mem U i j

/- 有限块中生成的每个字是单位元、零或块中的一个矩阵单位。 -/
lemma stage_finite {U : R} (hu : star U * U = 1) (n : ℕ) :
    FiniteDimensional ℂ (stage U n) := by
  have hf : (block U n).Finite := by
    refine (Set.finite_range (fun p : Fin n × Fin n => mat U p.1 p.2)).subset ?_
    rintro _ ⟨i, hi, j, hj, rfl⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  have hc : (↑(Submonoid.closure (block U n ∪ star (block U n))) : Set R) ⊆
      insert 1 (insert 0 (block U n)) := by
    intro x hx
    change x ∈ Submonoid.closure _ at hx
    induction hx using Submonoid.closure_induction_left with
    | one => exact Set.mem_insert _ _
    | mul_left x hx y _ ih =>
      have hm : x ∈ block U n := by
        rcases hx with h | h
        · exact h
        change star x ∈ block U n at h
        obtain ⟨i, hi, j, hj, e⟩ := h
        exact ⟨j, hj, i, hi, by rw [← mat_star, ← e, star_star]⟩
      rcases ih with h | h | h
      · rw [show y = 1 from h, mul_one]
        exact Or.inr (Or.inr hm)
      · rw [show y = 0 from h, mul_zero]
        exact Or.inr (Or.inl rfl)
      · obtain ⟨i, hi, j, _, rfl⟩ := hm
        obtain ⟨k, _, l, hl, rfl⟩ := h
        rw [mat_mul hu]
        split
        · exact Or.inr (Or.inr ⟨i, hi, l, hl, rfl⟩)
        · exact Or.inr (Or.inl rfl)
  change FiniteDimensional ℂ (StarAlgebra.adjoin ℂ (block U n)).toSubalgebra.toSubmodule
  rw [StarAlgebra.adjoin_eq_span]
  exact FiniteDimensional.span_of_finite ℂ (((hf.insert 0).insert 1).subset hc)

end Blocks

omit [CompleteSpace H] in
lemma leftCont (A : H →WOT[ℂ] H) : Continuous (fun X : H →WOT[ℂ] H => A * X) :=
  continuous_postcomp (E := H) (σ₁₂ := RingHom.id ℂ) (σ₁₃ := RingHom.id ℂ) A

omit [CompleteSpace H] in
lemma rightCont (A : H →WOT[ℂ] H) : Continuous (fun X : H →WOT[ℂ] H => X * A) :=
  continuous_precomp (G := H) (σ₂₃ := RingHom.id ℂ) (σ₁₃ := RingHom.id ℂ) A

omit [CompleteSpace H] in
lemma scaleLeft (z : ℂ) (X Y : H →WOT[ℂ] H) : (z • X) * Y = z • (X * Y) := rfl

omit [CompleteSpace H] in
lemma scaleRight (z : ℂ) (X Y : H →WOT[ℂ] H) : X * (z • Y) = z • (X * Y) := by
  apply ContinuousLinearMapWOT.ext
  intro x
  exact map_smul X.toCLM z (Y x)

def alg (U : H →WOT[ℂ] H) : Set (H →WOT[ℂ] H) :=
  closure (StarAlgebra.adjoin ℂ {U} : Set (H →WOT[ℂ] H))

/- 固定两个矩阵单位后的压缩是弱算子连续的。 -/
lemma compress {U : H →WOT[ℂ] H} (hu : star U * U = 1) {T : H →WOT[ℂ] H} (ht : T ∈ alg U) (i j : ℕ) :
    ∃ z : ℂ, mat U i i * T * mat U j j = z • mat U i j := by
  let L := Submodule.span ℂ ({mat U i j} : Set (H →WOT[ℂ] H))
  let f : (H →WOT[ℂ] H) → (H →WOT[ℂ] H) := fun X => mat U i i * X * mat U j j
  have hf : Continuous f := (rightCont _).comp (leftCont _)
  suffices h : f T ∈ L by
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨z, hz.symm⟩
  refine closure_minimal ?_ ((L.closed_of_finiteDimensional).preimage hf) ht
  intro X hx
  have hm : U ∈ StarAlgebra.adjoin ℂ {U} := StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton U)
  have hy : star U ^ i * X * U ^ j ∈ StarAlgebra.adjoin ℂ {U} :=
    mul_mem (mul_mem (pow_mem (star_mem hm) _) hx) (pow_mem hm _)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (poly_corner hu hy)
  change mat U i i * X * mat U j j ∈ Submodule.span ℂ {mat U i j}
  apply Submodule.mem_span_singleton.mpr
  refine ⟨z, ?_⟩
  simp only [mat_formula hu]
  calc
    _ = U ^ i * (z • defect U) * star U ^ j := by rw [scaleRight, scaleLeft]
    _ = _ := by rw [hz]; simp only [mul_assoc]

def cuts (U : H →WOT[ℂ] H) (n : ℕ) := ∑ i ∈ Finset.range n, mat U i i

lemma units_mem (U : H →WOT[ℂ] H) (i j : ℕ) : mat U i j ∈ alg U :=
  subset_closure (mat_mem U i j)

/- 中心元在 00 角取的标量，沿各列相同。 -/
lemma factor {U : H →WOT[ℂ] H} (hu : star U * U = 1)
    (hq : Tendsto (cuts U) atTop (𝓝 1)) : IsFactor (alg U) := by
  intro T ht hc
  obtain ⟨z, hz⟩ := compress hu ht 0 0
  have h0 : T * mat U 0 0 = z • mat U 0 0 := by
    rw [← hz, ← hc _ (units_mem U 0 0), mul_assoc]
    simp only [mat_mul hu, ↓reduceIte]
  have hi (i : ℕ) : T * mat U i i = z • mat U i i := by
    calc
      _ = T * (mat U i 0 * (mat U 0 0 * mat U 0 i)) := by simp [mat_mul hu]
      _ = _ := by
        rw [← mul_assoc, hc _ (units_mem U i 0), mul_assoc, ← mul_assoc T, h0,
          scaleLeft, scaleRight]
        simp [mat_mul hu]
  have he (n : ℕ) : T * cuts U n = z • cuts U n := by
    simp only [cuts, Finset.mul_sum, hi, Finset.smul_sum]
  have hl : Tendsto (fun n => T * cuts U n) atTop (𝓝 (T * 1)) :=
    ((leftCont T).tendsto _).comp hq
  have hr : Tendsto (fun n => T * cuts U n) atTop (𝓝 (z • (1 : H →WOT[ℂ] H))) := by
    simp_rw [he]
    exact hq.const_smul z
  exact ⟨z, by simpa only [mul_one] using tendsto_nhds_unique hl hr⟩

/- 两次分别取弱极限，不需要乘法关于弱算子拓扑联合连续。 -/
lemma dense_blocks {U : H →WOT[ℂ] H} (hu : star U * U = 1)
    (hq : Tendsto (cuts U) atTop (𝓝 1)) :
    alg U ⊆ closure (⋃ n, (Submodule.span ℂ (block U n) : Set (H →WOT[ℂ] H))) := by
  intro T ht
  let D := closure (⋃ n, (Submodule.span ℂ (block U n) : Set (H →WOT[ℂ] H)))
  have hd : IsClosed D := isClosed_closure
  have hmn (m n : ℕ) : cuts U m * T * cuts U n ∈ D := by
    refine subset_closure (Set.mem_iUnion.mpr ⟨max m n, ?_⟩)
    change cuts U m * T * cuts U n ∈ Submodule.span ℂ (block U (max m n))
    unfold cuts
    rw [Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun i hi => ?_
    rw [Finset.mul_sum]
    refine sum_mem fun j hj => ?_
    obtain ⟨z, hz⟩ := compress hu ht i j
    rw [hz]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i, (Finset.mem_range.mp hi).trans_le (le_max_left _ _),
      j, (Finset.mem_range.mp hj).trans_le (le_max_right _ _), rfl⟩
  have hm (m : ℕ) : cuts U m * T ∈ D := by
    have hlim : Tendsto (fun n => cuts U m * T * cuts U n) atTop (𝓝 (cuts U m * T)) := by
      simpa only [Function.comp_def, mul_one] using ((leftCont (cuts U m * T)).tendsto 1).comp hq
    exact hd.mem_of_tendsto hlim (Eventually.of_forall (hmn m))
  have hlim : Tendsto (fun m => cuts U m * T) atTop (𝓝 T) := by
    simpa only [Function.comp_def, one_mul] using ((rightCont T).tendsto 1).comp hq
  exact hd.mem_of_tendsto hlim (Eventually.of_forall hm)

lemma matrix_span {U : H →WOT[ℂ] H} (hu : star U * U = 1)
    (hq : Tendsto (cuts U) atTop (𝓝 1)) :
    alg U = closure (Submodule.span ℂ (Set.range (fun p : ℕ × ℕ => mat U p.1 p.2)) :
      Set (H →WOT[ℂ] H)) := by
  apply Set.Subset.antisymm
  · refine (dense_blocks hu hq).trans (closure_mono (Set.iUnion_subset fun n => ?_))
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_mono
    rintro X ⟨i, _, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩
  · apply closure_mono
    change Submodule.span ℂ _ ≤ (StarAlgebra.adjoin ℂ {U}).toSubalgebra.toSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact mat_mem U i j

lemma hyperfinite {U : H →WOT[ℂ] H} (hu : star U * U = 1)
    (hq : Tendsto (cuts U) atTop (𝓝 1)) : IsHyperfinite (alg U) := by
  refine ⟨stage U, increasing U, stage_finite hu, Set.Subset.antisymm ?_ ?_⟩
  · exact closure_mono (Set.iUnion_subset fun n => stage_le U n)
  refine (dense_blocks hu hq).trans (closure_mono (Set.iUnion_mono fun n => ?_))
  change Submodule.span ℂ (block U n) ≤ (stage U n).toSubalgebra.toSubmodule
  exact Submodule.span_le.mpr (StarAlgebra.subset_adjoin ℂ (block U n))

lemma classify [Nontrivial H] (U : H →WOT[ℂ] H) (hu : star U * U = 1)
    (ht : Tendsto (fun n : ℕ => U ^ n * star U ^ n) atTop (𝓝 0)) :
    IsFactor (alg U) ∧ IsTypeIInf (alg U) ∧ IsHyperfinite (alg U) := by
  have hq : Tendsto (cuts U) atTop (𝓝 1) := by
    change Tendsto (fun n => cuts U n) atTop (𝓝 1)
    simpa only [cuts, partialSum hu, sub_zero] using
      (tendsto_const_nhds (x := (1 : H →WOT[ℂ] H))).sub ht
  refine ⟨factor hu hq, ?_, hyperfinite hu hq⟩
  refine ⟨mat U, units_mem U, ?_, mat_star U, mat_mul hu, hq,
    matrix_span hu hq, fun T hT => compress hu hT 0 0⟩
  intro he
  rw [mat_zero hu, defect, sub_eq_zero] at he
  have h1 : Tendsto (fun n : ℕ => U ^ n * star U ^ n) atTop (𝓝 1) := by
    simp_rw [fun n => pow_mul_pow_eq_one n he.symm]
    exact tendsto_const_nhds
  have h01 := tendsto_nhds_unique ht h1
  exact zero_ne_one (congrArg toCLM h01 : (0 : H →L[ℂ] H) = 1)

lemma sameAlgebra (S U : H →L[ℂ] H) {r : ℂ} (hr : r ≠ 0)
    (hs : star U = r • S) : generated S = alg (ofCLM U) := by
  have e : star (ofCLM U) = r • ofCLM S := congrArg ofCLM hs
  suffices h : StarAlgebra.adjoin ℂ {ofCLM S} = StarAlgebra.adjoin ℂ {ofCLM U} by
    unfold generated alg
    rw [h]
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    have hm : ofCLM U ∈ StarAlgebra.adjoin ℂ {ofCLM U} :=
      StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _)
    have he := star_mem hm
    rw [e] at he
    change ofCLM S ∈ StarAlgebra.adjoin ℂ {ofCLM U}
    simpa only [inv_smul_smul₀ hr] using
      (StarAlgebra.adjoin ℂ {ofCLM U}).smul_mem he r⁻¹
  · apply StarAlgebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    have hm : ofCLM S ∈ StarAlgebra.adjoin ℂ {ofCLM S} :=
      StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _)
    have he := (StarAlgebra.adjoin ℂ {ofCLM S}).smul_mem hm r
    rw [← e] at he
    change ofCLM U ∈ StarAlgebra.adjoin ℂ {ofCLM S}
    simpa only [star_star] using star_mem he

lemma tree [Nontrivial H] (b : HilbertBasis V ℂ H) (S : H →L[ℂ] H) (c : V → V)
    (hc : ∀ w, ∃ a d, a ≠ d ∧ ∀ v, c v = w ↔ v = a ∨ v = d)
    (hs : ∀ v, S (b v) = b (c v)) :
    IsFactor (generated S) ∧ IsTypeIInf (generated S) ∧ IsHyperfinite (generated S) := by
  let a := Real.sqrt 2 / 2
  have ha : 0 < a := by unfold a; positivity
  have hsq : a * a * 2 = 1 := by
    unfold a
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hr : ‖(a : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    nlinarith
  let U := (a : ℂ) • star S
  have he : star U = (a : ℂ) • S := by simp [U]
  have hu : star U * U = 1 := by
    rw [he]
    change (a : ℂ) • S * ((a : ℂ) • star S) = 1
    rw [smul_mul_assoc, mul_smul_comm, double b S c hc hs, smul_smul, smul_smul,
      show (a : ℂ) * a * 2 = 1 by exact_mod_cast hsq, one_smul]
  have hb (v : V) : star U (b v) = (a : ℂ) • b (c v) := by
    rw [he, ← hs]
    rfl
  rw [sameAlgebra S U (by exact_mod_cast ha.ne') he]
  exact classify (ofCLM U) (congrArg ofCLM hu) (pureShift b U hu c _ hr hb)

end TreeShift

theorem OMA.solution : type_of% @OMA.S_mo_288941_c2.main := by
  intro V hV c _ _ hc S hs
  obtain ⟨v⟩ := hV
  let : Nontrivial ℓ²(V, ℂ) :=
    ⟨⟨vertexBasis V v, 0, (vertexBasis V).orthonormal.ne_zero v⟩⟩
  exact TreeShift.tree (vertexBasis V) S c hc hs
