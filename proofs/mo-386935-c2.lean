import OMAStatements.S_mo_386935_c2

open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_386935_c2
open scoped ENNReal

namespace WishartBound
noncomputable section

/- 固定其余坐标，在一个坐标上做积分。 -/
private lemma slice {α : Type} [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) [IsProbabilityMeasure μ] {d : ℕ} (i : Fin d)
    {s : Set (Fin d → α)} (hs : MeasurableSet s) {c : ℝ≥0∞}
    (h : ∀ f : Fin d → α, μ {a | Function.update f i a ∈ s} ≤ c) :
    (Measure.pi fun _ : Fin d => μ) s ≤ c := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => α) i
    have mp := (measurePreserving_piFinSuccAbove (α := fun _ => α)
      (fun _ => μ) i).symm
    rw [← mp.measure_preimage hs.nullMeasurableSet,
      Measure.prod_apply_symm (hs.preimage e.symm.measurable)]
    refine le_trans (lintegral_mono (g := fun _ => c) ?_) (by simp)
    intro y
    let f := e.symm (Classical.choice ‹Nonempty α›, y)
    refine le_trans (measure_mono ?_) (h f)
    intro a ha
    change e.symm (a, y) ∈ s at ha
    change Function.update f i a ∈ s
    have heq : Function.update f i a = e.symm (a, y) := by
      funext j
      revert j
      rw [i.forall_iff_succAbove]
      constructor
      · simp [e]
      · intro j
        simp [f, e]
    rwa [heq]

private abbrev normal (d : ℕ) := Measure.pi fun _ : Fin d => gaussianReal 0 1

private lemma interval_bound (u t : ℝ) :
    gaussianReal 0 1 (Set.Icc (u - t) (u + t)) ≤ ENNReal.ofReal (2 * t) := by
  rw [gaussianReal_apply _ one_ne_zero]
  refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) ?_) ?_
  · intro x
    apply ENNReal.ofReal_le_one.mpr
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    exact mul_le_one₀ (inv_le_one_of_one_le₀ hs) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith))
  · simp [Real.volume_Icc, show u + t - (u - t) = 2 * t by ring]

private lemma linear_bound {d : ℕ} (v : Fin d → ℝ) (i : Fin d)
    (t : ℝ) :
    normal d {a | |a ⬝ᵥ v| < t * |v i|} ≤ ENNReal.ofReal (2 * t) := by
  apply slice (gaussianReal 0 1) i
  · exact (isOpen_lt (by unfold dotProduct; fun_prop) continuous_const).measurableSet
  intro f
  let b := ∑ j ∈ Finset.univ.erase i, f j * v j
  let u := -b / v i
  refine le_trans (measure_mono ?_) (interval_bound u t)
  intro a ha
  change |Function.update f i a ⬝ᵥ v| < t * |v i| at ha
  have eq : Function.update f i a ⬝ᵥ v = a * v i + b := by
    unfold dotProduct
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [eq] at ha
  have hv : v i ≠ 0 := by
    intro hz
    simp [hz] at ha
    exact (abs_nonneg b).not_gt ha
  have eu : (a - u) * v i = a * v i + b := by
    dsimp [u]
    field_simp
    ring
  rw [← eu, abs_mul] at ha
  have hh := abs_lt.mp (lt_of_mul_lt_mul_right ha (abs_nonneg _))
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

variable {n p q : ℕ}

private def tensor (z : (Fin p → ℝ) × (Fin q → ℝ)) (k : Fin p × Fin q) :=
  z.1 k.1 * z.2 k.2

/- 先固定第二个向量。在第一层线性形式的系数过小时，
   再用第二个向量的一维高斯密度估计该例外事件。 -/
private lemma bilinear_bound (w : Fin p × Fin q → ℝ) (k : Fin p × Fin q)
    {t : ℝ} (ht : 0 < t) :
    ((normal p).prod (normal q)) {z | |tensor z ⬝ᵥ w| < t^2 * |w k|} ≤
      ENNReal.ofReal (4 * t) := by
  let v (b : Fin q → ℝ) (j : Fin p) := b ⬝ᵥ (fun l => w (j, l))
  let s := {b : Fin q → ℝ | |v b k.1| < t * |w k|}
  have hs : MeasurableSet s :=
    (isOpen_lt (by unfold v dotProduct; fun_prop) continuous_const).measurableSet
  have hprob : normal q s ≤ ENNReal.ofReal (2*t) :=
    linear_bound (fun l => w (k.1, l)) k.2 t
  have he (a : Fin p → ℝ) (b : Fin q → ℝ) : tensor (a,b) ⬝ᵥ w = a ⬝ᵥ v b := by
    simp only [dotProduct, Fintype.sum_prod_type, v, tensor, Finset.mul_sum, mul_assoc]
  rw [Measure.prod_apply_symm
    (isOpen_lt (by unfold dotProduct tensor; fun_prop) continuous_const).measurableSet]
  let c := ENNReal.ofReal (2 * t)
  refine le_trans (lintegral_mono (g := fun b => s.indicator (fun _ => 1) b + c) ?_) ?_
  · intro b
    dsimp only
    by_cases hb : b ∈ s
    · rw [Set.indicator_of_mem hb]
      exact (prob_le_one).trans (le_add_right le_rfl)
    rw [Set.indicator_of_notMem hb, zero_add]
    refine le_trans (measure_mono ?_) (linear_bound (v b) k.1 t)
    intro a ha
    change |tensor (a,b) ⬝ᵥ w| < t^2 * |w k| at ha
    rw [he, sq, mul_assoc] at ha
    exact ha.trans_le (mul_le_mul_of_nonneg_left (le_of_not_gt hb) ht.le)
  · rw [lintegral_add_right _ measurable_const, lintegral_indicator hs]
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, measure_univ, mul_one]
    refine (add_le_add_left hprob c).trans ?_
    unfold c
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg _ (by ring : 2*t + 2*t = 4*t))

private def Z (r : Rows n p q) : Matrix (Fin p × Fin q) (Fin n) ℝ :=
  Matrix.of fun k i => tensor (r i) k

private lemma factor (r : Rows n p q) : gram r = (Z r)ᵀ * Z r := by
  ext i j
  simp only [OMA.S_mo_386935_c2.gram, hadamard_apply, mul_apply, transpose_apply, of_apply, Z, tensor,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private lemma energy (r : Rows n p q) (x : Fin n → ℝ) :
    x ⬝ᵥ (gram r *ᵥ x) = ∑ k, ((Z r *ᵥ x) k)^2 := by
  rw [factor, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

private lemma null_vector {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (h : Fintype.card I < Fintype.card J) : ∃ x ≠ 0, M *ᵥ x = 0 := by
  have hn : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨x, hx0, LinearMap.mem_ker.mp hx⟩

private lemma orthogonal (r : Rows n p q) (i : Fin n) (h : n ≤ p*q) :
    ∃ w : Fin p × Fin q → ℝ, ∃ k, 0 < |w k| ∧
      (∀ l, |w l| ≤ |w k|) ∧ ∀ j ≠ i, tensor (r j) ⬝ᵥ w = 0 := by
  let M : Matrix {j : Fin n // j ≠ i} (Fin p × Fin q) ℝ :=
    Matrix.of fun j => tensor (r j.val)
  have hd : Fintype.card {j : Fin n // j ≠ i} < Fintype.card (Fin p × Fin q) := by
    have hi := i.isLt
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_subtype_eq]
    omega
  obtain ⟨w, hw, hM⟩ := null_vector M hd
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hw
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |w j|)
    ⟨l, Finset.mem_univ _⟩
  refine ⟨w, k, (abs_pos.mpr hl).trans_le (hk l (Finset.mem_univ _)),
    fun j => hk j (Finset.mem_univ _), ?_⟩
  intro j hj
  exact congrFun hM ⟨j, hj⟩

private lemma norm_bound (w : Fin p × Fin q → ℝ) (k : Fin p × Fin q)
    (hk : ∀ l, |w l| ≤ |w k|) :
    ∑ l, w l ^ 2 ≤ ((p : ℝ)*q) * |w k|^2 := by
  calc
    _ ≤ ∑ _l : Fin p × Fin q, |w k| ^ 2 := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← sq_abs (w l)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hk l) _
    _ = _ := by simp

private def bad (p q : ℕ) (i : Fin n) (t : ℝ) : Set (Rows n p q) :=
  {r | ∃ x : Fin n → ℝ,
    ((p : ℝ) * q) * (∑ k, ((Z r *ᵥ x) k)^2) < t^4 * (x i)^2}

private lemma bad_measurable (p q : ℕ) (i : Fin n) (t : ℝ) :
    MeasurableSet (bad p q i t) := by
  unfold bad
  rw [Set.ofPred_exists]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro x
  apply isOpen_lt _ continuous_const
  simp only [mulVec, dotProduct, Z, of_apply, tensor]
  fun_prop

/- 若某行对应的系数太大，则这一行沿其他行的任一法向量的投影都很小。 -/
private lemma projected {i : Fin n} {t : ℝ} {r : Rows n p q}
    (hr : r ∈ bad p q i t) (w : Fin p × Fin q → ℝ) (k : Fin p × Fin q)
    (hk : 0 < |w k|) (hm : ∀ l, |w l| ≤ |w k|)
    (ho : ∀ j ≠ i, tensor (r j) ⬝ᵥ w = 0) :
    |tensor (r i) ⬝ᵥ w| < t^2 * |w k| := by
  obtain ⟨x, hx⟩ := hr
  have he : w ⬝ᵥ (Z r *ᵥ x) = x i * (tensor (r i) ⬝ᵥ w) := by
    rw [← dotProduct_transpose_mulVec]
    change (∑ j, x j * (tensor (r j) ⬝ᵥ w)) = _
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => by rw [ho j hj, mul_zero]
  have hs : |tensor (r i) ⬝ᵥ w| ^ 2 * (x i)^2 < (t^2 * |w k|)^2 * (x i)^2 := by
    calc
      _ = (w ⬝ᵥ (Z r *ᵥ x)) ^ 2 := by rw [he, sq_abs]; ring
      _ ≤ (∑ l, w l ^ 2) * ∑ l, ((Z r *ᵥ x) l)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ w (Z r *ᵥ x)
      _ ≤ (((p : ℝ)*q) * |w k|^2) * ∑ l, ((Z r *ᵥ x) l)^2 :=
        mul_le_mul_of_nonneg_right (norm_bound w k hm) (by positivity)
      _ = |w k|^2 * (((p : ℝ)*q) * ∑ l, ((Z r *ᵥ x) l)^2) := by ring
      _ < |w k|^2 * (t^4 * (x i)^2) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = _ := by ring
  by_contra! h
  exact hs.not_ge (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (sq_nonneg _))

private lemma bad_prob (i : Fin n) (h : n ≤ p * q) {t : ℝ} (ht : 0 < t) :
    law n p q (bad p q i t) ≤ ENNReal.ofReal (4 * t) := by
  apply slice ((normal p).prod (normal q)) i (bad_measurable p q i t)
  intro f
  obtain ⟨w, k, hk, hm, ho⟩ := orthogonal f i h
  refine le_trans (measure_mono ?_) (bilinear_bound w k ht)
  intro z hz
  have hp := projected (r := Function.update f i z) (i := i) (t := t) hz w k hk hm
    (fun j hj => by rw [Function.update_of_ne hj]; exact ho j hj)
  rw [Function.update_self] at hp
  exact hp

private lemma cover (hn : 0 < n) (hd : n ≤ p*q) (t : ℝ) :
    {r : Rows n p q | ∃ x : Fin n → ℝ,
       x ⬝ᵥ (gram r *ᵥ x) < t ^ 4 / ((n : ℝ) * p * q) * (x ⬝ᵥ x)} ⊆
        ⋃ i : Fin n, bad p q i t := by
  rintro r ⟨x, hx⟩
  by_contra h
  have hi (i : Fin n) : t^4 * (x i)^2 ≤
      ((p : ℝ) * q) * (∑ k, ((Z r *ᵥ x) k)^2) := by
    exact le_of_not_gt (fun hh => h (Set.mem_iUnion.mpr ⟨i, x, hh⟩))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hpq : 0 < (p : ℝ)*q := by exact_mod_cast (hn.trans_le hd)
  rw [energy, div_mul_eq_mul_div, mul_assoc (n : ℝ) (p : ℝ),
      lt_div_iff₀ (by positivity), mul_comm _ ((n : ℝ) * _), mul_assoc] at hx
  simp only [dotProduct, ← sq] at hx
  exact hx.not_ge hs

end
end WishartBound

open WishartBound

theorem OMA.solution : type_of% @OMA.S_mo_386935_c2.main := by
  intro n p q h
  have hn : 0 < n := by omega
  constructor
  · intro hd r
    constructor
    · intro x
      rw [energy]
      positivity
    · obtain ⟨x, hx, hZ⟩ := null_vector (Z r) (by simpa using hd)
      exact ⟨x, hx, by rw [factor, ← mulVec_mulVec, hZ, mulVec_zero]⟩
  · intro hd t ht
    refine le_trans (measure_mono (cover hn hd t)) ?_
    refine le_trans (measure_iUnion_le _) ?_
    rw [tsum_fintype]
    refine le_trans (Finset.sum_le_sum (fun i _ => bad_prob i hd ht)) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg _ (by ring : (n : ℝ) * (4*t) = 4*n*t))
