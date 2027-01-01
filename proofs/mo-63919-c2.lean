import OMAStatements.S_mo_63919_c2
open MeasureTheory Filter Set
open scoped Pointwise ENNReal
namespace OMA.S_mo_63919_c2

variable {d N : ℕ}

private noncomputable def diag (d : ℕ) (t : ℝ) (k : Coord d) : ℝ :=
  if k.IsDiag then t else 0

private lemma qdiag (t : ℝ) (v : Fin d → ℝ) :
    quad (diag d t) v = t * ∑ i, v i ^ 2 := by
  simp [quad, diag, Sym2.mk_isDiag_iff, ite_mul, Finset.mul_sum, pow_two, mul_assoc]

private lemma qadd (a b : Coord d → ℝ) (v : Fin d → ℝ) :
    quad (a + b) v = quad a v + quad b v := by
  simp [quad, add_mul, Finset.sum_add_distrib]

private lemma perturb {a b : Coord d → ℝ} {r : ℝ} (ha : a ∈ region d r)
    (hb : ∀ k, |b k - a k| ≤ 1) :
    diag d d + b ∈ region d (r + (d + 1 : ℝ)) := by
  constructor
  · intro k
    have hd : |diag d d k| ≤ (d : ℝ) := by
      unfold diag
      split <;> simp
    rw [Pi.add_apply]
    have h := abs_sub_le (b k) (a k) 0
    simp only [sub_zero] at h
    linarith [abs_add_le (diag d d k) (b k), ha.1 k, hb k]
  intro v hv
  have h : quad a v ≤ quad b v + (d : ℝ) * ∑ i, v i ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ j, (b s(i,j) * v i * v j + (v i ^ 2 + v j ^ 2) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨hl, hu⟩ := abs_le.mp (hb s(i,j))
        rcases le_total 0 (v i * v j) with hp | hp
        · nlinarith [mul_le_mul_of_nonneg_right hl hp, sq_nonneg (v i - v j)]
        · nlinarith [mul_le_mul_of_nonpos_right hu hp, sq_nonneg (v i + v j)]
      _ = _ := by
        simp only [quad, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
  rw [qadd, qdiag]
  linarith [ha.2 v hv]

private lemma scale {r t : ℝ} (ht : 0 < t) {a : Coord d → ℝ}
    (ha : a ∈ region d r) : t • a ∈ region d (t * r) := by
  constructor
  · intro k
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (ha.1 k) ht.le
  intro v hv
  have h : quad (t • a) v = t * quad a v := by
    simp [quad, Finset.mul_sum, mul_assoc]
  rw [h]
  exact mul_pos ht (ha.2 v hv)

private lemma vol {r : ℝ} (hr : 0 < r) :
    volume.real (region d r) = r ^ dim d * c d := by
  have he : region d r = r • region d 1 := by
    ext a
    constructor
    · intro ha
      exact ⟨r⁻¹ • a, by simpa [hr.ne'] using scale (inv_pos.mpr hr) ha,
        smul_inv_smul₀ hr.ne' a⟩
    · rintro ⟨b, hb, rfl⟩
      simpa using scale hr hb
  rw [measureReal_def, he, Measure.addHaar_smul_of_nonneg _ hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Module.finrank_pi]
  simp [Coord, Sym2.card, dim, c, measureReal_def]

private lemma box (d : ℕ) (r : ℝ) :
    region d r ⊆ Icc (fun _ => -r) (fun _ => r) :=
  fun _ ha => ⟨fun k => (abs_le.mp (ha.1 k)).1, fun k => (abs_le.mp (ha.1 k)).2⟩

private lemma finitePts (d N : ℕ) : (points d N).Finite := by
  apply (finite_Icc (fun _ : Coord d => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro z hz
  have h := box d N hz
  constructor
  · intro k
    have hk : -(N : ℝ) ≤ (z k : ℝ) := h.1 k
    exact_mod_cast hk
  · intro k
    have hk : (z k : ℝ) ≤ N := h.2 k
    exact_mod_cast hk

private def cell (z : points d N) :=
  Set.pi univ fun k => Ico ((z.val k : ℝ)) ((z.val k : ℝ) + 1)

private def cells (d N : ℕ) := ⋃ z : points d N, cell z

private lemma cellsVol (d N : ℕ) : volume (cells d N) = (alpha d N : ℝ≥0∞) := by
  let := (finitePts d N).fintype
  have hd : Pairwise (Function.onFun Disjoint (@cell d N)) := by
    intro z w hne
    apply Set.disjoint_left.mpr
    intro x hz hw
    apply hne
    apply Subtype.ext
    funext k
    exact (Int.floor_eq_iff.mpr (hz k (mem_univ k)) : ⌊x k⌋ = z.val k).symm.trans
      (Int.floor_eq_iff.mpr (hw k (mem_univ k)))
  unfold cells
  rw [measure_iUnion hd (fun z => MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)),
    tsum_fintype]
  simp [cell, Real.volume_pi_Ico, alpha, Nat.card_eq_fintype_card]

private lemma upper (d N : ℕ) :
    (alpha d N : ℝ) ≤ ((N : ℝ) + (d + 1 : ℝ)) ^ dim d * c d := by
  have h : cells d N ⊆ (fun x => diag d d + x) ⁻¹' region d (N + (d + 1 : ℝ)) := by
    intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    apply perturb (a := fun k => (z.val k : ℝ)) z.property
    intro k
    obtain ⟨hl, hu⟩ := hz k (mem_univ k)
    apply abs_le.mpr
    constructor <;> linarith
  have hm := measure_mono (μ := volume) h
  rw [measure_preimage_add, cellsVol] at hm
  rw [← vol (by positivity : 0 < (N : ℝ) + (d + 1 : ℝ))]
  have hf := (measure_mono (μ := volume) (box d ((N : ℝ) + (d + 1 : ℝ)))).trans_lt
    measure_Icc_lt_top
  simpa [measureReal_def] using ENNReal.toReal_mono hf.ne hm

private lemma lower (hN : d + 1 < N) :
    ((N : ℝ) - (d + 1 : ℝ)) ^ dim d * c d ≤ (alpha d N : ℝ) := by
  have hr : 0 < (N : ℝ) - (d + 1 : ℝ) := sub_pos.mpr (by exact_mod_cast hN)
  have h : (fun x => -diag d d + x) ⁻¹' region d (N - (d + 1 : ℝ)) ⊆ cells d N := by
    intro x hx
    let z := fun k => ⌊x k⌋
    let y := fun k => (z k : ℝ)
    have hy : ∀ k, |(-diag d d + y) k - (-diag d d + x) k| ≤ 1 := by
      intro k
      simp only [Pi.add_apply, add_sub_add_left_eq_sub, y, z]
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (x k), Int.lt_floor_add_one (x k)]
    have hz : z ∈ points d N := by
      have hp := perturb (a := -diag d d + x) (r := N - (d + 1 : ℝ)) hx hy
      rw [add_neg_cancel_left, sub_add_cancel] at hp
      exact hp
    apply mem_iUnion.mpr
    exact ⟨⟨z, hz⟩, fun k _ => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
  have hm := measure_mono (μ := volume) h
  rw [measure_preimage_add, cellsVol] at hm
  rw [← vol hr]
  simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) hm

private lemma cpos (d : ℕ) : 0 < c d := by
  let z := fun k : Coord d => if k.IsDiag then (1 : ℤ) else 0
  have hz : z ∈ points d 1 := by
    change (fun k => (z k : ℝ)) ∈ region d (1 : ℕ)
    have he : (fun k => (z k : ℝ)) = diag d 1 := by
      funext k
      simp [z, diag]
    rw [he]
    constructor
    · intro k
      unfold diag
      split <;> simp
    intro v hv
    rw [qdiag, one_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let : Finite (points d 1) := (finitePts d 1).to_subtype
  let : Nonempty (points d 1) := ⟨⟨z, hz⟩⟩
  have ha : 0 < alpha d 1 := Nat.card_pos
  have hp := lt_of_lt_of_le (Nat.cast_pos.mpr ha) (upper d 1)
  exact pos_of_mul_pos_right hp (by positivity)

private lemma clim (d : ℕ) :
    Tendsto (fun N : ℕ => (alpha d N : ℝ) / (N : ℝ) ^ dim d) atTop (nhds (c d)) := by
  have ht : Tendsto (fun N : ℕ => ((d : ℝ) + 1) / N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).pow (dim d)).mul_const (c d)
  have hu := (((tendsto_const_nhds (x := (1 : ℝ))).add ht).pow (dim d)).mul_const (c d)
  simp only [sub_zero, add_zero, one_pow, one_mul] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (d + 1)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [show 1 - ((d : ℝ) + 1) / N = ((N : ℝ) - ((d : ℝ) + 1)) / N by rw [sub_div, div_self hn], div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (lower hN) (by positivity)
  · filter_upwards [eventually_gt_atTop (d + 1)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [show 1 + ((d : ℝ) + 1) / N = ((N : ℝ) + ((d : ℝ) + 1)) / N by
      rw [add_div (N : ℝ), div_self hn], div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (upper d N) (by positivity)

end OMA.S_mo_63919_c2

open OMA.S_mo_63919_c2

theorem OMA.solution : type_of% @OMA.S_mo_63919_c2.main := by
  intro d _
  refine ⟨cpos d, ?_, clim d, ?_⟩
  · apply (measureReal_mono (μ := volume) (box d 1) measure_Icc_lt_top.ne).trans
    rw [measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
    norm_num [Coord, Sym2.card, dim]
  intro N hN
  have hr : 0 < (N : ℝ) - (d + 1 : ℝ) := sub_pos.mpr (by exact_mod_cast hN)
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact upper d N
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact lower hN
