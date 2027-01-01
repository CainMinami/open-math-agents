import OMAStatements.S_mo_350195_c2
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Metric OMA.S_mo_350195_c2
noncomputable section
namespace SearchProof
lemma qpos : 0 < ((4 : ℝ≥0∞)⁻¹) := by norm_num
lemma qlt : ((4 : ℝ≥0∞)⁻¹) < 1 := by norm_num
lemma qpow (n : ℕ) : 0 < ((4 : ℝ≥0∞)⁻¹) ^ n := by have := qpos; positivity
lemma cost (n : ℕ) : (((4 : ℝ≥0∞)⁻¹) ^ n) ^ (3/2 : ℝ) = ((8 : ℝ≥0∞)^n)⁻¹ := by
  rw [← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul_natCast, ENNReal.inv_rpow,
    ← ENNReal.inv_pow]
  have h : (4 : ℝ≥0∞) ^ (3/2 : ℝ) = 8 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℕ) by norm_num, ← ENNReal.rpow_natCast_mul,
      show (↑(2 : ℕ) * (3 / 2 : ℝ)) = ↑(3 : ℕ) by norm_num, ENNReal.rpow_natCast]
    norm_num
  rw [h]

variable {X : Type} [MetricSpace X]

lemma net (u : Set X) (r : ℝ≥0∞) (hr : 0 < r) (b : ℕ)
    (bound : ∀ A : Finset X, (A : Set X) ⊆ u →
      (A : Set X).Pairwise (fun x y => r ≤ edist x y) → A.card ≤ b) :
    ∃ A : Finset X, (A : Set X) ⊆ u ∧ A.card ≤ b ∧
      (A : Set X).Pairwise (fun x y => r ≤ edist x y) ∧
      ∀ x ∈ u, ∃ y ∈ A, edist x y < r := by
  classical
  let P := fun k => ∃ A : Finset X, (A : Set X) ⊆ u ∧
    (A : Set X).Pairwise (fun x y => r ≤ edist x y) ∧ A.card = k
  have h0 : P 0 := ⟨∅, by simp⟩
  obtain ⟨A, ha, hp, he⟩ := Nat.findGreatest_spec (Nat.zero_le b) h0
  refine ⟨A, ha, bound A ha hp, hp, fun x hx => ?_⟩
  by_contra! h
  have hn : x ∉ A := fun hx' => hr.not_ge (by simpa using h x hx')
  have hu : (↑(insert x A) : Set X) ⊆ u := by
    rw [Finset.coe_insert]; exact insert_subset hx ha
  have hs : (↑(insert x A) : Set X).Pairwise (fun a b => r ≤ edist a b) := by
    rw [Finset.coe_insert]
    exact hp.insert fun y hy _ => ⟨h y hy, by rw [edist_comm]; exact h y hy⟩
  have H := Nat.le_findGreatest (bound _ hu hs) (show P _ from ⟨_, hu, hs, rfl⟩)
  rw [Finset.card_insert_of_notMem hn, he] at H
  omega

lemma budget (t : ℕ → Set X)
    (small : (∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (3/2 : ℝ)) < (8 : ℝ≥0∞)⁻¹)
    (n j : ℕ) (A : Finset X)
    (ha : ∀ x ∈ A, ∃ i, x ∈ t i ∧ ediam (t i) < ((4 : ℝ≥0∞)⁻¹) ^ n ∧
      (((4 : ℝ≥0∞)⁻¹) ^ (n+1) ≤ ediam (t i) ∨ i = j))
    (hp : (A : Set X).Pairwise fun x y => ((4 : ℝ≥0∞)⁻¹) ^ n ≤ edist x y) :
    A.card ≤ 8 ^ n := by
  classical
  choose! f hf hd hg using ha
  have hinj : Set.InjOn f A := by
    intro x hx y hy he
    by_contra hn
    have hy' := hf y hy
    rw [← he] at hy'
    exact (hd x hx).not_ge ((hp hx hy hn).trans (edist_le_ediam_of_mem (hf x hx) hy'))
  let B := (A.image f).erase j
  have hb : (B.card : ℝ≥0∞) * ((8 : ℝ≥0∞)^(n+1))⁻¹ < (8 : ℝ≥0∞)⁻¹ := by
    rw [← cost, ← nsmul_eq_mul, ← Finset.sum_const]
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) ((ENNReal.sum_le_tsum B).trans_lt small)
    intro i hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hmem
    exact le_iSup_of_le (show (t (f x)).Nonempty from ⟨x,hf x hx⟩)
      (ENNReal.rpow_le_rpow ((hg x hx).resolve_right hne) (by norm_num))
  have hlt : B.card < 8^n := by
    by_contra! h
    apply hb.not_ge
    calc
      _ = (8 : ℝ≥0∞)^n * ((8 : ℝ≥0∞)^(n+1))⁻¹ := by
        rw [pow_succ, ENNReal.mul_inv (by right; norm_num) (by right; norm_num),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by simp)
  have hc := Finset.card_image_of_injOn hinj
  unfold B at hlt
  by_cases hj : j ∈ A.image f
  · rw [Finset.card_erase_of_mem hj] at hlt
    have := Finset.card_pos.mpr ⟨j,hj⟩
    omega
  · rw [Finset.erase_eq_of_notMem hj] at hlt
    omega

lemma small_search [MeasurableSpace X] [BorelSpace X] {s : Set X}
    (h : μH[(3/2 : ℝ)] s = 0) : searchable s := by
  classical
  intro N
  rw [Measure.hausdorffMeasure_apply] at h
  have hsmall := (le_iSup₂ (((4 : ℝ≥0∞)⁻¹)^(N+1)) (qpow (N+1))).trans_lt
    (h.trans_lt (show (0 : ℝ≥0∞) < 8⁻¹ by norm_num))
  simp only [iInf_lt_iff] at hsmall
  obtain ⟨t, ht, hdiam, hcost⟩ := hsmall
  let u := fun n : ℕ => {x | x ∈ s ∧ ∃ i, x ∈ t i ∧ ediam (t i) < ((4 : ℝ≥0∞)⁻¹) ^ n ∧
    (((4 : ℝ≥0∞)⁻¹) ^ (n+1) ≤ ediam (t i) ∨ i = n-N)}
  choose F hu hb hp hc using fun n => net (u n) (((4 : ℝ≥0∞)⁻¹)^n) (qpow n) (8^n)
    (fun A ha => budget t hcost n (n-N) A (fun _ hx => (ha hx).2))
  refine ⟨F, fun n => ⟨fun _ hx => (hu n hx).1, hb n, hp n⟩, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
  rcases eq_or_ne (ediam (t i)) 0 with hz|hz
  · refine ⟨N+i, by omega, hc _ x ⟨hx,i,hi,?_,Or.inr (by omega)⟩⟩
    rw [hz]; exact qpow _
  have he : ∃ k : ℕ, ((4 : ℝ≥0∞)⁻¹)^k ≤ ediam (t i) :=
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one qlt).eventually
      (gt_mem_nhds (pos_iff_ne_zero.mpr hz))).exists.imp fun _ hk => hk.le
  have hN : N < Nat.find he := by
    by_contra! hn
    have h1 := pow_le_pow_of_le_one qpos.le qlt.le hn
    have h2 : ((4 : ℝ≥0∞)⁻¹)^(N+1) < ((4 : ℝ≥0∞)⁻¹)^N := by
      rw [pow_succ]
      exact (ENNReal.mul_lt_mul_right (qpow N).ne'
        (ENNReal.pow_ne_top qlt.ne_top) qlt).trans_eq (mul_one _)
    exact h2.not_ge (h1.trans ((Nat.find_spec he).trans (hdiam i)))
  refine ⟨Nat.find he - 1, by omega, hc _ x ⟨hx,i,hi,?_,Or.inl ?_⟩⟩
  · exact lt_of_not_ge (Nat.find_min he (by omega))
  · rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec he

lemma ratio {d : ℝ} (hd : 3/2 < d) : (8 : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹) ^ d < 1 := by
  have h := ENNReal.rpow_lt_rpow_of_exponent_gt qpos qlt hd
  have ht := cost 1
  simp only [pow_one] at ht
  rw [ht] at h
  exact (ENNReal.mul_lt_mul_right (by norm_num : (8 : ℝ≥0∞) ≠ 0) (by norm_num) h).trans_eq
    (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))


lemma large_search [MeasurableSpace X] [BorelSpace X] {s : Set X}
    (hs : searchable s) {d : ℝ} (hd : 3/2 < d) : μH[d] s ≠ ∞ := by
  classical
  choose F hf hc using hs
  let T := fun (N : ℕ) (p : Σ n, ↥(F N n)) =>
    if N ≤ p.1 then eball (p.2 : X) (((4 : ℝ≥0∞)⁻¹)^p.1) else ∅
  have bound (N : ℕ) (p : Σ n, ↥(F N n)) :
      ediam (T N p) ≤ 2 * ((4 : ℝ≥0∞)⁻¹)^p.1 := by
    unfold T
    split
    · exact ediam_eball_le
    · simp
  have hr : Tendsto (fun n : ℕ => 2 * ((4 : ℝ≥0∞)⁻¹)^n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one qlt)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  have ht : ∀ᶠ N : ℕ in atTop, ∀ p, ediam (T N p) ≤ 2 * ((4 : ℝ≥0∞)⁻¹)^N := by
    refine Eventually.of_forall fun N p => ?_
    by_cases h : N ≤ p.1
    · exact (bound N p).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one qpos.le qlt.le h) (by simp))
    · simp [T,h]
  have hcov : ∀ᶠ N : ℕ in atTop, s ⊆ ⋃ p, T N p := by
    refine Eventually.of_forall fun N x hx => ?_
    obtain ⟨n,hn,y,hy,hxy⟩ := hc N x hx
    refine mem_iUnion.mpr ⟨⟨n,y,hy⟩, ?_⟩
    simpa [T,hn,mem_eball] using hxy
  have hd0 : 0 ≤ d := by linarith
  let R := (8 : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹)^d
  have hfin : (2 : ℝ≥0∞)^d * (1 - R)⁻¹ < ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hd0 (by norm_num))
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ratio hd)).ne') |>.lt_top
  refine ne_of_lt (lt_of_le_of_lt ((Measure.hausdorffMeasure_le_liminf_tsum d s
    _ hr T ht hcov).trans (liminf_le_of_le (h := ?_))) hfin)
  intro b hb
  obtain ⟨N,hN⟩ := hb.exists
  refine hN.trans ?_
  refine (ENNReal.tsum_sigma (fun n (y : ↥(F N n)) => ediam (T N ⟨n,y⟩) ^ d)).trans_le ?_
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc
    _ ≤ ∑' _ : ↥(F N n), (2 * ((4 : ℝ≥0∞)⁻¹)^n)^d :=
      ENNReal.tsum_le_tsum fun y => ENNReal.rpow_le_rpow (bound N ⟨n,y⟩) hd0
    _ = ((F N n).card : ℝ≥0∞) * (2 * ((4 : ℝ≥0∞)⁻¹)^n)^d := by
      rw [tsum_fintype]; simp
    _ ≤ (8 : ℝ≥0∞)^n * (2 * ((4 : ℝ≥0∞)⁻¹)^n)^d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hf N n).2.1) (by simp)
    _ = _ := by
      unfold R
      rw [ENNReal.mul_rpow_of_nonneg _ _ hd0, ← ENNReal.rpow_natCast_mul,
        mul_comm (n : ℝ), ENNReal.rpow_mul_natCast, mul_pow]
      ac_rfl

end SearchProof
open SearchProof

theorem OMA.solution : type_of% @OMA.S_mo_350195_c2.main := by
  refine ⟨3/2, by norm_num, by norm_num, ?_⟩
  intro X inst s
  borelize X
  constructor
  · intro h
    apply small_search
    simpa using hausdorffMeasure_of_dimH_lt h.2
  · intro h hs
    obtain ⟨d,hlo,hhi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.1
    have hd := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlo)
    exact large_search hs (d := (d : ℝ)) (by simpa using hd)
      (hausdorffMeasure_of_lt_dimH hhi)
