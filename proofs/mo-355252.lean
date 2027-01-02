import OMAStatements.S_mo_355252
import Mathlib

section

open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_355252

lemma nat_ineq (N m : ℕ) : (N + 1) ^ (m + 1) ≤ N ^ (m + 1) + (m + 1) * (N + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : N ^ (m + 1) ≤ (N + 1) ^ (m + 1) := Nat.pow_le_pow_left N.le_succ _
    have h2 := Nat.mul_le_mul_left (N + 1) ih
    simp only [pow_succ] at *
    linarith

/-- counting inequality: card^(m+1) is at most (m+1) times the sum over j of
(number of elements of weight at most that of j)^m -/
lemma comb {ι : Type} (w : ι → ℝ≥0∞) (m : ℕ) (T : Finset ι) :
    T.card ^ (m + 1) ≤ (m + 1) * ∑ j ∈ T, (T.filter (fun k => w k ≤ w j)).card ^ m := by
  classical
  induction T using Finset.induction_on_max_value w with
  | empty => simp
  | insert a s ha hmax ih =>
    have hsum : ∑ j ∈ s, (s.filter (fun k => w k ≤ w j)).card ^ m
        ≤ ∑ j ∈ s, ((insert a s).filter (fun k => w k ≤ w j)).card ^ m := by
      gcongr
      exact Finset.subset_insert _ _
    rw [Finset.sum_insert ha, Finset.filter_true_of_mem
      ((Finset.forall_mem_insert a s (w · ≤ w a)).mpr ⟨le_rfl, hmax⟩), Finset.card_insert_of_notMem ha, mul_add]
    linarith [nat_ineq s.card m, Nat.mul_le_mul_left (m + 1) hsum]

open Classical in
/-- number of intervals through x of length at most L -/
noncomputable def h {ι : Type} (I : ι → Set ℝ) (L : ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' j, if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0

open Classical in
lemma pl {ι : Type} (I : ι → Set ℝ) (L : ℝ≥0∞) (x : ℝ) (m : ℕ) :
    h I L x ^ (m + 1) ≤ (m + 1) * ∑' j,
      (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0) * h I (volume (I j)) x ^ m := by
  rw [h, ENNReal.tsum_eq_iSup_sum, ENNReal.iSup_pow]
  refine iSup_le fun S => ?_
  rw [Finset.sum_boole]
  set T := S.filter fun j => volume (I j) ≤ L ∧ x ∈ I j with hT
  calc (T.card : ℝ≥0∞) ^ (m + 1)
      ≤ (m + 1) * ∑ j ∈ T, ((T.filter fun k => volume (I k) ≤ volume (I j)).card : ℝ≥0∞) ^ m :=
        mod_cast comb (fun k => volume (I k)) m T
    _ ≤ (m + 1) * ∑ j ∈ T, (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0)
          * h I (volume (I j)) x ^ m := by
        gcongr with j hj
        rw [if_pos (Finset.mem_filter.mp hj).2, one_mul]
        gcongr
        refine le_trans ?_ (ENNReal.sum_le_tsum (T.filter fun k => volume (I k) ≤ volume (I j)))
        rw [Finset.sum_ite_of_true]
        · simp
        intro k hk
        simp only [hT, Finset.mem_filter] at hk
        exact ⟨hk.2, hk.1.2.2⟩
    _ ≤ _ := by
        gcongr
        exact ENNReal.sum_le_tsum _

/-- two points of an order connected set of length at most L differ by at most L -/
lemma geo {s : Set ℝ} (hs : s.OrdConnected) {y z : ℝ} (hy : y ∈ s) (hz : z ∈ s) {L : ℝ≥0∞}
    (hv : volume s ≤ L) (hL : L ≠ ⊤) : -L.toReal ≤ y - z ∧ y - z ≤ L.toReal :=
  abs_le.mp <| (ENNReal.ofReal_le_iff_le_toReal hL).mp <|
    (Real.volume_interval.symm.trans_le (measure_mono (hs.uIcc_subset hz hy))).trans hv

section
variable {ι : Type} (I : ι → Set ℝ)

open Classical in
lemma ind_meas (hm : ∀ i, MeasurableSet (I i)) (L : ℝ≥0∞) (j : ι) :
    Measurable (fun x => if (volume (I j) ≤ L ∧ x ∈ I j) then (1 : ℝ≥0∞) else 0) :=
  Measurable.ite ((MeasurableSet.const _).inter (hm j)) measurable_const measurable_const

lemma h_meas [Countable ι] (hm : ∀ i, MeasurableSet (I i)) (L : ℝ≥0∞) :
    Measurable (h I L) :=
  Measurable.tsum fun j => ind_meas I hm L j

open Classical in
lemma term_le (hm : ∀ i, MeasurableSet (I i)) (L : ℝ≥0∞) (j : ι) (m : ℕ) (s : Set ℝ) :
    ∫⁻ x in s, (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0) * h I (volume (I j)) x ^ m
      ≤ ∫⁻ x in I j, h I (volume (I j)) x ^ m := by
  rw [← lintegral_indicator (hm j)]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => ?_)
  simp only [Set.indicator_apply]
  split_ifs with h1 h2 <;> simp_all

open Classical in
/-- one integration step: integrate the pointwise recursion pl term by term -/
lemma step [Countable ι] (hm : ∀ i, MeasurableSet (I i)) (K : ℝ) (L : ℝ≥0∞) (m : ℕ) (s : Set ℝ)
    (f : ι → ℝ≥0∞) (hf : ∀ j, ∫⁻ x in s,
      (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0) * h I (volume (I j)) x ^ m
        ≤ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m * f j) :
    ∫⁻ x in s, h I L x ^ (m + 1)
      ≤ (m + 1) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m * ∑' j, f j) := by
  refine (lintegral_mono fun x => pl I L x m).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum]
  · gcongr
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hf
  · exact fun j => ((ind_meas I hm _ j).mul ((h_meas I hm _).pow_const m)).aemeasurable

open Classical in
lemma int_bound [Countable ι]
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1 ∧ 0 < volume (I i))
    (K : ℝ) (hK : 0 < K) (hp : ∀ a b : ℝ, a < b →
      (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K * (b - a)))
    (m : ℕ) : ∀ i, ∫⁻ x in I i, h I (volume (I i)) x ^ m
      ≤ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m * volume (I i) := by
  have hm : ∀ i, MeasurableSet (I i) := fun i => (hI i).1.measurableSet
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    have hℓtop : volume (I i) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤) (measure_mono (hI i).2.1)
    obtain ⟨z, hz⟩ : (I i).Nonempty := nonempty_of_measure_ne_zero (hI i).2.2.ne'
    set l : ℝ := (volume (I i)).toReal with hl
    have hpos : 0 < l := ENNReal.toReal_pos (hI i).2.2.ne' hℓtop
    refine (step I hm K _ m _
      (fun j => if I j ⊆ Set.Icc (z - 2 * l) (z + 2 * l) then volume (I j) else 0) fun j => ?_).trans ?_
    · split_ifs with hsub
      · exact (term_le I hm _ j m _).trans (ih j)
      · rw [mul_zero, nonpos_iff_eq_zero]
        refine setLIntegral_eq_zero (hm i) fun x hx => ?_
        simp only [Pi.zero_apply]
        rw [if_neg, zero_mul]
        rintro ⟨hle, hxj⟩
        refine hsub fun y hy => ?_
        have h1 := geo (hI j).1 hy hxj hle hℓtop
        have h2 := geo (hI i).1 hx hz le_rfl hℓtop
        rw [← hl] at h1 h2
        exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    calc _ ≤ (m + 1 : ℝ≥0∞) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            ENNReal.ofReal (K * ((z + 2 * l) - (z - 2 * l)))) := by
          gcongr
          exact hp _ _ (by linarith)
      _ = _ := by
          rw [show K * ((z + 2 * l) - (z - 2 * l)) = 4 * K * l by ring,
            ENNReal.ofReal_mul (show 0 ≤ 4 * K by positivity), hl, ENNReal.ofReal_toReal hℓtop, Nat.factorial_succ]
          push_cast
          ring

end

end OMA.P_mo_355252

theorem OMA.solution : type_of% @OMA.S_mo_355252.main := by
  intro ι I hI ⟨K, hK, hp⟩
  open OMA.P_mo_355252 in
  classical
  have hm : ∀ i, MeasurableSet (I i) := fun i => (hI i).1.measurableSet
  have hs : ∑' i, volume (I i) ≤ ENNReal.ofReal K := by
    simpa [fun i => show I i ⊆ Set.Icc 0 1 from (hI i).2.1] using hp 0 1 one_pos
  have : Countable ι := Set.countable_univ_iff.mp <|
    (Summable.countable_support_ennreal <| ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs).mono
      fun i _ => (hI i).2.2.ne'
  have hf : ∀ x, h I ⊤ x = ∑' i, if x ∈ I i then (1 : ℝ≥0∞) else 0 := fun x => by simp [h]
  have hmeas := h_meas I hm ⊤
  have M : ∀ m, ∫⁻ x in Set.Icc (0 : ℝ) 1, h I ⊤ x ^ m
      ≤ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m * (1 + ENNReal.ofReal K) := fun m => by
    rcases m with _ | m
    · simp
    refine (step I hm K ⊤ m _ _ fun j =>
      (term_le I hm _ j m _).trans (int_bound I hI K hK hp m j)).trans ?_
    calc _ ≤ (m + 1 : ℝ≥0∞) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            (ENNReal.ofReal (4 * K) * (1 + ENNReal.ofReal K))) := by
          gcongr
          exact hs.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans
            (le_mul_of_one_le_right' le_self_add))
      _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  have Mtop : ∀ m, ∫⁻ x in Set.Icc (0 : ℝ) 1, h I ⊤ x ^ m ≠ ⊤ := fun m =>
    ne_top_of_le_ne_top (by finiteness) (M m)
  refine ⟨?_, fun p hp1 hptop => ?_, ?_⟩
  · refine (ae_lt_top hmeas (?_ : ∫⁻ x in Set.Icc (0 : ℝ) 1, h I ⊤ x ≠ ⊤)).mono
      fun x hx => (hf x).symm.trans_lt hx
    simpa using Mtop 1
  · obtain ⟨m, hpm⟩ := ENNReal.exists_nat_gt hptop.ne
    have : MemLp (fun x => (h I ⊤ x).toReal) m (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        (zero_lt_one.trans (hp1.trans_lt hpm)).ne' (by simp)]
      refine (lintegral_mono fun x => ?_).trans_lt (Mtop m).lt_top
      simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
      gcongr
      exact (Real.enorm_eq_ofReal ENNReal.toReal_nonneg).trans_le ENNReal.ofReal_toReal_le
    exact (this.mono_exponent hpm.le).ae_eq (ae_of_all _ fun x => congrArg ENNReal.toReal (hf x))
  · set c : ℝ := (4 * K * Real.exp 1)⁻¹ with hc
    refine ⟨c, Real.exp 1 * (1 + K), by positivity, by positivity, fun n => ?_⟩
    set m := ⌊c * n⌋₊
    have h1 : (m : ℝ) ≤ c * n := Nat.floor_le (by positivity)
    have h2 : c * n < m + 1 := Nat.lt_floor_add_one _
    have h3 : (m : ℝ) * (4 * K) ≤ n * Real.exp (-1) :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by rw [hc, Real.exp_neg]; field_simp)
    have h4 : (m.factorial : ℝ) * (4 * K) ^ m * (1 + K)
        ≤ Real.exp 1 * (1 + K) * Real.exp (-c * n) * (n : ℝ) ^ m := by
      have e : Real.exp (-1) ^ m ≤ Real.exp 1 * Real.exp (-c * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have e' : (m.factorial : ℝ) * (4 * K) ^ m ≤ (n : ℝ) ^ m * Real.exp (-1) ^ m := by
        rw [← mul_pow]
        refine (mul_le_mul_of_nonneg_right (mod_cast m.factorial_le_pow : (m.factorial : ℝ) ≤ (m : ℝ) ^ m) (by positivity)).trans ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h3 m
      refine (mul_le_mul_of_nonneg_right (e'.trans (mul_le_mul_of_nonneg_left e (by positivity)))
        (by positivity)).trans_eq (by ring)
    have hpos : 0 < (n : ℝ) ^ m :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h4) (by positivity)
    refine (measure_mono (t := {x | (n : ℝ≥0∞) ^ m ≤ h I ⊤ x ^ m} ∩ Set.Icc 0 1) fun x hx =>
      ⟨pow_le_pow_left' (hx.2.trans_eq (hf x).symm) m, hx.1⟩).trans ((Measure.le_restrict_apply _ _).trans ?_)
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [← ENNReal.ofReal_mul hpos.le]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h4.trans_eq (mul_comm _ _)))
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    refine ((mul_meas_ge_le_lintegral₀ (hmeas.pow_const m).aemeasurable _).trans (M m)).trans_eq ?_
    simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_add,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]

end
