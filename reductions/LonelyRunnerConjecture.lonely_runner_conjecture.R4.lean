import FormalConjectures.Wikipedia.LonelyRunnerConjecture

/-
# Reduction of the Lonely Runner Conjecture via Stationary-Frame Canonicalization, Small-Runner Closure, and Lacunary Splitting

Unconditionally proves in `main`:
1. Exact `UnitAddCircle` distance bridge (`dist_coe_eq_dist_abs_r4`, `dist_coe_zero_ge_of_Icc_r4`)
   and general interval-escape lemma (`exists_good_in_interval_r4`).
2. Stationary-frame shift, sign-collision folding, and strict monotone sorting via
   `Finset.orderEmbOfFin`, reducing any `n`-runner instance to `k ≤ n - 1` strictly increasing
   positive real speeds `0 < v 0 < v 1 < ... < v (k - 1)` with stronger gap `1 / (k + 1) ≥ 1 / n`.
3. Unconditional closure of all instances with `k ≤ 2` (`n ≤ 3` runners) for arbitrary real speeds.

Splits the remaining instances (`k ≥ 3`, i.e. `n ≥ 4` runners) with zero over-strengthening into:
- `H1`: Four-runner theorem (`k = 3`, Betke-Wills 1972) for arbitrary real speeds.
- `H2`: Sharp lacunary speeds (`4 ≤ k`, `2 * k * v_i ≤ (k - 1) * v_{i+1}`) via nested intervals.
- `H3`: The open non-lacunary core for `4 ≤ k` (`n ≥ 5` runners).
-/

open LonelyRunnerConjecture

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4

/-- Four-runner theorem (`k = 3`, i.e. `n = 4` runners, Betke-Wills 1972) for arbitrary real speeds. -/
def H1 : Prop :=
  ∀ (v : Fin 3 → ℝ), (∀ i, 0 < v i) → StrictMono v →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin 3,
      dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / (4 : ℝ)

/-- Sharp lacunary speeds (`4 ≤ k`, `2 * k * v_i ≤ (k - 1) * v_{i+1}`) for arbitrary real speeds. -/
def H2 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (v : Fin k → ℝ), (∀ i, 0 < v i) → StrictMono v →
    (∀ (i : ℕ) (hi : i + 1 < k),
      2 * (k : ℝ) * v ⟨i, by omega⟩ ≤ ((k : ℝ) - 1) * v ⟨i + 1, hi⟩) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin k,
      dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

/-- Open core: non-lacunary strictly increasing positive real speeds for `4 ≤ k` (`n ≥ 5` runners). -/
def H3 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (v : Fin k → ℝ), (∀ i, 0 < v i) → StrictMono v →
    (∃ (i : ℕ) (hi : i + 1 < k),
      ((k : ℝ) - 1) * v ⟨i + 1, hi⟩ < 2 * (k : ℝ) * v ⟨i, by omega⟩) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin k,
      dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

lemma dist_coe_zero_eq_abs_sub_round_r4 (x : ℝ) :
    dist ((x : ℝ) : UnitAddCircle) 0 = |x - round x| := by
  rw [dist_zero_right, AddCircle.norm_eq]
  simp

lemma dist_coe_zero_ge_of_Icc_r4 {x δ : ℝ} (m : ℤ)
    (hlo : (m : ℝ) + δ ≤ x) (hhi : x ≤ (m : ℝ) + (1 - δ)) :
    dist ((x : ℝ) : UnitAddCircle) 0 ≥ δ := by
  rw [dist_coe_zero_eq_abs_sub_round_r4]
  have hle_or : round x ≤ m ∨ m + 1 ≤ round x := by omega
  rcases hle_or with hle | hge
  · have hm : (round x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    have h1 : δ ≤ x - (round x : ℝ) := by linarith
    exact le_trans h1 (le_abs_self _)
  · have hm : (m : ℝ) + 1 ≤ (round x : ℝ) := by exact_mod_cast hge
    have h1 : δ ≤ (round x : ℝ) - x := by linarith
    exact le_trans h1 (by rw [abs_sub_comm]; exact le_abs_self _)

lemma dist_coe_eq_dist_abs_r4 (t a b : ℝ) :
    dist ((t * a : ℝ) : UnitAddCircle) ((t * b : ℝ) : UnitAddCircle) =
    dist ((t * |b - a| : ℝ) : UnitAddCircle) 0 := by
  rw [dist_eq_norm, dist_zero_right]
  have hsub : ((t * a : ℝ) : UnitAddCircle) - ((t * b : ℝ) : UnitAddCircle) =
      ((t * (a - b) : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_sub, ← mul_sub]
  rw [hsub]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have hneg : ((t * (a - b) : ℝ) : UnitAddCircle) = -((t * (b - a) : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_neg]
      congr 1
      ring
    rw [hneg, norm_neg]
  · rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]

lemma exists_good_in_interval_r4 {a b v δ : ℝ} (hv : 0 < v) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hlen : 2 * δ ≤ v * (b - a)) :
    ∃ s : ℝ, a ≤ s ∧ s ≤ b ∧ dist ((s * v : ℝ) : UnitAddCircle) 0 ≥ δ := by
  by_cases ha : dist ((a * v : ℝ) : UnitAddCircle) 0 ≥ δ
  · exact ⟨a, le_rfl, by nlinarith, ha⟩
  · push Not at ha
    rw [dist_coe_zero_eq_abs_sub_round_r4] at ha
    let m : ℤ := round (a * v)
    have habs : |a * v - (m : ℝ)| < δ := ha
    have hlo_av : (m : ℝ) - δ < a * v := by linarith [(abs_lt.mp habs).1]
    have hhi_av : a * v < (m : ℝ) + δ := by linarith [(abs_lt.mp habs).2]
    let s : ℝ := ((m : ℝ) + δ) / v
    have hs_mul : s * v = (m : ℝ) + δ := div_mul_cancel₀ _ hv.ne'
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hv]; linarith
    · rw [div_le_iff₀ hv]; nlinarith
    · rw [hs_mul]
      exact dist_coe_zero_ge_of_Icc_r4 m (le_rfl) (by linarith)

lemma lonely_runner_k_le_two_r4 (k : ℕ) (hk : k ≤ 2) (v : Fin k → ℝ)
    (hpos : ∀ i, 0 < v i) (hmono : StrictMono v) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin k,
      dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  interval_cases k
  · exact ⟨0, le_rfl, fun i => i.elim0⟩
  · refine ⟨1 / (2 * v 0), by have := hpos 0; positivity, fun i => ?_⟩
    fin_cases i
    have hv0 : 0 < v 0 := hpos 0
    have hmul : 1 / (2 * v 0) * v 0 = (0 : ℤ) + (1 / 2 : ℝ) := by
      push_cast; field_simp; ring
    change dist ((1 / (2 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / ((1 + 1 : ℕ) : ℝ)
    rw [hmul]
    have hge := dist_coe_zero_ge_of_Icc_r4 (x := (0 : ℤ) + (1 / 2 : ℝ)) (δ := 1 / 2) 0
      (le_rfl) (by norm_num)
    simpa using hge
  · have hv0 : 0 < v 0 := hpos 0
    have hv1 : 0 < v 1 := hpos 1
    have h01 : v 0 < v 1 := hmono (by decide : (0 : Fin 2) < 1)
    by_cases hratio : v 1 ≤ 2 * v 0
    · refine ⟨1 / (3 * v 0), by positivity, fun i => ?_⟩
      fin_cases i
      · have hmul : 1 / (3 * v 0) * v 0 = (0 : ℤ) + (1 / 3 : ℝ) := by
          push_cast; field_simp; ring
        change dist ((1 / (3 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / ((2 + 1 : ℕ) : ℝ)
        rw [hmul]
        have hge := dist_coe_zero_ge_of_Icc_r4 (x := (0 : ℤ) + (1 / 3 : ℝ)) (δ := 1 / 3) 0
          (le_rfl) (by norm_num)
        simpa using hge
      · have hlo : ((0 : ℤ) : ℝ) + 1 / 3 ≤ 1 / (3 * v 0) * v 1 := by
          push_cast
          have h1 : 1 / (3 * v 0) * v 1 = v 1 / (3 * v 0) := by ring
          rw [h1, le_div_iff₀ (by positivity)]
          linarith
        have hhi : 1 / (3 * v 0) * v 1 ≤ ((0 : ℤ) : ℝ) + (1 - 1 / 3) := by
          push_cast
          have h1 : 1 / (3 * v 0) * v 1 = v 1 / (3 * v 0) := by ring
          rw [h1, div_le_iff₀ (by positivity)]
          linarith
        have hge := dist_coe_zero_ge_of_Icc_r4 0 hlo hhi
        simpa using hge
    · push Not at hratio
      have hlen : 2 * (1 / 3 : ℝ) ≤ v 1 * (2 / (3 * v 0) - 1 / (3 * v 0)) := by
        have hdiff : 2 / (3 * v 0) - 1 / (3 * v 0) = 1 / (3 * v 0) := by ring
        rw [hdiff, show v 1 * (1 / (3 * v 0)) = v 1 / (3 * v 0) by ring,
          le_div_iff₀ (by positivity)]
        linarith
      obtain ⟨t, ht_lo, ht_hi, ht_v1⟩ :=
        exists_good_in_interval_r4 hv1 (by norm_num) (by norm_num) hlen
      refine ⟨t, le_trans (by positivity) ht_lo, fun i => ?_⟩
      fin_cases i
      · have hlo : ((0 : ℤ) : ℝ) + 1 / 3 ≤ t * v 0 := by
          push_cast
          have := mul_le_mul_of_nonneg_right ht_lo hv0.le
          have h1 : 1 / (3 * v 0) * v 0 = 1 / 3 := by field_simp
          linarith
        have hhi : t * v 0 ≤ ((0 : ℤ) : ℝ) + (1 - 1 / 3) := by
          push_cast
          have := mul_le_mul_of_nonneg_right ht_hi hv0.le
          have h1 : 2 / (3 * v 0) * v 0 = 2 / 3 := by field_simp
          linarith
        have hge := dist_coe_zero_ge_of_Icc_r4 0 hlo hhi
        simpa using hge
      · simpa using ht_v1

theorem main : H1 → H2 → H3 →
    type_of% @LonelyRunnerConjecture.lonely_runner_conjecture := by
  intro h1 h2 h3 n speed lonely lonely_def r
  classical
  -- Build the finite set of distinct positive relative speeds |speed r2 - speed r|
  let S : Finset ℝ := (Finset.univ.erase r).image (fun r2 => |speed r2 - speed r|)
  let k : ℕ := S.card
  let emb : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  let v : Fin k → ℝ := fun i => emb i
  have hpos : ∀ i : Fin k, 0 < v i := by
    intro i
    have hmem : v i ∈ S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_image.mp hmem with ⟨r2, hr2, hEq⟩
    have hne : r2 ≠ r := (Finset.mem_erase.mp hr2).1
    have hne_s : speed r2 ≠ speed r := fun h => hne (speed.injective h)
    rw [← hEq]
    exact abs_pos.mpr (sub_ne_zero.mpr hne_s)
  have hmono : StrictMono v := emb.strictMono
  have hk_le : k + 1 ≤ n := by
    have h1 : S.card ≤ (Finset.univ.erase r).card := Finset.card_image_le
    have h2 : (Finset.univ.erase r).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hn_pos : 0 < n := Fin.pos r
    omega
  -- Obtain t ≥ 0 solving the canonical k-speed problem with gap 1 / (k + 1)
  have hcanon_gen : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 < w i) → StrictMono w →
      ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin m,
        dist ((t * w i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m w hw_pos hw_mono
    by_cases hm2 : m ≤ 2
    · exact lonely_runner_k_le_two_r4 m hm2 w hw_pos hw_mono
    · by_cases hm3 : m = 3
      · subst hm3
        have := h1 w hw_pos hw_mono
        simpa using this
      · have hm4 : 4 ≤ m := by omega
        by_cases hlac : ∀ (i : ℕ) (hi : i + 1 < m),
            2 * (m : ℝ) * w ⟨i, by omega⟩ ≤ ((m : ℝ) - 1) * w ⟨i + 1, hi⟩
        · exact h2 m hm4 w hw_pos hw_mono hlac
        · push Not at hlac
          exact h3 m hm4 w hw_pos hw_mono hlac
  obtain ⟨t, ht0, ht_good⟩ := hcanon_gen k v hpos hmono
  refine ⟨t, ht0, (lonely_def r t).mpr ?_⟩
  intro r2 hr2
  rw [dist_coe_eq_dist_abs_r4]
  have hmem : |speed r2 - speed r| ∈ S :=
    Finset.mem_image.mpr ⟨r2, Finset.mem_erase.mpr ⟨hr2, Finset.mem_univ r2⟩, rfl⟩
  have hrange : Set.range emb = (S : Set ℝ) := S.range_orderEmbOfFin rfl
  have hmem_range : |speed r2 - speed r| ∈ Set.range emb := by
    rw [hrange]; exact hmem
  obtain ⟨i, hi⟩ := hmem_range
  have hgap : (1 : ℝ) / (n : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
    exact one_div_le_one_div_of_le hk_pos hkn
  have hi_good : dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := ht_good i
  change emb i = |speed r2 - speed r| at hi
  rw [← hi]
  exact le_trans hgap hi_good

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4
