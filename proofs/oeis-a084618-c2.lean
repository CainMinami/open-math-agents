import OMAStatements.S_oeis_a084618_c2
import Mathlib

open Metric MeasureTheory

namespace A84618
open OMA.S_oeis_a084618_c2

/-- Centres in a disc of radius `ρ` with distances at least 2. -/
def Pts (m : ℕ) (ρ : ℝ) : Prop :=
  ∃ c : Fin m → ℂ, (∀ i, ‖c i‖ ≤ ρ) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

lemma sub_ball {z : ℂ} {R : ℝ} (hR : 0 ≤ R) : closedBall z 1 ⊆ closedBall (0 : ℂ) R ↔ ‖z‖ ≤ R - 1 := by
  constructor
  · intro h
    by_cases hz : z = 0
    · have h1 : (1 : ℂ) ∈ closedBall z 1 := by simp [hz]
      have := h h1
      simp at this
      simp [hz, this]
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hw : z + (1 / ‖z‖ : ℝ) * z ∈ closedBall z 1 := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        field_simp; exact le_refl _
      have h2 := h hw
      rw [mem_closedBall, dist_zero_right] at h2
      have h3 : z + (1 / ‖z‖ : ℝ) * z = ((1 + 1 / ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
      rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
      have h4 : (1 + 1 / ‖z‖) * ‖z‖ = ‖z‖ + 1 := by field_simp
      linarith
  · intro h
    refine closedBall_subset_closedBall' ?_
    rw [dist_zero_right]; linarith

lemma packs_iff (m : ℕ) (A : ℝ) : Packs m A ↔ Pts m (Real.sqrt A - 1) := by
  unfold Packs Pts
  refine exists_congr fun c => and_congr (forall_congr' fun i => sub_ball (Real.sqrt_nonneg A))
    (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_)
  rw [disjoint_ball_ball_iff one_pos one_pos]
  norm_num

lemma pts_mono {m : ℕ} {ρ σ : ℝ} (h : ρ ≤ σ) : Pts m ρ → Pts m σ := by
  rintro ⟨c, h1, h2⟩
  exact ⟨c, fun i => (h1 i).trans h, h2⟩

lemma pts_anti {m k : ℕ} {ρ : ℝ} (h : k ≤ m) : Pts m ρ → Pts k ρ := by
  rintro ⟨c, h1, h2⟩
  exact ⟨fun i => c (Fin.castLE h i), fun i => h1 _, fun i j hij =>
    h2 _ _ (fun e => hij (Fin.castLE_injective h e))⟩

/-- Among `n + 2` angles two differ by at most `2π/(n+2)` on the circle. -/
lemma angles (n : ℕ) (t : Fin (n + 2) → ℝ) :
    ∃ i j, i ≠ j ∧ Real.cos (2 * Real.pi / (n + 2)) ≤ Real.cos (t i - t j) := by
  set α := 2 * Real.pi / ((n : ℝ) + 2) with hα
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hα0 : 0 < α := by positivity
  have hαn : α * (n + 2) = 2 * Real.pi := by rw [hα]; field_simp
  have hαpi : α ≤ Real.pi := by
    rw [hα, div_le_iff₀ hn]
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hs : ∀ i, ∃ s : ℝ, 0 ≤ s ∧ s < 2 * Real.pi ∧ ∃ k : ℤ, t i - t 0 = s + k * (2 * Real.pi) := by
    intro i
    have h := toIcoMod_mem_Ico (Real.two_pi_pos) 0 (t i - t 0)
    rw [zero_add] at h
    refine ⟨_, h.1, h.2, toIcoDiv Real.two_pi_pos 0 (t i - t 0), ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (t i - t 0)
    rw [zsmul_eq_mul] at this
    exact this.symm
  choose s h0 h1 k hk using hs
  have hcos : ∀ i j, Real.cos (t i - t j) = Real.cos (s i - s j) := by
    intro i j
    have : t i - t j = (s i - s j) + ((k i - k j : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; linear_combination hk i - hk j
    rw [this, Real.cos_add_int_mul_two_pi]
  by_cases hc : ∃ i, i ≠ 0 ∧ (s i ≤ α ∨ 2 * Real.pi - α ≤ s i)
  · obtain ⟨i, hi, hor⟩ := hc
    refine ⟨i, 0, hi, ?_⟩
    have : Real.cos (t i - t 0) = Real.cos (s i) := by
      rw [hk i, Real.cos_add_int_mul_two_pi]
    rw [this]
    rcases hor with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (h0 i) hαpi h
    · rw [← Real.cos_two_pi_sub (s i)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h1 i]) hαpi (by linarith)
  · push Not at hc
    have hmap : ∀ i : Fin (n + 1), ⌊s i.succ / α⌋₊ ∈ Finset.Ico 1 (n + 1) := by
      intro i
      obtain ⟨h2, h3⟩ := hc i.succ (Fin.succ_ne_zero i)
      rw [Finset.mem_Ico]
      constructor
      · rw [Nat.one_le_floor_iff, le_div_iff₀ hα0]; linarith
      · rw [Nat.floor_lt (div_nonneg (h0 _) hα0.le), div_lt_iff₀ hα0]
        push_cast
        nlinarith
    obtain ⟨i, _, j, _, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin (n + 1)))) (t := Finset.Ico 1 (n + 1))
      (f := fun i => ⌊s i.succ / α⌋₊) (by simp) (fun i _ => hmap i)
    refine ⟨i.succ, j.succ, fun h => hij (Fin.succ_injective _ h), ?_⟩
    rw [hcos, ← Real.cos_abs (s i.succ - s j.succ)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hαpi ?_
    have a1 := Nat.floor_le (div_nonneg (h0 i.succ) hα0.le)
    have a2 := Nat.lt_floor_add_one (s i.succ / α)
    have b1 := Nat.floor_le (div_nonneg (h0 j.succ) hα0.le)
    have b2 := Nat.lt_floor_add_one (s j.succ / α)
    have e' : ((⌊s i.succ / α⌋₊ : ℕ) : ℝ) = ((⌊s j.succ / α⌋₊ : ℕ) : ℝ) := by exact_mod_cast e
    have c1 : s i.succ / α * α = s i.succ := div_mul_cancel₀ _ hα0.ne'
    have c2 : s j.succ / α * α = s j.succ := div_mul_cancel₀ _ hα0.ne'
    rw [abs_le]
    constructor <;> nlinarith

lemma dist_formula (z w : ℂ) :
    dist z w ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (‖z‖ * ‖w‖) * Real.cos (z.arg - w.arg) := by
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  have h3 := Complex.norm_mul_cos_arg w
  have h4 := Complex.norm_mul_sin_arg w
  have e1 := Complex.sq_norm z
  have e2 := Complex.sq_norm w
  rw [Complex.normSq_apply] at e1 e2
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, e1, e2,
    Real.cos_sub]
  rw [← h1, ← h2, ← h3, ← h4]
  ring

/-- Two of the points are close. -/
lemma close (n : ℕ) (c : Fin (n + 2) → ℂ) (κ : ℝ) (hκ : κ ≤ Real.cos (2 * Real.pi / (n + 2))) :
    ∃ i j, i ≠ j ∧ dist (c i) (c j) ^ 2 ≤ ‖c i‖ ^ 2 + ‖c j‖ ^ 2 - 2 * (‖c i‖ * ‖c j‖) * κ := by
  obtain ⟨i, j, hij, h⟩ := angles n (fun i => (c i).arg)
  refine ⟨i, j, hij, ?_⟩
  rw [dist_formula]
  have : 0 ≤ ‖c i‖ * ‖c j‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (hκ.trans h) this]

lemma nopts (n : ℕ) (ρ κ : ℝ) (hκ : κ ≤ Real.cos (2 * Real.pi / (n + 2)))
    (hb : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r ≤ ρ → s ≤ ρ → r ^ 2 + s ^ 2 - 2 * (r * s) * κ < 4) :
    ¬ Pts (n + 2) ρ := by
  rintro ⟨c, h1, h2⟩
  obtain ⟨i, j, hij, h⟩ := close n c κ hκ
  have := hb _ _ (norm_nonneg (c i)) (norm_nonneg (c j)) (h1 i) (h1 j)
  have := h2 i j hij
  nlinarith

lemma no2 {ρ : ℝ} (h : ρ < 1) : ¬ Pts 2 ρ := by
  rintro ⟨c, h1, h2⟩
  have := h2 0 1 (by decide)
  have h3 := dist_le_norm_add_norm (c 0) (c 1)
  linarith [h1 0, h1 1]

lemma no3 {ρ : ℝ} (h : ρ ≤ 1) : ¬ Pts 3 ρ := by
  refine nopts 1 ρ (-1 / 2) ?_ ?_
  · have : 2 * Real.pi / (((1 : ℕ) : ℝ) + 2) = Real.pi - Real.pi / 3 := by push_cast; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · intro r s hr hs h1 h2
    nlinarith [mul_le_mul (h1.trans h) (h2.trans h) hs zero_le_one]

lemma no4 {ρ : ℝ} (h : ρ ^ 2 < 2) : ¬ Pts 4 ρ := by
  refine nopts 2 ρ 0 ?_ ?_
  · have : 2 * Real.pi / (((2 : ℕ) : ℝ) + 2) = Real.pi / 2 := by push_cast; ring
    rw [this, Real.cos_pi_div_two]
  · intro r s hr hs h1 h2
    nlinarith

lemma no5 {ρ : ℝ} (h : ρ ^ 2 ≤ 2.8) : ¬ Pts 5 ρ := by
  refine nopts 3 ρ 0.3 ?_ ?_
  · have : 2 * Real.pi / (((3 : ℕ) : ℝ) + 2) = 2 * (Real.pi / 5) := by push_cast; ring
    rw [this, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : (2.23 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  · intro r s hr hs h1 h2
    have h3 : r ^ 2 ≤ 2.8 := by nlinarith
    have h4 : s ^ 2 ≤ 2.8 := by nlinarith
    rcases le_total r s with h5 | h5
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr h5), mul_nonneg hs (sub_nonneg.mpr h5)]
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr h5), mul_nonneg hs (sub_nonneg.mpr h5)]

lemma no6 {ρ : ℝ} (h : ρ < 2) : ¬ Pts 6 ρ := by
  refine nopts 4 ρ (1 / 2) ?_ ?_
  · have : 2 * Real.pi / (((4 : ℕ) : ℝ) + 2) = Real.pi / 3 := by push_cast; ring
    rw [this, Real.cos_pi_div_three]
  · intro r s hr hs h1 h2
    rcases le_total r s with h5 | h5
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr h5)]
    · nlinarith [mul_nonneg hs (sub_nonneg.mpr h5)]

lemma no8 {ρ : ℝ} (h : ρ ≤ 2) : ¬ Pts 8 ρ := by
  rintro ⟨c, h1, h2⟩
  obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d : Fin 7 → ℂ, (∀ i, ‖d i‖ ≤ 2) ∧ (∀ i j, i ≠ j → 2 ≤ dist (d i) (d j)) ∧
      ∀ i, d i ≠ 0 := by
    by_cases hz : ∃ i, c i = 0
    · obtain ⟨i, hi⟩ := hz
      refine ⟨fun j => c (i.succAbove j), fun j => (h1 _).trans h,
        fun j k hjk => h2 _ _ (fun e => hjk (Fin.succAbove_right_injective e)), fun j hj => ?_⟩
      have := h2 _ _ (Fin.succAbove_ne i j)
      simp only at hj
      rw [hj, hi, dist_self] at this
      linarith
    · push Not at hz
      exact ⟨fun j => c j.succ, fun j => (h1 _).trans h,
        fun j k hjk => h2 _ _ (fun e => hjk (Fin.succ_injective _ e)), fun j => hz _⟩
  have hlt : (1 / 2 : ℝ) < Real.cos (2 * Real.pi / (((5 : ℕ) : ℝ) + 2)) := by
    rw [← Real.cos_pi_div_three]
    have := Real.pi_pos
    apply Real.cos_lt_cos_of_nonneg_of_le_pi <;> push_cast <;> [positivity; linarith; linarith]
  obtain ⟨i, j, hij, h3⟩ := close 5 d _ le_rfl
  have h4 := hd2 i j hij
  have h5 := norm_pos_iff.mpr (hd3 i)
  have h6 := norm_pos_iff.mpr (hd3 j)
  have h7 := mul_lt_mul_of_pos_left hlt (mul_pos h5 h6)
  have h8 := hd1 i
  have h9 := hd1 j
  have h10 : 4 ≤ dist (d i) (d j) ^ 2 := by nlinarith
  rcases le_total ‖d i‖ ‖d j‖ with h11 | h11
  · nlinarith [mul_nonneg h5.le (sub_nonneg.mpr h11)]
  · nlinarith [mul_nonneg h6.le (sub_nonneg.mpr h11)]

/-- Points from coordinates. -/
lemma mk {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : Fin m → ℝ) (h1 : ∀ i, x i ^ 2 + y i ^ 2 ≤ ρ ^ 2)
    (h2 : ∀ i j, i < j → 4 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2) : Pts m ρ := by
  have key : ∀ i j, i < j → 2 ≤ dist (⟨x i, y i⟩ : ℂ) ⟨x j, y j⟩ := by
    intro i j hij
    rw [Complex.dist_eq]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.normSq_apply]
    have := h2 i j hij
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith
  refine ⟨fun i => ⟨x i, y i⟩, fun i => ?_, fun i j hij => ?_⟩
  · refine le_of_sq_le_sq ?_ hρ
    rw [Complex.sq_norm, Complex.normSq_apply]
    have := h1 i
    simp only
    nlinarith
  · rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [dist_comm]; exact key j i h

lemma yes1 : Pts 1 0 := ⟨fun _ => 0, fun _ => by simp, fun i j h => absurd (Subsingleton.elim i j) h⟩

lemma yes2 : Pts 2 1 := by
  refine mk (by norm_num) ![1, -1] ![0, 0] ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | norm_num

lemma yes3 : Pts 3 1.2 := by
  refine mk (by norm_num) ![0, 1.01, -1.01] ![1.2, -0.6, -0.6] ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | norm_num

lemma yes4 : Pts 4 1.42 := by
  refine mk (by norm_num) ![1, -1, -1, 1] ![1, 1, -1, -1] ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | norm_num

lemma yes5 : Pts 5 1.82 := by
  refine mk (by norm_num) ![1.82, 0.56, -1.47, -1.47, 0.56] ![0, 1.73, 1.07, -1.07, -1.73] ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | norm_num

lemma yes7 : Pts 7 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine mk (by norm_num) ![0, 2, 1, -1, -2, -1, 1] ![0, 0, √3, √3, 0, -√3, -√3] ?_ ?_
  · intro i; fin_cases i <;> simp <;> nlinarith
  · intro i j h; fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert h; decide) | (simp; nlinarith)

lemma area (m n : ℕ) (h : Packs m n) : m ≤ n := by
  obtain ⟨c, h1, h2⟩ := h
  have hU : volume (⋃ i, ball (c i) 1) = ∑ i, volume (ball (c i) 1) := by
    rw [measure_iUnion (fun i j hij => h2 i j hij) (fun i => measurableSet_ball), tsum_fintype]
  have hle : volume (⋃ i, ball (c i) 1) ≤ volume (closedBall (0 : ℂ) (Real.sqrt n)) :=
    measure_mono (Set.iUnion_subset fun i => ball_subset_closedBall.trans (h1 i))
  rw [hU] at hle
  simp only [Complex.volume_ball, Complex.volume_closedBall, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, nsmul_eq_mul] at hle
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast] at hle
  have hpi0 : ((NNReal.pi : NNReal) : ENNReal) ≠ 0 := by
    simpa using NNReal.pi_ne_zero
  rw [ENNReal.mul_le_mul_iff_left hpi0 ENNReal.coe_ne_top] at hle
  exact_mod_cast hle

lemma great (n : ℕ) : IsGreatest {m : ℕ | Packs m n} (a n) ∧ a n ≤ n := by
  have hne : {m : ℕ | Packs m n}.Nonempty := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hb : BddAbove {m : ℕ | Packs m n} := ⟨n, fun m hm => area m n hm⟩
  have hm := Nat.sSup_mem hne hb
  exact ⟨⟨hm, fun q hq => le_csSup hb hq⟩, area _ n hm⟩

lemma val {n k : ℕ} (h1 : Pts k (Real.sqrt n - 1)) (h2 : ¬ Pts (k + 1) (Real.sqrt n - 1)) : a n = k := by
  obtain ⟨⟨h3, h4⟩, _⟩ := great n
  apply le_antisymm
  · by_contra hc
    push Not at hc
    exact h2 (pts_anti hc ((packs_iff _ _).mp h3))
  · exact h4 ((packs_iff _ _).mpr h1)

lemma two (A : ℝ) : Packs 2 A ↔ 4 ≤ A := by
  rw [packs_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine no2 ?_ h
    have : √A < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  · intro h
    refine pts_mono ?_ yes2
    have : 2 ≤ √A := Real.le_sqrt_of_sq_le (by linarith)
    linarith

lemma nine {A : ℝ} (h : 9 ≤ A) : Pts 7 (√A - 1) := by
  refine pts_mono ?_ yes7
  have : 3 ≤ √A := Real.le_sqrt_of_sq_le (by linarith)
  linarith

lemma nine' {A : ℝ} (h : Pts 6 (√A - 1)) : 9 ≤ A := by
  by_contra hc
  push Not at hc
  refine no6 ?_ h
  have : √A < 3 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  linarith

lemma six (A : ℝ) : (Packs 6 A ↔ 9 ≤ A) ∧ (Packs 7 A ↔ 9 ≤ A) := by
  rw [packs_iff, packs_iff]
  exact ⟨⟨nine', fun h => pts_anti (by norm_num) (nine h)⟩,
    ⟨fun h => nine' (pts_anti (by norm_num) h), nine⟩⟩

lemma lo {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 ≤ n) : r ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le h

lemma hi {n : ℕ} {r : ℝ} (hr : 0 < r) (h : (n : ℝ) < r ^ 2) : √(n : ℝ) < r := (Real.sqrt_lt' hr).mpr h

lemma no4' {x : ℝ} (h1 : 2.2 ≤ x) (h2 : x < 2.3) : ¬ Pts 4 (x - 1) := by
  have h3 : 0 ≤ x - 1 := by norm_num at h1; linarith
  have h4 : x - 1 ≤ 1.3 := by norm_num at h2 ⊢; linarith
  have h5 : (x - 1) ^ 2 ≤ 1.3 ^ 2 := pow_le_pow_left₀ h3 h4 2
  exact no4 (lt_of_le_of_lt h5 (by norm_num))

lemma vals : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 2 ∧ a 5 = 3 ∧ a 6 = 4 ∧ a 7 = 4 ∧ a 8 = 5 ∧ a 9 = 7 := by
  refine ⟨val ?_ ?_, val ?_ ?_, val ?_ ?_, val ?_ ?_, val ?_ ?_, val ?_ ?_, val ?_ ?_, val ?_ ?_, val ?_ ?_⟩
  · exact pts_mono (by linarith [lo (n := 1) (r := 1) (by norm_num) (by norm_num)]) yes1
  · exact no2 (by linarith [hi (n := 1) (r := 2) (by norm_num) (by norm_num)])
  · exact pts_mono (by linarith [lo (n := 2) (r := 1) (by norm_num) (by norm_num)]) yes1
  · exact no2 (by linarith [hi (n := 2) (r := 2) (by norm_num) (by norm_num)])
  · exact pts_mono (by linarith [lo (n := 3) (r := 1) (by norm_num) (by norm_num)]) yes1
  · exact no2 (by linarith [hi (n := 3) (r := 2) (by norm_num) (by norm_num)])
  · exact pts_mono (by linarith [lo (n := 4) (r := 2) (by norm_num) (by norm_num)]) yes2
  · refine no3 ?_
    have : √((4 : ℕ) : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  · exact pts_mono (by linarith [lo (n := 5) (r := 2.2) (by norm_num) (by norm_num)]) yes3
  · have h1 := lo (n := 5) (r := 2.2) (by norm_num) (by norm_num)
    have h2 := hi (n := 5) (r := 2.3) (by norm_num) (by norm_num)
    exact no4' h1 h2
  · exact pts_mono (by linarith [lo (n := 6) (r := 2.42) (by norm_num) (by norm_num)]) yes4
  · have h1 := lo (n := 6) (r := 2.42) (by norm_num) (by norm_num)
    have h2 := hi (n := 6) (r := 2.5) (by norm_num) (by norm_num)
    exact no5 (by nlinarith)
  · exact pts_mono (by linarith [lo (n := 7) (r := 2.42) (by norm_num) (by norm_num)]) yes4
  · have h1 := lo (n := 7) (r := 2.42) (by norm_num) (by norm_num)
    have h2 := hi (n := 7) (r := 2.65) (by norm_num) (by norm_num)
    exact no5 (by nlinarith)
  · exact pts_mono (by linarith [lo (n := 8) (r := 2.82) (by norm_num) (by norm_num)]) yes5
  · exact no6 (by linarith [hi (n := 8) (r := 3) (by norm_num) (by norm_num)])
  · exact pts_mono (by linarith [lo (n := 9) (r := 3) (by norm_num) (by norm_num)]) yes7
  · refine no8 ?_
    have : √((9 : ℕ) : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith

end A84618

theorem OMA.solution : type_of% @OMA.S_oeis_a084618_c2.main :=
  ⟨A84618.great, A84618.vals, A84618.two, A84618.six⟩
