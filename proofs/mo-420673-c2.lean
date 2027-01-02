import OMAStatements.S_mo_420673_c2
import Mathlib

namespace MO420673c2
open MeasureTheory Set OMA.S_mo_420673_c2

/-! ### The pair (maximum, age) is a fold along the path -/

def next (x : ℤ × ℕ) (z : ℤ) : ℤ × ℕ := if x.1 ≤ z then (z, 0) else (x.1, x.2 + 1)

lemma runMax_succ (s : ℕ → ℤ) (n : ℕ) : runMax s (n + 1) = max (runMax s n) (s (n + 1)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact le_max_of_le_left (Finset.le_sup' s (Finset.mem_range.2 h))
    · rw [h]; exact le_max_right _ _
  · refine max_le (Finset.sup'_le _ _ fun i hi => ?_) (Finset.le_sup' s (by simp))
    rw [Finset.mem_range] at hi
    exact Finset.le_sup' s (Finset.mem_range.2 (by omega))

lemma lastMax_le (s : ℕ → ℤ) (n : ℕ) : lastMax s n ≤ n := Nat.findGreatest_le n

lemma maxAge_zero (s : ℕ → ℤ) : maxAge s 0 = (s 0, 0) := by
  simp [maxAge, runMax]

lemma maxAge_succ (s : ℕ → ℤ) (n : ℕ) : maxAge s (n + 1) = next (maxAge s n) (s (n + 1)) := by
  have hle := lastMax_le s n
  by_cases h : runMax s n ≤ s (n + 1)
  · have hM : runMax s (n + 1) = s (n + 1) := by rw [runMax_succ, max_eq_right h]
    have hL : lastMax s (n + 1) = n + 1 := by
      unfold lastMax; rw [Nat.findGreatest_succ, if_pos hM.symm]
    simp [maxAge, next, h, hM, hL]
  · have hM : runMax s (n + 1) = runMax s n := by rw [runMax_succ, max_eq_left (not_le.1 h).le]
    have hL : lastMax s (n + 1) = lastMax s n := by
      unfold lastMax
      rw [Nat.findGreatest_succ, if_neg (by rw [hM]; exact fun h' => h h'.ge)]
      simp only [hM]
    simp only [maxAge, next, h, hM, hL, if_false]
    rw [Nat.sub_add_comm hle]

lemma maxAge_congr {s t : ℕ → ℤ} {n : ℕ} (h : ∀ i ≤ n, s i = t i) : maxAge s n = maxAge t n := by
  induction n with
  | zero => rw [maxAge_zero, maxAge_zero, h 0 le_rfl]
  | succ n ih =>
    rw [maxAge_succ, maxAge_succ, ih fun i hi => h i (by omega), h (n + 1) le_rfl]

/-! ### Weights of the excursion below the maximum -/

noncomputable def pass (p : ℤ → ℝ) (g : ℤ → ℝ) (z : ℤ) : ℝ :=
  g (z - 1) * p (z - 1) + g (z + 1) * (1 - p (z + 1))

noncomputable def wt (p : ℤ → ℝ) (M : ℤ) : ℕ → ℤ → ℝ
  | 0, z => if z = M then 1 else 0
  | a + 1, z => if z < M then pass p (wt p M a) z else 0

variable {p : ℤ → ℝ}

lemma pass_nonneg (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {g : ℤ → ℝ} (hg : ∀ z, 0 ≤ g z) (z : ℤ) :
    0 ≤ pass p g z :=
  add_nonneg (mul_nonneg (hg _) (hp _).1) (mul_nonneg (hg _) (by linarith [(hp (z + 1)).2]))

lemma wt_nonneg (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (M : ℤ) (a : ℕ) (z : ℤ) : 0 ≤ wt p M a z := by
  induction a generalizing z with
  | zero => unfold wt; split_ifs <;> norm_num
  | succ a ih => unfold wt; split_ifs; exacts [pass_nonneg hp ih z, le_rfl]

lemma wt_support (M : ℤ) (a : ℕ) (z : ℤ) (h : z ∉ Finset.Icc (M - a) M) : wt p M a z = 0 := by
  induction a generalizing z with
  | zero =>
    unfold wt; rw [if_neg]; rintro rfl; simp at h
  | succ a ih =>
    unfold wt
    split_ifs with hz
    · rw [Finset.mem_Icc] at h
      unfold pass
      rw [ih (z - 1) (by rw [Finset.mem_Icc]; push_cast at h; omega),
        ih (z + 1) (by rw [Finset.mem_Icc]; push_cast at h; omega)]
      simp
    · rfl

/-- The transition kernel of the pair. -/
noncomputable def kern (p : ℤ → ℝ) (x y : ℤ × ℕ) : ℝ :=
  (∑' z, if next x z = y then pass p (wt p x.1 x.2) z else 0) / ∑' z, wt p x.1 x.2 z

lemma wt_zero_of_tsum (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (M : ℤ) (a : ℕ) (h : ∑' z, wt p M a z = 0) :
    wt p M a = 0 := by
  have hs : Summable (wt p M a) := summable_of_ne_finset_zero (s := Finset.Icc (M - a) M)
    fun z hz => wt_support M a z hz
  exact (hasSum_zero_iff_of_nonneg (wt_nonneg hp M a)).1 (h ▸ hs.hasSum)

/-! ### Probability -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ}

lemma step_nonneg (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (x y : ℤ) : 0 ≤ step p x y := by
  unfold step; split_ifs; exacts [(hp x).1, by linarith [(hp x).2], le_rfl]

/-- extend a finite history by zero -/
def ext0 {n : ℕ} (b : Fin (n + 1) → ℤ) (i : ℕ) : ℤ := if h : i < n + 1 then b ⟨i, h⟩ else 0

lemma ext0_eq {n : ℕ} (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) :
    ext0 (fun j : Fin (n + 1) => f j) i = f i := by
  simp [ext0, Nat.lt_succ_of_le hi]

lemma meas_cyl (hS : ∀ n, Measurable (S n)) (n : ℕ) (s : ℕ → ℤ) :
    MeasurableSet {ω | ∀ i ≤ n, S i ω = s i} := by
  have : {ω | ∀ i ≤ n, S i ω = s i} = ⋂ i, ⋂ (_ : i ≤ n), S i ⁻¹' {s i} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    hS i (measurableSet_singleton _)

lemma cover (B : Set (ℕ → ℤ)) (n : ℕ) (hB : ∀ s t, (∀ i ≤ n, s i = t i) → s ∈ B → t ∈ B)
    (Z : Set Ω) : {ω | (fun k => S k ω) ∈ B} ∩ Z =
      ⋃ b ∈ {b : Fin (n + 1) → ℤ | ext0 b ∈ B}, ({ω | ∀ i ≤ n, S i ω = ext0 b i} ∩ Z) := by
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => S j ω, hB _ _ (fun i hi => (ext0_eq (fun k => S k ω) hi).symm) h1,
      fun i hi => (ext0_eq (fun k => S k ω) hi).symm, h2⟩
  · rintro ⟨b, h1, h2, h3⟩
    exact ⟨hB _ _ (fun i hi => (h2 i hi).symm) h1, h3⟩

lemma cyl_disj (n : ℕ) (Z : Set Ω) (D : Set (Fin (n + 1) → ℤ)) :
    D.PairwiseDisjoint fun b => {ω | ∀ i ≤ n, S i ω = ext0 b i} ∩ Z := by
  intro b _ c _ hbc
  refine Set.disjoint_left.2 fun ω h1 h2 => hbc ?_
  funext j
  have h3 := (h1.1 j (by omega)).symm.trans (h2.1 j (by omega))
  simpa [ext0, Nat.le_of_lt_succ j.2] using h3

lemma meas_B (hS : ∀ n, Measurable (S n)) (B : Set (ℕ → ℤ)) (n : ℕ)
    (hB : ∀ s t, (∀ i ≤ n, s i = t i) → s ∈ B → t ∈ B) :
    MeasurableSet {ω | (fun k => S k ω) ∈ B} := by
  have := cover (S := S) B n hB univ
  rw [inter_univ] at this
  rw [this]
  exact MeasurableSet.biUnion (to_countable _) fun b _ => (meas_cyl hS n _).inter .univ

/-- Markov property for events of the past. -/
lemma past (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hW : IsWalk P p S) (n : ℕ) (w z : ℤ) (B : Set (ℕ → ℤ))
    (hB : ∀ s t, (∀ i ≤ n, s i = t i) → s ∈ B → t ∈ B) (hw : ∀ s ∈ B, s n = w) :
    P.real ({ω | (fun k => S k ω) ∈ B} ∩ {ω | S (n + 1) ω = z}) =
      P.real {ω | (fun k => S k ω) ∈ B} * step p w z := by
  obtain ⟨hS, hM⟩ := hW
  have hz : MeasurableSet {ω | S (n + 1) ω = z} := hS (n + 1) (measurableSet_singleton z)
  have h1 : ∀ b : {b : Fin (n + 1) → ℤ | ext0 b ∈ B},
      P ({ω | ∀ i ≤ n, S i ω = ext0 b.1 i} ∩ {ω | S (n + 1) ω = z}) =
        P ({ω | ∀ i ≤ n, S i ω = ext0 b.1 i} ∩ univ) * ENNReal.ofReal (step p w z) := by
    rintro ⟨b, hb⟩
    have h2 := hM n (Function.update (ext0 b) (n + 1) z)
    have e1 : {ω | ∀ i ≤ n + 1, S i ω = Function.update (ext0 b) (n + 1) z i} =
        {ω | ∀ i ≤ n, S i ω = ext0 b i} ∩ {ω | S (n + 1) ω = z} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, by simpa using h (n + 1) le_rfl⟩
        have := h i (by omega)
        rwa [Function.update_of_ne (by omega)] at this
      · rintro ⟨h3, h4⟩ i hi
        rcases Nat.le_succ_iff.1 hi with h | h
        · rw [Function.update_of_ne (by omega)]; exact h3 i h
        · subst h; simpa using h4
    have e2 : {ω | ∀ i ≤ n, S i ω = Function.update (ext0 b) (n + 1) z i} =
        {ω | ∀ i ≤ n, S i ω = ext0 b i} := by
      ext ω
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (by omega)]
    rw [e1, e2, Function.update_self, Function.update_of_ne (by omega), hw _ hb] at h2
    rw [inter_univ, ← ENNReal.ofReal_toReal (measure_ne_top P ({ω | ∀ i ≤ n, S i ω = ext0 b i} ∩ _)),
      ← ENNReal.ofReal_toReal (measure_ne_top P {ω | ∀ i ≤ n, S i ω = ext0 b i}),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact congrArg ENNReal.ofReal h2
  have h3 : P ({ω | (fun k => S k ω) ∈ B} ∩ {ω | S (n + 1) ω = z}) =
      P ({ω | (fun k => S k ω) ∈ B} ∩ univ) * ENNReal.ofReal (step p w z) := by
    rw [cover B n hB, cover B n hB,
      measure_biUnion (to_countable _) (cyl_disj n _ _) fun b _ => (meas_cyl hS n _).inter hz,
      measure_biUnion (to_countable _) (cyl_disj n _ _) fun b _ => (meas_cyl hS n _).inter .univ,
      ← ENNReal.tsum_mul_right]
    exact tsum_congr h1
  rw [inter_univ] at h3
  rw [measureReal_def, measureReal_def, h3, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (step_nonneg hp w z)]

/-- total probability over the value of `S n` -/
lemma total (hS : ∀ n, Measurable (S n)) (n : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    P.real A = ∑' z, P.real (A ∩ {ω | S n ω = z}) := by
  have h : A = ⋃ z, A ∩ {ω | S n ω = z} := by ext; simp
  have h2 : P A = ∑' z, P (A ∩ {ω | S n ω = z}) := by
    conv_lhs => rw [h]
    refine measure_iUnion (fun a b hab => ?_) fun z => hA.inter (hS n (measurableSet_singleton z))
    exact Set.disjoint_left.2 fun ω h1 h2 => hab (h1.2.symm.trans h2.2)
  simp only [measureReal_def]
  rw [h2, ENNReal.tsum_toReal_eq fun z => measure_ne_top _ _]

/-- paths whose pair history up to time `n` is `x` -/
def H (x : ℕ → ℤ × ℕ) (n : ℕ) : Set (ℕ → ℤ) := {s | ∀ i ≤ n, maxAge s i = x i}

lemma H_congr (x : ℕ → ℤ × ℕ) (n : ℕ) (s t : ℕ → ℤ) (h : ∀ i ≤ n, s i = t i) (hs : s ∈ H x n) :
    t ∈ H x n := fun i hi => by
  rw [← maxAge_congr fun j hj => h j (hj.trans hi)]; exact hs i hi

/-- push the law one step forward -/
lemma forward (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hW : IsWalk P p S) (x : ℕ → ℤ × ℕ) (n : ℕ) (z : ℤ) :
    P.real ({ω | (fun k => S k ω) ∈ H x n} ∩ {ω | S (n + 1) ω = z}) =
      pass p (fun w => P.real ({ω | (fun k => S k ω) ∈ H x n} ∩ {ω | S n ω = w})) z := by
  have hm : MeasurableSet ({ω | (fun k => S k ω) ∈ H x n} ∩ {ω | S (n + 1) ω = z}) :=
    (meas_B hW.1 (H x n) n (H_congr x n)).inter (hW.1 (n + 1) (measurableSet_singleton z))
  have h1 : ∀ w, P.real (({ω | (fun k => S k ω) ∈ H x n} ∩ {ω | S (n + 1) ω = z}) ∩
      {ω | S n ω = w}) =
      P.real ({ω | (fun k => S k ω) ∈ H x n} ∩ {ω | S n ω = w}) * step p w z := by
    intro w
    have := past hp hW n w z (H x n ∩ {s | s n = w})
      (fun s t h hs => ⟨H_congr x n s t h hs.1, (h n le_rfl).symm.trans hs.2⟩) (fun s hs => hs.2)
    rw [inter_right_comm]
    exact this
  rw [total hW.1 n hm, tsum_congr h1, tsum_eq_sum (s := {z - 1, z + 1})]
  · rw [Finset.sum_pair (by omega)]
    simp only [pass, step]
    rw [if_pos (by ring), if_neg (by omega), if_pos (by ring)]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rw [step, if_neg (by omega), if_neg (by omega), mul_zero]

lemma H_succ (x : ℕ → ℤ × ℕ) (n : ℕ) (z : ℤ) :
    {ω | (fun k => S k ω) ∈ H x (n + 1)} ∩ {ω | S (n + 1) ω = z} =
      if next (x n) z = x (n + 1) then
        {ω | (fun k => S k ω) ∈ H x n} ∩ {ω | S (n + 1) ω = z} else ∅ := by
  ext ω
  have key : S (n + 1) ω = z → (((fun k => S k ω) ∈ H x (n + 1)) ↔
      ((fun k => S k ω) ∈ H x n ∧ next (x n) z = x (n + 1))) := by
    intro hz
    constructor
    · intro h
      refine ⟨fun i hi => h i (by omega), ?_⟩
      rw [← h (n + 1) le_rfl, maxAge_succ, h n (by omega), hz]
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.le_succ_iff.1 hi with h | h
      · exact h1 i h
      · subst h; rw [maxAge_succ, h1 n le_rfl, ← h2, hz]
  split_ifs with hc
  · simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨((key h.2).1 h.1).1, h.2⟩, fun h => ⟨(key h.2).2 ⟨h.1, hc⟩, h.2⟩⟩
  · simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hc ((key h.2).1 h.1).2

lemma pass_const (c : ℝ) (g : ℤ → ℝ) (z : ℤ) : pass p (fun w => c * g w) z = c * pass p g z := by
  unfold pass; ring

lemma pass_zero (z : ℤ) : pass p 0 z = 0 := by simp [pass]

/-- Given the history of the pair, the law of `S n` is proportional to a weight depending only on
the present value of the pair. -/
lemma law (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hW : IsWalk P p S) (x : ℕ → ℤ × ℕ) (n : ℕ) :
    ∃ c : ℝ, ∀ z, P.real ({ω | (fun k => S k ω) ∈ H x n} ∩ {ω | S n ω = z}) =
      c * wt p (x n).1 (x n).2 z := by
  induction n with
  | zero =>
    have h0 : ∀ ω, ((fun k => S k ω) ∈ H x 0 ↔ (S 0 ω, 0) = x 0) := fun ω =>
      ⟨fun h => by rw [← h 0 le_rfl, maxAge_zero], fun h i hi => by
        rw [Nat.le_zero.1 hi, maxAge_zero, h]⟩
    rcases hx : x 0 with ⟨M, a⟩
    rcases a with _ | a
    · refine ⟨P.real {ω | S 0 ω = M}, fun z => ?_⟩
      unfold wt
      split_ifs with hz
      · subst hz
        rw [mul_one]; congr 1; ext ω; simp [h0, hx]
      · rw [mul_zero, ← measureReal_empty (μ := P)]
        congr 1; ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, h0, hx, Prod.mk.injEq, and_true,
          mem_empty_iff_false, iff_false]
        rintro ⟨rfl, rfl⟩; exact hz rfl
    · refine ⟨0, fun z => ?_⟩
      rw [zero_mul, ← measureReal_empty (μ := P)]
      congr 1; ext ω; simp [h0, hx]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have hf : ∀ z, P.real ({ω | (fun k => S k ω) ∈ H x (n + 1)} ∩ {ω | S (n + 1) ω = z}) =
        if next (x n) z = x (n + 1) then c * pass p (wt p (x n).1 (x n).2) z else 0 := by
      intro z
      rw [H_succ]
      split_ifs
      · rw [forward hp hW, funext hc, pass_const]
      · simp
    simp only [hf]
    rcases hx : x (n + 1) with ⟨M', a'⟩
    rcases a' with _ | a'
    · refine ⟨if next (x n) M' = (M', 0) then c * pass p (wt p (x n).1 (x n).2) M' else 0,
        fun z => ?_⟩
      unfold wt
      by_cases hz : z = M'
      · subst hz; simp
      · rw [if_neg hz, mul_zero, if_neg]
        unfold next; split_ifs <;> simp [hz]
    · by_cases h : (x n).1 = M' ∧ (x n).2 = a'
      · obtain ⟨rfl, rfl⟩ := h
        refine ⟨c, fun z => ?_⟩
        unfold next
        conv_rhs => unfold wt
        by_cases hz : z < (x n).1
        · simp [hz, not_le.2 hz]
        · simp [hz, not_lt.1 hz]
      · refine ⟨0, fun z => ?_⟩
        rw [zero_mul, if_neg]
        unfold next; split_ifs
        · simp
        · simpa using h

end MO420673c2

open MeasureTheory Set OMA.S_mo_420673_c2 MO420673c2 in
theorem OMA.solution : type_of% @OMA.S_mo_420673_c2.main := by
  intro p hp
  refine ⟨kern p, fun x y => div_nonneg (tsum_nonneg fun z => ?_)
    (tsum_nonneg fun z => wt_nonneg hp _ _ z), ?_⟩
  · split_ifs; exacts [pass_nonneg hp (wt_nonneg hp _ _) z, le_rfl]
  intro Ω _ P _ S hW n x
  obtain ⟨c, hc⟩ := law hp hW x n
  have h1 : P.real {ω | ∀ i ≤ n, maxAge (fun k => S k ω) i = x i} =
      c * ∑' z, wt p (x n).1 (x n).2 z := by
    rw [← tsum_mul_left, ← tsum_congr hc]
    exact total hW.1 n (meas_B hW.1 (H x n) n (H_congr x n))
  have h2 : P.real {ω | ∀ i ≤ n + 1, maxAge (fun k => S k ω) i = x i} =
      c * ∑' z, if next (x n) z = x (n + 1) then pass p (wt p (x n).1 (x n).2) z else 0 := by
    rw [← tsum_mul_left]
    refine (total hW.1 (n + 1) (meas_B hW.1 (H x (n + 1)) (n + 1) (H_congr x (n + 1)))).trans
      (tsum_congr fun z => ?_)
    rw [H_succ]
    split_ifs
    · rw [forward hp hW, funext hc, pass_const]
    · simp
  rw [h1, h2, kern]
  by_cases h0 : ∑' z, wt p (x n).1 (x n).2 z = 0
  · have := wt_zero_of_tsum hp _ _ h0
    simp [this, pass_zero]
  · rw [mul_assoc, mul_div_cancel₀ _ h0]
