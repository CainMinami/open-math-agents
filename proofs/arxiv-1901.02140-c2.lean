import OMAStatements.S_arxiv_1901_02140_c2
import Mathlib

namespace W27Ses
open OMA.S_arxiv_1901_02140_c2

private lemma ch (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; rw [mul_add, ih]; ring

/-- The pairs that satisfy the necessary conditions. -/
def surv : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10,3,1,9), (10,3,2,8), (10,4,2,11), (10,4,3,10), (10,5,3,13), (10,6,2,18), (10,7,3,20), (10,8,4,22), (10,10,2,31),
   (10,10,4,29), (10,11,5,31), (10,12,7,31), (10,13,3,40), (10,14,6,40), (10,23,13,60), (11,3,2,8), (11,4,2,12),
   (11,7,3,21), (11,8,4,23), (12,4,2,12), (12,8,4,24), (13,4,2,13), (14,4,2,13)]

/-- The necessary conditions, as a Boolean test. -/
def test (r d t M : ℕ) : Bool :=
  decide (r * d ^ 2 < (M + t) ^ 2) && decide (r * d ^ 2 ≤ M ^ 2 + r * t ^ 2) &&
  decide (M ^ 2 + r * M ≤ r * (d ^ 2 + 3 * d - (t ^ 2 + t - 4))) &&
  (List.range 9).all fun k => decide (2 * k * M ≤ d ^ 2 + 3 * d - (t ^ 2 + t - 4) + r * (k * (k - 1)))

private lemma search : ((List.range 20).all fun r => decide (r < 10) || (List.range 25).all fun d =>
    (List.range d).all fun t => decide (t = 0) || (List.range 4).all fun j =>
      !(test r d t (3 * d + 4 - t - j)) || decide ((r, d, t, 3 * d + 4 - t - j) ∈ surv)) = true := by decide +kernel

private lemma search' {r d t j : ℕ} (h1 : r < 20) (h2 : 10 ≤ r) (h3 : d < 25) (h4 : t < d) (h5 : 1 ≤ t) (h6 : j < 4)
    (h : test r d t (3 * d + 4 - t - j) = true) : (r, d, t, 3 * d + 4 - t - j) ∈ surv := by
  have a := List.all_eq_true.1 search r (List.mem_range.2 h1)
  rw [Bool.or_eq_true, decide_eq_true_eq] at a
  have b := List.all_eq_true.1 (a.resolve_left (by omega)) d (List.mem_range.2 h3)
  have c := List.all_eq_true.1 b t (List.mem_range.2 h4)
  rw [Bool.or_eq_true, decide_eq_true_eq] at c
  have e := List.all_eq_true.1 (c.resolve_left (by omega)) j (List.mem_range.2 h6)
  rw [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at e
  exact e

private lemma arith {r d t M S : ℕ} (hr : 10 ≤ r) (ht : 1 ≤ t) (htd : t < d)
    (b0 : S ≤ d ^ 2 + 3 * d - (t ^ 2 + t - 4)) (b1 : M ^ 2 + r * M ≤ r * S) (a1 : r * d ^ 2 < (M + t) ^ 2)
    (a2 : r * d ^ 2 ≤ M ^ 2 + r * t ^ 2) : M + t ≤ 3 * d + 4 ∧ r < 20 ∧ d < 25 ∧ 3 * d < M + t := by
  have h : r * (M + d ^ 2) ≤ r * (S + t ^ 2) := by rw [mul_add, mul_add]; linarith
  have h' := Nat.le_of_mul_le_mul_left h (by omega)
  have h3 : t ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left htd.le 2
  have a3 : M + t ≤ 3 * d + 4 ∧ (t = 1 → M + t ≤ 3 * d + 2) := by
    constructor
    · rcases Nat.lt_or_ge t 2 with h4 | h4
      · obtain rfl : t = 1 := by omega
        omega
      · have : 2 * t ≤ t ^ 2 := by nlinarith
        omega
    · rintro rfl; omega
  have h1 : r * d ^ 2 < (3 * d + 4) ^ 2 := a1.trans_le (Nat.pow_le_pow_left a3.1 2)
  refine ⟨a3.1, ?_, ?_, ?_⟩
  · by_contra hc
    have h5 := Nat.mul_le_mul_right (d ^ 2) (not_lt.1 hc)
    have hd2 : d = 2 := by
      by_contra h
      have : 3 ≤ d := by omega
      nlinarith
    subst hd2
    have h6 := Nat.pow_le_pow_left (a3.2 (by omega)) 2
    omega
  · by_contra hc
    have h5 := Nat.mul_le_mul_right (d ^ 2) hr
    nlinarith
  · by_contra hc
    have h6 := Nat.pow_le_pow_left (not_lt.1 hc) 2
    have h5 := Nat.mul_le_mul_right (d ^ 2) hr
    nlinarith

private lemma cover {r : ℕ} {μ : ℝ} (hr : 10 ≤ r) (h1 : (r : ℝ) < μ ^ 2) (h2 : μ ^ 2 < r + 1) (hμ : 0 < μ)
    {d t : ℕ} {m : Fin r → ℕ} (hT : IsTestPair d t) (hs : IneqSesh μ d t m) (hss : IneqDim d t m) :
    (r, d, t, ∑ i, m i) ∈ surv ∧ μ * d - (∑ i, m i : ℕ) ≤ t * √(μ ^ 2 - r) := by
  obtain ⟨hd, ht, htd⟩ := hT
  set M := ∑ i, m i with hM
  set S := ∑ i, m i * (m i + 1) with hS
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have a0 : μ * d - (M : ℝ) ≤ t * √(μ ^ 2 - r) := by
    have := hs; unfold IneqSesh at this
    rw [div_le_iff₀ ht'] at this
    rw [hM]; push_cast; linarith
  refine ⟨?_, a0⟩
  -- the bound for the sum of squares
  have b0 : S ≤ d ^ 2 + 3 * d - (t ^ 2 + t - 4) := by
    have h := hss; unfold IneqDim at h
    have e1 : 2 * ∑ i, ((m i + 1).choose 2 : ℤ) = S := by
      rw [hS, Finset.mul_sum]; push_cast
      exact Finset.sum_congr rfl fun i _ => by have := ch (m i); zify at this; rw [this]; ring
    have e2 : 2 * ((d + 2).choose 2 : ℤ) = (d + 2) * (d + 1) := by have := ch (d + 1); zify at this; rw [this]; ring
    have e3 : 2 * ((t + 1).choose 2 : ℤ) = (t + 1) * t := by have := ch t; zify at this; exact this
    have f1 := lt_of_le_of_lt (le_max_left _ _) h
    have f2 := lt_of_le_of_lt (le_max_right _ _) h
    have g1 : (S : ℤ) + (t ^ 2 + t) ≤ d ^ 2 + 3 * d + 4 := by nlinarith
    have g2 : (S : ℤ) ≤ d ^ 2 + 3 * d := by nlinarith
    have g1' : S + (t ^ 2 + t) ≤ d ^ 2 + 3 * d + 4 := by exact_mod_cast g1
    have g2' : S ≤ d ^ 2 + 3 * d := by exact_mod_cast g2
    omega
  have b1 : M ^ 2 + r * M ≤ r * S := by
    have c := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := m)
    rw [Finset.card_univ, Fintype.card_fin] at c
    have : S = ∑ i, m i ^ 2 + M := by
      rw [hS, hM, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, mul_add]; exact Nat.add_le_add_right c _
  have b2 : ∀ k, 2 * k * M ≤ S + r * (k * (k - 1)) := by
    intro k
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), 2 * k * m i ≤ m i * (m i + 1) + k * (k - 1) := by
      intro i _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        rcases le_or_gt (m i) k with h | h
        · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
          rw [hc]; nlinarith [Nat.zero_le (c * (c + 1))]
        · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h
          rw [hc]; nlinarith [Nat.zero_le (c * (c + 1))]
    have h := Finset.sum_le_sum this
    rwa [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
  -- the consequences of (∗)
  set u := √(μ ^ 2 - r) with hu
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have u2 : u ^ 2 = μ ^ 2 - r := Real.sq_sqrt (by linarith)
  have u1 : u < 1 := by nlinarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have htd' : (t : ℝ) < d := by exact_mod_cast htd
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have a1 : r * d ^ 2 < (M + t) ^ 2 := by
    have h : μ * d ≤ M + t := by nlinarith
    have h' : (μ * d) ^ 2 ≤ ((M : ℝ) + t) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h'' : (r : ℝ) * d ^ 2 < (μ * d) ^ 2 := by rw [mul_pow]; gcongr
    exact_mod_cast h''.trans_le h'
  have a2 : r * d ^ 2 ≤ M ^ 2 + r * t ^ 2 := by
    have hpos : 0 ≤ μ * d - t * u := by
      have : u < μ := by nlinarith
      nlinarith [mul_pos ht' (sub_pos.2 this), mul_pos hμ (sub_pos.2 htd')]
    have h : (μ * d - t * u) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ hpos (by linarith) 2
    have h' : (r : ℝ) * d ^ 2 ≤ M ^ 2 + r * t ^ 2 := by
      have e : (r : ℝ) = μ ^ 2 - u ^ 2 := by linarith
      rw [e]; nlinarith [sq_nonneg (μ * t - u * d)]
    exact_mod_cast h'
  obtain ⟨a3, a4, a5, a6⟩ := arith hr ht htd b0 b1 a1 a2
  have e2 : 3 * d + 4 - t - (3 * d + 4 - (M + t)) = M := by omega
  have := search' (j := 3 * d + 4 - (M + t)) a4 hr a5 htd ht (by omega)
  rw [e2] at this
  refine this ?_
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨a1, a2⟩, b1.trans (Nat.mul_le_mul_left r b0)⟩, fun k _ => (b2 k).trans (Nat.add_le_add_right b0 _)⟩

private lemma sq_form {r d t M : ℕ} {μ : ℝ} (h1 : (r : ℝ) < μ ^ 2) (h : μ * d - M ≤ t * √(μ ^ 2 - r))
    (h0 : (M : ℝ) ≤ μ * d) : (μ * d - M) ^ 2 ≤ t ^ 2 * (μ ^ 2 - r) := by
  have := pow_le_pow_left₀ (by linarith) h 2
  rwa [mul_pow, Real.sq_sqrt (by linarith)] at this

/-- A quadratic `c μ² - 2 e μ + f` that is positive at `b`, with its vertex to the right of `b`, is positive below `b`. -/
private lemma quad {c e f b μ : ℝ} (hc : 0 < c) (hv : c * b ≤ e) (hb : 0 ≤ c * b ^ 2 - 2 * e * b + f) (h : μ < b)
    (hq : c * μ ^ 2 - 2 * e * μ + f ≤ 0) : False := by
  have h1 : 0 < b - μ := sub_pos.2 h
  nlinarith [mul_pos hc (mul_pos h1 h1), mul_nonneg h1.le (sub_nonneg.2 hv)]

private lemma no_pair {r d t M : ℕ} {μ : ℝ} (hμ : 0 < μ) (h1 : (r : ℝ) < μ ^ 2) (h2 : μ ^ 2 < r + 1)
    (h : μ * d - M ≤ t * √(μ ^ 2 - r)) (hm : (r, d, t, M) ∈ surv) (h3 : μ < mu0 r) : False := by
  have key := sq_form h1 h
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have p3 := Real.sqrt_nonneg 3
  have p13 := Real.sqrt_nonneg 13
  clear h
  by_cases r10 : r = 10
  · subst r10
    have l : (3.16 : ℝ) < μ := by push_cast at h1; nlinarith
    have h3' : μ < 77 / 24 := by simpa [mu0] using h3
    have c : ∀ d t M : ℕ, (M : ℝ) ≤ 3.16 * d → (0 : ℝ) < d ^ 2 - t ^ 2 → ((d : ℝ) ^ 2 - t ^ 2) * (77 / 24) ≤ d * M →
        (0 : ℝ) ≤ (d ^ 2 - t ^ 2) * (77 / 24) ^ 2 - 2 * (d * M) * (77 / 24) + (M ^ 2 + t ^ 2 * 10) →
        ((M : ℝ) ≤ μ * d → (μ * d - M) ^ 2 ≤ t ^ 2 * (μ ^ 2 - (10 : ℕ))) → False := by
      intro d t M g1 g2 g3 g4 g5
      have g6 := g5 (g1.trans (mul_le_mul_of_nonneg_right l.le (Nat.cast_nonneg _)))
      refine quad g2 g3 g4 h3' ?_
      push_cast at g6; linarith
    simp only [surv, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    norm_num at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    exact c _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) key
  have hr : (r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14) := by
    simp only [surv, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm; omega
  simp only [surv, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num at hm h1 h2
  · have l : (3.31 : ℝ) < μ := by nlinarith
    have l2 : μ < 3.5 := by nlinarith
    have h3' : μ < 4 - √3 / 3 := by simpa [mu0] using h3
    have h6 : 3 < (3 * (4 - μ)) ^ 2 := by nlinarith
    rcases hm with h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> have := key (by push_cast; linarith) <;>
      push_cast at this
    · exact quad (c := 5) (e := 24) (f := 108) (b := 3.5) (by norm_num) (by norm_num) (by norm_num) l2 (by linarith)
    · linarith
    · exact quad (c := 40) (e := 147) (f := 540) (b := 3.5) (by norm_num) (by norm_num) (by norm_num) l2 (by linarith)
    · exact quad (c := 48) (e := 184) (f := 705) (b := 3.5) (by norm_num) (by norm_num) (by norm_num) l2 (by linarith)
  · have l : (3.46 : ℝ) < μ := by nlinarith
    have l2 : μ < 3.7 := by nlinarith
    rcases hm with h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> have := key (by push_cast; linarith) <;>
      push_cast at this <;> nlinarith
  · have l : (3.6 : ℝ) < μ := by nlinarith
    have h3' : μ < (26 - √13) / 6 := by simpa [mu0] using h3
    have l2 : μ < 3.8 := by nlinarith
    have h6 : 13 < (26 - 6 * μ) ^ 2 := by nlinarith
    obtain ⟨rfl, rfl, rfl⟩ := hm
    have := key (by push_cast; linarith)
    push_cast at this; linarith
  · have l : (3.7 : ℝ) < μ := by nlinarith
    have l2 : μ < 3.9 := by nlinarith
    obtain ⟨rfl, rfl, rfl⟩ := hm
    have := key (by push_cast; linarith)
    push_cast at this
    exact quad (c := 12) (e := 52) (f := 225) (b := 3.9) (by norm_num) (by norm_num) (by norm_num) l2 (by linarith)

private lemma mk {r d t M : ℕ} {μ : ℝ} (ht : 0 < t) (m : Fin r → ℕ) (hm : ∑ i, m i = M)
    (h : μ * d - M ≤ 0 ∨ (μ * d - M) ^ 2 ≤ t ^ 2 * (μ ^ 2 - r)) (h1 : (r : ℝ) < μ ^ 2) : IneqSesh μ d t m := by
  unfold IneqSesh
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have e : (∑ i, (m i : ℝ)) = M := by rw [← hm]; push_cast; rfl
  rw [e, div_le_iff₀ ht', mul_comm _ (t : ℝ)]
  have hs := Real.sqrt_nonneg (μ ^ 2 - r)
  rcases h with h | h
  · exact h.trans (by positivity)
  · refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by linarith)]

end W27Ses

open W27Ses OMA.S_arxiv_1901_02140_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_02140_c2.main := by
  intro r μ hr h1 h2
  have hμ : 0 < μ := (Real.sqrt_nonneg _).trans_lt h1
  have h1' : (r : ℝ) < μ ^ 2 := (Real.sqrt_lt' hμ).1 h1
  have h2' : μ ^ 2 < r + 1 := (Real.lt_sqrt hμ.le).1 h2
  constructor
  · rintro ⟨d, t, m, hT, hs, hss⟩
    obtain ⟨a, b⟩ := cover hr h1' h2' hμ hT hs hss
    exact not_lt.1 fun h3 => no_pair hμ h1' h2' b a h3
  · intro h
    have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have s13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have p3 := Real.sqrt_nonneg 3
    have p13 := Real.sqrt_nonneg 13
    by_cases r10 : r = 10
    · subst r10
      simp [mu0] at h h1' h2'
      rcases le_or_gt μ (13 / 4) with h3 | h3
      · refine ⟨10, 2, ![4, 3, 3, 3, 3, 3, 3, 3, 3, 3], ⟨by norm_num, by norm_num, by norm_num⟩,
          mk (M := 31) (by norm_num) _ (by decide) (Or.inr ?_) (by push_cast; linarith), by unfold IneqDim; decide⟩
        push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h3)]
      · refine ⟨3, 1, ![1, 1, 1, 1, 1, 1, 1, 1, 1, 0], ⟨by norm_num, by norm_num, by norm_num⟩,
          mk (M := 9) (by norm_num) _ (by decide) (Or.inr ?_) (by push_cast; linarith), by unfold IneqDim; decide⟩
        have h4 : μ < 7 / 2 := by nlinarith
        push_cast; nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h4)]
    by_cases r11 : r = 11
    · subst r11
      simp [mu0] at h h1' h2'
      refine ⟨4, 2, ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ⟨by norm_num, by norm_num, by norm_num⟩,
        mk (M := 12) (by norm_num) _ (by decide) (Or.inr ?_) (by push_cast; linarith), by unfold IneqDim; decide⟩
      have h3 : 3 * (4 - μ) ≤ √3 := by linarith
      have h4 : μ < 4 := by nlinarith
      have h5 : (3 * (4 - μ)) ^ 2 ≤ 3 := by nlinarith
      push_cast; nlinarith
    by_cases r13 : r = 13
    · subst r13
      simp [mu0] at h h1' h2'
      refine ⟨4, 2, fun _ => 1, ⟨by norm_num, by norm_num, by norm_num⟩,
        mk (M := 13) (by norm_num) _ (by decide) (Or.inr ?_) (by push_cast; linarith), by unfold IneqDim; decide⟩
      have h3 : 26 - 6 * μ ≤ √13 := by linarith
      have h4 : μ < 4 := by nlinarith
      have h5 : (26 - 6 * μ) ^ 2 ≤ 13 := by nlinarith
      push_cast; nlinarith
    · simp only [mu0, r10, r11, r13, if_false] at h
      exact absurd h2 (not_lt.2 h)
