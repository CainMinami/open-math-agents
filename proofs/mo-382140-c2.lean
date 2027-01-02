import OMAStatements.S_mo_382140_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-382140-c2.lean (declaration OMA.S_mo_382140_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof (elementary; the conditions at the jumps are those of lphil's MathOverflow answer).
-- Index everything by ℕ. Let φ t = √(1 + t²), strictly convex. (1) A shortest string `S` in the tube
-- exists (compactness). (2) Moving one interior node `k` by `e` changes two terms of the length; by
-- strict convexity `u k = S k - Y k` equals `λ` where the increments `d = ΔS` jump up and `-λ` where
-- they jump down: `u k (d k - d (k-1)) = λ |d k - d (k-1)|`. (3) For any `z`,
-- ½(y-z)² - ½(y-d)² ≥ (d - y)(z - d), `d - y = Δu` with `u 0 = u N = 0`; summation by parts and
-- `|u| ≤ λ` give `F z ≥ F d`. (4) `F` has at most one minimizer (midpoint identity with the term
-- ⅛ ∑ (w - w')²). (→) the minimizer equals `d`, so its partial sums are `S`; (←) apply (2)-(3).

namespace W47mo382140

open Finset

noncomputable def φ (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

theorem φ_pos (t : ℝ) : 0 < φ t := Real.sqrt_pos.2 (by positivity)

theorem φ_sq (t : ℝ) : φ t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

theorem φ_mul_gt (a b : ℝ) (h : a ≠ b) : 1 + a * b < φ a * φ b := by
  have ha : 0 ≤ 1 + a ^ 2 := by positivity
  rw [φ, φ, ← Real.sqrt_mul ha]
  have hab : a - b ≠ 0 := sub_ne_zero.2 h
  have h2 : 0 < (a - b) ^ 2 := by positivity
  have : (1 + a * b) ^ 2 < (1 + a ^ 2) * (1 + b ^ 2) := by nlinarith
  calc 1 + a * b ≤ |1 + a * b| := le_abs_self _
    _ = Real.sqrt ((1 + a * b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ < Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) this

theorem φ_conv (a b t : ℝ) (h : a ≠ b) (t0 : 0 < t) (t1 : t < 1) :
    φ ((1 - t) * a + t * b) < (1 - t) * φ a + t * φ b := by
  have hpa := φ_pos a
  have hpb := φ_pos b
  have ht' : 0 < 1 - t := sub_pos.2 t1
  have hR : 0 < (1 - t) * φ a + t * φ b := by positivity
  rw [φ, Real.sqrt_lt' hR]
  have hexp : ((1 - t) * φ a + t * φ b) ^ 2 =
      (1 - t) ^ 2 * (1 + a ^ 2) + t ^ 2 * (1 + b ^ 2) + 2 * (t * (1 - t)) * (φ a * φ b) := by
    rw [← φ_sq a, ← φ_sq b]; ring
  rw [hexp]
  have H := mul_lt_mul_of_pos_left (φ_mul_gt a b h) (mul_pos t0 ht')
  nlinarith [H]

theorem φ_two (a b e : ℝ) (hab : a < b) (he0 : 0 < e) (heb : e < b - a) :
    φ (a + e) + φ (b - e) < φ a + φ b := by
  have hba : 0 < b - a := sub_pos.2 hab
  set t := e / (b - a) with ht
  have t0 : 0 < t := div_pos he0 hba
  have t1 : t < 1 := (div_lt_one hba).2 heb
  have hte : t * (b - a) = e := div_mul_cancel₀ e hba.ne'
  have h1 : a + e = (1 - t) * a + t * b := by linear_combination (-1 : ℝ) * hte
  have h2 : b - e = (1 - (1 - t)) * a + (1 - t) * b := by linear_combination hte
  have c1 := φ_conv a b t hab.ne t0 t1
  have c2 := φ_conv a b (1 - t) hab.ne (sub_pos.2 t1) (by linarith)
  rw [h1, h2]
  linarith

/-! ### The problem indexed by ℕ -/

def Yc (y : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, y i

def Feas (N : ℕ) (y : ℕ → ℝ) (lam : ℝ) (S : ℕ → ℝ) : Prop :=
  S 0 = 0 ∧ S N = Yc y N ∧ ∀ k ≤ N, |S k - Yc y k| ≤ lam

noncomputable def len (N : ℕ) (S : ℕ → ℝ) : ℝ := ∑ i ∈ range N, φ (S (i + 1) - S i)

noncomputable def Fo (N : ℕ) (y : ℕ → ℝ) (lam : ℝ) (w : ℕ → ℝ) : ℝ :=
  (1 / 2) * ∑ i ∈ range N, (y i - w i) ^ 2 + lam * ∑ i ∈ range (N - 1), |w (i + 1) - w i|

theorem len_update (N : ℕ) (S : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) (e : ℝ) :
    len N (Function.update S k (S k + e)) = len N S +
      (φ ((S k - S (k - 1)) + e) - φ (S k - S (k - 1))) +
      (φ ((S (k + 1) - S k) - e) - φ (S (k + 1) - S k)) := by
  set S' := Function.update S k (S k + e) with hS'
  have hk : S' k = S k + e := by simp [hS']
  have hne : ∀ j, j ≠ k → S' j = S j := fun j hj => by simp [hS', hj]
  have hdiff : len N S' - len N S =
      ∑ i ∈ range N, (φ (S' (i + 1) - S' i) - φ (S (i + 1) - S i)) := by
    rw [len, len, sum_sub_distrib]
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rw [sum_eq_add_of_mem (k - 1) k (mem_range.2 (by omega)) (mem_range.2 hkN) (by omega)] at hdiff
  · rw [hk', hk, hne (k - 1) (by omega), hne (k + 1) (by omega)] at hdiff
    have e1 : S k + e - S (k - 1) = (S k - S (k - 1)) + e := by ring
    have e2 : S (k + 1) - (S k + e) = (S (k + 1) - S k) - e := by ring
    rw [e1, e2] at hdiff
    linarith
  · intro c _ hc
    rw [hne c hc.2, hne (c + 1) (by omega), sub_self]

theorem feas_update {N : ℕ} {y : ℕ → ℝ} {lam : ℝ} {S : ℕ → ℝ} (hF : Feas N y lam S)
    (k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) (e : ℝ) (he : |S k + e - Yc y k| ≤ lam) :
    Feas N y lam (Function.update S k (S k + e)) := by
  obtain ⟨h0, hN, hb⟩ := hF
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h0
  · rw [Function.update_of_ne (by omega)]; exact hN
  · by_cases hjk : j = k
    · subst hjk; rw [Function.update_self]; exact he
    · rw [Function.update_of_ne hjk]; exact hb j hj

theorem kkt {N : ℕ} {y : ℕ → ℝ} {lam : ℝ} {S : ℕ → ℝ} (hF : Feas N y lam S)
    (hmin : ∀ S', Feas N y lam S' → len N S ≤ len N S') (k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) :
    (S k - Yc y k) * ((S (k + 1) - S k) - (S k - S (k - 1))) =
      lam * |(S (k + 1) - S k) - (S k - S (k - 1))| := by
  set a := S k - S (k - 1) with ha
  set b := S (k + 1) - S k with hb
  set u := S k - Yc y k with hu
  have hub : |u| ≤ lam := hF.2.2 k hkN.le
  rcases lt_trichotomy a b with hab | hab | hab
  · have hul : u = lam := by
      by_contra hne
      have hlt : u < lam := lt_of_le_of_ne (abs_le.1 hub).2 hne
      set e := min (lam - u) ((b - a) / 2) with he
      have he0 : 0 < e := lt_min (sub_pos.2 hlt) (by linarith)
      have he1 : e ≤ lam - u := min_le_left _ _
      have he2 : e ≤ (b - a) / 2 := min_le_right _ _
      have hfe := feas_update hF k hk1 hkN e (by
        rw [show S k + e - Yc y k = u + e by rw [hu]; ring]
        exact abs_le.2 ⟨by linarith [(abs_le.1 hub).1], by linarith⟩)
      have hl := len_update N S k hk1 hkN e
      have hc := φ_two a b e hab he0 (by linarith)
      have := hmin _ hfe
      linarith
    rw [hul, abs_of_pos (sub_pos.2 hab)]
  · rw [hab, sub_self, abs_zero, mul_zero, mul_zero]
  · have hul : u = -lam := by
      by_contra hne
      have hlt : -lam < u := lt_of_le_of_ne (abs_le.1 hub).1 (Ne.symm hne)
      set m := min (u + lam) ((a - b) / 2) with hm
      have hm0 : 0 < m := lt_min (by linarith) (by linarith)
      have hm1 : m ≤ u + lam := min_le_left _ _
      have hm2 : m ≤ (a - b) / 2 := min_le_right _ _
      have hfe := feas_update hF k hk1 hkN (-m) (by
        rw [show S k + -m - Yc y k = u - m by rw [hu]; ring]
        exact abs_le.2 ⟨by linarith, by linarith [(abs_le.1 hub).2]⟩)
      have hl := len_update N S k hk1 hkN (-m)
      have hc := φ_two b a m hab hm0 (by linarith)
      have := hmin _ hfe
      rw [show a + -m = a - m by ring, show b - -m = b + m by ring] at hl
      linarith
    rw [hul, abs_of_neg (sub_neg.2 hab)]; ring

theorem sbp (u w : ℕ → ℝ) : ∀ M, ∑ i ∈ range (M + 1), (u (i + 1) - u i) * w i =
    u (M + 1) * w M - u 0 * w 0 - ∑ j ∈ range M, u (j + 1) * (w (j + 1) - w j)
  | 0 => by simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty]; ring
  | M + 1 => by rw [sum_range_succ, sbp u w M, sum_range_succ]; ring

theorem opt {N : ℕ} {y : ℕ → ℝ} {lam : ℝ} {S : ℕ → ℝ} (hF : Feas N y lam S)
    (hkkt : ∀ k, 1 ≤ k → k < N → (S k - Yc y k) * ((S (k + 1) - S k) - (S k - S (k - 1))) =
      lam * |(S (k + 1) - S k) - (S k - S (k - 1))|) (z : ℕ → ℝ) :
    Fo N y lam (fun i => S (i + 1) - S i) ≤ Fo N y lam z := by
  rcases N with _ | M
  · simp [Fo]
  set d : ℕ → ℝ := fun i => S (i + 1) - S i with hd
  set u : ℕ → ℝ := fun j => S j - Yc y j with hu
  have hu0 : u 0 = 0 := by simp [hu, hF.1, Yc]
  have huN : u (M + 1) = 0 := by simp [hu, hF.2.1]
  have hdy : ∀ i, d i - y i = u (i + 1) - u i := fun i => by
    simp only [hd, hu, Yc, sum_range_succ]; ring
  have h1 : ∑ i ∈ range (M + 1), (d i - y i) * (z i - d i) ≤
      (1 / 2) * ∑ i ∈ range (M + 1), (y i - z i) ^ 2 -
        (1 / 2) * ∑ i ∈ range (M + 1), (y i - d i) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (z i - d i)]
  have h2 : ∑ i ∈ range (M + 1), (d i - y i) * (z i - d i) =
      -∑ j ∈ range M, u (j + 1) * ((z (j + 1) - z j) - (d (j + 1) - d j)) := by
    simp_rw [hdy]
    rw [sbp u (fun i => z i - d i) M, hu0, huN]
    simp only [zero_mul, sub_zero, zero_sub]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have h3 : ∀ j ∈ range M, u (j + 1) * ((z (j + 1) - z j) - (d (j + 1) - d j)) ≤
      lam * |z (j + 1) - z j| - lam * |d (j + 1) - d j| := by
    intro j hj
    have hk := hkkt (j + 1) (by omega) (by simp at hj; omega)
    simp only [Nat.add_sub_cancel] at hk
    have hk' : u (j + 1) * (d (j + 1) - d j) = lam * |d (j + 1) - d j| := by
      simp only [hu, hd]; exact hk
    have hub : |u (j + 1)| ≤ lam := hF.2.2 (j + 1) (by simp at hj; omega)
    have : u (j + 1) * (z (j + 1) - z j) ≤ lam * |z (j + 1) - z j| :=
      calc u (j + 1) * (z (j + 1) - z j) ≤ |u (j + 1) * (z (j + 1) - z j)| := le_abs_self _
        _ = |u (j + 1)| * |z (j + 1) - z j| := abs_mul _ _
        _ ≤ lam * |z (j + 1) - z j| := mul_le_mul_of_nonneg_right hub (abs_nonneg _)
    rw [mul_sub, hk']; linarith
  have h4 := sum_le_sum h3
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h4
  simp only [Fo, Nat.add_sub_cancel]
  linarith

theorem uniq {N : ℕ} {y : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (w w' : ℕ → ℝ)
    (hw : ∀ z, Fo N y lam w ≤ Fo N y lam z) (hw' : ∀ z, Fo N y lam w' ≤ Fo N y lam z) :
    ∀ i < N, w i = w' i := by
  set m : ℕ → ℝ := fun i => (w i + w' i) / 2 with hm
  have e1 : (1 / 2) * ∑ i ∈ range N, (y i - m i) ^ 2 =
      (1 / 4) * ∑ i ∈ range N, (y i - w i) ^ 2 + (1 / 4) * ∑ i ∈ range N, (y i - w' i) ^ 2 -
        (1 / 8) * ∑ i ∈ range N, (w i - w' i) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [hm]; ring
  have e2 : ∑ i ∈ range (N - 1), |m (i + 1) - m i| ≤
      (1 / 2) * ∑ i ∈ range (N - 1), |w (i + 1) - w i| +
        (1 / 2) * ∑ i ∈ range (N - 1), |w' (i + 1) - w' i| := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    calc |m (i + 1) - m i| = |(1 / 2) * (w (i + 1) - w i) + (1 / 2) * (w' (i + 1) - w' i)| := by
          simp only [hm]; congr 1; ring
      _ ≤ |(1 / 2) * (w (i + 1) - w i)| + |(1 / 2) * (w' (i + 1) - w' i)| := abs_add_le _ _
      _ = (1 / 2) * |w (i + 1) - w i| + (1 / 2) * |w' (i + 1) - w' i| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hA := hw m
  have hB := hw' m
  simp only [Fo] at hA hB
  have e3 := mul_le_mul_of_nonneg_left e2 hlam
  have hs : ∑ i ∈ range N, (w i - w' i) ^ 2 ≤ 0 := by nlinarith
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i - w' i))).1
    (le_antisymm hs (sum_nonneg fun i _ => sq_nonneg _))
  intro i hi
  have := hz i (mem_range.2 hi)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

end W47mo382140

namespace W47mo382140

open Finset OMA.S_mo_382140_c2

/-! ### From `Fin` to `ℕ` -/

def ex {m : ℕ} (f : Fin m → ℝ) (k : ℕ) : ℝ := if h : k < m then f ⟨k, h⟩ else 0

theorem ex_val {m : ℕ} (f : Fin m → ℝ) (k : ℕ) (hk : k < m) : ex f k = f ⟨k, hk⟩ := dif_pos hk

theorem ex_fin {m : ℕ} (f : Fin m → ℝ) (i : Fin m) : ex f i = f i := ex_val f i i.isLt

theorem tv_eq {n : ℕ} (y x : Fin n → ℝ) (lam : ℝ) :
    tvObjective y x lam = Fo n (ex y) lam (ex x) := by
  unfold tvObjective Fo
  congr 2
  · rw [← Fin.sum_univ_eq_sum_range (fun i => (ex y i - ex x i) ^ 2) n]
    simp only [ex_fin]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => |ex x (i + 1) - ex x i|) (n - 1)]
    refine sum_congr rfl fun i _ => ?_
    rw [ex_val x _ (by omega), ex_val x _ (by omega)]

theorem cum_eq {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (hk : k < n + 1) :
    cumulative x ⟨k, hk⟩ = Yc (ex x) k := by
  unfold cumulative Yc
  have h1 : (∑ i : Fin n, if (i : ℕ) < k then x i else 0) =
      ∑ i ∈ range n, if i < k then ex x i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < k then ex x i else 0) n]
    simp only [ex_fin]
  rw [show ((⟨k, hk⟩ : Fin (n + 1)) : ℕ) = k from rfl, h1, ← sum_filter]
  congr 1
  ext i; simp only [mem_filter, mem_range]; omega

theorem ex_cum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ex (cumulative x) k = Yc (ex x) k := by
  rw [ex_val _ k (by omega), cum_eq]

theorem len_eq {n : ℕ} (s : Fin (n + 1) → ℝ) : length s = len n (ex s) := by
  unfold length len
  rw [← Fin.sum_univ_eq_sum_range (fun i => φ (ex s (i + 1) - ex s i)) n]
  refine sum_congr rfl fun i _ => ?_
  rw [ex_val s _ (by omega), ex_val s _ (by omega)]
  rfl

theorem tube_iff {n : ℕ} (y : Fin n → ℝ) (lam : ℝ) (s : Fin (n + 1) → ℝ) :
    tube y lam s ↔ Feas n (ex y) lam (ex s) := by
  unfold tube Feas
  rw [ex_val s 0 (by omega), ex_val s n (by omega), ← cum_eq y n (by omega)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h k hk => ?_, fun h k => ?_⟩)
  · rw [ex_val s k (by omega), ← cum_eq y k (by omega)]; exact h _
  · have := h k.val (by omega)
    rwa [ex_val s _ k.isLt, ← cum_eq y _ k.isLt] at this

theorem feas_congr {N : ℕ} {y : ℕ → ℝ} {lam : ℝ} {S S' : ℕ → ℝ} (h : ∀ k ≤ N, S k = S' k) :
    Feas N y lam S ↔ Feas N y lam S' := by
  unfold Feas
  rw [h 0 (Nat.zero_le _), h N le_rfl]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun k hk => by rw [h k hk]))

theorem len_congr {N : ℕ} {S S' : ℕ → ℝ} (h : ∀ k ≤ N, S k = S' k) : len N S = len N S' := by
  unfold len
  exact sum_congr rfl fun i hi => by
    rw [mem_range] at hi; rw [h i (by omega), h (i + 1) (by omega)]

theorem Fo_congr {N : ℕ} {y : ℕ → ℝ} {lam : ℝ} {w w' : ℕ → ℝ} (h : ∀ i < N, w i = w' i) :
    Fo N y lam w = Fo N y lam w' := by
  unfold Fo
  congr 2
  · exact sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [h i hi]
  · exact sum_congr rfl fun i hi => by
      rw [mem_range] at hi; rw [h i (by omega), h (i + 1) (by omega)]

theorem exists_min {n : ℕ} (y : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ s, tube y lam s ∧ ∀ s', tube y lam s' → length s ≤ length s' := by
  set T := {s : Fin (n + 1) → ℝ | tube y lam s} with hT
  have hne : cumulative y ∈ T := by
    refine ⟨?_, rfl, fun k => by simp [hlam]⟩
    simp [cumulative]
  have hcl : IsClosed T := by
    have : T = ({s | s 0 = 0} ∩ {s | s (Fin.last n) = cumulative y (Fin.last n)}) ∩
        ⋂ k, {s : Fin (n + 1) → ℝ | |s k - cumulative y k| ≤ lam} := by
      ext s; simp [hT, tube, and_assoc]
    rw [this]
    exact ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply _) continuous_const)).inter
      (isClosed_iInter fun k => isClosed_le ((continuous_apply k).sub continuous_const).abs
        continuous_const)
  have hb : Bornology.IsBounded T := (Metric.isBounded_closedBall (x := cumulative y)
      (r := lam)).subset fun s hs => by
    rw [Metric.mem_closedBall, dist_pi_le_iff hlam]
    intro k; rw [Real.dist_eq]; exact hs.2.2 k
  have hc : IsCompact T := Metric.isCompact_of_isClosed_isBounded hcl hb
  have hcont : Continuous (length : (Fin (n + 1) → ℝ) → ℝ) := by
    unfold length
    exact continuous_finsetSum _ fun i _ => Real.continuous_sqrt.comp
      (continuous_const.add (((continuous_apply i.succ).sub (continuous_apply i.castSucc)).pow 2))
  obtain ⟨s, hs, hmin⟩ := hc.exists_isMinOn ⟨_, hne⟩ hcont.continuousOn
  exact ⟨s, hs, fun s' hs' => hmin hs'⟩

end W47mo382140

open W47mo382140 Finset OMA.S_mo_382140_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_382140_c2.main := by
  intro n y x lam hlam
  have transfer : ∀ s : Fin (n + 1) → ℝ, (∀ s', tube y lam s' → length s ≤ length s') →
      ∀ S', Feas n (ex y) lam S' → len n (ex s) ≤ len n S' := by
    intro s hs S' hS'
    have hagree : ∀ k ≤ n, ex (fun k : Fin (n + 1) => S' k) k = S' k := fun k hk =>
      ex_val _ k (by omega)
    have ht : tube y lam (fun k : Fin (n + 1) => S' k) :=
      (tube_iff y lam _).2 ((feas_congr hagree).2 hS')
    have := hs _ ht
    rwa [len_eq, len_eq, len_congr hagree] at this
  have optim : ∀ s : Fin (n + 1) → ℝ, tube y lam s →
      (∀ s', tube y lam s' → length s ≤ length s') →
      ∀ z : ℕ → ℝ, Fo n (ex y) lam (fun i => ex s (i + 1) - ex s i) ≤ Fo n (ex y) lam z := by
    intro s ht hs z
    have hF := (tube_iff y lam s).1 ht
    exact opt hF (fun k hk1 hkN => kkt hF (transfer s hs) k hk1 hkN) z
  have hinc : ∀ i < n, ex (cumulative x) (i + 1) - ex (cumulative x) i = ex x i := by
    intro i hi
    rw [ex_cum x _ (by omega), ex_cum x _ (by omega), Yc, Yc, sum_range_succ]; ring
  constructor
  · intro hx
    obtain ⟨s, hsT, hsmin⟩ := exists_min y lam hlam
    have hxN : ∀ z : ℕ → ℝ, Fo n (ex y) lam (ex x) ≤ Fo n (ex y) lam z := by
      intro z
      have := hx (fun i => z i)
      rwa [tv_eq, tv_eq, Fo_congr (w := ex fun i : Fin n => z i) (w' := z)
        (fun i hi => ex_val _ i hi)] at this
    have heq := uniq hlam _ _ hxN (optim s hsT hsmin)
    have hs0 : ex s 0 = 0 := ((tube_iff y lam s).1 hsT).1
    have hcs : cumulative x = s := by
      funext k
      rw [show k = ⟨k.val, k.isLt⟩ from rfl, cum_eq, Yc,
        sum_congr rfl fun i hi => heq i (by rw [mem_range] at hi; omega),
        sum_range_sub (fun i => ex s i), hs0, sub_zero, ex_val s _ k.isLt]
    rw [hcs]; exact ⟨hsT, hsmin⟩
  · rintro ⟨ht, hmin⟩ z
    have := optim _ ht hmin (ex z)
    rwa [tv_eq, tv_eq, ← Fo_congr hinc]
