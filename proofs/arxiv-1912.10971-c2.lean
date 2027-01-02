import OMAStatements.S_arxiv_1912_10971_c2

/-!
Proof of the corrected 1D parallel Schwarz scalability theorem (`arxiv-1912.10971-c2`).
-/

namespace OMA.P_arxiv_1912_10971_c2

open OMA.S_arxiv_1912_10971_c2

private lemma advance_mono {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u v : Trace n} (h : ∀ p, u p ≤ v p) (p : Fin (n + 2) × Bool) :
    advance r u p ≤ advance r v p := by
  rcases p with ⟨i, b⟩
  unfold advance
  have h1r : 0 ≤ 1 - r := by linarith
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    cases b
    · simp
    · exact mul_le_mul_of_nonneg_left (h _) h1r
  · by_cases hlt : i.val + 1 < n + 2
    · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [mul_le_mul_of_nonneg_left (h (previous i, true)) h1r,
          mul_le_mul_of_nonneg_left (h (⟨i.val + 1, hlt⟩, false)) hr0]
      · simp only [↓reduceIte]
        linarith [mul_le_mul_of_nonneg_left (h (previous i, true)) hr0,
          mul_le_mul_of_nonneg_left (h (⟨i.val + 1, hlt⟩, false)) h1r]
    · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (h _) h1r
      · simp

private lemma advance_smul {n : ℕ} (r c : ℝ) (v : Trace n) (p : Fin (n + 2) × Bool) :
    advance r (fun q => c * v q) p = c * advance r v p := by
  rcases p with ⟨i, b⟩
  unfold advance
  dsimp only
  split_ifs <;> ring

private lemma advance_abs_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (v : Trace n) (p : Fin (n + 2) × Bool) :
    |advance r v p| ≤ advance r (fun q => |v q|) p := by
  rcases p with ⟨i, b⟩
  unfold advance
  have h1r : 0 ≤ 1 - r := by linarith
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    cases b
    · simp
    · simp only [↓reduceIte, abs_mul, abs_of_nonneg h1r]
      exact le_rfl
  · by_cases hlt : i.val + 1 < n + 2
    · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc |(1 - r) * v (previous i, true) + r * v (⟨i.val + 1, hlt⟩, false)|
            ≤ |(1 - r) * v (previous i, true)| + |r * v (⟨i.val + 1, hlt⟩, false)| := abs_add_le _ _
          _ = (1 - r) * |v (previous i, true)| + r * |v (⟨i.val + 1, hlt⟩, false)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1r, abs_of_nonneg hr0]
      · simp only [↓reduceIte]
        calc |r * v (previous i, true) + (1 - r) * v (⟨i.val + 1, hlt⟩, false)|
            ≤ |r * v (previous i, true)| + |(1 - r) * v (⟨i.val + 1, hlt⟩, false)| := abs_add_le _ _
          _ = r * |v (previous i, true)| + (1 - r) * |v (⟨i.val + 1, hlt⟩, false)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg h1r]
    · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_nonneg h1r]
        exact le_rfl
      · simp

private lemma power_mono {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u v : Trace n} (h : ∀ p, u p ≤ v p) (k : ℕ) (p : Fin (n + 2) × Bool) :
    power r u k p ≤ power r v k p := by
  induction k generalizing p with
  | zero => exact h p
  | succ k ih => exact advance_mono hr0 hr1 ih p

private lemma power_smul {n : ℕ} (r c : ℝ) (v : Trace n) (k : ℕ) :
    power r (fun q => c * v q) k = fun q => c * power r v k q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    simp only [power, ih, advance_smul]

private lemma power_add {n : ℕ} (r : ℝ) (v : Trace n) (a b : ℕ) :
    power r v (a + b) = power r (power r v a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ]; exact congrArg (advance r) ih

private lemma power_abs_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (v : Trace n) (k : ℕ) (p : Fin (n + 2) × Bool) :
    |power r v k p| ≤ power r (fun q => |v q|) k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    calc |advance r (power r v k) p|
        ≤ advance r (fun q => |power r v k q|) p := advance_abs_le hr0 hr1 _ p
      _ ≤ advance r (power r (fun q => |v q|) k) p := advance_mono hr0 hr1 ih p

private lemma power_nonneg {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) (p : Fin (n + 2) × Bool) :
    0 ≤ power r (ones n) k p := by
  induction k generalizing p with
  | zero => simp [power, ones]
  | succ k ih =>
    have hz : advance r (fun _ : Fin (n + 2) × Bool => (0 : ℝ)) p = 0 := by
      rcases p with ⟨i, b⟩; unfold advance; dsimp only; split_ifs <;> ring
    rw [← hz]
    exact advance_mono hr0 hr1 ih p

private lemma power_le_one {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) (p : Fin (n + 2) × Bool) :
    power r (ones n) k p ≤ 1 := by
  have hstep : ∀ q, advance r (ones n) q ≤ ones n q := by
    rintro ⟨i, b⟩
    unfold advance ones
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; cases b
      · simp
      · simp; linarith
    · by_cases hlt : i.val + 1 < n + 2
      · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]; cases b <;> simp
      · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]; cases b
        · simp; linarith
        · simp
  induction k generalizing p with
  | zero => simp [power, ones]
  | succ k ih =>
    calc advance r (power r (ones n) k) p
        ≤ advance r (ones n) p := advance_mono hr0 hr1 ih p
      _ ≤ ones n p := hstep p
      _ = 1 := rfl

private lemma power_antitone {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) (p : Fin (n + 2) × Bool) :
    power r (ones n) (k + 1) p ≤ power r (ones n) k p := by
  have hstep : ∀ q, advance r (ones n) q ≤ ones n q := by
    rintro ⟨i, b⟩
    unfold advance ones
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; cases b
      · simp
      · simp; linarith
    · by_cases hlt : i.val + 1 < n + 2
      · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]; cases b <;> simp
      · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]; cases b
        · simp; linarith
        · simp
  have heq : power r (ones n) (k + 1) = power r (advance r (ones n)) k := by
    rw [show k + 1 = 1 + k by omega, power_add]; rfl
  rw [heq]
  exact power_mono hr0 hr1 hstep k p

private lemma power_sym {n : ℕ} (r : ℝ) (k : ℕ) (i : Fin (n + 2)) (b : Bool) :
    power r (ones n) k (i, b) = power r (ones n) k (⟨n + 1 - i.val, by omega⟩, !b) := by
  induction k generalizing i b with
  | zero => simp [power, ones]
  | succ k ih =>
    change advance r (power r (ones n) k) (i, b) =
      advance r (power r (ones n) k) (⟨n + 1 - i.val, by omega⟩, !b)
    unfold advance
    by_cases h0 : i.val = 0
    · have hj0 : ¬ (n + 1 - i.val = 0) := by omega
      have hjlt : ¬ (n + 1 - i.val + 1 < n + 2) := by omega
      simp only [h0, ↓reduceIte, show n + 1 - 0 ≠ 0 by omega, show ¬(n + 1 - 0 + 1 < n + 2) by omega, ↓reduceDIte]
      cases b
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have h := ih ⟨1, by omega⟩ false
        have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 2)) = previous ⟨n + 1 - 0, by omega⟩ :=
          Fin.ext (by simp [previous])
        rw [hidx] at h
        simpa only [Bool.not_false] using h
    · by_cases hlt : i.val + 1 < n + 2
      · have hj0 : ¬ (n + 1 - i.val = 0) := by omega
        have hjlt : n + 1 - i.val + 1 < n + 2 := by omega
        simp only [h0, hlt, hj0, hjlt, ↓reduceIte, ↓reduceDIte]
        have h1 := ih (previous i) true
        have h2 := ih ⟨i.val + 1, hlt⟩ false
        have hi1 : (⟨n + 1 - (previous i).val, by omega⟩ : Fin (n + 2)) =
            ⟨n + 1 - i.val + 1, hjlt⟩ := by
          ext; dsimp [previous]; omega
        have hi2 : (⟨n + 1 - (i.val + 1), by omega⟩ : Fin (n + 2)) =
            previous ⟨n + 1 - i.val, by omega⟩ := by
          ext; dsimp [previous]; omega
        rw [hi1] at h1
        rw [hi2] at h2
        cases b
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          rw [h1, h2]; simp only [Bool.not_true, Bool.not_false]; ring
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [h1, h2]; simp only [Bool.not_true, Bool.not_false]; ring
      · have hi_eq : i.val = n + 1 := by omega
        have hj0 : n + 1 - i.val = 0 := by omega
        simp only [h0, hlt, hj0, ↓reduceIte, ↓reduceDIte]
        cases b
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          congr 1
          have h := ih (previous i) true
          have hidx : (⟨n + 1 - (previous i).val, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [previous]; omega)
          rw [hidx] at h
          simpa using h
        · simp

private lemma power_pos {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (k : ℕ) (hk : 1 ≤ k) (i : Fin (n + 2)) (b : Bool)
    (h : ¬ ((i.val = 0 ∧ b = false) ∨ (i.val = n + 1 ∧ b = true))) :
    0 < power r (ones n) k (i, b) := by
  have h1r : 0 < 1 - r := by linarith
  induction k, hk using Nat.le_induction generalizing i b with
  | base =>
    change 0 < advance r (ones n) (i, b)
    unfold advance ones
    by_cases h0 : i.val = 0
    · cases b
      · exfalso; exact h (Or.inl ⟨h0, rfl⟩)
      · simp [h0, h1r]
    · by_cases hlt : i.val + 1 < n + 2
      · cases b <;> simp [h0, hlt]
      · cases b
        · simp [h0, hlt, h1r]
        · exfalso; exact h (Or.inr ⟨by omega, rfl⟩)
  | succ k hk ih =>
    change 0 < advance r (power r (ones n) k) (i, b)
    unfold advance
    by_cases h0 : i.val = 0
    · cases b
      · exfalso; exact h (Or.inl ⟨h0, rfl⟩)
      · simp only [h0, ↓reduceIte]
        exact mul_pos h1r (ih ⟨1, by omega⟩ false (by simp))
    · by_cases hlt : i.val + 1 < n + 2
      · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
        have hp1 := ih (previous i) true (by simp [previous]; omega)
        have hp2 := ih ⟨i.val + 1, hlt⟩ false (by simp)
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · linarith [mul_pos h1r hp1, mul_pos hr0 hp2]
        · linarith [mul_pos hr0 hp1, mul_pos h1r hp2]
      · cases b
        · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
          have := i.isLt; exact mul_pos h1r (ih (previous i) true (by simp [previous]; omega))
        · exfalso; exact h (Or.inr ⟨by omega, rfl⟩)

private lemma power_lt_one_iff {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (k : ℕ) (hk : 1 ≤ k) (i : Fin (n + 2)) (b : Bool) :
    power r (ones n) k (i, b) < 1 ↔ i.val < k ∨ n + 2 - k ≤ i.val := by
  have h1r : 0 < 1 - r := by linarith
  induction k, hk using Nat.le_induction generalizing i b with
  | base =>
    change advance r (ones n) (i, b) < 1 ↔ i.val < 1 ∨ n + 2 - 1 ≤ i.val
    unfold advance ones
    by_cases h0 : i.val = 0
    · cases b <;> simp [h0] <;> linarith
    · by_cases hlt : i.val + 1 < n + 2
      · have hn : ¬(i.val < 1 ∨ n + 2 - 1 ≤ i.val) := by omega
        cases b <;> simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, hn, iff_false, not_lt] <;> linarith
      · have hy : i.val < 1 ∨ n + 2 - 1 ≤ i.val := Or.inr (by omega)
        cases b <;> simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, hy, iff_true]
        · linarith
        · linarith
  | succ k hk ih =>
    change advance r (power r (ones n) k) (i, b) < 1 ↔ i.val < k + 1 ∨ n + 2 - (k + 1) ≤ i.val
    unfold advance
    have hbd := @power_le_one n r hr0.le hr1.le k
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      have htrue : (0 : ℕ) < k + 1 ∨ n + 2 - (k + 1) ≤ 0 := Or.inl (by omega)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_lt_one, true_iff]; exact htrue
      · simp only [↓reduceIte, htrue, iff_true]
        have := hbd (⟨1, by omega⟩, false)
        nlinarith
    · by_cases hlt : i.val + 1 < n + 2
      · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
        have hb1 := hbd (previous i, true)
        have hb2 := hbd (⟨i.val + 1, hlt⟩, false)
        have ih1 := ih (previous i) true
        have ih2 := ih ⟨i.val + 1, hlt⟩ false
        have hprev : (previous i).val = i.val - 1 := rfl
        have hiff : (power r (ones n) k (previous i, true) < 1 ∨
            power r (ones n) k (⟨i.val + 1, hlt⟩, false) < 1) ↔
            (i.val < k + 1 ∨ n + 2 - (k + 1) ≤ i.val) := by
          simp only [ih1, ih2, hprev]; omega
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · constructor
          · intro hc
            rw [← hiff]
            by_contra hnot
            push Not at hnot
            have e1 : power r (ones n) k (previous i, true) = 1 := le_antisymm hb1 hnot.1
            have e2 : power r (ones n) k (⟨i.val + 1, hlt⟩, false) = 1 := le_antisymm hb2 hnot.2
            rw [e1, e2] at hc; linarith
          · intro hc
            rw [← hiff] at hc
            rcases hc with h1 | h2 <;> nlinarith
        · constructor
          · intro hc
            rw [← hiff]
            by_contra hnot
            push Not at hnot
            have e1 : power r (ones n) k (previous i, true) = 1 := le_antisymm hb1 hnot.1
            have e2 : power r (ones n) k (⟨i.val + 1, hlt⟩, false) = 1 := le_antisymm hb2 hnot.2
            rw [e1, e2] at hc; linarith
          · intro hc
            rw [← hiff] at hc
            rcases hc with h1 | h2 <;> nlinarith
      · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
        have htrue : i.val < k + 1 ∨ n + 2 - (k + 1) ≤ i.val := Or.inr (by omega)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, htrue, iff_true]
          have := hbd (previous i, true)
          nlinarith
        · simp only [↓reduceIte, zero_lt_one, true_iff]; exact htrue

private lemma ones_norm (n : ℕ) : ‖ones n‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro p; simp [ones]
  · calc (1 : ℝ) = ‖ones n (⟨0, by omega⟩, false)‖ := by simp [ones]
      _ ≤ ‖ones n‖ := norm_le_pi_norm _ _

private lemma norm_power_le_ones {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (v : Trace n) (k : ℕ) :
    ‖power r v k‖ ≤ ‖v‖ * ‖power r (ones n) k‖ := by
  have hpt : ∀ p, |power r v k p| ≤ ‖v‖ * power r (ones n) k p := by
    intro p
    calc |power r v k p|
        ≤ power r (fun q => |v q|) k p := power_abs_le hr0 hr1 v k p
      _ ≤ power r (fun q => ‖v‖ * ones n q) k p := by
          apply power_mono hr0 hr1 _ k p
          intro q
          simp only [ones, mul_one]
          exact norm_le_pi_norm v q
      _ = ‖v‖ * power r (ones n) k p := by rw [power_smul]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro p
  calc ‖power r v k p‖
      = |power r v k p| := Real.norm_eq_abs _
    _ ≤ ‖v‖ * power r (ones n) k p := hpt p
    _ ≤ ‖v‖ * ‖power r (ones n) k‖ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc power r (ones n) k p
            ≤ |power r (ones n) k p| := le_abs_self _
          _ = ‖power r (ones n) k p‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖power r (ones n) k‖ := norm_le_pi_norm _ p

private lemma parent_thm {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    let s := ‖power r (ones n) k‖
    IsGreatest {a : ℝ | ∃ v : Trace n, ‖v‖ ≤ 1 ∧ a = ‖power r v k‖} s ∧
    s ≤ 1 ∧ (s < 1 ↔ (n + 3) / 2 ≤ k) := by
  intro s
  have hgreat : IsGreatest {a : ℝ | ∃ v : Trace n, ‖v‖ ≤ 1 ∧ a = ‖power r v k‖} s := by
    refine ⟨⟨ones n, (ones_norm n).le, rfl⟩, ?_⟩
    rintro a ⟨v, hv, rfl⟩
    calc ‖power r v k‖
        ≤ ‖v‖ * s := norm_power_le_ones hr0.le hr1.le v k
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = s := one_mul s
  have hs_le : s ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (power_nonneg hr0.le hr1.le k p)]
    exact power_le_one hr0.le hr1.le k p
  have hs_lt : s < 1 ↔ (n + 3) / 2 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [s, power, ones_norm, lt_self_iff_false, false_iff]
      omega
    · have hk1 : 1 ≤ k := by omega
      constructor
      · intro hlt
        by_contra hnot
        let i : Fin (n + 2) := ⟨k, by omega⟩
        have h1 : power r (ones n) k (i, false) = 1 := by
          apply le_antisymm (power_le_one hr0.le hr1.le k _)
          by_contra hc
          push Not at hc
          have := (power_lt_one_iff hr0 hr1 k hk1 i false).mp hc
          dsimp [i] at this; omega
        have hle : 1 ≤ s := by
          calc (1 : ℝ) = ‖power r (ones n) k (i, false)‖ := by rw [h1]; norm_num
            _ ≤ s := norm_le_pi_norm _ _
        linarith
      · intro hge
        have hne : (Finset.univ : Finset (Fin (n + 2) × Bool)).Nonempty :=
          ⟨(⟨0, by omega⟩, false), Finset.mem_univ _⟩
        have hlt_all : ∀ p : Fin (n + 2) × Bool, ‖power r (ones n) k p‖ < 1 := by
          rintro ⟨i, b⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (power_nonneg hr0.le hr1.le k _)]
          rw [power_lt_one_iff hr0 hr1 k hk1]
          omega
        exact (pi_norm_lt_iff zero_lt_one).mpr hlt_all
  exact ⟨hgreat, hs_le, hs_lt⟩

private def powerC {n : ℕ} (r : ℝ) (v : TraceC n) : ℕ → TraceC n
  | 0 => v
  | k + 1 => advanceC r (powerC r v k)

private lemma advanceC_norm_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (v : TraceC n) (p : Fin (n + 2) × Bool) :
    ‖advanceC r v p‖ ≤ advance r (fun q => ‖v q‖) p := by
  rcases p with ⟨i, b⟩
  unfold advanceC advance
  have h1r : 0 ≤ 1 - r := by linarith
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    cases b
    · simp
    · simp only [↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r]
      exact le_rfl
  · by_cases hlt : i.val + 1 < n + 2
    · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc ‖((1 - r : ℝ) : ℂ) * v (previous i, true) + (r : ℂ) * v (⟨i.val + 1, hlt⟩, false)‖
            ≤ ‖((1 - r : ℝ) : ℂ) * v (previous i, true)‖ +
                ‖(r : ℂ) * v (⟨i.val + 1, hlt⟩, false)‖ := norm_add_le _ _
          _ = (1 - r) * ‖v (previous i, true)‖ + r * ‖v (⟨i.val + 1, hlt⟩, false)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg h1r, Real.norm_of_nonneg hr0]
      · simp only [↓reduceIte]
        calc ‖(r : ℂ) * v (previous i, true) + ((1 - r : ℝ) : ℂ) * v (⟨i.val + 1, hlt⟩, false)‖
            ≤ ‖(r : ℂ) * v (previous i, true)‖ +
                ‖((1 - r : ℝ) : ℂ) * v (⟨i.val + 1, hlt⟩, false)‖ := norm_add_le _ _
          _ = r * ‖v (previous i, true)‖ + (1 - r) * ‖v (⟨i.val + 1, hlt⟩, false)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hr0, Real.norm_of_nonneg h1r]
    · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1r]
        exact le_rfl
      · simp

private lemma powerC_norm_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (v : TraceC n) (k : ℕ) (p : Fin (n + 2) × Bool) :
    ‖powerC r v k p‖ ≤ power r (fun q => ‖v q‖) k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    calc ‖advanceC r (powerC r v k) p‖
        ≤ advance r (fun q => ‖powerC r v k q‖) p := advanceC_norm_le hr0 hr1 _ p
      _ ≤ advance r (power r (fun q => ‖v q‖) k) p := advance_mono hr0 hr1 ih p

private lemma advanceC_smul {n : ℕ} (r : ℝ) (μ : ℂ) (v : TraceC n) :
    advanceC r (μ • v) = μ • advanceC r v := by
  ext ⟨i, b⟩
  simp only [advanceC, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma powerC_eig {n : ℕ} {r : ℝ} {μ : ℂ} {v : TraceC n}
    (hv : advanceC r v = μ • v) (k : ℕ) :
    powerC r v k = (μ ^ k) • v := by
  induction k with
  | zero => simp [powerC]
  | succ k ih =>
    simp only [powerC, ih, advanceC_smul, hv, smul_smul, pow_succ]

private lemma part_geom_spec {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let m := (n + 3) / 2
    let ρ0 := ‖power r (ones n) m‖
    ρ0 < 1 ∧
    (∀ k : ℕ, ‖power r (ones n) k‖ ≤ ρ0 ^ (k / m)) ∧
    Filter.Tendsto (fun k : ℕ => ‖power r (ones n) k‖) Filter.atTop (nhds 0) ∧
    (∀ (μ : ℂ) (v : TraceC n), v ≠ 0 → advanceC r v = μ • v → ‖μ‖ ^ m ≤ ρ0 ∧ ‖μ‖ < 1) := by
  intro m ρ0
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hρ0_lt : ρ0 < 1 := (parent_thm hr0 hr1 m).2.2.mpr le_rfl
  have hρ0_nn : 0 ≤ ρ0 := norm_nonneg _
  have hmul_step : ∀ q : ℕ, ‖power r (ones n) (m * q)‖ ≤ ρ0 ^ q := by
    intro q
    induction q with
    | zero => simp [power, ones_norm]
    | succ q ih =>
      rw [show m * (q + 1) = m * q + m by ring, power_add, pow_succ]
      calc ‖power r (power r (ones n) (m * q)) m‖
          ≤ ‖power r (ones n) (m * q)‖ * ρ0 := norm_power_le_ones hr0.le hr1.le _ m
        _ ≤ ρ0 ^ q * ρ0 := mul_le_mul_of_nonneg_right ih hρ0_nn
  have hgeom : ∀ k : ℕ, ‖power r (ones n) k‖ ≤ ρ0 ^ (k / m) := by
    intro k
    have hk_eq : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    have hrem : ‖power r (ones n) (k % m)‖ ≤ 1 := (parent_thm hr0 hr1 (k % m)).2.1
    calc ‖power r (ones n) k‖
        = ‖power r (power r (ones n) (k % m)) (m * (k / m))‖ := by
          have h := congrArg (fun j => ‖power r (ones n) j‖) (show k = k % m + m * (k / m) by omega)
          rw [power_add] at h; exact h
      _ ≤ ‖power r (ones n) (k % m)‖ * ‖power r (ones n) (m * (k / m))‖ :=
          norm_power_le_ones hr0.le hr1.le _ _
      _ ≤ 1 * ρ0 ^ (k / m) :=
          mul_le_mul hrem (hmul_step (k / m)) (norm_nonneg _) zero_le_one
      _ = ρ0 ^ (k / m) := one_mul _
  have htend : Filter.Tendsto (fun k : ℕ => ‖power r (ones n) k‖) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun k : ℕ => k / m) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b * m, fun k hk => (Nat.le_div_iff_mul_le hm_pos).mpr (by linarith)⟩
    exact squeeze_zero (fun _ => norm_nonneg _) hgeom
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0_nn hρ0_lt).comp hdiv)
  have hspec : ∀ (μ : ℂ) (v : TraceC n), v ≠ 0 → advanceC r v = μ • v →
      ‖μ‖ ^ m ≤ ρ0 ∧ ‖μ‖ < 1 := by
    intro μ v hv heig
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpow := powerC_eig heig m
    have hle : ‖μ‖ ^ m * ‖v‖ ≤ ρ0 * ‖v‖ := by
      calc ‖μ‖ ^ m * ‖v‖
          = ‖(μ ^ m) • v‖ := by rw [norm_smul, norm_pow]
        _ = ‖powerC r v m‖ := by rw [hpow]
        _ ≤ ‖power r (fun q => ‖v q‖) m‖ := by
            rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro p
            calc ‖powerC r v m p‖
                ≤ power r (fun q => ‖v q‖) m p := powerC_norm_le hr0.le hr1.le v m p
              _ ≤ ‖power r (fun q => ‖v q‖) m p‖ := by
                  rw [Real.norm_eq_abs]; exact le_abs_self _
              _ ≤ ‖power r (fun q => ‖v q‖) m‖ := norm_le_pi_norm _ p
        _ ≤ ‖fun q => ‖v q‖‖ * ρ0 := norm_power_le_ones hr0.le hr1.le _ m
        _ = ‖v‖ * ρ0 := by
            congr 1
            apply le_antisymm
            · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]; intro q; simp only [Real.norm_eq_abs, abs_norm]; exact norm_le_pi_norm v q
            · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (fun q => ‖v q‖))]; intro q
              have := norm_le_pi_norm (fun q => ‖v q‖) q
              simpa only [Real.norm_eq_abs, abs_norm] using this
        _ = ρ0 * ‖v‖ := mul_comm _ _
    have hμm : ‖μ‖ ^ m ≤ ρ0 := le_of_mul_le_mul_right hle hvn_pos
    have hμ_lt : ‖μ‖ < 1 := by
      by_contra hge
      push Not at hge
      have : 1 ≤ ‖μ‖ ^ m := one_le_pow₀ hge
      linarith
    exact ⟨hμm, hμ_lt⟩
  exact ⟨hρ0_lt, hgeom, htend, hspec⟩

private lemma profile_invariant {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hrhalf : r ≤ 1 / 2) :
    let fl := (n + 2) / 2
    ∀ k : ℕ, 1 ≤ k →
      (∀ i : Fin (n + 2), i.val < fl →
        power r (ones n) k (i, false) ≤ power r (ones n) k (i, true)) ∧
      (∀ (i : Fin (n + 2)) (h : i.val + 1 < fl),
        power r (ones n) k (i, false) ≤ power r (ones n) k (⟨i.val + 1, by omega⟩, false) ∧
        power r (ones n) k (i, true) ≤ power r (ones n) k (⟨i.val + 1, by omega⟩, true)) ∧
      (∀ (i : Fin (n + 2)) (h : i.val + 1 < fl),
        power r (ones n) k (i, true) ≤ power r (ones n) k (⟨i.val + 2, by omega⟩, false)) ∧
      (Odd (n + 2) → ∀ h : fl < n + 2,
        power r (ones n) k (⟨fl - 1, by omega⟩, false) ≤ power r (ones n) k (⟨fl, h⟩, false) ∧
        power r (ones n) k (⟨fl - 1, by omega⟩, true) ≤ power r (ones n) k (⟨fl, h⟩, true)) ∧
      (∀ (i : Fin (n + 2)) (h : i.val + 1 < fl), i.val < k →
        power r (ones n) k (i, false) < power r (ones n) k (⟨i.val + 1, by omega⟩, false) ∧
        power r (ones n) k (i, true) < power r (ones n) k (⟨i.val + 1, by omega⟩, true)) := by
  intro fl
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h12r : 0 ≤ 1 - 2 * r := by linarith
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hval : ∀ (i : Fin (n + 2)) (b : Bool),
        power r (ones n) 1 (i, b) =
          if i.val = 0 then (if b then 1 - r else 0)
          else if i.val + 1 < n + 2 then 1
          else (if b then 0 else 1 - r) := by
      intro i b; change advance r (ones n) (i, b) = _; unfold advance ones
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases hlt : i.val + 1 < n + 2
        · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]; cases b <;> simp <;> ring
        · simp [h0, hlt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hval, hval]
      by_cases h0 : i.val = 0
      · simp [h0]; linarith
      · have hlt : i.val + 1 < n + 2 := by omega
        simp [h0, hlt]
    · intro i hi
      rw [hval, hval, hval, hval]
      have h10 : ¬ (i.val + 1 = 0) := by omega
      have h1lt : i.val + 1 + 1 < n + 2 := by omega
      by_cases h0 : i.val = 0
      · simp only [h0, show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 + 1 < n + 2 by omega, ↓reduceIte, Bool.false_eq_true]
        constructor <;> linarith
      · have hlt : i.val + 1 < n + 2 := by omega
        simp only [h0, hlt, h10, h1lt, ↓reduceIte, le_refl, and_self]
    · intro i hi
      rw [hval, hval]
      have h20 : ¬ (i.val + 2 = 0) := by omega
      have h2lt : i.val + 2 + 1 < n + 2 := by omega
      by_cases h0 : i.val = 0
      · simp only [h0, show (0 : ℕ) + 2 ≠ 0 by omega, show (0 : ℕ) + 2 + 1 < n + 2 by omega, ↓reduceIte]; linarith
      · have hlt : i.val + 1 < n + 2 := by omega
        simp only [h0, hlt, h20, h2lt, ↓reduceIte, le_refl]
    · intro hodd hfl
      rw [hval, hval, hval, hval]
      have hf0 : ¬ (fl = 0) := by dsimp [fl]; omega
      have hflt : fl + 1 < n + 2 := by rcases hodd with ⟨m, hm⟩; dsimp [fl]; omega
      by_cases hfm : fl - 1 = 0
      · simp [hfm, hf0, hflt]; linarith
      · have hmlt : fl - 1 + 1 < n + 2 := by omega
        simp [hfm, hmlt, hf0, hflt]
    · intro i hi hik
      have hi0 : i.val = 0 := by omega
      have h10 : ¬ (i.val + 1 = 0) := by omega
      have h1lt : i.val + 1 + 1 < n + 2 := by omega
      rw [hval, hval, hval, hval]
      simp only [hi0, show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 + 1 < n + 2 by omega, ↓reduceIte, Bool.false_eq_true]
      constructor <;> linarith
  | succ k hk ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4, ih5⟩
    set u := power r (ones n) k
    set w := power r (ones n) (k + 1)
    have hstep0 : ∀ b : Bool, w (⟨0, by omega⟩, b) =
        if b then (1 - r) * u (⟨1, by omega⟩, false) else 0 := by
      intro b; change advance r u (⟨0, by omega⟩, b) = _; simp [advance]
    have hstepM : ∀ (i : Fin (n + 2)) (_h0 : i.val ≠ 0) (hlt : i.val + 1 < n + 2) (b : Bool),
        w (i, b) = if b then r * u (⟨i.val - 1, by omega⟩, true) + (1 - r) * u (⟨i.val + 1, hlt⟩, false)
                   else (1 - r) * u (⟨i.val - 1, by omega⟩, true) + r * u (⟨i.val + 1, hlt⟩, false) := by
      intro i h0 hlt b; change advance r u (i, b) = _; simp [advance, h0, hlt, previous]
    have hstep_mid : ∀ (i : Fin (n + 2)) (h : i.val + 1 < fl),
        u (⟨i.val + 1, by omega⟩, false) ≤ u (⟨i.val + 2, by omega⟩, false) := by
      intro i hi
      by_cases h2 : i.val + 2 < fl
      · exact (ih2 ⟨i.val + 1, by omega⟩ h2).1
      · have hfl_eq : i.val + 2 = fl := by omega
        by_cases hodd : Odd (n + 2)
        · have h := (ih4 hodd (by dsimp [fl] at *; omega)).1
          have hi1 : (⟨fl - 1, by dsimp [fl] at *; omega⟩ : Fin (n + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hi2 : (⟨fl, by dsimp [fl] at *; omega⟩ : Fin (n + 2)) = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi1, hi2] at h; exact h
        · have hev : Even (n + 2) := Nat.not_odd_iff_even.mp hodd
          have hlt1 : i.val + 1 < n + 2 := by dsimp [fl] at *; omega
          have hsym := power_sym r k ⟨i.val + 1, hlt1⟩ true
          have hidx : (⟨n + 1 - (i.val + 1), by omega⟩ : Fin (n + 2)) = ⟨i.val + 2, by dsimp [fl] at *; omega⟩ :=
            Fin.ext (by dsimp only; rcases hev with ⟨m, hm⟩; dsimp [fl] at hfl_eq; omega)
          rw [hidx, Bool.not_true] at hsym
          have hh := ih1 ⟨i.val + 1, by dsimp [fl] at *; omega⟩ (by omega)
          dsimp only [u]; rw [← hsym]; exact hh
    have hstep_c1 : ∀ i : Fin (n + 2), i.val < fl → w (i, false) ≤ w (i, true) := by
      intro i hi
      by_cases h0 : i.val = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hieq, hstep0, hstep0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg h1r.le (power_nonneg hr0.le hr1.le k _)
      · have hlt : i.val + 1 < n + 2 := by omega
        rw [hstepM i h0 hlt false, hstepM i h0 hlt true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hgap : u (⟨i.val - 1, by omega⟩, true) ≤ u (⟨i.val + 1, hlt⟩, false) := by
          have := ih3 ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
          have heq : (⟨i.val - 1 + 2, by omega⟩ : Fin (n + 2)) = ⟨i.val + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at this; exact this
        nlinarith only [h12r, hgap]
    have hstep_c2 : ∀ (i : Fin (n + 2)) (h : i.val + 1 < fl),
        w (i, false) ≤ w (⟨i.val + 1, by omega⟩, false) ∧
        w (i, true) ≤ w (⟨i.val + 1, by omega⟩, true) := by
      intro i hi
      have h10 : i.val + 1 ≠ 0 := by omega
      have h1lt : i.val + 1 + 1 < n + 2 := by omega
      by_cases h0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h0
        have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hfl_ge2 : 1 + 1 < n + 2 := by dsimp [fl] at hi; omega
        rw [hi1_eq]; rw [show w (i, false) = w (⟨0, by omega⟩, false) from congrArg (fun j => w (j, false)) hi_eq]
        rw [show w (i, true) = w (⟨0, by omega⟩, true) from congrArg (fun j => w (j, true)) hi_eq]
        rw [hstep0 false, hstep0 true, hstepM ⟨1, by omega⟩ (by simp) hfl_ge2 false,
            hstepM ⟨1, by omega⟩ (by simp) hfl_ge2 true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hp_nn : 0 ≤ u (⟨1 - 1, by omega⟩, true) := power_nonneg hr0.le hr1.le k _
        have h2nn : 0 ≤ u (⟨2, by omega⟩, false) := power_nonneg hr0.le hr1.le k _
        have hm := hstep_mid ⟨0, by omega⟩ (by dsimp only; omega)
        constructor
        · nlinarith only [hr0, h1r, hp_nn, h2nn]
        · nlinarith only [hr0, h1r, hp_nn, hm]
      · have hlt : i.val + 1 < n + 2 := by omega
        rw [hstepM i h0 hlt false, hstepM i h0 hlt true,
            hstepM ⟨i.val + 1, by omega⟩ h10 h1lt false,
            hstepM ⟨i.val + 1, by omega⟩ h10 h1lt true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hl : u (⟨i.val - 1, by omega⟩, true) ≤ u (⟨i.val, by omega⟩, true) := by
          have := (ih2 ⟨i.val - 1, by omega⟩ (by dsimp only; omega)).2
          have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at this; exact this
        have hidx_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx_eq]
        have hr := hstep_mid i hi
        constructor <;> nlinarith only [hr0, h1r, hl, hr]
    have hstep_c3 : ∀ (i : Fin (n + 2)) (h : i.val + 1 < fl),
        w (i, true) ≤ w (⟨i.val + 2, by omega⟩, false) := by
      intro i hi
      have h20 : i.val + 2 ≠ 0 := by omega
      have h2lt : i.val + 2 + 1 < n + 2 := by omega
      by_cases hfl_eq : i.val + 2 = fl
      · have hfl_lt : fl < n + 2 := by omega
        by_cases hodd : Odd (n + 2)
        · have hflm_lt : fl - 1 < n + 2 := by dsimp [fl]; omega
          have hflp_lt : fl + 1 < n + 2 := by rcases hodd with ⟨m, hm⟩; dsimp [fl]; omega
          have hsym := power_sym r k ⟨fl - 1, hflm_lt⟩ true
          have hidx : (⟨n + 1 - (fl - 1), by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl + 1, hflp_lt⟩ :=
            Fin.ext (by dsimp only; rcases hodd with ⟨m, hm⟩; dsimp [fl]; omega)
          rw [hidx, Bool.not_true] at hsym
          have hwc : w (⟨i.val + 2, by omega⟩, false) = u (⟨fl - 1, hflm_lt⟩, true) := by
            have := hstepM ⟨i.val + 2, by omega⟩ h20 h2lt false
            simp only [Bool.false_eq_true, ↓reduceIte] at this
            rw [this]
            have e1 : (⟨i.val + 2 - 1, by omega⟩ : Fin (n + 2)) = ⟨fl - 1, hflm_lt⟩ := Fin.ext (by dsimp only; omega)
            have e2 : (⟨i.val + 2 + 1, h2lt⟩ : Fin (n + 2)) = ⟨fl + 1, hflp_lt⟩ := Fin.ext (by dsimp only; omega)
            rw [e1, e2]; dsimp only [u]; rw [← hsym]; ring
          rw [hwc]
          have hanti : w (i, true) ≤ u (i, true) := power_antitone hr0.le hr1.le k _
          have hmono : u (i, true) ≤ u (⟨fl - 1, hflm_lt⟩, true) := by
            have e1 := (ih2 i hi).2
            have heq : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨fl - 1, hflm_lt⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at e1; exact e1
          linarith only [hanti, hmono]
        · have hev : Even (n + 2) := Nat.not_odd_iff_even.mp hodd
          have hflm_lt : fl - 1 < n + 2 := by dsimp [fl]; omega
          have hsym2 := power_sym r (k + 1) ⟨fl - 1, hflm_lt⟩ true
          have hidx : (⟨n + 1 - (fl - 1), by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt⟩ :=
            Fin.ext (by dsimp only; rcases hev with ⟨m, hm⟩; dsimp [fl]; omega)
          rw [hidx, Bool.not_true] at hsym2
          have e_eq : (⟨i.val + 2, by omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [e_eq]; dsimp only [w]; rw [← hsym2]
          have hm := (hstep_c2 i hi).2
          have e1 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨fl - 1, hflm_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [e1] at hm; exact hm
      · have hi2_lt : i.val + 2 < fl := by omega
        rw [hstepM ⟨i.val + 2, by omega⟩ h20 h2lt false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq1 : (⟨i.val + 2 - 1, by omega⟩ : Fin (n + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq1]
        have h1_c1 : u (⟨i.val + 1, by omega⟩, false) ≤ u (⟨i.val + 1, by omega⟩, true) :=
          ih1 ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
        by_cases h0 : i.val = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h0
          have heq3 : (⟨i.val + 2 + 1, h2lt⟩ : Fin (n + 2)) = ⟨3, by dsimp [fl] at hi2_lt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq3]; rw [show w (i, true) = w (⟨0, by omega⟩, true) from congrArg (fun j => w (j, true)) hi_eq]; rw [hstep0 true]
          simp only [↓reduceIte]
          have h3nn : 0 ≤ u (⟨3, by dsimp [fl] at hi2_lt; omega⟩, false) := power_nonneg hr0.le hr1.le k _
          have heq1' : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1'] at h1_c1 ⊢
          nlinarith only [hr0, h1r, h1_c1, h3nn]
        · have hlt : i.val + 1 < n + 2 := by omega
          rw [hstepM i h0 hlt true]
          simp only [↓reduceIte]
          have hleft : u (⟨i.val - 1, by omega⟩, true) ≤ u (⟨i.val + 1, by omega⟩, false) := by
            have := ih3 ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
            have heq : (⟨i.val - 1 + 2, by omega⟩ : Fin (n + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at this; exact this
          have hright : u (⟨i.val + 1, by omega⟩, true) ≤ u (⟨i.val + 3, h2lt⟩, false) :=
            ih3 ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
          nlinarith only [hr0, h1r, h1_c1, hleft, hright]
    have hstep_c4 : Odd (n + 2) → ∀ h : fl < n + 2,
        w (⟨fl - 1, by omega⟩, false) ≤ w (⟨fl, h⟩, false) ∧
        w (⟨fl - 1, by omega⟩, true) ≤ w (⟨fl, h⟩, true) := by
      intro hodd hfl
      have hflm_lt : fl - 1 < n + 2 := by dsimp [fl]; omega
      have hsym := power_sym r k ⟨fl - 1, hflm_lt⟩ true
      have hidx : (⟨n + 1 - (fl - 1), by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl + 1, by rcases hodd with ⟨m, hm⟩; dsimp [fl]; omega⟩ :=
        Fin.ext (by dsimp only; rcases hodd with ⟨m, hm⟩; dsimp [fl]; omega)
      rw [hidx, Bool.not_true] at hsym
      have hfl0 : fl ≠ 0 := by dsimp [fl]; omega
      have hfllt : fl + 1 < n + 2 := by rcases hodd with ⟨m, hm⟩; dsimp [fl]; omega
      have hcf : w (⟨fl, hfl⟩, false) = u (⟨fl - 1, hflm_lt⟩, true) := by
        rw [hstepM ⟨fl, hfl⟩ hfl0 hfllt false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [u]; rw [← hsym]; ring
      have hct : w (⟨fl, hfl⟩, true) = u (⟨fl - 1, hflm_lt⟩, true) := by
        rw [hstepM ⟨fl, hfl⟩ hfl0 hfllt true]
        simp only [↓reduceIte]
        dsimp only [u]; rw [← hsym]; ring
      have hanti : w (⟨fl - 1, by omega⟩, true) ≤ u (⟨fl - 1, by omega⟩, true) :=
        power_antitone hr0.le hr1.le k _
      have hc1 := hstep_c1 ⟨fl - 1, by omega⟩ (by dsimp [fl]; omega)
      rw [hcf, hct]
      exact ⟨le_trans hc1 hanti, hanti⟩
    have hstep_c5 : ∀ (i : Fin (n + 2)) (h : i.val + 1 < fl), i.val < k + 1 →
        w (i, false) < w (⟨i.val + 1, by omega⟩, false) ∧
        w (i, true) < w (⟨i.val + 1, by omega⟩, true) := by
      intro i hi hik
      have h10 : i.val + 1 ≠ 0 := by omega
      have h1lt : i.val + 1 + 1 < n + 2 := by omega
      by_cases h0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h0
        have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hfl_ge2 : 1 + 1 < n + 2 := by dsimp [fl] at hi; omega
        rw [hi1_eq]; rw [show w (i, false) = w (⟨0, by omega⟩, false) from congrArg (fun j => w (j, false)) hi_eq]
        rw [show w (i, true) = w (⟨0, by omega⟩, true) from congrArg (fun j => w (j, true)) hi_eq]
        rw [hstep0 false, hstep0 true, hstepM ⟨1, by omega⟩ (by simp) hfl_ge2 false,
            hstepM ⟨1, by omega⟩ (by simp) hfl_ge2 true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hp_pos : 0 < u (⟨0, by omega⟩, true) := power_pos hr0 hr1 k hk _ _ (by simp)
        have h2nn : 0 ≤ u (⟨2, by omega⟩, false) := power_nonneg hr0.le hr1.le k _
        have hm := hstep_mid ⟨0, by omega⟩ (by dsimp only; omega)
        constructor <;> nlinarith only [hr0, h1r, hp_pos, h2nn, hm]
      · have hlt : i.val + 1 < n + 2 := by omega
        rw [hstepM i h0 hlt false, hstepM i h0 hlt true,
            hstepM ⟨i.val + 1, by omega⟩ h10 h1lt false,
            hstepM ⟨i.val + 1, by omega⟩ h10 h1lt true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hl_strict : u (⟨i.val - 1, by omega⟩, true) < u (⟨i.val, by omega⟩, true) := by
          have := (ih5 ⟨i.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
          have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at this; exact this
        have hidx_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx_eq]
        have hr := hstep_mid i hi
        constructor <;> nlinarith only [hr0, h1r, hl_strict, hr]
    exact ⟨hstep_c1, hstep_c2, hstep_c3, hstep_c4, hstep_c5⟩

private lemma norm_eq_center {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hrhalf : r ≤ 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖power r (ones n) k‖ = power r (ones n) k (⟨(n + 3) / 2 - 1, by omega⟩, true) := by
  have hr1 : r < 1 := by linarith
  set fl := (n + 2) / 2
  set m := (n + 3) / 2
  set u := power r (ones n) k
  obtain ⟨h1, h2, _, h4, _⟩ := profile_invariant hr0 hrhalf k hk
  have hmono_le : ∀ (a b : ℕ) (ha : a < fl) (hb : b < fl), a ≤ b →
      u (⟨a, by omega⟩, true) ≤ u (⟨b, by omega⟩, true) := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_rfl
      · have hle := ih (by omega) (by omega)
        have hstep := (h2 ⟨b, by omega⟩ hb).2
        exact le_trans hle hstep
  have hcenter_ge : ∀ (i : Fin (n + 2)) (b : Bool), u (i, b) ≤ u (⟨m - 1, by omega⟩, true) := by
    intro i b
    have hhalf_ge : ∀ (j : Fin (n + 2)) (c : Bool), j.val ≤ m - 1 →
        u (j, c) ≤ u (⟨m - 1, by omega⟩, true) := by
      intro j c hj
      by_cases hfl : j.val < fl
      · have hc : u (j, c) ≤ u (j, true) := by
          cases c
          · exact h1 j hfl
          · exact le_rfl
        have hm : u (j, true) ≤ u (⟨fl - 1, by omega⟩, true) :=
          hmono_le j.val (fl - 1) hfl (by dsimp [fl]; omega) (by omega)
        by_cases hodd : Odd (n + 2)
        · have hm_eq : m - 1 = fl := by rcases hodd with ⟨t, ht⟩; dsimp [m, fl]; omega
          have heq : (⟨m - 1, by omega⟩ : Fin (n + 2)) = ⟨fl, by rcases hodd with ⟨t, ht⟩; dsimp [fl]; omega⟩ := by
            ext; exact hm_eq
          rw [heq]
          exact le_trans hc (le_trans hm (h4 hodd _).2)
        · have hev : Even (n + 2) := Nat.not_odd_iff_even.mp hodd
          have hm_eq : m - 1 = fl - 1 := by rcases hev with ⟨t, ht⟩; dsimp [m, fl]; omega
          have heq : (⟨m - 1, by omega⟩ : Fin (n + 2)) = ⟨fl - 1, by omega⟩ := by ext; exact hm_eq
          rw [heq]; exact le_trans hc hm
      · have hodd : Odd (n + 2) := by
          by_contra hno
          have hev := Nat.not_odd_iff_even.mp hno
          rcases hev with ⟨t, ht⟩; dsimp [m, fl] at hj hfl; omega
        have hj_eq : j.val = fl := by rcases hodd with ⟨t, ht⟩; dsimp [m, fl] at hj hfl; omega
        have hm_eq : m - 1 = fl := by rcases hodd with ⟨t, ht⟩; dsimp [m, fl]; omega
        have hfl_lt' : fl < n + 2 := by dsimp [fl]; omega
        have hsym : u (⟨fl, hfl_lt'⟩, false) = u (⟨fl, hfl_lt'⟩, true) := by
          have := power_sym r k ⟨fl, hfl_lt'⟩ false
          have hidx : (⟨n + 1 - fl, by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt'⟩ :=
            Fin.ext (by dsimp only; rcases hodd with ⟨t, ht⟩; dsimp [fl]; omega)
          rw [hidx, Bool.not_false] at this; exact this
        have hjf : j = ⟨m - 1, by dsimp [m]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hjf]
        cases c
        · have e1 : (⟨m - 1, by omega⟩ : Fin (n + 2)) = ⟨fl, by omega⟩ := by ext; omega
          rw [e1, hsym]
        · exact le_rfl
    by_cases hle : i.val ≤ m - 1
    · exact hhalf_ge i b hle
    · dsimp only [u]; rw [power_sym r k i b]
      exact hhalf_ge ⟨n + 1 - i.val, by omega⟩ (!b) (by dsimp [m]; omega)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (power_nonneg hr0.le hr1.le k _)]
    rintro ⟨i, b⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (power_nonneg hr0.le hr1.le k _)]
    exact hcenter_ge i b
  · calc u (⟨m - 1, by omega⟩, true)
        = |u (⟨m - 1, by omega⟩, true)| := (abs_of_nonneg (power_nonneg hr0.le hr1.le k _)).symm
      _ = ‖u (⟨m - 1, by omega⟩, true)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := norm_le_pi_norm _ _

private lemma strict_decay {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hrhalf : r ≤ 1 / 2)
    (k : ℕ) (hk : (n + 3) / 2 ≤ k) :
    (Even (n + 2) → ‖power r (ones n) (k + 1)‖ < ‖power r (ones n) k‖) ∧
    (Odd (n + 2) → ‖power r (ones n) (k + 2)‖ < ‖power r (ones n) k‖) := by
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  set fl := (n + 2) / 2
  set m := (n + 3) / 2
  have hk1 : 1 ≤ k := by dsimp [m] at hk; omega
  constructor
  · intro hev
    rw [norm_eq_center hr0 hrhalf (k + 1) (by omega), norm_eq_center hr0 hrhalf k hk1]
    have hm_eq : m - 1 = fl - 1 := by rcases hev with ⟨t, ht⟩; dsimp [m, fl]; omega
    have hidx : (⟨m - 1, by omega⟩ : Fin (n + 2)) = ⟨fl - 1, by omega⟩ := by ext; exact hm_eq
    rw [hidx]
    by_cases hfl1 : fl = 1
    · have hn0 : n = 0 := by rcases hev with ⟨t, ht⟩; dsimp [fl] at hfl1; omega
      have h0 : (⟨fl - 1, by omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h0]
      have hsym : power r (ones n) k (⟨1, by omega⟩, false) = power r (ones n) k (⟨0, by omega⟩, true) := by
        have := @power_sym n r k ⟨0, by omega⟩ true
        have e : (⟨n + 1 - 0, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [e, Bool.not_true] at this; exact this.symm
      change advance r (power r (ones n) k) (⟨0, by omega⟩, true) < _
      simp only [advance, ↓reduceIte, hsym]
      have hp : 0 < power r (ones n) k (⟨0, by omega⟩, true) := power_pos hr0 hr1 k hk1 _ _ (by simp)
      nlinarith only [hr0, hp]
    · have hfl2 : 2 ≤ fl := by dsimp [fl] at *; omega
      have h0 : fl - 1 ≠ 0 := by omega
      have hlt : fl - 1 + 1 < n + 2 := by rcases hev with ⟨t, ht⟩; dsimp [fl]; omega
      have hfl_lt' : fl < n + 2 := by omega
      have hflm_lt : fl - 1 < n + 2 := by dsimp [fl]; omega
      have hsym : power r (ones n) k (⟨fl, hfl_lt'⟩, false) =
          power r (ones n) k (⟨fl - 1, hflm_lt⟩, true) := by
        have := power_sym r k ⟨fl - 1, hflm_lt⟩ true
        have e : (⟨n + 1 - (fl - 1), by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt'⟩ :=
          Fin.ext (by dsimp only; rcases hev with ⟨t, ht⟩; dsimp [fl]; omega)
        rw [e, Bool.not_true] at this; exact this.symm
      have hstep : power r (ones n) (k + 1) (⟨fl - 1, by omega⟩, true) =
          r * power r (ones n) k (⟨fl - 2, by omega⟩, true) +
            (1 - r) * power r (ones n) k (⟨fl, hfl_lt'⟩, false) := by
        change advance r (power r (ones n) k) (⟨fl - 1, by omega⟩, true) = _
        simp only [advance, h0, hlt, ↓reduceIte, ↓reduceDIte, previous]
        have ep1 : (⟨fl - 1 - 1, by omega⟩ : Fin (n + 2)) = ⟨fl - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        have ep2 : (⟨fl - 1 + 1, hlt⟩ : Fin (n + 2)) = ⟨fl, hfl_lt'⟩ := Fin.ext (by dsimp only; omega)
        rw [ep1, ep2]
      rw [hstep, hsym]
      have hstrict := ((@profile_invariant n r hr0 hrhalf k hk1).2.2.2.2 ⟨fl - 2, by dsimp [fl]; omega⟩ (by dsimp only; dsimp [fl]; omega)
        (by dsimp only; dsimp [m] at hk; omega)).2
      have heq : (⟨fl - 2 + 1, by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl - 1, hflm_lt⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hstrict
      nlinarith only [hr0, hstrict]
  · intro hodd
    rw [norm_eq_center hr0 hrhalf (k + 2) (by omega), norm_eq_center hr0 hrhalf k hk1]
    have hm_eq : m - 1 = fl := by rcases hodd with ⟨t, ht⟩; dsimp [m, fl]; omega
    have hfl_lt : fl < n + 2 := by rcases hodd with ⟨t, ht⟩; dsimp [fl]; omega
    have hidx : (⟨m - 1, by omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt⟩ := by ext; exact hm_eq
    rw [hidx]
    have hfl0 : fl ≠ 0 := by dsimp [fl]; omega
    have hfllt : fl + 1 < n + 2 := by rcases hodd with ⟨t, ht⟩; dsimp [fl]; omega
    have hsym_k : ∀ j : ℕ, power r (ones n) j (⟨fl + 1, hfllt⟩, false) =
        power r (ones n) j (⟨fl - 1, by omega⟩, true) := by
      intro j
      have hflm_lt : fl - 1 < n + 2 := by dsimp [fl]; omega
      have := power_sym r j ⟨fl - 1, hflm_lt⟩ true
      have e : (⟨n + 1 - (fl - 1), by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl + 1, hfllt⟩ :=
        Fin.ext (by dsimp only; rcases hodd with ⟨t, ht⟩; dsimp [fl]; omega)
      rw [e, Bool.not_true] at this; exact this.symm
    have hctr : ∀ j : ℕ, power r (ones n) (j + 1) (⟨fl, hfl_lt⟩, true) =
        power r (ones n) j (⟨fl - 1, by omega⟩, true) := by
      intro j
      change advance r (power r (ones n) j) (⟨fl, hfl_lt⟩, true) = _
      simp only [advance, hfl0, hfllt, ↓reduceIte, ↓reduceDIte, previous]
      rw [hsym_k j]; ring
    have hctr_f : ∀ j : ℕ, power r (ones n) (j + 1) (⟨fl, hfl_lt⟩, false) =
        power r (ones n) j (⟨fl - 1, by omega⟩, true) := by
      intro j
      have := power_sym r (j + 1) ⟨fl, hfl_lt⟩ false
      have e : (⟨n + 1 - fl, by omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt⟩ := by
        ext; rcases hodd with ⟨t, ht⟩; dsimp [fl]; omega
      rw [e, Bool.not_false] at this
      rw [this, hctr j]
    have hle1 : power r (ones n) (k + 1) (⟨fl, hfl_lt⟩, true) ≤
        power r (ones n) k (⟨fl, hfl_lt⟩, true) := power_antitone hr0.le hr1.le k _
    have hle2 : power r (ones n) (k + 2) (⟨fl, hfl_lt⟩, true) ≤
        power r (ones n) (k + 1) (⟨fl, hfl_lt⟩, true) := power_antitone hr0.le hr1.le (k + 1) _
    by_cases hlt1 : power r (ones n) (k + 1) (⟨fl, hfl_lt⟩, true) <
        power r (ones n) k (⟨fl, hfl_lt⟩, true)
    · exact lt_of_le_of_lt hle2 hlt1
    · have heq1 : power r (ones n) (k + 1) (⟨fl, hfl_lt⟩, true) =
          power r (ones n) k (⟨fl, hfl_lt⟩, true) := le_antisymm hle1 (le_of_not_gt hlt1)
      have hsym_ctr : power r (ones n) k (⟨fl, hfl_lt⟩, false) =
          power r (ones n) k (⟨fl, hfl_lt⟩, true) := by
        have := power_sym r k ⟨fl, hfl_lt⟩ false
        have e : (⟨n + 1 - fl, by omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt⟩ := by
          ext; rcases hodd with ⟨t, ht⟩; dsimp [fl]; omega
        rw [e, Bool.not_false] at this; exact this
      rw [hctr (k + 1), ← heq1, hctr k]
      by_cases hfl1 : fl = 1
      · have h0 : (⟨fl - 1, by omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h0]
        change advance r (power r (ones n) k) (⟨0, by omega⟩, true) < _
        simp only [advance, ↓reduceIte]
        have hf_eq : (⟨1, by omega⟩ : Fin (n + 2)) = ⟨fl, hfl_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [hf_eq, hsym_ctr, ← heq1, hctr k, h0]
        have hp : 0 < power r (ones n) k (⟨0, by omega⟩, true) := power_pos hr0 hr1 k hk1 _ _ (by simp)
        nlinarith only [hr0, hp]
      · have hfl2 : 2 ≤ fl := by omega
        have h0 : fl - 1 ≠ 0 := by omega
        have hlt_m : fl - 1 + 1 < n + 2 := by omega
        have hstep : power r (ones n) (k + 1) (⟨fl - 1, by omega⟩, true) =
            r * power r (ones n) k (⟨fl - 2, by omega⟩, true) +
              (1 - r) * power r (ones n) k (⟨fl, hfl_lt⟩, false) := by
          change advance r (power r (ones n) k) (⟨fl - 1, by omega⟩, true) = _
          simp only [advance, h0, hlt_m, ↓reduceIte, ↓reduceDIte, previous]
          have ep1 : (⟨fl - 1 - 1, by omega⟩ : Fin (n + 2)) = ⟨fl - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          have ep2 : (⟨fl - 1 + 1, hlt_m⟩ : Fin (n + 2)) = ⟨fl, hfl_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [ep1, ep2]
        rw [hstep, hsym_ctr, ← heq1, hctr k]
        have hstrict := ((@profile_invariant n r hr0 hrhalf k hk1).2.2.2.2 ⟨fl - 2, by dsimp [fl]; omega⟩ (by dsimp only; dsimp [fl]; omega)
          (by dsimp only; dsimp [m] at hk; omega)).2
        have heq : (⟨fl - 2 + 1, by dsimp [fl]; omega⟩ : Fin (n + 2)) = ⟨fl - 1, by dsimp [fl]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at hstrict
        nlinarith only [hr0, hstrict]

end OMA.P_arxiv_1912_10971_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10971_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n r hr0 hr1 k
    exact OMA.P_arxiv_1912_10971_c2.parent_thm hr0 hr1 k
  · intro n r hr0 hr1
    exact OMA.P_arxiv_1912_10971_c2.part_geom_spec hr0 hr1
  · intro n r hr0 hr1 k
    refine ⟨OMA.P_arxiv_1912_10971_c2.power_sym r k, ?_, ?_⟩
    · intro i b
      exact ⟨OMA.P_arxiv_1912_10971_c2.power_nonneg hr0.le hr1.le k (i, b),
        OMA.P_arxiv_1912_10971_c2.power_le_one hr0.le hr1.le k (i, b)⟩
    · intro hk i b
      exact OMA.P_arxiv_1912_10971_c2.power_lt_one_iff hr0 hr1 k hk i b
  · intro n r hr0 hrhalf
    refine ⟨?_, ?_⟩
    · intro k hk
      obtain ⟨h1, _, _, h4, h5⟩ := OMA.P_arxiv_1912_10971_c2.profile_invariant hr0 hrhalf k hk
      exact ⟨h1, h5, h4⟩
    · intro k hk
      exact OMA.P_arxiv_1912_10971_c2.strict_decay hr0 hrhalf k hk
  · constructor
    · simp only [OMA.S_arxiv_1912_10971_c2.power, OMA.S_arxiv_1912_10971_c2.advance,
        OMA.S_arxiv_1912_10971_c2.previous, OMA.S_arxiv_1912_10971_c2.ones]
      norm_num
    · simp only [OMA.S_arxiv_1912_10971_c2.power, OMA.S_arxiv_1912_10971_c2.advance,
        OMA.S_arxiv_1912_10971_c2.previous, OMA.S_arxiv_1912_10971_c2.ones]
      norm_num
