import OMAStatements.S_oeis_a304239_c2

open OMA.S_oeis_a304239_c2

namespace MertensScan

private lemma mertens_zero : mertens 0 = 0 := by
  simp [mertens]

/- 相邻整数处的 Mertens 函数值相差至多 1，故非零时不能从正跳到负或从负跳到正。 -/
private lemma sign_step (n : ℕ) (hn : mertens n ≠ 0) (hs : mertens (n + 1) ≠ 0) :
    0 < mertens (n + 1) ↔ 0 < mertens n := by
  have step : mertens (n + 1) = mertens n + ArithmeticFunction.moebius (n + 1) := by
    unfold mertens
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  rcases ArithmeticFunction.moebius_eq_or (n + 1) with h | h | h <;> omega

private lemma gap_sign {a b : ℕ} (g : Gap a b) :
    (∀ k, a < k → k < b → 0 < mertens k) ∨
    (∀ k, a < k → k < b → mertens k < 0) := by
  have nz := g.2.2.2
  have same : ∀ k, a + 1 ≤ k → k < b → (0 < mertens k ↔ 0 < mertens (a + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact Iff.rfl
    | succ n hn ih =>
      intro h
      exact (sign_step n (nz n hn (by omega)) (nz _ (by omega) h)).trans (ih (by omega))
  by_cases hp : 0 < mertens (a + 1)
  · exact Or.inl fun k hk hb => (same k hk hb).mpr hp
  · right
    intro k hk hb
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hp ((same k hk hb).mp h))) (nz k hk hb)

private lemma reset {n : ℕ} (hn : mertens n = 0) : bestIndex n = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [bestIndex, hn]

/- 在零点 a 后扫描至 n，最优下标始终在本段内。并列时保留较早者。 -/
private lemma running {a n : ℕ} (ha : mertens a = 0) (han : a < n)
    (nz : ∀ k, a < k → k ≤ n → mertens k ≠ 0) :
    a < bestIndex n ∧ bestIndex n ≤ n ∧
    (∀ k, a < k → k ≤ n → |mertens k| ≤ |mertens (bestIndex n)|) ∧
    (∀ k, a < k → k < bestIndex n → mertens k ≠ mertens (bestIndex n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := nz _ han le_rfl
    rw [bestIndex, if_neg hs]
    by_cases he : a = n
    · subst n
      rw [reset ha, mertens_zero, abs_zero, if_pos (abs_pos.mpr hs)]
      refine ⟨han, le_rfl, ?_, ?_⟩
      · intro k hk hk'
        rw [show k = a + 1 by omega]
      · intro k hk hk'
        omega
    obtain ⟨hl, hu, hmax, hfirst⟩ :=
      ih (by omega) (fun k hk hk' => nz k hk (by omega))
    split
    · rename_i h
      refine ⟨han, le_rfl, ?_, ?_⟩
      · intro k hk hk'
        by_cases e : k = n + 1
        · exact le_of_eq (congrArg (fun j => |mertens j|) e)
        · exact (hmax k hk (by omega)).trans h.le
      · intro k hk hk' heq
        have hlt := lt_of_le_of_lt (hmax k hk (by omega)) h
        exact hlt.ne (congrArg abs heq)
    · rename_i h
      refine ⟨hl, by omega, ?_, hfirst⟩
      intro k hk hk'
      by_cases e : k = n + 1
      · subst k
        exact le_of_not_gt h
      exact hmax k hk (by omega)

private lemma winner {a n : ℕ} (g : Gap a (n + 1)) :
    FirstExtremum a (n + 1) (bestIndex n) := by
  have hab := g.1
  obtain ⟨hl, hu, hmax, hfirst⟩ :=
    running (n := n) g.2.1 (by omega) (fun k hk hk' => g.2.2.2 k hk (by omega))
  refine ⟨hl, by omega, ?_, hfirst⟩
  rcases gap_sign g with hp | hn
  · left
    intro k hk hb
    refine ⟨hp k hk hb, ?_⟩
    simpa only [abs_of_pos (hp k hk hb), abs_of_pos (hp _ hl (by omega))] using
      hmax k hk (by omega)
  · right
    intro k hk hb
    refine ⟨hn k hk hb, ?_⟩
    simpa only [abs_of_neg (hn k hk hb), abs_of_neg (hn _ hl (by omega)), neg_le_neg_iff] using
      hmax k hk (by omega)

private lemma unique {a b i j : ℕ} (hi : FirstExtremum a b i) (hj : FirstExtremum a b j) :
    i = j := by
  obtain ⟨hai, hib, ei, fi⟩ := hi
  obtain ⟨haj, hjb, ej, fj⟩ := hj
  have eq : mertens i = mertens j := by
    rcases ei with p | q <;> rcases ej with r | s
    · exact le_antisymm (r i hai hib).2 (p j haj hjb).2
    · exact False.elim ((p i hai hib).1.asymm (s i hai hib).1)
    · exact False.elim ((r j haj hjb).1.asymm (q j haj hjb).1)
    · exact le_antisymm (q j haj hjb).2 (s i hai hib).2
  exact le_antisymm (le_of_not_gt fun h => fi j haj h eq.symm)
    (le_of_not_gt fun h => fj i hai h eq)

lemma one_per_gap (a b : ℕ) (g : Gap a b) : ∃! i, FirstExtremum a b i := by
  cases b with
  | zero => have := g.1; omega
  | succ n => exact ⟨bestIndex n, winner g, fun _ h => unique h (winner g)⟩

private lemma last_zero (n : ℕ) :
    ∃ a, a ≤ n ∧ mertens a = 0 ∧ ∀ k, a < k → k ≤ n → mertens k ≠ 0 := by
  induction n with
  | zero => exact ⟨0, le_rfl, mertens_zero, fun k hk hk' => by omega⟩
  | succ n ih =>
    by_cases h : mertens (n + 1) = 0
    · exact ⟨n + 1, le_rfl, h, fun k hk hk' => by omega⟩
    obtain ⟨a, ha, hz, hn⟩ := ih
    refine ⟨a, by omega, hz, ?_⟩
    intro k hk hk'
    by_cases e : k = n + 1
    · subst k
      exact h
    exact hn k hk (by omega)

/- 恰在非空区间的右端点输出，且输出该区间的首次极值下标。 -/
private lemma emit_iff (n i : ℕ) :
    ((mertens (n + 1) = 0 ∧ mertens (bestIndex n) ≠ 0) ∧ i = bestIndex n) ↔
    ∃ a, Gap a (n + 1) ∧ FirstExtremum a (n + 1) i := by
  constructor
  · rintro ⟨⟨hz, hi⟩, rfl⟩
    obtain ⟨a, ha, hzero, hn⟩ := last_zero n
    have hne : a ≠ n := by
      rintro rfl
      exact hi (by rw [reset hzero, mertens_zero])
    have g : Gap a (n + 1) := ⟨by omega, hzero, hz, fun k h klt => hn k h (by omega)⟩
    exact ⟨a, g, winner g⟩
  · rintro ⟨a, g, hi⟩
    have w := winner g
    exact ⟨⟨g.2.2.1, g.2.2.2 _ w.1 w.2.1⟩, unique hi w⟩

private lemma mem_step (n i : ℕ) :
    i ∈ indices (n + 1) ↔
      i ∈ indices n ∨ ∃ a, Gap a (n + 1) ∧ FirstExtremum a (n + 1) i := by
  rw [indices, ← emit_iff]
  split <;> rename_i h <;> simp [h]

lemma mem_indices (N i : ℕ) :
    i ∈ indices N ↔ ∃ a b, b ≤ N ∧ Gap a b ∧ FirstExtremum a b i := by
  induction N with
  | zero =>
    constructor
    · simp [indices]
    · rintro ⟨a, b, hb, g, _⟩
      have := g.1
      omega
  | succ n ih =>
    rw [mem_step, ih]
    constructor
    · rintro (⟨a, b, hb, g, hi⟩ | ⟨a, g, hi⟩)
      · exact ⟨a, b, by omega, g, hi⟩
      · exact ⟨a, n + 1, le_rfl, g, hi⟩
    · rintro ⟨a, b, hb, g, hi⟩
      rcases hb.eq_or_lt with he | hl
      · subst b
        exact Or.inr ⟨a, g, hi⟩
      exact Or.inl ⟨a, b, by omega, g, hi⟩

lemma ordered (N : ℕ) : (indices N).Pairwise (· < ·) := by
  induction N with
  | zero => simp [indices]
  | succ n ih =>
    rw [indices]
    split
    · rename_i h
      obtain ⟨a, g, w⟩ := (emit_iff n _).mp ⟨h, rfl⟩
      rw [List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro i hi j hj
      rw [List.mem_singleton] at hj
      subst j
      obtain ⟨c, b, hb, old, p⟩ := (mem_indices n i).mp hi
      have hba : b ≤ a := le_of_not_gt fun hlt => g.2.2.2 b hlt (by omega) old.2.2.1
      exact lt_trans (lt_of_lt_of_le p.2.1 hba) w.1
    · exact ih

/- 对齐 A304239 和 A304240 的两个寄存器，再逐次对齐输出表。 -/
private lemma registers (n : ℕ) : mertens (bestIndex n) = bestValue n := by
  induction n with
  | zero => exact mertens_zero
  | succ n ih =>
    rw [bestIndex, bestValue, ih]
    by_cases hz : mertens (n + 1) = 0
    · rw [if_pos hz, if_pos hz, mertens_zero]
    rw [if_neg hz, if_neg hz]
    split
    · rfl
    · exact ih

lemma map_indices (N : ℕ) : (indices N).map mertens = extrema N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [indices, extrema, registers]
    split
    · rw [List.map_append, ih, List.map_singleton, registers]
    · exact ih

end MertensScan

theorem OMA.solution : type_of% @OMA.S_oeis_a304239_c2.main := by
  exact ⟨MertensScan.one_per_gap, fun N =>
    ⟨MertensScan.ordered N, MertensScan.mem_indices N, MertensScan.map_indices N⟩⟩
