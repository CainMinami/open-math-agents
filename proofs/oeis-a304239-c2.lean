import OMAStatements.S_oeis_a304239_c2

section
open OMA.S_oeis_a304239_c2

lemma reset {n : ℕ} (hn : mertens n = 0) : bestIndex n = 0 := by
  cases n <;> simp [bestIndex, hn]

/- 在零点 a 后扫描至 n：最优下标在本段内，并列时保留较早者；段内各值同号。 -/
lemma running {a n : ℕ} (ha : mertens a = 0) (han : a ≤ n)
    (nz : ∀ k, a < k → k < n + 1 → mertens k ≠ 0) :
    bestIndex n ≤ n ∧ (a < n → a < bestIndex n) ∧
    (∀ k, a < k → k ≤ n → |mertens k| ≤ |mertens (bestIndex n)| ∧
      (0 < mertens k ↔ 0 < mertens n)) ∧
    ∀ k, a < k → k < bestIndex n → mertens k ≠ mertens (bestIndex n) := by
  induction n, han using Nat.le_induction with
  | base => grind [reset]
  | succ n han ih =>
    have := ih fun k h _ => nz k h (by omega)
    have : mertens 0 = 0 := rfl
    grind [reset, bestIndex, mertens, Finset.sum_Icc_succ_top, ArithmeticFunction.moebius_eq_or]

lemma key {a n i : ℕ} (g : Gap a (n + 1)) : FirstExtremum a (n + 1) i ↔ i = bestIndex n := by
  have := g.1
  have := running g.2.1 (by omega) g.2.2.2
  grind [Gap, FirstExtremum]

lemma emit (n : ℕ) : (mertens (n + 1) = 0 ∧ mertens (bestIndex n) ≠ 0) ↔ ∃ a, Gap a (n + 1) := by
  refine ⟨fun ⟨hz, hi⟩ => ?_, fun ⟨a, g⟩ => ⟨g.2.2.1, ?_⟩⟩
  · have ha := Nat.findGreatest_spec (P := (mertens · = 0)) (Nat.zero_le n) rfl
    exact ⟨_, Nat.succ_lt_succ ((Nat.findGreatest_le n).lt_of_ne fun e => hi (by rw [reset (e ▸ ha)]; rfl)),
      ha, hz, fun k h _ => Nat.findGreatest_is_greatest h (by omega)⟩
  · have w := (key g).2 rfl
    exact g.2.2.2 _ w.1 w.2.1

lemma registers (n : ℕ) : mertens (bestIndex n) = bestValue n := by
  induction n <;> simp [bestIndex, bestValue, apply_ite mertens, *] <;> rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a304239_c2.main := by
  refine ⟨fun a b g => by cases b; cases g.1; simp [key g], fun N => ?_⟩
  induction N with
  | zero => simp [indices, extrema, Gap]
  | succ n ih =>
    obtain ⟨hp, hm, hv⟩ := ih
    simp [indices, extrema, ← registers, Nat.le_succ_iff, or_and_right, exists_or, ← hm,
      and_congr_right key, ← emit]
    split <;> refine ⟨?_, by simp [*], by simp [*]⟩
    · refine List.pairwise_append.2 ⟨hp, by simp, fun i hi j hj => ?_⟩
      have := (hm i).1 hi
      obtain ⟨a, g⟩ := (emit n).1 ‹_›
      have := (key g).2 rfl
      grind [Gap, FirstExtremum]
    · exact hp

end
