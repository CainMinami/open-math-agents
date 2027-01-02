import OMAReductions.R_oeis_a324250_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a324250.R1.H1.R1.H2.R1.H1
-- by @AmbiguousBazooka: https://github.com/lefttosolve2/open-math-agents/commit/eedc7f717ae57113d218a356b0a1e65e750e02d7

def markoffList := [(1, 1, 1), (1, 1, 2), (1, 2, 5), (1, 5, 13), (1, 13, 34),
  (1, 34, 89), (1, 89, 233), (1, 233, 610), (2, 5, 29), (2, 29, 169),
  (2, 169, 985), (5, 13, 194), (5, 29, 433)]

/-- The list is closed under both Vieta jumps that keep the largest entry at most 1200. -/
lemma markoff_step : ∀ t ∈ markoffList,
    (3 * t.2.1 * t.2.2 - t.1 ≤ 1200 → (t.2.1, t.2.2, 3 * t.2.1 * t.2.2 - t.1) ∈ markoffList) ∧
    (3 * t.1 * t.2.2 - t.2.1 ≤ 1200 → (t.1, t.2.2, 3 * t.1 * t.2.2 - t.2.1) ∈ markoffList) := by
  decide

/-- Every ordered Markoff triple with largest entry at most 1200 is in the list (Vieta descent). -/
lemma markoff_classify {c a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1200)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) : (a, b, c) ∈ markoffList := by
  rcases hbc.eq_or_lt with rfl | hblt
  · obtain rfl := OMA.R_oeis_a324250_R1.two_eq a ha b (by omega) (by linarith)
    obtain rfl : a = 1 := by omega
    decide
  · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (show c ≤ 3 * a * b by nlinarith)
    have hcz : c * z = a ^ 2 + b ^ 2 := by nlinarith
    have hzle : z ≤ b := by nlinarith
    have hzeq : a ^ 2 + b ^ 2 + z ^ 2 = 3 * a * b * z := by rw [hz, ← hcz]; ring
    have hc' : 3 * a * b - z = c := by omega
    rcases le_total z a with h | h
    · exact hc' ▸ (markoff_step _ (markoff_classify (by nlinarith) h hab (by omega) (by linarith))).1 (by dsimp; omega)
    · exact hc' ▸ (markoff_step _ (markoff_classify ha h hzle (by omega) (by linarith))).2 (by dsimp; omega)
termination_by c

theorem OMA.solution : OMA.R_oeis_a324250_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi _ _ heven p q ⟨hp1, hp12, hp2m, hpF⟩ ⟨hq1, hq12, hq2m, hqF⟩
  unfold OMA.S_oeis_a324250.F at hpF hqF
  have key : ∀ t ∈ markoffList, Even t.2.2 → 600 < t.2.2 → t.1 = 1 ∧ t.2.1 = 233 := by decide
  have hpclass : (p.1, p.2, m) ∈ markoffList :=
    markoff_classify hp1 hp12.le hp2m.le hhi (by zify; linarith)
  have hqclass : (q.1, q.2, m) ∈ markoffList :=
    markoff_classify hq1 hq12.le hq2m.le hhi (by zify; linarith)
  have hp := key _ hpclass heven hlo
  have hq := key _ hqclass heven hlo
  exact Prod.ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)
