import OMAReductions.R_oeis_a324250_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a324250.R1.H2.R1.H2.R1.H1
-- by @cenyejinxi: https://github.com/lefttosolve2/open-math-agents/commit/5bd910fc95f88dadeebd367a4cda4cadfac4ca94

/-!
Markoff triples (a, b, c) with 0 < a <= b <= c <= 1200 form a finite list T:
Vieta descent on c, with the closure of T under the two exchanges checked by a
decision, puts every triple with c <= 1200 in T.  Among the triples of T only
(2, 169, 985) and (1, 233, 610) have 600 < c <= 1200, and no two triples of T
share the same third entry.  Hence for m in (600, 1200] a pair (x, y) with
0 < x < y < m and F m x y = -m^2 is unique.
-/

open OMA.S_oeis_a324250

def T : List (ℕ × ℕ × ℕ) :=
  [(1,1,1),(1,1,2),(1,2,5),(1,5,13),(1,13,34),(1,34,89),(1,89,233),(2,5,29),(2,29,169),(5,13,194),(5,29,433),(1,233,610),(2,169,985)]

lemma step : ∀ t ∈ T, ∀ s ∈ [(t.2.1, t.2.2, 3*(t.2.1*t.2.2) - t.1), (t.1, t.2.2, 3*(t.1*t.2.2) - t.2.1)],
    s.2.2 ≤ 1200 → s ∈ T := by
  decide

lemma cl {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1200)
    (h : F c a b = -c^2) : (a,b,c) ∈ T := by
  unfold F at h
  obtain rfl | hlt := hbc.eq_or_lt
  · obtain rfl : a = 1 := by nlinarith
    simp at h
    obtain rfl : b = 1 := by nlinarith
    decide
  · lift 3*((a:ℤ)*b) - c to ℕ using by nlinarith with z hz
    have h0 : 0 < z := by nlinarith
    have h1 : z ≤ b := by nlinarith
    have h3 : F b z a = -b^2 := by
      simp [F, hz]; linear_combination h
    obtain rfl : c = 3*(a*b) - z := by omega
    rcases le_total z a with h4 | h4
    · exact step _ (cl h0 h4 hab (by omega) h3) _ (.head _) hc
    · exact step _ (cl ha h4 h1 (by omega) (by unfold F at *; linarith)) _ (.tail _ (.head _)) hc
termination_by c

theorem OMA.solution : OMA.R_oeis_a324250_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hm0 hm1 _ _ _ p q hp hq
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨k1, k2, k3, k4⟩ := hq
  have key : ∀ t ∈ T, 600 < t.2.2 → ∀ s ∈ T, s.2.2 = t.2.2 → s = t := by decide
  have ep : (p.1, p.2, m) ∈ T := cl h1 h2.le h3.le hm1 h4
  have eq : (q.1, q.2, m) ∈ T := cl k1 k2.le k3.le hm1 k4
  have hsame : (q.1, q.2, m) = (p.1, p.2, m) := key (p.1, p.2, m) ep hm0 (q.1, q.2, m) eq rfl
  have hq1 : q.1 = p.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.1) hsame
  have hq2 : q.2 = p.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hsame
  exact Prod.ext hq1.symm hq2.symm
