import OMAReductions.R_oeis_a177356_R1_H1_R3_H1_R1

-- Step oeis-a177356.R1.H1.R3.H1.R1.H1
-- Credit: @charlesbreeze
-- Credit: @bear20252026 (rumor sequence formalization)
-- Source: https://oeis.org/A177356
-- Credit: @hafidh561 (base-two reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/163124
-- Credit: @Geespe (descent to odd starting values)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/242905
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/201262
-- Credit: @walterreade (range through 300)
-- Source: https://lefttosolve.com/r/142606
-- Credit: Gemini Neon (Lean checker and proof), GPT-6 (collision search, certificates and review)
-- Credit: @felayerlatos (replacement, finite checkpoint certificate)
-- Credit: @remuonageru (related finite checkpoint proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375399
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a177356.R1.H1.R1.H2.R1.H1.lean#L7-L16 (via LTS Wiki)

open OMA.S_oeis_a177356 (rumorSeq)

private def hits (n x : ℕ) := ∃ k, rumorSeq 2 n x k = 0

private lemma jump (n x d k : ℕ) :
    rumorSeq 2 n x (d+k) = rumorSeq 2 (n+d) (rumorSeq 2 n x d) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, rumorSeq, ih]
    conv_rhs => rw [rumorSeq]
    rw [show d+k+1+n = k+1+(n+d) by omega]

private lemma back (n x d : ℕ) (h : hits (n+d) (rumorSeq 2 n x d)) : hits n x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨d+k, (jump n x d k).trans hk⟩

-- Each list covers the image of the preceding list after d steps.
private lemma link (n d : ℕ) (s t : List ℕ)
    (h : (s.all fun x => t.contains (rumorSeq 2 n x d)) = true)
    (ht : ∀ y ∈ t, hits (n+d) y) : ∀ x ∈ s, hits n x :=
  fun x hx => back n x d (ht _ (List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma bounded (n x : ℕ) (hn : n ≤ 300) : hits n x := by
  apply back n x (300-n+1)
  rw [show n+(300-n+1) = 301 by omega]
  suffices ∀ y ∈ List.range 301, hits 301 y by
    apply this
    rw [List.mem_range, rumorSeq]
    exact (Nat.mod_lt _ (by omega)).trans_le (by omega)
  refine link _ 99 _ [0, 74, 82, 112, 136, 146, 170, 200, 202, 232, 256, 266, 320, 328, 336] (by decide +kernel) ?_
  refine link _ 200 _ [0, 8, 296, 306, 594] (by decide +kernel) ?_
  refine link _ 2400 _ [0, 602] (by decide +kernel) ?_
  refine link _ 3000 _ [0, 1266] (by decide +kernel) ?_
  refine link _ 3000 _ [0, 8056] (by decide +kernel) ?_
  refine link _ 3230 _ [0] (by decide +kernel) ?_
  simp only [List.mem_singleton]
  rintro _ rfl
  exact ⟨0, rfl⟩

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R3_H1_R1.H1 := by
  intro n x hn
  intros
  exact bounded n x hn
