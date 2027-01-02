import OMAReductions.R_OeisA103151_conjecture_R1_H1_R1_H2_R1
import Mathlib

private def T (n : ℕ) : Bool :=
  1 < n && (List.range 41).all fun d => d < 2 || n < d * d || n % d != 0

private theorem P {n : ℕ} (h : T n = true) (hn : n < 1681) : n.Prime := by
  simp only [T, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1, fun d h2 hs hd => ?_⟩
  have := Nat.le_sqrt.1 hs
  have := h.2 d (by nlinarith)
  have := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem C : ∀ m < 402, 100 < m → m % 2 = 1 → m % 3 ≠ 0 → T m = true ∨
    (List.range 98).any (fun r => r != 2 && T r && (T (3 * m - 2 * r) || T ((3 * m - r) / 2))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro m _ _ _ hp _ h
  obtain ⟨r, hm, hh⟩ := List.any_eq_true.1 <|
    (C m (by omega) (by omega) (by omega) (by omega)).resolve_left fun t => hp (P t (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hh
  obtain ⟨⟨h2, hr⟩, hh⟩ := hh
  rw [List.mem_range] at hm
  have := h r (by omega) (P hr (by omega)) h2
  rcases hh with t | t
  · exact (this.1 (P t (by omega))).elim
  · exact (this.2 (P t (by omega))).elim
