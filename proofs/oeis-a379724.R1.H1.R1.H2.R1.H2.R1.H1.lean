import OMAReductions.R_oeis_a379724_R1_H1_R1_H2_R1_H2_R1

/-!
# Step H1: the range `302 < k ≤ 604`

The kernel computes `σ k` for every `k` in the range and finds `σ k ≠ 2k - 1` except at
`k = 512 = 2 ^ 9`, where the conclusion holds directly.
-/

namespace A379724Step

def allAt (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => f i && allAt f n (i+1)

def Seg (f : ℕ → Bool) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → f i = true

theorem cert {f : ℕ → Bool} {n lo : ℕ} (h : allAt f n lo = true) : Seg f lo (lo+n) := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [allAt, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases e : i = lo
    · subst e; exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem join {f : ℕ → Bool} {lo mid hi : ℕ} (L : Seg f lo mid) (R : Seg f mid hi) :
    Seg f lo hi := by
  intro i l h
  by_cases m : i < mid
  · exact L i l m
  · exact R i (by omega) h

def tst (k : ℕ) : Bool := k == 512 || decide (OMA.S_oeis_a379724.sigma k ≠ 2 * k - 1)

set_option maxRecDepth 100000 in
theorem c0 : Seg tst 303 323 := cert (n := 20) (lo := 303) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c1 : Seg tst 323 343 := cert (n := 20) (lo := 323) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c2 : Seg tst 343 363 := cert (n := 20) (lo := 343) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c3 : Seg tst 363 383 := cert (n := 20) (lo := 363) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c4 : Seg tst 383 403 := cert (n := 20) (lo := 383) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c5 : Seg tst 403 423 := cert (n := 20) (lo := 403) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c6 : Seg tst 423 443 := cert (n := 20) (lo := 423) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c7 : Seg tst 443 463 := cert (n := 20) (lo := 443) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c8 : Seg tst 463 483 := cert (n := 20) (lo := 463) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c9 : Seg tst 483 503 := cert (n := 20) (lo := 483) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c10 : Seg tst 503 523 := cert (n := 20) (lo := 503) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c11 : Seg tst 523 543 := cert (n := 20) (lo := 523) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c12 : Seg tst 543 563 := cert (n := 20) (lo := 543) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c13 : Seg tst 563 583 := cert (n := 20) (lo := 563) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c14 : Seg tst 583 603 := cert (n := 20) (lo := 583) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem c15 : Seg tst 603 605 := cert (n := 2) (lo := 603) (by decide +kernel)

theorem tst_all : Seg tst 303 605 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join c0 c1) c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13) c14) c15)

end A379724Step

open A379724Step in
theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a379724_R1_H1_R1_H2_R1_H2_R1.H1
  intro k h1 h2 _ hs
  by_cases e : k = 512
  · exact ⟨9, by subst e; norm_num⟩
  · exfalso
    have ht := tst_all k (by omega) (by omega)
    simp only [tst, Bool.or_eq_true, beq_iff_eq, e, false_or, decide_eq_true_eq] at ht
    exact ht hs
