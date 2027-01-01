import OMAStatements.S_oeis_a089574_c2

open Finset OMA.S_oeis_a089574_c2
namespace Fourth

private theorem heads (d l : ℕ) (f : List ℕ → ℕ) :
    ∑ w ∈ words d (l+1), f w =
      ∑ x ∈ range (d+1), ∑ w ∈ words d l, f (x :: w) := by
  rw [words, sum_biUnion]
  · refine sum_congr rfl fun x _ => sum_image ?_
    intro a _ b _ h
    exact (List.cons.inj h).2
  · intro x _ y _ h
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨a, _, rfl⟩ := mem_image.mp hw
    obtain ⟨b, _, e⟩ := mem_image.mp hw'
    exact h (List.cons.inj e).1.symm

private def B (d l r : ℕ) :=
  ∑ w ∈ words d l, if w.sum = r then 1 else 0

private def E (d l r : ℕ) :=
  ∑ w ∈ words d l, if w.sum = d + r ∧ d ∈ w then 1 else 0

private theorem bounded (d l r : ℕ) :
    B d (l+1) r = ∑ x ∈ range (min d r + 1), B d l (r-x) := by
  unfold B
  rw [heads]
  trans ∑ x ∈ range (min d r + 1), ∑ w ∈ words d l,
    if (x :: w).sum = r then 1 else 0
  · symm
    apply sum_subset (range_mono (by omega))
    intro x hx h
    simp only [mem_range] at hx h
    apply sum_eq_zero
    intro w _
    rw [List.sum_cons, if_neg (by omega)]
  · apply sum_congr rfl
    intro x hx
    simp only [mem_range] at hx
    apply sum_congr rfl
    intro w _
    simp only [List.sum_cons, show x + w.sum = r ↔ w.sum = r - x by omega]

/- A leading maximum leaves a bounded word of sum r. Otherwise the tail
still has to contain d, so the leading entry cannot exceed r. -/
private theorem exactMax (d l r : ℕ) :
    E d (l+1) r = (∑ x ∈ range (min d (r+1)), E d l (r-x)) + B d l r := by
  unfold E B
  rw [heads, sum_range_succ]
  congr 1
  · trans ∑ x ∈ range (min d (r+1)), ∑ w ∈ words d l,
      if (x :: w).sum = d + r ∧ d ∈ x :: w then 1 else 0
    · symm
      apply sum_subset (range_mono (by omega))
      intro x hx h
      simp only [mem_range] at hx h
      apply sum_eq_zero
      intro w _
      rw [if_neg]
      simp only [List.sum_cons, List.mem_cons]
      rintro ⟨he, he'⟩
      have hw : d ∈ w := he'.resolve_left (by omega)
      have := List.single_le_sum (fun a _ => Nat.zero_le a) d hw
      omega
    · apply sum_congr rfl
      intro x hx
      simp only [mem_range] at hx
      apply sum_congr rfl
      intro w _
      simp only [List.sum_cons, List.mem_cons, show d ≠ x by omega, false_or,
        show x + w.sum = d + r ↔ w.sum = d + (r-x) by omega]
  · simp

/- The eight counts for residual sums 0 through 3 close under both recurrences.
Once d ≥ 4 all the minima in the recurrences are independent of d. -/
private theorem table0 (l : ℕ) :
    B 0 l 3 = 0 ∧ E 0 l 3 = 0 := by
  induction l with
  | zero =>
    simp only [B, E, words, sum_singleton]
    simp
  | succ l ih =>
    rw [bounded, exactMax]
    norm_num [sum_range_succ, ih.1]

private theorem table1 (l : ℕ) :
    B 1 l 0 = 1 ∧
    B 1 l 1 = l ∧
    B 1 l 2 = l.choose 2 ∧
    B 1 l 3 = l.choose 3 ∧
    E 1 l 0 = l ∧
    E 1 l 1 = l.choose 2 ∧
    E 1 l 2 = l.choose 3 ∧
    E 1 l 3 = l.choose 4 := by
  induction l with
  | zero =>
    simp only [B, E, words, sum_singleton]
    simp
  | succ l ih =>
    obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3⟩ := ih
    simp only [bounded, exactMax]
    norm_num [sum_range_succ, b0, b1, b2, b3, e0, e1, e2, e3,
      Nat.choose_succ_succ]
    omega

private theorem table2 (l : ℕ) :
    B 2 l 0 = 1 ∧
    B 2 l 1 = l ∧
    B 2 l 2 = l + l.choose 2 ∧
    B 2 l 3 = 2*l.choose 2 + l.choose 3 ∧
    E 2 l 0 = l ∧
    E 2 l 1 = 2*l.choose 2 ∧
    E 2 l 2 = l.choose 2 + 3*l.choose 3 ∧
    E 2 l 3 = 3*l.choose 3 + 4*l.choose 4 := by
  induction l with
  | zero =>
    simp only [B, E, words, sum_singleton]
    simp
  | succ l ih =>
    obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3⟩ := ih
    simp only [bounded, exactMax]
    norm_num [sum_range_succ, b0, b1, b2, b3, e0, e1, e2, e3,
      Nat.choose_succ_succ]
    omega

private theorem table3 (l : ℕ) :
    B 3 l 0 = 1 ∧
    B 3 l 1 = l ∧
    B 3 l 2 = l + l.choose 2 ∧
    B 3 l 3 = l + 2*l.choose 2 + l.choose 3 ∧
    E 3 l 0 = l ∧
    E 3 l 1 = 2*l.choose 2 ∧
    E 3 l 2 = 2*l.choose 2 + 3*l.choose 3 ∧
    E 3 l 3 = l.choose 2 + 6*l.choose 3 + 4*l.choose 4 := by
  induction l with
  | zero =>
    simp only [B, E, words, sum_singleton]
    simp
  | succ l ih =>
    obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3⟩ := ih
    simp only [bounded, exactMax]
    norm_num [sum_range_succ, b0, b1, b2, b3, e0, e1, e2, e3,
      Nat.choose_succ_succ]
    omega

private theorem table4 (d : ℕ) (hd : 4 ≤ d) (l : ℕ) :
    B d l 0 = 1 ∧
    B d l 1 = l ∧
    B d l 2 = l + l.choose 2 ∧
    B d l 3 = l + 2*l.choose 2 + l.choose 3 ∧
    E d l 0 = l ∧
    E d l 1 = 2*l.choose 2 ∧
    E d l 2 = 2*l.choose 2 + 3*l.choose 3 ∧
    E d l 3 = 2*l.choose 2 + 6*l.choose 3 + 4*l.choose 4 := by
  induction l with
  | zero =>
    simp only [B, E, words, sum_singleton]
    simp
  | succ l ih =>
    obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3⟩ := ih
    simp only [bounded, exactMax,
      min_eq_right (show 0 ≤ d by omega),
      min_eq_right (show 1 ≤ d by omega),
      min_eq_right (show 2 ≤ d by omega),
      min_eq_right (show 3 ≤ d by omega),
      min_eq_right (show 4 ≤ d by omega)]
    norm_num [sum_range_succ, b0, b1, b2, b3, e0, e1, e2, e3,
      Nat.choose_succ_succ]
    omega


private def F (l : ℕ) := 2*l.choose 2 + 6*l.choose 3 + 4*l.choose 4

private theorem total (n : ℕ) :
    ∑ l ∈ range n, F l = 2*n.choose 3 + 6*n.choose 4 + 4*n.choose 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold F
    norm_num [Nat.choose_succ_succ]
    omega

private theorem large (m : ℕ) :
    ∑ i ∈ range (m+2), E (4+i) (m+5-(4+i)) 3 =
      2*(m+2).choose 3 + 6*(m+2).choose 4 + 4*(m+2).choose 5 := by
  rw [← total, ← sum_range_reflect F (m+2)]
  apply sum_congr rfl
  intro i _
  rw [show m+5-(4+i) = m+2-1-i by omega]
  exact (table4 (4+i) (by omega) _).2.2.2.2.2.2.2

end Fourth

open Fourth

theorem OMA.solution : type_of% @OMA.S_oeis_a089574_c2.main := by
  intro m
  have h : diagonal (m+5) =
      ∑ d ∈ range (4+(m+2)), E d (m+5-d) 3 := by
    unfold diagonal
    rw [show m+5+1 = 4+(m+2) by omega]
    simp [E]
  rw [h, sum_range_add, large]
  have h0 := (table0 (m+5)).2
  have h1 := (table1 (m+4)).2.2.2.2.2.2.2
  have h2 := (table2 (m+3)).2.2.2.2.2.2.2
  have h3 := (table3 (m+2)).2.2.2.2.2.2.2
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [show m+5-0 = m+5 by omega, show m+5-1 = m+4 by omega,
      show m+5-2 = m+3 by omega, show m+5-3 = m+2 by omega,
      h0, h1, h2, h3]
  norm_num [P, Nat.choose_succ_succ]
  omega

