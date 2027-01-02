import OMAReductions.R_oeis_a094405_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a094405_R2_H1_R1.H1 := by
  intro s h N t x hn ht hx small
  let r := fun i => s i % i
  let q := fun i => s i / i
  have div (i : ℕ) : r i + i*q i = s i := Nat.mod_add_div _ _
  have localStep (j : ℕ) (hj : j < t) :
      q (x+j+1) = q (x+j) ∧ r (x+j+1) + q (x+j) = 2*r (x+j) := by
    let i := x+j
    have u : q i < N ∧ r i < N := small j hj.le
    have v : q (i+1) < N ∧ r (i+1) < N := small (j+1) hj
    have inc : s (i+1) = s i + r i := h i (by unfold i; omega)
    have big : 2*N ≤ i := by unfold i; omega
    have relation : r (i+1)+(i+1)*q (i+1)+q i = (i+1)*q i + 2*r i := by
      rw [div,inc,← div i]
      ring
    have eq : q (i+1) = q i := by
      rcases lt_trichotomy (q (i+1)) (q i) with a|a|a
      · have low := Nat.mul_le_mul_left (i+1) (show q (i+1)+1 ≤ q i from a)
        rw [mul_add,mul_one] at low
        omega
      · exact a
      · have low := Nat.mul_le_mul_left (i+1) (show q i+1 ≤ q (i+1) from a)
        rw [mul_add,mul_one] at low
        omega
    rw [eq] at relation
    exact ⟨eq,show r (i+1)+q i=2*r i by omega⟩
  have start : r x = q x := by
    by_contra ne
    have growth (j : ℕ) (hj : j ≤ t) :
        r (x+j)+2^j ≤ q (x+j) ∨ q (x+j)+2^j ≤ r (x+j) := by
      induction j with
      | zero => rw [pow_zero,Nat.add_zero]; omega
      | succ j ih =>
        have prev := ih (by omega)
        obtain ⟨eq,twice⟩ := localStep j hj
        rw [pow_succ,← Nat.add_assoc]
        omega
    have endBound : q (x+t) < N ∧ r (x+t) < N := small t le_rfl
    have endGrowth := growth t le_rfl
    omega
  have size : q x < N := (small 0 (by omega)).1
  have fixed (i : ℕ) (hi : x ≤ i) : q i = q x ∧ r i = q x := by
    induction i,hi using Nat.le_induction with
    | base => exact ⟨rfl,start⟩
    | succ i hi ih =>
      have inc : s (i+1) = s i + r i := h i (by omega)
      rw [← div i,ih.1,ih.2] at inc
      have form : s (i+1) = q x + (i+1)*q x := by rw [inc]; ring
      have lt : q x < i+1 := by omega
      constructor
      · change s (i+1)/(i+1) = q x
        rw [form,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt lt,zero_add]
      · change s (i+1)%(i+1) = q x
        rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  exact fun i hi => (fixed i hi).1

