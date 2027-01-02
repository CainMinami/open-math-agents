import OMAReductions.R_oeis_a078506_R1

-- Credit: @sashaMSU
-- The rectangle of multiplicities is suggested in @jwiedeman's note #892889
-- as cited by the parent reduction.
theorem OMA.solution : OMA.R_oeis_a078506_R1.H1 := by
  intro n
  let R := Fin (n/4+1) × Fin (n/6+1)
  let pack (x : R) : Nat.Partition n := {
    parts := Multiset.replicate x.1.val 2 + Multiset.replicate x.2.val 3 +
      Multiset.replicate (n - 2*x.1.val - 3*x.2.val) 1
    parts_pos := by
      intro i hi
      simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
      omega
    parts_sum := by
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      have h := x.1.isLt
      have g := x.2.isLt
      omega }
  have inj : Function.Injective pack := by
    intro x y he
    have eq (k : ℕ) := congrArg (fun p : Nat.Partition n => p.parts.count k) he
    apply Prod.ext <;> apply Fin.ext
    · simpa [pack, Multiset.count_replicate] using eq 2
    · simpa [pack, Multiset.count_replicate] using eq 3
  have bound := Fintype.card_le_of_injective pack inj
  simp only [R, Fintype.card_prod, Fintype.card_fin] at bound
  calc
    _ ≤ (4 * (n/4+1)) * (6 * (n/6+1)) := by rw [sq]; gcongr <;> omega
    _ = 24 * ((n/4+1)*(n/6+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound
