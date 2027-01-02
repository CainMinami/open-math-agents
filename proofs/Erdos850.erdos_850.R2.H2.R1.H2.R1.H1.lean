import OMAReductions.R_Erdos850_erdos_850_R2_H2_R1_H2_R1

-- Source: https://www.erdosproblems.com/850
-- Credit: @AndyYuGit (R2), @walterreade (R2.H2.R1).
-- Interval split: https://github.com/lefttosolve2/open-math-agents/blob/be2249483d551f785c7b4c9a17d5faf48f3e7c33/reductions/Erdos850.erdos_850.R2.H2.R1.H2.R1.lean

-- The product of just these prime divisors already exceeds the whole interval.
private def ps : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,53,59,61,67,71,73,79,83,97,101,103,113,
   127,131,137,139,149,157,163,167,179,181,191,197,199,211,229,233,239,251,257,271,
   281,293,311,337,347,359,419,431,449,461,487,521,569,577,599]

private def hit (y : Nat) : List Nat :=
  ps.filter fun p => decide (p ∣ y * (y+1) * (y+2))

private def checkBlock (i : Nat) : Bool :=
  (List.range 61).all fun j => decide (610 < (hit (306 + (61*i+j))).prod)

private theorem block0 : checkBlock 0 = true := by decide +kernel
private theorem block1 : checkBlock 1 = true := by decide +kernel
private theorem block2 : checkBlock 2 = true := by decide +kernel
private theorem block3 : checkBlock 3 = true := by decide +kernel
private theorem block4 : checkBlock 4 = true := by decide +kernel

private theorem hitBound (y : Nat) (lo : 305 < y) (hi : y ≤ 610) :
    610 < (hit y).prod := by
  have cert : ([0,1,2,3,4] : List Nat).all checkBlock = true := by
    simp only [List.all_cons, block0, block1, block2, block3, block4,
      Bool.true_and, List.all_nil]
  let k := y-306
  have hk : k < 305 := by dsimp [k]; omega
  rw [← show List.range 5 = [0,1,2,3,4] by decide] at cert
  have row := List.all_eq_true.1 cert (k / 61) (List.mem_range.2 (by omega))
  unfold checkBlock at row
  have h := of_decide_eq_true (List.all_eq_true.1 row (k % 61) (List.mem_range.2 (by omega)))
  rw [Nat.div_add_mod k 61, show 306+k = y by dsimp [k]; omega] at h
  exact h

theorem OMA.solution : OMA.R_Erdos850_erdos_850_R2_H2_R1_H2_R1.H1 := by
  intro y lo hi _ hrad
  have hn : ps.Nodup := by decide +kernel
  have primes : (ps.all fun p => decide p.Prime) = true := by decide +kernel
  let a := y * (y+1) * (y+2)
  have hy : 0 < y := by omega
  have ha : a ≠ 0 := by unfold a; positivity
  have sub : (hit y).toFinset ⊆ a.primeFactors := by
    intro p hp
    unfold hit at hp
    obtain ⟨hmem, hd⟩ := List.mem_filter.1 (List.mem_toFinset.1 hp)
    exact Nat.mem_primeFactors.2
      ⟨of_decide_eq_true (List.all_eq_true.1 primes p hmem), of_decide_eq_true hd, ha⟩
  have nd : (hit y).Nodup := by
    unfold hit
    exact hn.filter _
  have dvd := Finset.prod_dvd_prod_of_subset _ _ id sub
  rw [List.prod_toFinset id nd, List.map_id] at dvd
  have pos : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have lower : (hit y).prod ≤ ∏ p ∈ a.primeFactors, p := Nat.le_of_dvd pos dvd
  change (∏ p ∈ a.primeFactors, p) + 5 ≤ y at hrad
  have := hitBound y lo hi
  omega
