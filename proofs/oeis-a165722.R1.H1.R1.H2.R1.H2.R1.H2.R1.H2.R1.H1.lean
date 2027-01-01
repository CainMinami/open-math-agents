import OMAReductions.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Split into two equal decimal blocks at each level, down to four digits.
private def ds (x : ℕ) := (Nat.digits 10 x).sum

private lemma first (x : ℕ) : ds x = x % 10 + ds (x/10) := by
  by_cases h : x = 0
  · simp [h,ds]
  · simp only [ds, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private lemma splitAtPow (k x : ℕ) :
    ds x = ds (x % 10^k) + ds (x / 10^k) := by
  induction k generalizing x with
  | zero => simp [ds, Nat.mod_one]
  | succ k ih =>
    rw [pow_succ', first x, first (x % _), Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, ih (x/10), add_assoc]

private def block : ℕ → ℕ → ℕ
  | 0 => fun x => Nat.add (Nat.mod x 10)
      (Nat.add (Nat.mod (Nat.div x 10) 10) (Nat.add (Nat.mod (Nat.div x 100) 10) (Nat.div x 1000)))
  | j+1 => fun x =>
    let b := 10^(4*2^j)
    Nat.add (block j (Nat.mod x b)) (block j (Nat.div x b))

private lemma correct (j x : ℕ) (h : x < 10^(4*2^j)) : ds x = block j x := by
  induction j generalizing x with
  | zero =>
    change x < 10000 at h
    rw [block, first x, first (x/10), first (x/10/10), first (x/10/10/10),
      show x/10/10/10/10 = 0 by omega, show ds 0 = 0 by simp [ds]]
    rw [add_zero, Nat.mod_eq_of_lt (show x/10/10/10 < 10 by omega)]
    simp only [Nat.div_div_eq_div_mul]
    rfl
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_two, pow_add] at h
    rw [block, splitAtPow (4*2^j), ih _ (Nat.mod_lt _ (by positivity)),
      ih _ (Nat.div_lt_of_lt_mul h)]
    rfl

private def good (k : ℕ) : Prop :=
  block 10 (16^k % 10^(3*k/10)) ≤ 3*k/2

private instance (k : ℕ) : Decidable (good k) := by unfold good; infer_instance

private def Slice (s n : ℕ) : Prop := ∀ i : Fin n, good (s+i.val)

private lemma pair {s : ℕ} (a b : ℕ) (u : Slice s a) (v : Slice (s+a) b) :
    Slice s (a+b) := by
  intro i
  by_cases h : i.val < a
  · exact u ⟨i.val, h⟩
  · have t := v ⟨i.val-a, by omega⟩
    change good (s+a+(i.val-a)) at t
    rwa [show s+a+(i.val-a) = s+i.val by omega] at t

set_option maxHeartbeats 32000000 in
private lemma part6001 : Slice 6001 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part6251 : Slice 6251 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part6501 : Slice 6501 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part6751 : Slice 6751 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part7001 : Slice 7001 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part7251 : Slice 7251 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part7501 : Slice 7501 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part7751 : Slice 7751 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part8001 : Slice 8001 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part8251 : Slice 8251 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part8501 : Slice 8501 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part8751 : Slice 8751 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part9001 : Slice 9001 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part9251 : Slice 9251 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part9501 : Slice 9501 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part9751 : Slice 9751 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part10001 : Slice 10001 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part10251 : Slice 10251 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part10501 : Slice 10501 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part10751 : Slice 10751 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part11001 : Slice 11001 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part11251 : Slice 11251 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part11501 : Slice 11501 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxHeartbeats 32000000 in
private lemma part11751 : Slice 11751 250 :=
  (pair 100 150 (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 50 100 (by unfold Slice; decide +kernel)
    (pair 50 50 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

private lemma complete : Slice 6001 6000 :=
  (pair 3000 3000 (pair 1500 1500 (pair 750 750 (pair 250 500 part6001
    (pair 250 250 part6251
    part6501))
    (pair 250 500 part6751
    (pair 250 250 part7001
    part7251)))
    (pair 750 750 (pair 250 500 part7501
    (pair 250 250 part7751
    part8001))
    (pair 250 500 part8251
    (pair 250 250 part8501
    part8751))))
    (pair 1500 1500 (pair 750 750 (pair 250 500 part9001
    (pair 250 250 part9251
    part9501))
    (pair 250 500 part9751
    (pair 250 250 part10001
    part10251)))
    (pair 750 750 (pair 250 500 part10501
    (pair 250 250 part10751
    part11001))
    (pair 250 500 part11251
    (pair 250 250 part11501
    part11751)))))

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  have t := complete ⟨k-6001, by omega⟩
  change good (6001+(k-6001)) at t
  rw [show 6001+(k-6001) = k by omega] at t
  change ds _ ≤ _
  rw [correct 10 _ (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact t

