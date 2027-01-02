import OMAStatements.S_oeis_a359217_c2
open OMA.S_oeis_a359217_c2

private def pos (s k : ℤ) : Point :=
  if k = 0 then (2*s-2, 0)
  else if k ≤ 2*s then (2*s-k, k)
  else if k ≤ 4*s then (2*s-k, 4*s-k)
  else if k ≤ 6*s then (k-6*s, 4*s-k)
  else (k-6*s, k-8*s)

set_option maxHeartbeats 2000000 in
private theorem step (s k : ℤ) (hs : 0 < s) (hk : 0 ≤ k) (hl : k < 8*s) :
    move (move (pos s k)) = pos s (k+1) ∧ (move (pos s k)).2 = (pos s k).2 := by
  unfold pos
  split_ifs <;> try omega
  all_goals
    simp only [move]
    split_ifs <;> simp_all only [Prod.mk.injEq, and_true] <;> omega

private def base (r : ℕ) := 8*r*(r+1)

private theorem spiralSegment (r : ℕ) (h : walk (base r) = (2*(r : ℤ), 0))
    (k : ℕ) (hk : k ≤ 8*(r+1)) :
    walk (base r + 2*k) = pos (r+1) k := by
  induction k with
  | zero => simp [h, pos]; ring
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, walk, walk, ih (by omega), Nat.cast_succ]
    exact (step _ _ (by omega) (by omega) (by omega)).1

private theorem start (r : ℕ) : walk (base r) = (2*(r : ℤ), 0) := by
  induction r with
  | zero => simp [base, walk]
  | succ r ih =>
    rw [show base (r+1) = base r + 2*(8*(r+1)) by unfold base; ring,
      spiralSegment r ih _ le_rfl]
    push_cast
    unfold pos
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private theorem bounds (n r : ℕ) (hr : r = ringIndex n) :
    base r ≤ n ∧ n < base (r+1) := by
  unfold ringIndex at hr
  have hp : 1 ≤ Nat.sqrt (8*(n/16)+1) := Nat.le_sqrt.mpr (by omega)
  have h₁ : (2*r+1)*(2*r+1) ≤ 8*(n/16)+1 := Nat.le_sqrt.mp (by omega)
  have h₂ : 8*(n/16)+1 < (2*r+3)*(2*r+3) := Nat.sqrt_lt.mp (by omega)
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (r+1)
  unfold base
  constructor
  · nlinarith [show 16*(n/16) ≤ n by omega]
  · have : n/16 < m := by nlinarith
    nlinarith [show n < 16*m by omega]

private theorem gate (u d : ℤ) (hu : 0 ≤ u) (hd : 0 < d) (hl : u < 2*d) :
    u/d = if u < d then 0 else 1 := by
  have h (i : ℤ) : u/d < i ↔ u < i*d := Int.ediv_lt_iff_lt_mul hd
  have a := h 0
  have b := h 1
  have c := h 2
  simp only [zero_mul, one_mul] at a b
  split <;> omega

private theorem ordinate (r t : ℕ) (ht : t < 16*(r+1)) :
    (walk (base r + t)).2 = (pos (r+1) (↑(t/2 : ℕ))).2 := by
  have h := spiralSegment r (start r) (t/2) (by omega)
  rcases show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega with he | ho
  · exact (congrArg Prod.snd ((congrArg (fun i => walk (base r + i)) he).trans h))
  · conv => lhs; rw [ho, ← Nat.add_assoc, walk, h]
    exact (step _ _ (by omega) (by omega) (by omega)).2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a359217_c2.main := by
  intro n
  let r := ringIndex n
  obtain ⟨h₁,h₂⟩ := bounds n r rfl
  rw [show base (r+1) = base r + 16*(r+1) by unfold base; ring] at h₂
  have h := ordinate r (n-base r) (by omega)
  rw [Nat.add_sub_of_le h₁] at h
  rw [h]
  unfold claimed
  dsimp only

  have hb : (base r : ℤ) = 8*(r : ℤ)*(r+1) := by simp [base]
  rw [show 8*(ringIndex n : ℤ)*(↑(ringIndex n)+1) = (base r : ℤ) from hb.symm]
  rw [gate ((n : ℤ) - ↑(base r) + 12*((r : ℤ)+1)-1) (16*((r : ℤ)+1)) (by omega) (by omega) (by omega),
      gate ((n : ℤ) - ↑(base r) + 8*((r : ℤ)+1)-1) (16*((r : ℤ)+1)) (by omega) (by omega) (by omega),
      gate ((n : ℤ) - ↑(base r) + 4*((r : ℤ)+1)-1) (16*((r : ℤ)+1)) (by omega) (by omega) (by omega)]
  unfold pos
  split_ifs <;> omega

