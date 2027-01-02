import OMAStatements.S_oeis_a347684_c2

open OMA.S_oeis_a347684_c2

private lemma inv_spec {u v : ℕ} (hv : 2 ≤ v) (hc : u.Coprime v) :
    u * invMod u v ≡ 1 [MOD v] ∧ 0 < invMod u v ∧ invMod u v < v := by
  let : NeZero v := ⟨by omega⟩
  have he : u * invMod u v ≡ 1 [MOD v] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, invMod, ZMod.natCast_zmod_val, ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm v u, hc]
  refine ⟨he, ?_, ZMod.val_lt _⟩
  by_contra! h
  have hz : invMod u v = 0 := by omega
  unfold Nat.ModEq at he
  simp [hz, Nat.mod_eq_of_lt (show 1 < v by omega)] at he

private lemma formula {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hc : n.Coprime k) :
    (A347684 n k : ℤ) = 2 * k * redInv k n +
      (if 2 * invMod k n ≤ n then -1 else 1) := by
  let : NeZero n := ⟨by omega⟩
  rw [A347684, if_pos hc]
  by_cases h : k = 1
  · subst k
    have hu : invMod 1 n = 1 := by
      obtain ⟨he, _, hl⟩ := inv_spec hn hc.symm
      rw [one_mul] at he
      exact he.eq_of_lt_of_lt hl hn
    have hz : invMod n 1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ZMod.val_lt _))
    unfold redInv
    rw [hu, hz]
    simp [show 2 ≤ n from hn, show 1 ≤ n - 1 by omega]
  obtain ⟨ha, pa, la⟩ := inv_spec (show 2 ≤ k by omega) hc
  obtain ⟨hb, pb, lb⟩ := inv_spec hn hc.symm
  have hs : n * invMod n k + k * invMod k n ≡ 1 [MOD n*k] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    unfold Nat.ModEq at *
    constructor
    · rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, hb]
    · rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, ha]
  have al := Nat.mul_lt_mul_of_pos_left la (show 0 < n by omega)
  have bl := Nat.mul_lt_mul_of_pos_left lb (show 0 < k by omega)
  rw [Nat.mul_comm k n] at bl
  have ap := Nat.mul_le_mul_left n (show 1 ≤ invMod n k from pa)
  rw [mul_one] at ap
  have np : 1 < n*k := by nlinarith
  let s := n * invMod n k + k * invMod k n
  have hm : s % (n*k) = 1 := Eq.trans hs (Nat.mod_eq_of_lt np)
  have eq := Nat.mod_add_div s (n*k)
  rw [hm] at eq
  have hq : s / (n*k) = 1 := by
    by_contra hq
    rcases lt_or_gt_of_ne hq with hq | hq
    · rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hq), mul_zero] at eq
      unfold s at eq
      omega
    · have hg := Nat.mul_le_mul_left (n*k) (show 2 ≤ s / (n*k) by omega)
      change 1 + _ = n * invMod n k + k * invMod k n at eq
      omega
  rw [hq, mul_one] at eq
  unfold s at eq
  unfold redInv
  rw [Nat.cast_add, mul_assoc, ← Nat.cast_mul]
  split_ifs with ht
  · have ht' := Nat.mul_le_mul_left k ht
    have ha' : k - invMod n k ≤ invMod n k := by
      by_contra! hh
      have := Nat.mul_lt_mul_of_pos_left hh (show 0 < n by omega)
      rw [Nat.mul_sub] at this
      rw [mul_left_comm k 2, Nat.mul_comm k n] at ht'
      omega
    rw [min_eq_right ha', min_eq_left (show invMod k n ≤ n - invMod k n by omega),
      Nat.mul_sub]
    omega
  · have ht' := Nat.mul_le_mul_left k (show n + 1 ≤ 2 * invMod k n by omega)
    have ha' : invMod n k ≤ k - invMod n k := by
      by_contra! hh
      have := Nat.mul_lt_mul_of_pos_left hh (show 0 < n by omega)
      rw [Nat.mul_sub] at this
      rw [mul_add, mul_one, mul_left_comm k 2, Nat.mul_comm k n] at ht'
      omega
    rw [min_eq_left ha', min_eq_right (show n - invMod k n ≤ invMod k n by omega),
      Nat.mul_sub, Nat.mul_comm k n]
    omega

private lemma progression {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (j : ℕ) :
    (A347684 n (j*n+i) : ℤ) = A347684 n i + 2*n*j*
      (if n.Coprime i then (redInv i n : ℤ) else 0) := by
  have hp : n.Coprime (j*n+i) ↔ n.Coprime i := by
    rw [Nat.add_comm, Nat.coprime_add_mul_right_right]
  by_cases hc : n.Coprime i
  · have he : invMod (j*n+i) n = invMod i n := by
      unfold invMod
      simp
    have hr : redInv (j*n+i) n = redInv i n := by rw [redInv, he]; rfl
    rw [formula hn (by omega) (hp.mpr hc), formula hn hi hc, hr, he, if_pos hc]
    push_cast
    ring
  · simp [A347684, hp, hc]

theorem OMA.solution : type_of% @OMA.S_oeis_a347684_c2.main := by
  intro n j i hn hi _
  have h := progression hn hi 1
  rw [one_mul, Nat.cast_one, mul_one] at h
  rw [progression hn hi j, A347683, A347687, h, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ (by omega)]

