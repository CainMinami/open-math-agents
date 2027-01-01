import OMAStatements.S_mo_23916_c2

namespace OMA.S_mo_23916_c2

private theorem binary_ok {α : Type} (mul : α → α → α) (f : ℕ → α)
    (h : ∀ i j, mul (f i) (f j) = f (i+j)) (n : ℕ) :
    binary (f 0) mul (f 1) n = f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [binary]
    split
    · subst n
      rfl
    · dsimp only
      rw [ih (n/2) (by omega)]
      split
      · rw [h]
        congr 1; omega
      · rw [h, h]
        congr 1; omega

private theorem fast_ok {m : ℕ} (x : ZMod m) (n : ℕ) : fast x n = x ^ n := by
  simpa only [fast, pow_zero, pow_one] using
    binary_ok (· * ·) (fun i => x ^ i) (fun i j => (pow_add x i j).symm) n

private theorem cap (m u v : ℕ) : min m (min m u * v) = min m (u * v) := by
  by_cases hu : u ≤ m
  · rw [min_eq_right hu]
  cases v with
  | zero => simp
  | succ v =>
    rw [min_eq_left (show m ≤ u by omega), Nat.mul_succ, Nat.mul_succ]
    omega

private theorem capped (m b c : ℕ) :
    binary (min m 1) (fun u v => min m (u*v)) (min m b) c = min m (b^c) := by
  have h : ∀ i j : ℕ, min m (min m (b^i) * min m (b^j)) = min m (b^(i+j)) := by
    intro i j
    rw [cap, Nat.mul_comm, cap, Nat.mul_comm, pow_add]
  simpa only [pow_zero, pow_one] using
    binary_ok (fun u v => min m (u*v)) (fun i => min m (b^i)) h c

private theorem cycleExists {m : ℕ} [NeZero m] (x : ZMod m) :
    ∃ d ∈ Finset.Icc 1 m, x^m * x^d = x^m := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (m+1) => x ^ k.val) (by rw [ZMod.card, Fintype.card_fin]; omega)
  suffices aux : ∀ u v : Fin (m+1), u < v → x^u.val = x^v.val →
      ∃ d ∈ Finset.Icc 1 m, x^m * x^d = x^m by
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux i j h he
    · exact aux j i h he.symm
  intro u v h e
  refine ⟨v.val-u.val, Finset.mem_Icc.mpr (by omega), ?_⟩
  calc
    _ = x ^ (m-u.val + v.val) := by rw [← pow_add]; congr 1; omega
    _ = x ^ m := by rw [pow_add, ← e, ← pow_add]; congr 1; omega

private theorem period_ok {m : ℕ} [NeZero m] (x : ZMod m) (hint : ℕ) :
    let d := period m x hint
    0 < d ∧ d ≤ m ∧ x^m * x^d = x^m := by
  simp only [period, fast_ok]
  split
  · assumption
  · let s := (Finset.Icc 1 m).filter fun d => x^m * x^d = x^m
    obtain ⟨k,hk,he⟩ := cycleExists x
    obtain ⟨i,hi,eq⟩ := s.exists_mem_eq_sup ⟨k, Finset.mem_filter.mpr ⟨hk,he⟩⟩ id
    rw [eq]
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_Icc.mp h1).1,(Finset.mem_Icc.mp h1).2,h2⟩

private theorem reducePow {m d : ℕ} (x : ZMod m) (hd : 0 < d)
    (he : x^m * x^d = x^m) (b c : ℕ) :
    smallExp m d b c < m+d ∧ x ^ smallExp m d b c = x ^ (b^c) := by
  simp only [smallExp, capped, fast_ok]
  split
  · have hb : b^c < m := by omega
    rw [min_eq_right hb.le]
    exact ⟨by omega,rfl⟩
  · have hb : m ≤ b^c := by omega
    rw [← Nat.cast_pow, ← Nat.cast_sub hb, ZMod.val_natCast]
    refine ⟨Nat.add_lt_add_left (Nat.mod_lt _ hd) _, ?_⟩
    have aux (k : ℕ) : x^m * x^(d*k) = x^m := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, he]
    have eq : b^c = m + d*((b^c-m)/d) + (b^c-m)%d := by
      have := Nat.mod_add_div (b^c-m) d
      omega
    conv => rhs; rw [eq, pow_add, pow_add, aux]
    rw [pow_add]

private theorem inner (b c : ℤ) (hc : c < 0 → b.natAbs = 1) :
    (b : ℚ)^c = ((b ^ c.natAbs : ℤ) : ℚ) := by
  rw [Int.cast_pow]
  by_cases h : c < 0
  · have eq : c = -(c.natAbs : ℤ) := by omega
    conv => lhs; rw [eq, zpow_neg, zpow_natCast, ← inv_pow]
    have hb := hc h
    have hinv : (b : ℚ)⁻¹ = (b : ℚ) := by
      rcases show b = 1 ∨ b = -1 by omega with h1 | h1 <;> rw [h1] <;> norm_num
    rw [hinv]
  · have eq : c = (c.natAbs : ℤ) := by omega
    conv => lhs; rw [eq, zpow_natCast]

private theorem signPow (b : ℤ) (n : ℕ) : b^n < 0 ↔ b < 0 ∧ Odd n := by
  constructor
  · intro h
    constructor
    · by_contra! hb
      exact (pow_nonneg hb n).not_gt h
    · by_contra hn
      exact ((Nat.not_odd_iff_even.mp hn).pow_nonneg b).not_gt h
  · exact fun h => h.2.pow_neg h.1

end OMA.S_mo_23916_c2

open OMA.S_mo_23916_c2

theorem OMA.solution : type_of% @OMA.S_mo_23916_c2.main := by
  intro m hm a b c hint hc hu
  obtain ⟨hd,hle,he⟩ := period_ok (base m a b c) hint
  obtain ⟨hs,hpow⟩ := reducePow _ hd he b.natAbs c.natAbs
  refine ⟨inner b c hc, hs.trans_le (by omega), ZMod.val_lt _, ?_⟩
  simp only [tower, ZMod.natCast_zmod_val, fast_ok, reduced, hpow, Int.natAbs_pow]
  unfold base
  by_cases hn : b ^ c.natAbs < 0
  · rw [if_pos hn, if_pos ((signPow b c.natAbs).mp hn), ← mul_pow, mul_comm,
      ZMod.mul_inv_of_unit _ (hu hn), one_pow]
  · rw [if_neg hn, if_neg (mt (signPow b c.natAbs).mpr hn)]
