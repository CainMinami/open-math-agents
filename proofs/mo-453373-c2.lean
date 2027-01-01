import OMAStatements.S_mo_453373_c2

open OMA.S_mo_453373_c2

namespace PeriodProof

variable {b d : ℕ} {f : ℕ → ℕ}

private theorem bound (hf : ∀ i, f i + 1 < b) (n k : ℕ) :
    block b f n k + 1 ≤ b ^ k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, pow_succ']
    have h := Nat.mul_le_mul_left b ih
    rw [Nat.mul_add, Nat.mul_one] at h
    have := hf (n + k)
    omega

private theorem strictBound (hf : ∀ i, f i + 1 < b)
    (hd : 0 < d) (n : ℕ) : block b f n d < b ^ d - 1 := by
  cases d with
  | zero => omega
  | succ k =>
    rw [block, pow_succ']
    have h := Nat.mul_le_mul_left b (bound hf n k)
    rw [Nat.mul_add, Nat.mul_one] at h
    have := hf (n + k)
    omega

private theorem headDigit (b : ℕ) (f : ℕ → ℕ) (n k : ℕ) :
    block b f n (k+1) = f n * b ^ k + block b f (n+1) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, ih, block, pow_succ, show n + (k+1) = n+1+k by omega]
    ring

private theorem rotate (hb : 1 < b) (hp : ∀ i, f (i+d) = f i) (n : ℕ) :
    block b f n d * b = block b f (n+1) d + f n * (b ^ d - 1) := by
  have h := headDigit b f n d
  rw [block, hp] at h
  have ht : b ^ d - 1 + 1 = b ^ d := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  rw [← ht, mul_add, mul_one] at h
  rw [mul_comm (block _ _ _ _) b]
  omega

private theorem shift (hb : 1 < b) (hp : ∀ i, f (i+d) = f i) (n r : ℕ) :
    block b f n d * b ^ r ≡ block b f (n+r) d [MOD b ^ d - 1] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
    apply (ih.mul_right b).trans
    rw [rotate hb hp]
    simp [Nat.ModEq]

private theorem reduce (m w x : ℕ) (hm : 0 < m) :
    w * x ≡ w [MOD m] ↔ x ≡ 1 [MOD m / Nat.gcd m w] := by
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_div_gcd (c := w) hm (by simpa using h)
  · intro h
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right m w
    have he := h.mul_left' (Nat.gcd m w)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m w), mul_one] at he
    rw [hk, mul_right_comm]
    exact he.mul_right k

private theorem criterion (hb : 1 < b) (hf : ∀ i, f i + 1 < b)
    (hd : 0 < d) (hp : ∀ i, f (i+d) = f i) (r : ℕ) :
    (∀ i, f (i+r) = f i) ↔
      block b f 0 d * b ^ r ≡ block b f 0 d [MOD b ^ d - 1] := by
  constructor
  · intro h
    have hw : ∀ k, block b f (0+r) k = block b f 0 k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [block, block, ih, show 0+r+k = 0+k+r by omega, h]
    exact (shift hb hp 0 r).trans (by rw [hw d])
  · intro h
    have he : ∀ i, block b f (i+r) d = block b f i d := by
      intro i
      have hc := (shift hb hp 0 (r+i)).symm
      rw [zero_add, add_comm r i, pow_add, mul_left_comm] at hc
      have ht := h.mul_left (b ^ i)
      have hi := shift hb hp 0 i
      rw [zero_add, mul_comm (block _ _ _ _) _] at hi
      exact (hc.trans (ht.trans hi)).eq_of_lt_of_lt
        (strictBound hf hd _) (strictBound hf hd _)
    intro i
    have h1 := rotate hb hp (i+r)
    rw [he i, show i+r+1 = i+1+r by omega, he (i+1), rotate hb hp i] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (strictBound hf hd 0))
      (Nat.add_left_cancel h1.symm)

end PeriodProof

open PeriodProof

theorem OMA.solution : type_of% @OMA.S_mo_453373_c2.main := by
  intro a p q hp hq
  constructor
  · intro ha
    have hd : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hb : 1 < q + 1 := Nat.succ_lt_succ hq.pos
    have hf : ∀ i, residue a p q i + 1 < q + 1 :=
      fun i => Nat.succ_lt_succ (Nat.mod_lt _ hq.pos)
    have hc : a.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => ha (Nat.mod_eq_zero_of_dvd h))).symm
    have ht : ∀ i, residue a p q (i + (p - 1)) = residue a p q i := by
      intro i
      have h := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).mul_left (a ^ i)
      rw [mul_one, ← pow_add] at h
      exact congrArg (fun x : ℕ => x % q) (show a ^ (i + (p-1)) % p = a ^ i % p from h)
    have hm := Nat.zero_lt_of_lt (strictBound hf hd 0)
    have spec : ∀ r, (∀ i, residue a p q (i+r) = residue a p q i) ↔ period a p q ∣ r := by
      intro r
      rw [criterion hb hf hd ht, reduce _ _ _ hm, period, orderOf_dvd_iff_pow_eq_one,
        ← Nat.cast_pow]
      have h := ZMod.natCast_eq_natCast_iff ((q+1)^r) 1 (denominator a p q)
      rw [Nat.cast_one] at h
      exact h.symm
    exact ⟨Nat.pos_of_dvd_of_pos ((spec _).mp ht) hd, spec⟩
  · intro ha
    constructor
    · simp only [residue, pow_zero, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hq.one_lt]
    · intro i
      simp [residue, pow_succ, Nat.mul_mod _ a p, ha]
