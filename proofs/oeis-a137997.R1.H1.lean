import OMAReductions.R_oeis_a137997_R1

-- Step oeis-a137997.R1.H1: hypothesis H1 of reduction oeis-a137997.R1
-- Credit: @huurou

namespace TriangularSieve

/- 合成数の第mビットは、2以上300以下の真の約数のいずれかで検出できる。
   各dについて0とdを除いた倍数に印を付け、1にも印を付ける。
   90441以下の範囲で残った印を三角数の分だけずらし、論理和で表現可能性を調べる。
   表や各整数の分解を入力せず、被覆の等式をカーネル自身で判定する。 -/

private def stripe (d : ℕ) : ℕ :=
  (2 ^ (d * (90441 / d + 1)) - 1) / (2 ^ d - 1)

private def multiples : ℕ → ℕ
  | 0 => 2
  | i+1 => multiples i ||| (stripe (i+2) ^^^ 2 ^ (i+2) ^^^ 1)

private def candidates : ℕ := (2 ^ 90442 - 1) ^^^ multiples 299

private def cover : ℕ → ℕ
  | 0 => 0
  | k+1 => cover k ||| (candidates <<< (k * (k + 1) / 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem cover_eq :
    ((cover 425 &&& (2 ^ 90442 - 1)) ||| 2 ^ 216) = 2 ^ 90442 - 1 := by
  decide +kernel

-- Credit: @BAIPIAOKER
-- Source: https://lefttosolve.com/r/192513#proofs/oeis-a247225.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @Falcury
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9784f8bc32bba7afa8bf15948855bd933f46be96/proofs/oeis-a247225.R1.H2.R2.H2.R1.H2.R1.H1.lean
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/917f6ce8b2186d7667975ee47bbad426d4ae8b65/proofs/oeis-a247225.R1.H2.R2.H2.R1.H1.lean#L30-L240
-- 等比数列の補題はA247225のgeom_bitsとstripe_iffを利用し、上限を本問に合わせた。
private theorem geom_bits {p : ℕ} (hp : 0 < p) (n m : ℕ) (hm : m < p*n) :
    (∑ j ∈ Finset.range n, ((2:ℕ)^p)^j).testBit m = true ↔ p ∣ m := by
  induction n generalizing m with
  | zero => simp at hm
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _
      (Nat.one_lt_pow hp.ne' (by decide : 1 < (2:ℕ)))]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hd
        by_contra h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
        omega
    · rw [Nat.mul_succ] at hm
      rw [ih (m-p) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl p)]

private theorem stripe_iff {p m : ℕ} (hp : 0 < p) (hm : m ≤ 90441) :
    (stripe p).testBit m = true ↔ p ∣ m := by
  have h : 1 < (2:ℕ)^p := Nat.one_lt_pow hp.ne' (by decide)
  rw [stripe, Nat.pow_mul, ← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]
  apply geom_bits hp
  have d := Nat.mod_add_div 90441 p
  have r := Nat.mod_lt 90441 hp
  rw [Nat.mul_succ]
  omega

-- 2からi+1までの約数が存在すれば、その値自身と0を除いた印が立つ。
private theorem sift {m : ℕ} (hm : m ≤ 90441) (i : ℕ)
    (h : (multiples i).testBit m = false) :
    m ≠ 1 ∧ ∀ d : ℕ, 2 ≤ d → d ≤ i+1 → d < m → ¬ d ∣ m := by
  induction i with
  | zero =>
    constructor
    · rintro rfl
      change true = false at h
      contradiction
    · intro d hd hu
      omega
  | succ i ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_false_iff] at h
    obtain ⟨h1, prev⟩ := ih h.1
    refine ⟨h1, ?_⟩
    intro d hd hu hlt hdvd
    by_cases e : d = i+2
    · have last := h.2
      rw [← e, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow,
        (stripe_iff (by omega : 0 < d) hm).mpr hdvd,
        decide_eq_false (by omega : ¬ d = m)] at last
      have h0 : (1:ℕ).testBit m = false := by
        rw [← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
        omega
      rw [h0, Bool.xor_false, Bool.xor_false] at last
      contradiction
    · exact prev d hd (by omega) hlt hdvd

private theorem xor_mask {m width sieve : ℕ} (hm : m < width)
    (h : ((2 ^ width - 1) ^^^ sieve).testBit m = true) : sieve.testBit m = false := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hm,
    Bool.true_xor, Bool.not_eq_true'] at h
  exact h

set_option maxRecDepth 4096 in
private theorem candidate_ok {m : ℕ} (hm : m ≤ 90441)
    (h : candidates.testBit m = true) : m = 0 ∨ m.Prime := by
  unfold candidates at h
  have none : (multiples 299).testBit m = false :=
    xor_mask (width := 90442) (sieve := multiples 299) (by omega) h
  obtain ⟨hne, noDiv⟩ := sift hm 299 none
  clear h none
  by_cases hz : m = 0
  · exact .inl hz
  right
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hle
  have hs : m.sqrt < 301 := Nat.sqrt_lt.mpr (by omega)
  exact noDiv d hd (by omega) (hle.trans_lt (Nat.sqrt_lt_self (by omega)))

private theorem cover_ok {n : ℕ} (hn : n ≤ 90441) (count : ℕ)
    (h : (cover count).testBit n = true) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ n = p + k * (k + 1) / 2 := by
  induction count with
  | zero => simp [cover] at h
  | succ k ih =>
    rw [cover, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨n - k * (k + 1) / 2, k, candidate_ok ((Nat.sub_le _ _).trans hn) h.2,
        (Nat.sub_add_cancel h.1).symm⟩

private theorem covered {n width exception bits : ℕ} (hn : n < width) (hne : n ≠ exception)
    (he : ((bits &&& (2 ^ width - 1)) ||| 2 ^ exception) = 2 ^ width - 1) :
    bits.testBit n = true := by
  have h : ((bits &&& (2 ^ width - 1)) ||| 2 ^ exception).testBit n =
      (2 ^ width - 1).testBit n := congrArg (fun x : ℕ => x.testBit n) he
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true hn, decide_eq_false (Ne.symm hne),
    Bool.and_true, Bool.or_false] at h
  exact h

end TriangularSieve

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a137997_R1.H1 := by
  intro n _ hn hne
  exact TriangularSieve.cover_ok hn 425
    (TriangularSieve.covered (width := 90442) (exception := 216)
      (bits := TriangularSieve.cover 425) (by omega) hne TriangularSieve.cover_eq)
