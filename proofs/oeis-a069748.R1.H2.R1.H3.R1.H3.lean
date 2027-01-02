import OMAReductions.R_oeis_a069748_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A069748 (Vladimir Shevelev's conjecture).
-- Credit: @Dugongue (statement), @strantalis and @AaronChapman (parent reductions).
-- The two-ended test traces to @i-kacba in desk note 645302.
-- Credit: @Genbox, reductions/oeis-a069748.R1.H2.R1.H3.R1.lean.
-- The digit extraction proof and interval comparison below adapt the
-- four-digit argument in block and main to five digits. The extra digit
-- rules out all 40 possible suffixes in the 899 branch.

open OMA.S_oeis_a069748

private def rev5 (x : ℕ) : ℕ :=
  x % 10 * 10000 + x / 10 % 10 * 1000 + x / 100 % 10 * 100 +
    x / 1000 % 10 * 10 + x / 10000 % 10

private lemma block5 (n m : ℕ) (hl : (Nat.digits 10 n).length = m + 5)
    (hp : IsPalindrome10 n) :
    rev5 (n % 100000) * 10 ^ m ≤ n ∧ n < (rev5 (n % 100000) + 1) * 10 ^ m := by
  have h := Nat.ofDigits_digits 10 n
  have hr := h
  unfold IsPalindrome10 at hp
  rw [← hp] at hr
  have hb : ∀ x ∈ Nat.digits 10 n, x < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  generalize Nat.digits 10 n = l at hl h hr hb
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ := l <;>
    simp only [List.length_cons, List.length_nil] at hl
  all_goals try omega
  simp only [List.forall_mem_cons] at hb
  obtain ⟨ha, hb, hc, hd, he, ht⟩ := hb
  have hlen : t.length = m := by omega
  have ht' := Nat.ofDigits_lt_base_pow_length (b := 10) (l := t.reverse)
    (by decide) (fun x hx => ht x (List.mem_reverse.mp hx))
  rw [List.length_reverse, hlen] at ht'
  simp only [Nat.ofDigits_cons] at h
  have hv : rev5 (n % 100000) = a * 10000 + b * 1000 + c * 100 + d * 10 + e := by
    unfold rev5
    omega
  simp only [Nat.ofDigits_reverse_cons, List.length_cons, hlen, pow_succ] at hr
  rw [hv]
  constructor <;> nlinarith only [hr, ht', Nat.zero_le (Nat.ofDigits 10 t.reverse)]

-- A common normalization by 10^(3*m) leaves a factor of 10^10 in
-- the two endpoints for the cube, since 3*(m+5) - 5 = 3*m + 10.
private lemma noOverlap899 : ∀ (i : Fin 4) (j : Fin 10),
    let p := 899 + 1000 * (6 + i.val) + 10000 * j.val
    rev5 p ^ 3 < (rev5 (p ^ 3 % 100000) + 1) * 10000000000 →
    rev5 (p ^ 3 % 100000) * 10000000000 < (rev5 p + 1) ^ 3 → False := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a069748_R1_H2_R1_H3_R1.H3 := by
  intro n d hn h899 h6 hl hc hp hq
  have hd := (Nat.lt_digits_length_iff (b := 10) (k := 6) (by decide) n).mpr hn
  let m := d - 4
  obtain ⟨a, b⟩ := block5 n m (by unfold m; omega) hp
  obtain ⟨c, e⟩ := block5 (n ^ 3) (3 * m + 10) (by unfold m; omega) hq
  rw [pow_add, mul_comm 3 m, pow_mul, show (10 : ℕ)^10 = 10000000000 by decide] at c e
  have u := lt_of_le_of_lt (Nat.pow_le_pow_left a 3) e
  have v := lt_of_le_of_lt c (Nat.pow_lt_pow_left b (by decide : 3 ≠ 0))
  rw [mul_pow, mul_comm ((10 ^ m) ^ 3), ← mul_assoc, Nat.pow_mod] at u v
  have hu := Nat.lt_of_mul_lt_mul_right u
  have hv := Nat.lt_of_mul_lt_mul_right v
  let i : Fin 4 := ⟨n / 1000 % 10 - 6, by omega⟩
  let j : Fin 10 := ⟨n / 10000 % 10, by omega⟩
  have he : 899 + 1000 * (6 + i.val) + 10000 * j.val = n % 100000 := by
    simp only [i, j]
    omega
  have h := noOverlap899 i j
  dsimp only at h
  rw [he] at h
  exact h hu hv
