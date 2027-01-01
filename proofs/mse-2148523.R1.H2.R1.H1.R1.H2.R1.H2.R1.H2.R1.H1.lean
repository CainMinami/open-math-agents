import OMAReductions.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- The two-factor case of https://math.stackexchange.com/questions/2148523.
-- Habsieger, Explicit Bounds for the Diophantine Equation A!B! = C!,
-- arXiv:1903.08370, §5, reports a Maple search including this range.
-- Here the kernel checks an independent certificate using seven odd primes.
namespace Factorial2148523

def moduli : List ℕ := [2749, 3797, 3461, 3923, 2927, 2797, 2411]

lemma valid (p : ℕ) (hp : p ∈ moduli) : p.Prime ∧ p % 2 = 1 := by
  simp only [moduli, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

-- If x = y², then x^((p+1)/2) = y^(p+1) = y² modulo p, even if p divides y.
lemma square_test (y p : ℕ) (hp : p.Prime) (ho : p % 2 = 1) :
    (y ^ 2 % p) ^ ((p + 1) / 2) % p = y ^ 2 % p := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  rw [Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul,
      show 2 * ((p + 1) / 2) = p + 1 by omega, pow_succ, ZMod.pow_card, pow_two]

def obstruction (n : ℕ) : Bool :=
  moduli.any fun p =>
    let r := (4 * n.factorial + 1) % p
    r ^ ((p + 1) / 2) % p != r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma coverage : (List.range' 1201 1200).all obstruction = true := by
  decide +kernel

theorem no_product (n a : ℕ) (lo : 1200 < n) (hi : n ≤ 2400) :
    a * (a + 1) ≠ n.factorial := by
  intro he
  have hn : n ∈ List.range' 1201 1200 := List.mem_range'_1.mpr (by omega)
  have h := List.all_eq_true.mp coverage n hn
  obtain ⟨p, hp, bad⟩ := List.any_eq_true.mp h
  have ⟨prime, odd⟩ := valid p hp
  have eq : 4 * n.factorial + 1 = (2 * a + 1) ^ 2 := by rw [← he]; ring
  rw [eq] at bad
  exact (bne_iff_ne.mp bad) (square_test (2 * a + 1) p prime odd)

end Factorial2148523

theorem OMA.solution : OMA.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a lo hi _ _
  exact Factorial2148523.no_product n a lo hi
