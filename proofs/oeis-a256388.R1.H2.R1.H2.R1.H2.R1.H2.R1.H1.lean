import OMAReductions.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Two witnesses per residue. Each 23-bit record gives p and one
prime divisor on either side. The cofactors may equal the divisors. -/
namespace TwoWitnesses

open ArithmeticFunction OMA.S_oeis_a256388

private def test (x : ℕ) : Bool :=
  if x ≤ 256 then decide x.Prime else x.gcd (Nat.factorial 256) == 1

private lemma correct {x : ℕ} (h : x < 65536) : test x = true ↔ x.Prime := by
  unfold test
  split
  · simp
  rw [beq_iff_eq]
  constructor
  · intro eq
    by_contra bad
    have le := Nat.minFac_sq_le_self (by omega : 0 < x) bad
    have b : x.minFac ≤ 256 := by
      by_contra! big
      exact (not_lt_of_ge (Nat.pow_le_pow_left big.le 2)) (le.trans_lt h)
    have pr := Nat.minFac_prime (by omega : x ≠ 1)
    have dv := Nat.dvd_gcd (Nat.minFac_dvd x) (pr.dvd_factorial.mpr b)
    rw [eq] at dv
    exact pr.ne_one (Nat.dvd_one.mp dv)
  · intro pr
    exact pr.coprime_iff_not_dvd.mpr (fun d => by have := pr.dvd_factorial.mp d; omega)

private def prime (x : ℕ) := decide (x < 65536) && test x

private lemma isPrime {x : ℕ} (h : prime x = true) : x.Prime := by
  simp only [prime,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (correct h.1).mp h.2

private def pair (x d : ℕ) :=
  prime d && prime (x/d) && decide (d*(x/d) = x)

private lemma two {x d : ℕ} (h : pair x d = true) : cardFactors x = 2 := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := isPrime h.1.1
  have b := isPrime h.1.2
  exact h.2 ▸ (show cardFactors (d*(x/d)) = 2 by
    rw [cardFactors_mul a.ne_zero b.ne_zero,cardFactors_apply_prime a,cardFactors_apply_prime b])

private def record (i : ℕ) := 0xb0d40ae1a691c34ca28697df15718e2a931c354ae8695c315408a1a6b2c54d2e8a97cb0d2b8a1a4b0c559e2869dcd2d59ba3a6b0c54b228695d10d20961a3b1c551a28e97df0d288e1a4b0c74ae9868ecb153bbe2a590c54823868b450d20862a331cb54a58a95c31d2f8e1a39743446586874715209a2a2d14350e986a0431d19a21a0b1cb4ee58e9643150e9a1a090c545a38687451d34962a651c34668867f510d11ae19f334543a98a82450cfb8e19eb0c546628679c7151c8e29f37c33d668677d70d058a19f33454d268a79cd0d1c9a19eb0c53be38673c72d289a39f33433ee58674c50ce7ba19c97c541688a73c314f9a219d34c339e5866dc72d118e29eb0c53922866ec50cf3ae19b11473d698a77cd0ce6ba19af1433e658673c714f39629d30c536298668c314d19619992c7416e8e7f431ce78629a52c334a986635d2d04ba29cf0c536e38661530ccc8e197b1473e668a64470cc88a197f2c32f68865d451cd78e29997433d66866ed30cd8ae196f2c739a88a72510cb38a195b0c72fe3865d4d1ce7a639c114334628659c50cba86295b1472de58a58510cbfae19613432f618e59d31cc69a397f >>> (23*i)

private def valid (n v : ℕ) :=
  let p := v % 2048
  prime p && decide (n < p) && pair (p-n) ((v >>> 11)%64) && pair (p+n) ((v >>> 17)%64)

private lemma mem {n v : ℕ} (h : valid n v = true) : v%2048 ∈ primesFor n := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨isPrime h.1.1.1,h.1.1.2,two h.1.2,two h.2⟩

private def row (i : ℕ) :=
  let n := 306+4*i
  let a := record (2*i)
  let b := record (2*i+1)
  valid n a && valid n b && decide (a%2048 < b%2048)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private lemma cert : ∀ i : Fin 75, row i.val = true := by decide +kernel

end TwoWitnesses

open TwoWitnesses

theorem OMA.solution : OMA.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi rem _ one
  let i : Fin 75 := ⟨(n-306)/4,by omega⟩
  have e : 306+4*i.val = n := by dsimp [i]; omega
  have h := cert i
  simp only [row,e,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨p,hp⟩ := Set.ncard_eq_one.mp one
  have a := mem h.1.1
  have b := mem h.1.2
  rw [hp,Set.mem_singleton_iff] at a b
  exact h.2.ne (a.trans b.symm)

