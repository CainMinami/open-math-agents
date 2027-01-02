import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2
-- Miller (1976) Euler totient phi(a*b) = (a-1)*(b-1) computation hardness for balanced
-- prime products implies balanced prime-product inversion hardness.

/-!
# Balanced-prime Euler totient computation hardness to prime-product inversion hardness

For distinct primes `a, b` and any bitstring `out_bs`, if `out := operands out_bs`
satisfies `out.1 * out.2 = a * b`, then `out.1 ≥ 2` and `out.2 ≥ 2` (since
`out_bs.length / 2 = 0` would give `out.1 * out.2 = 1 < 4 ≤ a * b`). By unique prime
factorization, `{out.1, out.2} = {a, b}`, so `(out.1 - 1) * (out.2 - 1) = (a - 1) * (b - 1)`.
Thus any polynomial-time inverter for balanced prime products yields a polynomial-time
algorithm computing Euler's totient `φ(a * b) = (a - 1) * (b - 1)` with no greater
failure rate.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R2

open Turing BitstringEncoding

private lemma mul_eq_prime_mul {a b u v : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (h : u * v = a * b) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hdvd : a ∣ u * v := ⟨b, h⟩
  rcases ha.dvd_mul.mp hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hkv : k * v = b := by
      have h1 : a * (k * v) = a * b := by
        calc a * (k * v) = (a * k) * v := by ring
          _ = u * v := by rw [← hk]
          _ = a * b := h
      exact Nat.eq_of_mul_eq_mul_left ha.pos h1
    have hk_eq : k = 1 := by
      rcases hb.eq_one_or_self_of_dvd k ⟨v, hkv.symm⟩ with hk1 | hkb
      · exact hk1
      · exfalso
        have hv1 : v = 1 := by
          have h1 : b * v = b * 1 := by rw [hkb] at hkv; rw [hkv, mul_one]
          exact Nat.eq_of_mul_eq_mul_left hb.pos h1
        omega
    left; exact ⟨by rw [hk, hk_eq, mul_one], by rw [hk_eq, one_mul] at hkv; exact hkv⟩
  · have hku : u * k = b := by
      have h1 : a * (u * k) = a * b := by
        calc a * (u * k) = u * (a * k) := by ring
          _ = u * v := by rw [← hk]
          _ = a * b := h
      exact Nat.eq_of_mul_eq_mul_left ha.pos h1
    have hk_eq : k = 1 := by
      rcases hb.eq_one_or_self_of_dvd k ⟨u, by rw [mul_comm]; exact hku.symm⟩ with hk1 | hkb
      · exact hk1
      · exfalso
        have hu1 : u = 1 := by
          have h1 : b * u = b * 1 := by rw [hkb] at hku; rw [mul_comm, hku, mul_one]
          exact Nat.eq_of_mul_eq_mul_left hb.pos h1
        omega
    right; exact ⟨by rw [hk_eq, mul_one] at hku; exact hku, by rw [hk, hk_eq, mul_one]⟩

/-- Conditional on distinct balanced primes, no polynomial-time algorithm computes
Euler's totient `(a - 1) * (b - 1)` on more than `1 - 1 / n^c` of trials. -/
def H1 : Prop :=
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  let f := fun (bs : List Bool) =>
    let (a,b) := operands bs
    bitEncode (List.replicate bs.length false) ++ false :: bitEncode (bitEncode (a*b)) ++ [false]
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let valLE : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ c : ℕ, ∀ (phiAlg : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id phiAlg) →
    ∃ N : ℕ, ∀ n ≥ N,
      (@Finset.filter ((Fin n → Bool) × (Fin (coins.eval n) → Bool)) (fun z =>
        let bs := List.ofFn z.1
        let a := (operands bs).1
        let b := (operands bs).2
        a.Prime ∧ b.Prime ∧ a ≠ b)
        (fun _ => Classical.propDecidable _) Finset.univ).card ≤
      n^c * (@Finset.filter ((Fin n → Bool) × (Fin (coins.eval n) → Bool)) (fun z =>
        let bs := List.ofFn z.1
        let a := (operands bs).1
        let b := (operands bs).2
        let y := f bs
        a.Prime ∧ b.Prime ∧ a ≠ b ∧ valLE (phiAlg (n,y,List.ofFn z.2)) ≠ (a - 1) * (b - 1))
        (fun _ => Classical.propDecidable _) Finset.univ).card

/-- Post-processing a balanced prime-product inverter `invert` by computing
`encodeNat ((out.1 - 1) * (out.2 - 1))` preserves polynomial-time TM2 computability. -/
def H2 : Prop :=
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (invert : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    Nonempty (TM2ComputableInPolyTime enc id (fun p =>
      let out := operands (invert p)
      Computability.encodeNat ((out.1 - 1) * (out.2 - 1))))

private lemma valLE_encodePosNum (n : PosNum) :
    (Computability.encodePosNum n).foldr (fun b acc => 2 * acc + cond b 1 0) 0 = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    change 2 * (Computability.encodePosNum n).foldr (fun b acc => 2 * acc + cond b 1 0) 0 + 0 = _
    rw [ih, PosNum.cast_bit0]; omega
  | bit1 n ih =>
    change 2 * (Computability.encodePosNum n).foldr (fun b acc => 2 * acc + cond b 1 0) 0 + 1 = _
    rw [ih, PosNum.cast_bit1]; omega

private lemma valLE_encodeNat (n : ℕ) :
    (Computability.encodeNat n).foldr (fun b acc => 2 * acc + cond b 1 0) 0 = n := by
  unfold Computability.encodeNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hn : (n : Num) with
  | zero =>
    rw [hn] at hcast
    have h0 : n = 0 := by simpa using hcast.symm
    subst h0; rfl
  | pos p =>
    simp only [Computability.encodeNum]
    rw [valLE_encodePosNum]
    rw [hn] at hcast
    simpa using hcast

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨c, hPhi⟩ hWrap
  refine ⟨c, fun invert coins hInv => ?_⟩
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  let phiAlg : ℕ × List Bool × List Bool → List Bool := fun p =>
    let out := operands (invert p)
    Computability.encodeNat ((out.1 - 1) * (out.2 - 1))
  obtain ⟨N, hN⟩ := hPhi phiAlg coins (hWrap invert hInv)
  refine ⟨N, fun n hn => (hN n hn).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  obtain ⟨hmem, ha, hb, hne, hmiss⟩ := hz
  refine ⟨hmem, ha, hb, hne, ?_⟩
  intro hprod
  apply hmiss
  dsimp only [phiAlg]
  rw [valLE_encodeNat]
  set out_bs := invert (n,
    bitEncode (List.replicate (List.ofFn z.1).length false) ++
      false :: bitEncode (bitEncode ((operands (List.ofFn z.1)).1 * (operands (List.ofFn z.1)).2)) ++ [false],
    List.ofFn z.2)
  set out := operands out_bs
  change out.1 * out.2 = (operands (List.ofFn z.1)).1 * (operands (List.ofFn z.1)).2 at hprod
  have hge2 : 2 ≤ out.1 ∧ 2 ≤ out.2 := by
    by_cases hm0 : out_bs.length / 2 = 0
    · exfalso
      have h1 : out.1 = 1 := by simp [out, operands, hm0, value]
      have h2 : out.2 = 1 := by simp [out, operands, hm0, value]
      rw [h1, h2] at hprod
      have ha2 : 2 ≤ (operands (List.ofFn z.1)).1 := ha.two_le
      have hb2 : 2 ≤ (operands (List.ofFn z.1)).2 := hb.two_le
      nlinarith
    · have hpow : 2 ≤ 2 ^ (out_bs.length / 2) := by
        have : 1 ≤ out_bs.length / 2 := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (out_bs.length / 2) := Nat.pow_le_pow_right (by norm_num) this
      exact ⟨by dsimp only [out, operands]; omega, by dsimp only [out, operands]; omega⟩
  rcases mul_eq_prime_mul ha hb hge2.1 hge2.2 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R2
