import FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture
import Mathlib

/-
Reduction LanderParkinSelfridge.lander_parkin_selfridge.R3 of the Lander-Parkin-Selfridge
conjecture (1967).

Unconditionally proved inside `main`:
1. Symmetry normalization `n ≤ m` (swapping left and right sides if `m < n`).
2. Unconditional closure of `k ≤ 3` (using `n + m ≥ 2` and injectivity of `t ↦ t ^ 3`) and of
   `n = 1 ∧ m = 1` for all `k ≥ 1`, leaving `4 ≤ k`, `3 ≤ n + m`, and `n + m < k`.
3. Primitive (GCD-1) reduction by strong induction on `∑ i, x i`: every counterexample reduces
   to a primitive one where no prime `p` divides all `x i` and all `y j`.
4. Universal Fermat-prime modular balance: for every prime `p` with `(p - 1) ∣ k` and `m < p`,
   the count of `x i` coprime to `p` equals the count of `y j` coprime to `p`, and is at least 1
   (by primitivity).

Zero-overstrengthening split of the remaining reduced counterexample core (`4 ≤ k`, `1 ≤ n ≤ m`,
`3 ≤ n + m < k`, primitive, with universal Fermat-prime modular balance):
* `H1`: Fermat-Euler three-term theorem (`n = 1 ∧ m = 2 ∧ (3 ∣ k ∨ 4 ∣ k)`), covering all
  exponents divisible by `3` or `4` (including `k = 4, 6, 8, 9, 12, ...`).
* `H2`: Constant-side / uniform-power collapse (`(∀ i1 i2, x i1 = x i2) ∧ (∀ j1 j2, y j1 = y j2)`),
  i.e., `n * a ^ k = m * b ^ k` with `a ≠ b` (which forces `k ≤ 2 ^ k ≤ max n m < n + m`).
* `H3`: Open core (literal specialization of `lander_parkin_selfridge` with `n + m < k`).
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R3

open Finset

/-- Fermat-Euler three-term theorem: no positive integers satisfy `x 0 ^ k = y 0 ^ k + y 1 ^ k`
when `4 ≤ k` and `3 ∣ k ∨ 4 ∣ k`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (x : Fin 1 → ℕ) (y : Fin 2 → ℕ),
    4 ≤ k → (3 ∣ k ∨ 4 ∣ k) →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    ∑ i, x i ^ k ≠ ∑ j, y j ^ k

/-- Constant-side power-collapse theorem: if `x` and `y` are both constant (`n * a ^ k = m * b ^ k`
with `a ≠ b`), then `k ≤ n + m` (contradicting `n + m < k`). -/
def H2 : Prop :=
  ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
    4 ≤ k → 0 < n → n ≤ m → n + m < k →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    (∀ i1 i2, x i1 = x i2) → (∀ j1 j2, y j1 = y j2) →
    ∑ i, x i ^ k ≠ ∑ j, y j ^ k

/-- Open core of the Lander-Parkin-Selfridge conjecture (`4 ≤ k`, `1 ≤ n ≤ m`, `3 ≤ n + m < k`,
primitive, universal Fermat-prime modular balance, outside `H1` and `H2`). -/
def H3 : Prop :=
  ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
    4 ≤ k → 0 < n → n ≤ m → 3 ≤ n + m → n + m < k →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    (∀ p : ℕ, p.Prime → ¬ ((∀ i, p ∣ x i) ∧ (∀ j, p ∣ y j))) →
    (∀ p : ℕ, p.Prime → (p - 1) ∣ k → m < p →
      (Finset.univ.filter (fun i : Fin n => ¬ p ∣ x i)).card =
        (Finset.univ.filter (fun j : Fin m => ¬ p ∣ y j)).card ∧
      1 ≤ (Finset.univ.filter (fun i : Fin n => ¬ p ∣ x i)).card) →
    ¬ (n = 1 ∧ m = 2 ∧ (3 ∣ k ∨ 4 ∣ k)) →
    ¬ ((∀ i1 i2, x i1 = x i2) ∧ (∀ j1 j2, y j1 = y j2)) →
    ∑ i, x i ^ k ≠ ∑ j, y j ^ k

lemma exists_primitive_sol {k n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℕ) (y : Fin m → ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hxy : ∀ i j, x i ≠ y j)
    (hsum : ∑ i, x i ^ k = ∑ j, y j ^ k) :
    ∃ (x' : Fin n → ℕ) (y' : Fin m → ℕ),
      (∀ i, 0 < x' i) ∧ (∀ j, 0 < y' j) ∧ (∀ i j, x' i ≠ y' j) ∧
      (∑ i, x' i ^ k = ∑ j, y' j ^ k) ∧
      (∀ p : ℕ, p.Prime → ¬ ((∀ i, p ∣ x' i) ∧ (∀ j, p ∣ y' j))) := by
  suffices h : ∀ S : ℕ, ∀ (x : Fin n → ℕ) (y : Fin m → ℕ),
      (∑ i, x i = S) → (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      (∑ i, x i ^ k = ∑ j, y j ^ k) →
      ∃ (x' : Fin n → ℕ) (y' : Fin m → ℕ),
        (∀ i, 0 < x' i) ∧ (∀ j, 0 < y' j) ∧ (∀ i j, x' i ≠ y' j) ∧
        (∑ i, x' i ^ k = ∑ j, y' j ^ k) ∧
        (∀ p : ℕ, p.Prime → ¬ ((∀ i, p ∣ x' i) ∧ (∀ j, p ∣ y' j))) by
    exact h (∑ i, x i) x y rfl hx hy hxy hsum
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro x y hS hx hy hxy hsum
    by_cases hprim : ∀ p : ℕ, p.Prime → ¬ ((∀ i, p ∣ x i) ∧ (∀ j, p ∣ y j))
    · exact ⟨x, y, hx, hy, hxy, hsum, hprim⟩
    · have hex : ∃ p : ℕ, p.Prime ∧ (∀ i, p ∣ x i) ∧ (∀ j, p ∣ y j) := by
        by_contra hnone
        apply hprim
        intro p hp hdiv
        exact hnone ⟨p, hp, hdiv.1, hdiv.2⟩
      obtain ⟨p, hp, hpx, hpy⟩ := hex
      let x1 : Fin n → ℕ := fun i => x i / p
      let y1 : Fin m → ℕ := fun j => y j / p
      have hx1_mul : ∀ i, p * x1 i = x i := fun i => Nat.mul_div_cancel' (hpx i)
      have hy1_mul : ∀ j, p * y1 j = y j := fun j => Nat.mul_div_cancel' (hpy j)
      have hx1_pos : ∀ i, 0 < x1 i := by
        intro i
        by_contra h0
        have hze : x1 i = 0 := by omega
        have hm := hx1_mul i
        rw [hze, mul_zero] at hm
        have := hx i
        omega
      have hy1_pos : ∀ j, 0 < y1 j := by
        intro j
        by_contra h0
        have hze : y1 j = 0 := by omega
        have hm := hy1_mul j
        rw [hze, mul_zero] at hm
        have := hy j
        omega
      have hxy1 : ∀ i j, x1 i ≠ y1 j := by
        intro i j heq
        apply hxy i j
        rw [← hx1_mul i, ← hy1_mul j, heq]
      have hsum1 : ∑ i, x1 i ^ k = ∑ j, y1 j ^ k := by
        have hmul : p ^ k * ∑ i, x1 i ^ k = p ^ k * ∑ j, y1 j ^ k := by
          rw [Finset.mul_sum, Finset.mul_sum]
          have hL : ∑ i, p ^ k * x1 i ^ k = ∑ i, x i ^ k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_pow, hx1_mul i]
          have hR : ∑ j, p ^ k * y1 j ^ k = ∑ j, y j ^ k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_pow, hy1_mul j]
          rw [hL, hR, hsum]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul
      have hlt : ∑ i, x1 i < S := by
        have hS_eq : S = p * ∑ i, x1 i := by
          rw [← hS, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (hx1_mul i).symm
        have hsum_pos : 0 < ∑ i, x1 i := by
          have i0 : Fin n := ⟨0, hn⟩
          have hle := Finset.single_le_sum (f := x1) (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
          have := hx1_pos i0
          omega
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      exact ih (∑ i, x1 i) hlt x1 y1 rfl hx1_pos hy1_pos hxy1 hsum1

lemma pow_mod_prime_of_dvd {p k a : ℕ} (hp : p.Prime) (hk : 0 < k) (hpk : (p - 1) ∣ k) :
    (a ^ k : ZMod p) = if p ∣ a then 0 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpa : p ∣ a
  · rw [if_pos hpa]
    have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
    rw [ha0, zero_pow hk.ne']
  · rw [if_neg hpa]
    have ha0 : (a : ZMod p) ≠ 0 := fun h => hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
    obtain ⟨t, rfl⟩ := hpk
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one ha0, one_pow]

lemma fermat_prime_balance {k n m p : ℕ} (hk : 0 < k) (hnm : n ≤ m)
    (hp : p.Prime) (hpk : (p - 1) ∣ k) (hmp : m < p)
    (x : Fin n → ℕ) (y : Fin m → ℕ)
    (hsum : ∑ i, x i ^ k = ∑ j, y j ^ k)
    (hprim : ∀ q : ℕ, q.Prime → ¬ ((∀ i, q ∣ x i) ∧ (∀ j, q ∣ y j))) :
    (Finset.univ.filter (fun i : Fin n => ¬ p ∣ x i)).card =
      (Finset.univ.filter (fun j : Fin m => ¬ p ∣ y j)).card ∧
    1 ≤ (Finset.univ.filter (fun i : Fin n => ¬ p ∣ x i)).card := by
  let cx := (Finset.univ.filter (fun i : Fin n => ¬ p ∣ x i)).card
  let cy := (Finset.univ.filter (fun j : Fin m => ¬ p ∣ y j)).card
  have hcx_lt : cx < p := by
    have : cx ≤ n := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ¬ p ∣ x i)
      simpa using this
    omega
  have hcy_lt : cy < p := by
    have : cy ≤ m := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => ¬ p ∣ y j)
      simpa using this
    omega
  have hL : ((∑ i, x i ^ k : ℕ) : ZMod p) = (cx : ZMod p) := by
    rw [Nat.cast_sum]
    have hterm : ∑ i : Fin n, ((x i ^ k : ℕ) : ZMod p) =
        ∑ i : Fin n, if ¬ p ∣ x i then (1 : ZMod p) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, pow_mod_prime_of_dvd hp hk hpk]
      by_cases h : p ∣ x i <;> simp [h]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hR : ((∑ j, y j ^ k : ℕ) : ZMod p) = (cy : ZMod p) := by
    rw [Nat.cast_sum]
    have hterm : ∑ j : Fin m, ((y j ^ k : ℕ) : ZMod p) =
        ∑ j : Fin m, if ¬ p ∣ y j then (1 : ZMod p) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_pow, pow_mod_prime_of_dvd hp hk hpk]
      by_cases h : p ∣ y j <;> simp [h]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hz : (cx : ZMod p) = (cy : ZMod p) := by
    rw [← hL, ← hR, hsum]
  have hmod : cx % p = cy % p := (ZMod.natCast_eq_natCast_iff' cx cy p).mp hz
  have hceq : cx = cy := by
    rw [Nat.mod_eq_of_lt hcx_lt, Nat.mod_eq_of_lt hcy_lt] at hmod
    exact hmod
  have hcpos : 1 ≤ cx := by
    by_contra h0
    have hcx0 : cx = 0 := by omega
    have hcy0 : cy = 0 := by omega
    have hx_all : ∀ i : Fin n, p ∣ x i := by
      intro i
      by_contra hnd
      have hpos : 0 < cx := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩⟩
      omega
    have hy_all : ∀ j : Fin m, p ∣ y j := by
      intro j
      by_contra hnd
      have hpos : 0 < cy := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩⟩
      omega
    exact hprim p hp ⟨hx_all, hy_all⟩
  exact ⟨hceq, hcpos⟩

lemma reduced_case (h1 : H1) (h2 : H2) (h3 : H3)
    {k n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (x : Fin n → ℕ) (y : Fin m → ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hxy : ∀ i j, x i ≠ y j)
    (hsum : ∑ i, x i ^ k = ∑ j, y j ^ k) : k ≤ n + m := by
  by_contra hlt
  have hk_gt : n + m < k := by omega
  by_cases hk2 : k ≤ 2
  · omega
  · by_cases hnm2 : n + m = 2
    · have hn1 : n = 1 := by omega
      have hm1 : m = 1 := by omega
      subst hn1; subst hm1
      have h0 : x 0 ^ k = y 0 ^ k := by simpa using hsum
      have heq : x 0 = y 0 := Nat.pow_left_injective (by omega : k ≠ 0) h0
      exact hxy 0 0 heq
    · have hnm3 : 3 ≤ n + m := by omega
      have hk4 : 4 ≤ k := by omega
      obtain ⟨x', y', hx', hy', hxy', hsum', hprim⟩ :=
        exists_primitive_sol hn (by omega) x y hx hy hxy hsum
      by_cases h1c : n = 1 ∧ m = 2 ∧ (3 ∣ k ∨ 4 ∣ k)
      · rcases h1c with ⟨rfl, rfl, hd⟩
        exact h1 k x' y' hk4 hd hx' hy' hxy' hsum'
      · by_cases h2c : (∀ i1 i2, x' i1 = x' i2) ∧ (∀ j1 j2, y' j1 = y' j2)
        · exact h2 k n m x' y' hk4 hn hnm hk_gt hx' hy' hxy' h2c.1 h2c.2 hsum'
        · have hbal : ∀ p : ℕ, p.Prime → (p - 1) ∣ k → m < p →
              (Finset.univ.filter (fun i : Fin n => ¬ p ∣ x' i)).card =
                (Finset.univ.filter (fun j : Fin m => ¬ p ∣ y' j)).card ∧
              1 ≤ (Finset.univ.filter (fun i : Fin n => ¬ p ∣ x' i)).card :=
            fun p hp hpk hmp => fermat_prime_balance (by omega) hnm hp hpk hmp x' y' hsum' hprim
          exact h3 k n m x' y' hk4 hn hnm hnm3 hk_gt hx' hy' hxy' hprim hbal h1c h2c hsum'

theorem main : H1 → H2 → H3 → type_of% @LanderParkinSelfridge.lander_parkin_selfridge := by
  intro h1 h2 h3 k n m x y hn hm hx hy hxy hsum
  rcases le_total n m with hnm | hmn
  · exact reduced_case h1 h2 h3 hn hnm x y hx hy hxy hsum
  · have h := reduced_case h1 h2 h3 hm hmn y x hy hx (fun j i => (hxy i j).symm) hsum.symm
    omega

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R3
