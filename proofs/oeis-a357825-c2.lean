import OMAStatements.S_oeis_a357825_c2
import Mathlib

/-!
Proof of the completing edition of oeis-a357825.

Conjunct 1 is the parent's theorem (Bala's supercongruence), proved by the parent's Lean proof on
upstream, copied below unchanged apart from the statement namespace, the visibility keyword dropped
from its helper lemmas, and its last lemma renamed bala_thm. The parent proof's own summary follows.
New part: a path of length x + 1 ending at y is a path of length x ending at y - 1 or y + 1 with one
more step, when y >= 0, so the path counts satisfy the Maple recursion b; the tuples with common end
point (n, n - 2j) are the functions from the n indices into the paths ending there, (b n (n-2j))^n of
them, and different j give disjoint sets of tuples.
-/

/-!
# A357825: `a(2*p-1) == 1 (mod p^3)` for every prime `p >= 5` (conjecture of Peter Bala, Mar 20 2023)

`a(n) = Sum_{j=0..floor(n/2)} b(n, n-2*j)^n`, where `b(x,y)` counts the semi-Dyck paths from `(0,0)`
to `(x,y)`.

Proof. Put `n = 2*p - 1` and work in `R = ZMod (p^3)`, where `P = p` satisfies `P^3 = 0`.

* L0 (ballot numbers). By induction on `x`: `b x x = 1` and
  `b x (x - 2*(j+1)) + C(x,j) = C(x,j+1)` for `2*(j+1) <= x + 1`. Hence
  `a(n) = 1 + Sum_{k < p-1} (C(n,k+1) - C(n,k))^n`.
* L1, L2. With `x_k = 1/(k+1)`, `H k = Sum_{i<k} x_i`, `Hq k = Sum_{i<k} x_i^2` and
  `G k = Prod_{i<k} (1 - 2*P*x_i)`: `G k = 1 - 2*P*H k + 2*P^2*((H k)^2 - Hq k)`, and
  `C(n,k) = (-1)^k * G k` in `R` for `k < p` (from `C(n,k+1)*(k+1) = C(n,k)*(n-k)`).
* L3. `C(n,k+1) - C(n,k) = 2*(-1)^(k+1) * e_k` with `e_k = G k * (1 - P*x_k) = 1 + P*w_k`.
* L4. `(1 + P*w)^(2p-1) = 1 - P*w + P^2*(w^2 + 2*w)`, from `(1 + P*w)^p = 1 + P^2*w` and the inverse
  `1 - P*w + P^2*w^2`. So
  `e_k^n = 1 + P*(2*H k + x_k) + P^2*((H k)^2 + (H (k+1))^2 + 2*Hq k - 2*(2*H k + x_k))`.
* L5 (telescoping). `Sum_{k<m} (-1)^(k+1) * (e_k^n - 1)
  = (-1)^m * (P*H m + P^2*((H m)^2 + Hq m - 2*H m)) - P^2 * Q m`, `Q m = Sum_{k<m} (-1)^(k+1)*x_k^2`.
* L6. `P^2 * Hq (p-1) = 0`: modulo `p` the sum of the inverse squares of the nonzero residues is
  the sum of their squares, which vanishes because `2 < p - 1`.
* L7. `P * H (p-1) = 0` (Wolstenholme): pairing `j` with `p - j` gives
  `2*P*H (p-1) = -P^2 * Hq (p-1)`.
* L8. `P^2 * Q (p-1) = 0`: the pairing `j <-> p - j` changes the sign.

Since `p - 1` is even, `Sum_{k<p-1} (-1)^(k+1) = 0`, and the signed sum of the `e_k^n` vanishes in `R`;
therefore `a(n) = 1 + 2^n * 0 = 1` in `ZMod (p^3)`.
-/

namespace A357825

open Finset OMA.S_oeis_a357825_c2

/-! ## L0: the ballot formula for the path counts -/

lemma b_eq_zero (x : ℕ) (y : ℤ) (h : (x : ℤ) < y ∨ y < 0) : b x y = 0 := by
  cases x <;> simp only [b] <;> split_ifs <;> first | rfl | omega

lemma b_ballot (x : ℕ) :
    b x (x : ℤ) = 1 ∧
      ∀ j : ℕ, 2 * (j + 1) ≤ x + 1 →
        b x ((x : ℤ) - 2 * ((j : ℤ) + 1)) + x.choose j = x.choose (j + 1) := by
  induction x with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [b]; simp
    · intro j hj
      omega
  | succ x ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [b, if_neg (by push_cast; omega)]
      have h1 : ((x + 1 : ℕ) : ℤ) - 1 = (x : ℤ) := by push_cast; ring
      rw [h1, ihA, b_eq_zero _ _ (Or.inl (by push_cast; omega))]
    · intro j hj
      by_cases hb : 2 * (j + 1) = x + 2
      · rw [b_eq_zero _ _ (Or.inr (by push_cast; omega)), zero_add]
        have hx : x + 1 = 2 * j + 1 := by omega
        rw [hx]
        exact (Nat.choose_symm_half j).symm
      · have hle : 2 * (j + 1) ≤ x + 1 := by omega
        rw [b, if_neg (by push_cast; omega)]
        have e1 : ((x + 1 : ℕ) : ℤ) - 2 * ((j : ℤ) + 1) - 1 = (x : ℤ) - 2 * ((j : ℤ) + 1) := by
          push_cast; ring
        rw [e1]
        have hB1 := ihB j hle
        cases j with
        | zero =>
          have e2 : ((x + 1 : ℕ) : ℤ) - 2 * (((0 : ℕ) : ℤ) + 1) + 1 = (x : ℤ) := by
            push_cast; ring
          rw [e2, ihA]
          simp only [Nat.choose_zero_right, zero_add, Nat.choose_one_right] at hB1 ⊢
          omega
        | succ j' =>
          have e2 : ((x + 1 : ℕ) : ℤ) - 2 * (((j' + 1 : ℕ) : ℤ) + 1) + 1 =
              (x : ℤ) - 2 * ((j' : ℤ) + 1) := by
            push_cast; ring
          rw [e2]
          have hB2 := ihB j' (by omega)
          have p1 : (x + 1).choose (j' + 1) = x.choose j' + x.choose (j' + 1) :=
            Nat.choose_succ_succ x j'
          have p2 : (x + 1).choose (j' + 1 + 1) = x.choose (j' + 1) + x.choose (j' + 1 + 1) :=
            Nat.choose_succ_succ x (j' + 1)
          omega

lemma a_eq (n : ℕ) :
    a n = 1 + ∑ k ∈ range (n / 2), ((n.choose (k + 1) : ℤ) - (n.choose k : ℤ)) ^ n := by
  unfold a
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp [(b_ballot n).1]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hB := (b_ballot n).2 k (by omega)
    have h1 : (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * ((k : ℤ) + 1) := by
      push_cast; ring
    rw [h1]
    have hBz : ((b n ((n : ℤ) - 2 * ((k : ℤ) + 1)) : ℕ) : ℤ) + (n.choose k : ℤ) =
        (n.choose (k + 1) : ℤ) := by
      exact_mod_cast hB
    rw [← hBz]
    ring

/-! ## Algebra in a commutative ring with `P ^ 3 = 0` -/

section alg

variable {R : Type*} [CommRing R]

def Hs (x : ℕ → R) (k : ℕ) : R := ∑ i ∈ range k, x i

def Hq (x : ℕ → R) (k : ℕ) : R := ∑ i ∈ range k, x i ^ 2

def Gs (P : R) (x : ℕ → R) (k : ℕ) : R := ∏ i ∈ range k, (1 - 2 * P * x i)

def Qs (x : ℕ → R) (k : ℕ) : R := ∑ i ∈ range k, (-1) ^ (i + 1) * x i ^ 2

lemma Hs_succ (x : ℕ → R) (k : ℕ) : Hs x (k + 1) = Hs x k + x k := by
  unfold Hs; rw [sum_range_succ]

lemma Hq_succ (x : ℕ → R) (k : ℕ) : Hq x (k + 1) = Hq x k + x k ^ 2 := by
  unfold Hq; rw [sum_range_succ]

lemma Gs_succ (P : R) (x : ℕ → R) (k : ℕ) :
    Gs P x (k + 1) = Gs P x k * (1 - 2 * P * x k) := by
  unfold Gs; rw [prod_range_succ]

lemma Qs_succ (x : ℕ → R) (k : ℕ) :
    Qs x (k + 1) = Qs x k + (-1) ^ (k + 1) * x k ^ 2 := by
  unfold Qs; rw [sum_range_succ]

/-- L1 -/
lemma Gs_eq (P : R) (h3 : P ^ 3 = 0) (x : ℕ → R) (k : ℕ) :
    Gs P x k = 1 - 2 * P * Hs x k + 2 * P ^ 2 * (Hs x k ^ 2 - Hq x k) := by
  induction k with
  | zero => simp [Gs, Hs, Hq]
  | succ k ih =>
    rw [Gs_succ, ih, Hs_succ, Hq_succ]
    linear_combination (-4 * x k * (Hs x k ^ 2 - Hq x k)) * h3

lemma one_add_pow_of_cube (y : R) (hy : y ^ 3 = 0) (m : ℕ) :
    (1 + y) ^ m = 1 + (m : R) * y + (m.choose 2 : R) * y ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [pow_succ, ih, hc, Nat.choose_one_right]
    push_cast
    linear_combination (m.choose 2 : R) * hy

lemma pow_p {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (P w : R) (hpP : (p : R) = P)
    (h3 : P ^ 3 = 0) : (1 + P * w) ^ p = 1 + P ^ 2 * w := by
  have hy : (P * w) ^ 3 = 0 := by rw [mul_pow, h3, zero_mul]
  rw [one_add_pow_of_cube _ hy p]
  obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := 2) (by norm_num) hp2
  rw [hc]
  push_cast
  rw [hpP]
  linear_combination (c : R) * w ^ 2 * h3

/-- L4 -/
lemma pow_two_p_sub_one {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (P w : R)
    (hpP : (p : R) = P) (h3 : P ^ 3 = 0) :
    (1 + P * w) ^ (2 * p - 1) = 1 - P * w + P ^ 2 * (w ^ 2 + 2 * w) := by
  have hinv : (1 + P * w) * (1 - P * w + P ^ 2 * w ^ 2) = 1 := by
    linear_combination w ^ 3 * h3
  have h2p : (1 + P * w) ^ (2 * p - 1) * (1 + P * w) = (1 + P ^ 2 * w) ^ 2 := by
    rw [← pow_succ, show 2 * p - 1 + 1 = p * 2 by omega, pow_mul, pow_p hp hp2 P w hpP h3]
  calc (1 + P * w) ^ (2 * p - 1)
      = (1 + P * w) ^ (2 * p - 1) * ((1 + P * w) * (1 - P * w + P ^ 2 * w ^ 2)) := by
        rw [hinv, mul_one]
    _ = ((1 + P * w) ^ (2 * p - 1) * (1 + P * w)) * (1 - P * w + P ^ 2 * w ^ 2) := by ring
    _ = (1 + P ^ 2 * w) ^ 2 * (1 - P * w + P ^ 2 * w ^ 2) := by rw [h2p]
    _ = 1 - P * w + P ^ 2 * (w ^ 2 + 2 * w) := by
        linear_combination
          (P ^ 3 * w ^ 4 - P ^ 2 * w ^ 3 + P * (2 * w ^ 3 + w ^ 2) - 2 * w ^ 2) * h3

/-- L3 + L4 -/
lemma e_pow {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (P : R) (hpP : (p : R) = P)
    (h3 : P ^ 3 = 0) (x : ℕ → R) (k : ℕ) :
    (Gs P x k * (1 - P * x k)) ^ (2 * p - 1) =
      1 + (P * (2 * Hs x k + x k) +
        P ^ 2 * (Hs x k ^ 2 + Hs x (k + 1) ^ 2 + 2 * Hq x k - 2 * (2 * Hs x k + x k))) := by
  have hw : Gs P x k * (1 - P * x k) =
      1 + P * (-(2 * Hs x k + x k) +
        P * (2 * Hs x k ^ 2 - 2 * Hq x k + 2 * Hs x k * x k)) := by
    rw [Gs_eq P h3]
    linear_combination (-2 * x k * (Hs x k ^ 2 - Hq x k)) * h3
  rw [hw, pow_two_p_sub_one hp hp2 P _ hpP h3, Hs_succ]
  linear_combination
    (-2 * (2 * Hs x k + x k) * (2 * Hs x k ^ 2 - 2 * Hq x k + 2 * Hs x k * x k) +
      P * (2 * Hs x k ^ 2 - 2 * Hq x k + 2 * Hs x k * x k) ^ 2 +
      2 * (2 * Hs x k ^ 2 - 2 * Hq x k + 2 * Hs x k * x k)) * h3

/-- L5 -/
lemma tele (P : R) (x : ℕ → R) (m : ℕ) :
    ∑ k ∈ range m, (-1) ^ (k + 1) *
        (P * (2 * Hs x k + x k) +
          P ^ 2 * (Hs x k ^ 2 + Hs x (k + 1) ^ 2 + 2 * Hq x k - 2 * (2 * Hs x k + x k))) =
      (-1) ^ m * (P * Hs x m + P ^ 2 * (Hs x m ^ 2 + Hq x m - 2 * Hs x m)) - P ^ 2 * Qs x m := by
  induction m with
  | zero => simp [Hs, Hq, Qs]
  | succ m ih =>
    rw [sum_range_succ, ih, Hs_succ, Hq_succ, Qs_succ]
    ring

lemma sum_signs (j : ℕ) : ∑ k ∈ range (2 * j), (-1 : R) ^ (k + 1) = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (-1 : R) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have e1 : (-1 : R) ^ (2 * j + 1) = -1 := by rw [pow_succ, h1]; ring
    have e2 : (-1 : R) ^ (2 * j + 1 + 1) = 1 := by rw [pow_succ, e1]; ring
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, e1, e2]
    ring

/-- The whole signed sum, for an even number `2 * j` of terms. -/
lemma signed_sum {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (P : R) (hpP : (p : R) = P)
    (h3 : P ^ 3 = 0) (x : ℕ → R) (j : ℕ) :
    ∑ k ∈ range (2 * j), (-1) ^ (k + 1) * (Gs P x k * (1 - P * x k)) ^ (2 * p - 1) =
      P * Hs x (2 * j) + P ^ 2 * (Hs x (2 * j) ^ 2 + Hq x (2 * j) - 2 * Hs x (2 * j)) -
        P ^ 2 * Qs x (2 * j) := by
  have h1 : (-1 : R) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
  have hterm : ∀ k ∈ range (2 * j),
      (-1 : R) ^ (k + 1) * (Gs P x k * (1 - P * x k)) ^ (2 * p - 1) =
        (-1) ^ (k + 1) + (-1) ^ (k + 1) *
          (P * (2 * Hs x k + x k) +
            P ^ 2 * (Hs x k ^ 2 + Hs x (k + 1) ^ 2 + 2 * Hq x k - 2 * (2 * Hs x k + x k))) := by
    intro k _
    rw [e_pow hp hp2 P hpP h3]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_signs, tele, h1]
  ring

end alg

/-! ## The ring `Z p` -/

abbrev Z (p : ℕ) : Type := ZMod (p ^ 3)

def xi (p k : ℕ) : Z p := ((k + 1 : ℕ) : Z p)⁻¹

lemma P_cube (p : ℕ) : (p : Z p) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma unit_mul_inv {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k + 1 < p) :
    ((k + 1 : ℕ) : Z p) * xi p k = 1 := by
  unfold xi
  exact ZMod.coe_mul_inv_eq_one (k + 1)
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk)).symm.pow_right 3)

lemma two_cancel {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {t : Z p}
    (h : 2 * t = 0) : t = 0 := by
  have hu := unit_mul_inv hp (k := 1) (by omega)
  push_cast at hu
  linear_combination (xi p 1) * h - t * hu

/-- L2 -/
lemma choose_eq {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    (((2 * p - 1).choose k : ℕ) : Z p) =
      (-1) ^ k * Gs (p : Z p) (xi p) k := by
  induction k with
  | zero => simp [Gs]
  | succ k ih =>
    have ih' := ih (by omega)
    have hch : (2 * p - 1).choose (k + 1) * (k + 1) =
        (2 * p - 1).choose k * (2 * p - 1 - k) :=
      Nat.choose_succ_right_eq (2 * p - 1) k
    have hsub : 2 * p - 1 - k + (k + 1) = 2 * p := by omega
    have hch' : (2 * p - 1).choose (k + 1) * (k + 1) + (2 * p - 1).choose k * (k + 1) =
        (2 * p - 1).choose k * (2 * p) := by
      rw [hch, ← mul_add, hsub]
    have hZ : (((2 * p - 1).choose (k + 1) : ℕ) : Z p) *
          ((k + 1 : ℕ) : Z p) +
        (((2 * p - 1).choose k : ℕ) : Z p) * ((k + 1 : ℕ) : Z p) =
        (((2 * p - 1).choose k : ℕ) : Z p) * (2 * (p : Z p)) := by
      exact_mod_cast congrArg (Nat.cast (R := Z p)) hch'
    have hu := unit_mul_inv hp hk
    rw [Gs_succ]
    rw [ih'] at hZ
    linear_combination (xi p k) * hZ -
      ((((2 * p - 1).choose (k + 1) : ℕ) : Z p) +
        (-1) ^ k * Gs (p : Z p) (xi p) k) * hu

/-- Pairing `k + 1` with `p - (k + 1)`. -/
lemma refl_facts {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k + 1 < p) :
    (p : Z p) ^ 2 * xi p (p - 1 - 1 - k) = -((p : Z p) ^ 2 * xi p k) ∧
    (p : Z p) * (xi p k + xi p (p - 1 - 1 - k)) =
      -((p : Z p) ^ 2 * xi p k ^ 2) ∧
    (p : Z p) ^ 2 * xi p (p - 1 - 1 - k) ^ 2 = (p : Z p) ^ 2 * xi p k ^ 2 := by
  have h3 := P_cube p
  have hy := unit_mul_inv hp hk
  have hz := unit_mul_inv hp (k := p - 1 - 1 - k) (by omega)
  have hcast : ((p - 1 - 1 - k + 1 : ℕ) : Z p) =
      (p : Z p) - ((k + 1 : ℕ) : Z p) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    congr 1
    omega
  rw [hcast] at hz
  have r1 : (p : Z p) ^ 2 * xi p (p - 1 - 1 - k) =
      -((p : Z p) ^ 2 * xi p k) := by
    linear_combination (xi p k * xi p (p - 1 - 1 - k)) * h3 -
      ((p : Z p) ^ 2 * xi p (p - 1 - 1 - k)) * hy -
      ((p : Z p) ^ 2 * xi p k) * hz
  refine ⟨r1, ?_, ?_⟩
  · linear_combination (xi p k) * r1 - ((p : Z p) * xi p k) * hz -
      ((p : Z p) * xi p (p - 1 - 1 - k)) * hy
  · linear_combination (xi p (p - 1 - 1 - k) - xi p k) * r1

/-- L7 -/
lemma P_mul_Hs {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h6 : (p : Z p) ^ 2 * Hq (xi p) (p - 1) = 0) :
    (p : Z p) * Hs (xi p) (p - 1) = 0 := by
  apply two_cancel hp hp2
  have hrefl : Hs (xi p) (p - 1) = ∑ k ∈ range (p - 1), xi p (p - 1 - 1 - k) := by
    unfold Hs
    exact (sum_range_reflect (xi p) (p - 1)).symm
  calc (2 : Z p) * ((p : Z p) * Hs (xi p) (p - 1))
      = (p : Z p) *
          (Hs (xi p) (p - 1) + ∑ k ∈ range (p - 1), xi p (p - 1 - 1 - k)) := by
        rw [← hrefl]; ring
    _ = ∑ k ∈ range (p - 1), (p : Z p) * (xi p k + xi p (p - 1 - 1 - k)) := by
        unfold Hs
        rw [← sum_add_distrib, mul_sum]
    _ = ∑ k ∈ range (p - 1), -((p : Z p) ^ 2 * xi p k ^ 2) := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        exact (refl_facts hp (by omega)).2.1
    _ = -((p : Z p) ^ 2 * Hq (xi p) (p - 1)) := by
        unfold Hq
        rw [sum_neg_distrib, mul_sum]
    _ = 0 := by rw [h6, neg_zero]

/-- L8 -/
lemma Psq_mul_Qs {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (p : Z p) ^ 2 * Qs (xi p) (p - 1) = 0 := by
  apply two_cancel hp hp2
  have hrefl : Qs (xi p) (p - 1) =
      ∑ k ∈ range (p - 1), (-1) ^ (p - 1 - 1 - k + 1) * xi p (p - 1 - 1 - k) ^ 2 := by
    unfold Qs
    exact (sum_range_reflect (fun i => (-1 : Z p) ^ (i + 1) * xi p i ^ 2) (p - 1)).symm
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  calc 2 * ((p : Z p) ^ 2 * Qs (xi p) (p - 1))
      = (p : Z p) ^ 2 * Qs (xi p) (p - 1) +
          (p : Z p) ^ 2 *
            ∑ k ∈ range (p - 1), (-1) ^ (p - 1 - 1 - k + 1) * xi p (p - 1 - 1 - k) ^ 2 := by
        rw [← hrefl]; ring
    _ = ∑ k ∈ range (p - 1),
          ((p : Z p) ^ 2 * ((-1) ^ (k + 1) * xi p k ^ 2) +
            (p : Z p) ^ 2 *
              ((-1) ^ (p - 1 - 1 - k + 1) * xi p (p - 1 - 1 - k) ^ 2)) := by
        unfold Qs
        rw [mul_sum, mul_sum, ← sum_add_distrib]
    _ = ∑ k ∈ range (p - 1), (0 : Z p) := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        have r3 := (refl_facts hp (k := k) (by omega)).2.2
        have hpk : (-1 : Z p) ^ (p - 1 - 1 - k + 1) * (-1) ^ (k + 1) = -1 := by
          rw [← pow_add, show p - 1 - 1 - k + 1 + (k + 1) = p by omega]
          exact hodd.neg_one_pow
        have hsq : ((-1 : Z p) ^ (k + 1)) * ((-1) ^ (k + 1)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        have hsign : (-1 : Z p) ^ (p - 1 - 1 - k + 1) = -(-1) ^ (k + 1) := by
          linear_combination ((-1 : Z p) ^ (k + 1)) * hpk -
            ((-1 : Z p) ^ (p - 1 - 1 - k + 1)) * hsq
        rw [hsign]
        linear_combination (-(-1 : Z p) ^ (k + 1)) * r3
    _ = 0 := by simp

lemma cast_zero_imp {p : ℕ} (hp : p.Prime) (t : Z p)
    (h : ZMod.castHom (dvd_pow_self p (by norm_num : (3 : ℕ) ≠ 0)) (ZMod p) t = 0) :
    (p : Z p) ^ 2 * t = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [← ZMod.natCast_zmod_val t, hc, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨c, by ring⟩

lemma sum_inv_sq_zmod {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ range (p - 1), (((k + 1 : ℕ) : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hall : ∑ y : ZMod p, (y⁻¹) ^ 2 = 0 :=
    (Equiv.sum_comp (Equiv.inv _) fun y => y ^ 2).trans
      (FiniteField.sum_pow_lt_card_sub_one _ 2 (by rw [ZMod.card]; omega))
  have hbij : ∑ i ∈ range p, (((i : ℕ) : ZMod p)⁻¹) ^ 2 = ∑ y : ZMod p, (y⁻¹) ^ 2 :=
    Finset.sum_nbij' (fun i => ((i : ℕ) : ZMod p)) (fun y => y.val) (fun _ _ => mem_univ _)
      (fun y _ => mem_range.mpr (ZMod.val_lt y)) (fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi))
      (fun y _ => ZMod.natCast_zmod_val y) fun _ _ => rfl
  have hsplit : ∑ i ∈ range p, (((i : ℕ) : ZMod p)⁻¹) ^ 2 =
      ∑ k ∈ range (p - 1), (((k + 1 : ℕ) : ZMod p)⁻¹) ^ 2 + (((0 : ℕ) : ZMod p)⁻¹) ^ 2 := by
    rw [show range p = range (p - 1 + 1) by congr 1; omega, sum_range_succ']
  rw [hbij, hall] at hsplit
  simpa using hsplit.symm

/-- L6 -/
lemma Psq_mul_Hq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : Z p) ^ 2 * Hq (xi p) (p - 1) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  apply cast_zero_imp hp
  unfold Hq
  rw [map_sum]
  refine Eq.trans ?_ (sum_inv_sq_zmod hp h5)
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [map_pow]
  congr 1
  have hm := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : (3 : ℕ) ≠ 0)) (ZMod p))
    (unit_mul_inv hp (k := k) (by omega))
  rw [map_mul, map_one, map_natCast] at hm
  exact eq_inv_of_mul_eq_one_right hm

/-! ## The theorem -/

lemma bala_thm (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((p : ℤ) ^ 3) ∣ (a (2 * p - 1) - 1) := by
  have hp2 : 2 < p := by omega
  have h3 := P_cube p
  have hn2 : (2 * p - 1) / 2 = p - 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, p - 1 = 2 * j := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m, by omega⟩
  have hS : ∑ k ∈ range (p - 1), (-1 : Z p) ^ (k + 1) *
      (Gs (p : Z p) (xi p) k * (1 - (p : Z p) * xi p k)) ^ (2 * p - 1) = 0 := by
    have h6 := Psq_mul_Hq hp h5
    have h7 := P_mul_Hs hp hp2 h6
    have h8 := Psq_mul_Qs hp hp2
    rw [hj] at h6 h7 h8 ⊢
    rw [signed_sum hp hp2 (p : Z p) rfl h3 (xi p) j]
    linear_combination
      (1 + (p : Z p) * Hs (xi p) (2 * j) - 2 * (p : Z p)) * h7 + h6 - h8
  have hterm : ∀ k ∈ range (p - 1),
      ((((2 * p - 1).choose (k + 1) : ℕ) : Z p) -
          (((2 * p - 1).choose k : ℕ) : Z p)) ^ (2 * p - 1) =
        2 ^ (2 * p - 1) * ((-1) ^ (k + 1) *
          (Gs (p : Z p) (xi p) k * (1 - (p : Z p) * xi p k)) ^ (2 * p - 1)) := by
    intro k hk
    rw [mem_range] at hk
    rw [choose_eq hp (k + 1) (by omega), choose_eq hp k (by omega), Gs_succ]
    have hsgn : ((-1 : Z p) ^ (k + 1)) ^ (2 * p - 1) = (-1) ^ (k + 1) := by
      rw [pow_right_comm, Odd.neg_one_pow ⟨p - 1, by omega⟩]
    have hfac : (-1 : Z p) ^ (k + 1) *
          (Gs (p : Z p) (xi p) k * (1 - 2 * (p : Z p) * xi p k)) -
        (-1) ^ k * Gs (p : Z p) (xi p) k =
        2 * ((-1) ^ (k + 1) *
          (Gs (p : Z p) (xi p) k * (1 - (p : Z p) * xi p k))) := by
      ring
    rw [hfac, mul_pow, mul_pow, hsgn]
  have hcast : ((a (2 * p - 1) - 1 : ℤ) : Z p) = 0 := by
    have hsum : ((a (2 * p - 1) - 1 : ℤ) : Z p) =
        ∑ k ∈ range (p - 1),
          ((((2 * p - 1).choose (k + 1) : ℕ) : Z p) -
            (((2 * p - 1).choose k : ℕ) : Z p)) ^ (2 * p - 1) := by
      rw [a_eq, hn2]
      push_cast
      ring
    rw [hsum, sum_congr rfl hterm, ← mul_sum, hS, mul_zero]
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  exact_mod_cast hdvd

end A357825


namespace OMA.P_oeis_a357825_c2

open OMA.S_oeis_a357825_c2

/-! New part: the paths and the tuples of the entry's name. -/

theorem mem_succ (x : ℕ) (y : ℤ) (s : Fin (x + 2) → ℤ) :
    (s ∈ SD (x + 1) ∧ s (Fin.last (x + 1)) = y) ↔
      (s (Fin.last (x + 1)) = y ∧ Fin.init s ∈ SD x ∧
        (y = Fin.init s (Fin.last x) + 1 ∨ y = Fin.init s (Fin.last x) - 1) ∧ 0 ≤ y) := by
  constructor
  · rintro ⟨⟨h0, hs, hnn⟩, ht⟩
    refine ⟨ht, ⟨h0, fun i => hs i.castSucc, fun i => hnn i.castSucc⟩, ?_, ?_⟩
    · have := hs (Fin.last x)
      rw [← ht]; exact this
    · rw [← ht]; exact hnn _
  · rintro ⟨ht, ⟨h0, hs, hnn⟩, hy, hy0⟩
    refine ⟨⟨h0, fun i => ?_, fun i => ?_⟩, ht⟩
    · refine Fin.lastCases ?_ (fun j => hs j) i
      show s (Fin.last (x + 1)) = s (Fin.last x).castSucc + 1 ∨
        s (Fin.last (x + 1)) = s (Fin.last x).castSucc - 1
      rw [ht]; exact hy
    · refine Fin.lastCases ?_ (fun j => hnn j) i
      rw [ht]; exact hy0

theorem set_succ (x : ℕ) (y : ℤ) :
    {s | s ∈ SD (x + 1) ∧ s (Fin.last (x + 1)) = y} =
      (fun s' : Fin (x + 1) → ℤ => (Fin.snoc s' y : Fin (x + 2) → ℤ)) ''
        {s' | s' ∈ SD x ∧ (y = s' (Fin.last x) + 1 ∨ y = s' (Fin.last x) - 1) ∧ 0 ≤ y} := by
  ext s
  rw [Set.mem_setOf_eq, mem_succ]
  constructor
  · rintro ⟨ht, hs, hb, hy⟩
    refine ⟨Fin.init s, ⟨hs, hb, hy⟩, ?_⟩
    rw [← ht]; exact Fin.snoc_init_self s
  · rintro ⟨s', ⟨hs, hb, hy⟩, rfl⟩
    simp only [Fin.snoc_last, Fin.init_snoc]
    exact ⟨trivial, hs, hb, hy⟩

theorem snoc_inj (x : ℕ) (y : ℤ) :
    Function.Injective (fun s' : Fin (x + 1) → ℤ => (Fin.snoc s' y : Fin (x + 2) → ℤ)) := by
  intro u v h
  have := congrArg Fin.init h
  simpa [Fin.init_snoc] using this

theorem encard_eq (x : ℕ) : ∀ y : ℤ, ({s | s ∈ SD x ∧ s (Fin.last x) = y}).encard = b x y := by
  induction x with
  | zero =>
    intro y
    by_cases hy : y = 0
    · subst hy
      have : {s : Fin 1 → ℤ | s ∈ SD 0 ∧ s (Fin.last 0) = 0} = {fun _ => 0} := by
        ext s
        simp only [SD, Set.mem_setOf_eq, Set.mem_singleton_iff, IsEmpty.forall_iff, true_and]
        constructor
        · rintro ⟨⟨h0, -⟩, -⟩; funext i; rw [Subsingleton.elim i 0]; exact h0
        · rintro rfl; exact ⟨⟨rfl, fun _ => le_refl 0⟩, rfl⟩
      rw [this, Set.encard_singleton, b, if_pos rfl]; rfl
    · have : {s : Fin 1 → ℤ | s ∈ SD 0 ∧ s (Fin.last 0) = y} = ∅ := by
        ext s
        simp only [SD, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h0 hl
        exact hy (hl ▸ h0.1)
      rw [this, Set.encard_empty, b, if_neg hy]; rfl
  | succ x ih =>
    intro y
    rw [set_succ, (snoc_inj x y).encard_image, b]
    by_cases hy : y < 0
    · rw [if_pos (Or.inl hy)]
      have : {s' : Fin (x + 1) → ℤ | s' ∈ SD x ∧
          (y = s' (Fin.last x) + 1 ∨ y = s' (Fin.last x) - 1) ∧ 0 ≤ y} = ∅ := by
        ext s'
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ _ h; omega
      rw [this, Set.encard_empty]; rfl
    · have e : {s' : Fin (x + 1) → ℤ | s' ∈ SD x ∧
          (y = s' (Fin.last x) + 1 ∨ y = s' (Fin.last x) - 1) ∧ 0 ≤ y} =
          {s | s ∈ SD x ∧ s (Fin.last x) = y - 1} ∪ {s | s ∈ SD x ∧ s (Fin.last x) = y + 1} := by
        ext s'
        simp only [Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨hs, h | h, -⟩
          · exact Or.inl ⟨hs, by omega⟩
          · exact Or.inr ⟨hs, by omega⟩
        · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
          · exact ⟨hs, Or.inl (by omega), by omega⟩
          · exact ⟨hs, Or.inr (by omega), by omega⟩
      rw [e, Set.encard_union_eq, ih, ih]
      · by_cases hb : ((x : ℤ) + 1) < y
        · rw [if_pos (Or.inr hb), A357825.b_eq_zero x (y - 1) (Or.inl (by omega)),
            A357825.b_eq_zero x (y + 1) (Or.inl (by omega))]
          rfl
        · rw [if_neg (by omega)]; push_cast; rfl
      · rw [Set.disjoint_left]
        rintro s ⟨-, h1⟩ ⟨-, h2⟩
        omega

theorem pcount_eq (x : ℕ) (y : ℤ) : pcount x y = b x y := by
  unfold pcount
  rw [Set.ncard_def, encard_eq]
  rfl

theorem finE (x : ℕ) (y : ℤ) : ({s | s ∈ SD x ∧ s (Fin.last x) = y}).Finite :=
  Set.finite_of_encard_eq_coe (encard_eq x y)

theorem tup_card (n : ℕ) : ((Tup n).ncard : ℤ) = a n := by
  classical
  let F : ℕ → Finset (Fin (n + 1) → ℤ) := fun j => (finE n ((n : ℤ) - 2 * (j : ℤ))).toFinset
  have hF : ∀ j s, s ∈ F j ↔ s ∈ SD n ∧ s (Fin.last n) = (n : ℤ) - 2 * (j : ℤ) := by
    intro j s
    simp only [F, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hT : Tup n = ↑((Finset.range (n / 2 + 1)).biUnion
      (fun j => Fintype.piFinset (fun _ : Fin n => F j))) := by
    ext t
    simp only [Tup, Set.mem_setOf_eq, Finset.coe_biUnion, Finset.coe_range, Set.mem_Iio,
      Set.mem_iUnion, Finset.mem_coe, Fintype.mem_piFinset, hF, exists_prop]
    constructor
    · rintro ⟨h1, j, hj, h2⟩
      exact ⟨j, by omega, fun i => ⟨h1 i, h2 i⟩⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨fun i => (h i).1, j, by omega, fun i => (h i).2⟩
  rw [hT, Set.ncard_coe_finset, Finset.card_biUnion]
  · unfold a
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have : (F j).card = b n ((n : ℤ) - 2 * (j : ℤ)) := by
      rw [← pcount_eq]
      unfold pcount
      rw [Set.ncard_eq_toFinset_card _ (finE n _)]
    rw [this]
    push_cast
    rfl
  · intro j hj j' hj' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h1 h2
    rw [Fintype.mem_piFinset] at h1 h2
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; apply hne; simp at hj hj'; omega
    · have e1 := ((hF j _).mp (h1 ⟨0, hpos⟩)).2
      have e2 := ((hF j' _).mp (h2 ⟨0, hpos⟩)).2
      apply hne
      omega

theorem edition_thm :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ((p : ℤ) ^ 3) ∣ (a (2 * p - 1) - 1)) ∧
    (∀ (x : ℕ) (y : ℤ), pcount x y = b x y) ∧
    ∀ n : ℕ, ((Tup n).ncard : ℤ) = a n :=
  ⟨fun p hp h5 => A357825.bala_thm p hp h5, pcount_eq, tup_card⟩

end OMA.P_oeis_a357825_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a357825_c2.main :=
  OMA.P_oeis_a357825_c2.edition_thm
