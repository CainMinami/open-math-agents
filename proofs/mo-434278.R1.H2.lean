import OMAReductions.R_mo_434278_R1
import Mathlib

/-
# Proof of `mo-434278.R1.H2`

Proves that for every elliptic curve `E` over a characteristic-zero field `K` and every `N > 0`,
the `N`-torsion subgroup `{P : E.toAffine.Point | N • P = 0}` is finite of cardinality at most `N^2`.

## Method
1. **Universal Elliptic Divisibility Sequence theorem** (`eds_main`):
   In any integral domain `R` with an odd sequence `P : ℤ → R` satisfying `P 0 = 0`, `P 1 = 1`,
   `P n ≠ 0` for `n ≠ 0`, and the standard even/odd recurrences, we prove simultaneously by strong
   induction on `u + v` the 3-term EDS identity
   `P(u + v) P(u - v) = P(u + 1) P(u - 1) P(v)^2 - P(v + 1) P(v - 1) P(u)^2`
   and the constant-ratio 4-term identity
   `P(2) P(3) (P(m + 2) P(m - 1)^2 + P(m - 2) P(m + 1)^2 + P(2)^2 P(m)^3) = (P(4) + P(2)^5) P(m) P(m - 1) P(m + 1)`.
2. **Montgomery `x`-coordinate ladder for `W.Φ` and `W.ΨSq`**:
   Specializing to `P n = mk W (W.Ψ n)` in the integral domain `W.toAffine.CoordinateRing` and
   pulling back via injectivity of `mk W ∘ C` yields the exact polynomial identities
   `(Φ_m - X ΨSq_m)^2 = ΨSq_{m+1} ΨSq_{m-1}` and
   `Φ_{m+1} ΨSq_{m-1} + Φ_{m-1} ΨSq_{m+1} = 2 Φ_m X (Φ_m + X ΨSq_m) + b₂ Φ_m X ΨSq_m + b₄ (Φ_m + X ΨSq_m) ΨSq_m + b₆ ΨSq_m^2`.
3. **Prime torsion bound `|E[p]| ≤ p^2`**:
   - For `p = 2`: nonzero `2`-torsion points satisfy `W.Ψ₂Sq.eval x = 0` with unique `y`, giving `≤ 1 + 3 = 4`.
   - For odd prime `p`: for every nonzero `P = (x, y) ∈ E[p]`, induction on `1 ≤ k < p` shows
     `(W.ΨSq k).eval x ≠ 0` and `x(k • P) = (W.Φ k).eval x / (W.ΨSq k).eval x`; at `k = p - 1`,
     `(p - 1) • P = -P` forces `(W.ΨSq p).eval x = 0` hence `(W.preΨ' p).eval x = 0`. Since
     `deg (W.preΨ' p) = (p^2 - 1)/2` and each `x` yields at most `2` points `y`, `|E[p]| ≤ 1 + 2*(p^2 - 1)/2 = p^2`.
4. **Multiplicativity**:
   Induction on `N` via `Nat.exists_prime_and_dvd` using the group hom `P ↦ p • P : E[p * m] → E[m]`
   whose fibers are cosets of `E[p]` gives `|E[N]| ≤ N^2` for all `N > 0`.
-/

namespace Mo434278H2Proof

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

section EDS

variable {R : Type*} [CommRing R] [IsDomain R]
variable (P : ℤ → R)

private def D (m : ℤ) : R := P (m + 1) * P (m - 1)
private def F (x y : ℤ) : R := D P x * P y ^ 2 - D P y * P x ^ 2

omit [IsDomain R] in
private lemma F_self (x : ℤ) : F P x x = 0 := by
  unfold F; ring

omit [IsDomain R] in
private lemma F_zero_right (h0 : P 0 = 0) (h1 : P 1 = 1) (hneg : ∀ n, P (-n) = -P n) (x : ℤ) :
    F P x 0 = P x ^ 2 := by
  unfold F D
  have hm1 : P (-1) = -1 := by rw [hneg, h1]
  simp [h0, h1, hm1]

omit [IsDomain R] in
private lemma F_one_right (h0 : P 0 = 0) (h1 : P 1 = 1) (x : ℤ) :
    F P x 1 = P (x + 1) * P (x - 1) := by
  unfold F D
  simp [h0, h1]

private lemma B_step
    (hne : ∀ n : ℤ, n ≠ 0 → P n ≠ 0)
    (m : ℤ) (hm : 2 ≤ m)
    (hAm : P (m + 2) * P (m - 2) = F P m 2)
    (hAm1 : P (m + 3) * P (m - 1) = F P (m + 1) 2)
    (hBm : P 2 * P 3 * (P (m + 2) * P (m - 1) ^ 2 + P (m - 2) * P (m + 1) ^ 2 + P 2 ^ 2 * P m ^ 3) =
      (P 4 + P 2 ^ 5) * P m * P (m - 1) * P (m + 1)) :
    P 2 * P 3 * (P (m + 3) * P m ^ 2 + P (m - 1) * P (m + 2) ^ 2 + P 2 ^ 2 * P (m + 1) ^ 3) =
      (P 4 + P 2 ^ 5) * P (m + 1) * P m * P (m + 2) := by
  have hP1 : P (m - 1) ≠ 0 := hne (m - 1) (by omega)
  apply mul_left_cancel₀ hP1
  have hAm' : P (m + 2) * P (m - 2) = P (m + 1) * P (m - 1) * P 2 ^ 2 - P 3 * P 1 * P m ^ 2 := by
    simpa [F, D] using hAm
  have hAm1' : P (m + 3) * P (m - 1) = P (m + 2) * P m * P 2 ^ 2 - P 3 * P 1 * P (m + 1) ^ 2 := by
    simpa [F, D, show m + 1 + 1 = m + 2 by ring] using hAm1
  have hdiff : P (m - 1) *
      (P (m + 3) * P m ^ 2 + P (m - 1) * P (m + 2) ^ 2 + P 2 ^ 2 * P (m + 1) ^ 3) =
      P (m + 2) *
      (P (m + 2) * P (m - 1) ^ 2 + P (m - 2) * P (m + 1) ^ 2 + P 2 ^ 2 * P m ^ 3) := by
    linear_combination P m ^ 2 * hAm1' - P (m + 1) ^ 2 * hAm'
  calc P (m - 1) *
        (P 2 * P 3 * (P (m + 3) * P m ^ 2 + P (m - 1) * P (m + 2) ^ 2 + P 2 ^ 2 * P (m + 1) ^ 3))
      = P 2 * P 3 *
          (P (m - 1) * (P (m + 3) * P m ^ 2 + P (m - 1) * P (m + 2) ^ 2 + P 2 ^ 2 * P (m + 1) ^ 3)) := by
        ring
    _ = P (m + 2) *
          (P 2 * P 3 * (P (m + 2) * P (m - 1) ^ 2 + P (m - 2) * P (m + 1) ^ 2 + P 2 ^ 2 * P m ^ 3)) := by
        rw [hdiff]; ring
    _ = P (m + 2) * ((P 4 + P 2 ^ 5) * P m * P (m - 1) * P (m + 1)) := by rw [hBm]
    _ = P (m - 1) * ((P 4 + P 2 ^ 5) * P (m + 1) * P m * P (m + 2)) := by ring

private lemma eds_B_of_A
    (h0 : P 0 = 0) (h1 : P 1 = 1)
    (hne : ∀ n : ℤ, n ≠ 0 → P n ≠ 0)
    (N : ℕ)
    (hA : ∀ u v : ℤ, 0 ≤ v → v ≤ u → u + v ≤ N → P (u + v) * P (u - v) = F P u v) :
    ∀ m : ℤ, 2 ≤ m → m + 2 ≤ N →
      P 2 * P 3 * (P (m + 2) * P (m - 1) ^ 2 + P (m - 2) * P (m + 1) ^ 2 + P 2 ^ 2 * P m ^ 3) =
        (P 4 + P 2 ^ 5) * P m * P (m - 1) * P (m + 1) := by
  intro m hm hmN
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 2 := ⟨(m - 2).toNat, by omega⟩
  induction k with
  | zero =>
    simp [h0, h1]
    ring
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hAm : P (((k : ℤ) + 2) + 2) * P (((k : ℤ) + 2) - 2) = F P ((k : ℤ) + 2) 2 :=
      hA ((k : ℤ) + 2) 2 (by omega) (by omega) (by omega)
    have hAm1 : P (((k : ℤ) + 2) + 3) * P (((k : ℤ) + 2) - 1) = F P (((k : ℤ) + 2) + 1) 2 := by
      have h := hA (((k : ℤ) + 2) + 1) 2 (by omega) (by omega) (by omega)
      simpa [show ((k : ℤ) + 2) + 1 + 2 = ((k : ℤ) + 2) + 3 by ring,
             show ((k : ℤ) + 2) + 1 - 2 = ((k : ℤ) + 2) - 1 by ring] using h
    have hstep := B_step P hne ((k : ℤ) + 2) (by omega) hAm hAm1 hprev
    have hcast : ((k + 1 : ℕ) : ℤ) + 2 = ((k : ℤ) + 2) + 1 := by push_cast; ring
    rw [hcast]
    simpa [show ((k : ℤ) + 2) + 1 + 2 = ((k : ℤ) + 2) + 3 by ring,
           show ((k : ℤ) + 2) + 1 - 1 = (k : ℤ) + 2 by ring,
           show ((k : ℤ) + 2) + 1 - 2 = ((k : ℤ) + 2) - 1 by ring,
           show ((k : ℤ) + 2) + 1 + 1 = ((k : ℤ) + 2) + 2 by ring] using hstep

omit [IsDomain R] in
private lemma eds_F_symm_step
    (h1 : P 1 = 1)
    {u v : ℤ}
    (hAu : P (u + 1) * P (u - 3) = F P (u - 1) 2)
    (hAv : P (v + 2) * P (v - 2) = F P v 2)
    (hBu : P 2 * P 3 * (P (u + 1) * P (u - 2) ^ 2 + P (u - 3) * P u ^ 2 + P 2 ^ 2 * P (u - 1) ^ 3) =
      (P 4 + P 2 ^ 5) * P (u - 1) * P (u - 2) * P u)
    (hBv : P 2 * P 3 * (P (v + 2) * P (v - 1) ^ 2 + P (v - 2) * P (v + 1) ^ 2 + P 2 ^ 2 * P v ^ 3) =
      (P 4 + P 2 ^ 5) * P v * P (v - 1) * P (v + 1)) :
    P 2 * P 3 * (F P u v * F P (u - 2) v - F P (u - 1) (v + 1) * F P (u - 1) (v - 1)) = 0 := by
  have hAu' : P (u + 1) * P (u - 3) = P u * P (u - 2) * P 2 ^ 2 - P 3 * P (u - 1) ^ 2 := by
    have h := hAu
    simp only [F, D, show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
      h1, mul_one, show u - 1 + 1 = u by ring, show u - 1 - 1 = u - 2 by ring] at h
    exact h
  have hAv' : P (v + 2) * P (v - 2) = P (v + 1) * P (v - 1) * P 2 ^ 2 - P 3 * P v ^ 2 := by
    have h := hAv
    simp only [F, D, show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
      h1, mul_one] at h
    exact h
  unfold F D
  simp only [show u - 2 + 1 = u - 1 by ring, show u - 2 - 1 = u - 3 by ring,
    show u - 1 + 1 = u by ring, show u - 1 - 1 = u - 2 by ring,
    show v + 1 + 1 = v + 2 by ring, show v + 1 - 1 = v by ring,
    show v - 1 + 1 = v by ring, show v - 1 - 1 = v - 2 by ring]
  linear_combination
    P 2 * P 3 * P (u - 1) ^ 2 * P v ^ 4 * hAu'
    - P 2 * P 3 * P v ^ 2 * P (u - 1) ^ 4 * hAv'
    - P (u - 1) * P v ^ 2 * P (v + 1) * P (v - 1) * hBu
    + P v * P (u - 1) ^ 2 * P u * P (u - 2) * hBv

private lemma eds_main
    (h0 : P 0 = 0) (h1 : P 1 = 1) (hneg : ∀ n, P (-n) = -P n)
    (hne : ∀ n : ℤ, n ≠ 0 → P n ≠ 0)
    (heven : ∀ m : ℤ, P (2 * m) * P 2 =
      P (m - 1) ^ 2 * P m * P (m + 2) - P (m - 2) * P m * P (m + 1) ^ 2)
    (hodd : ∀ m : ℤ, P (2 * m + 1) = P (m + 2) * P m ^ 3 - P (m - 1) * P (m + 1) ^ 3) :
    ∀ N : ℕ, ∀ u v : ℤ, 0 ≤ v → v ≤ u → u + v ≤ N →
      P (u + v) * P (u - v) = F P u v := by
  intro N
  induction N with
  | zero =>
    intro u v hv hvu huv
    have hu : u = 0 := by omega
    have hv0 : v = 0 := by omega
    subst hu; subst hv0
    simp [h0, F_self]
  | succ N ih =>
    have hB : ∀ m : ℤ, 2 ≤ m → m + 2 ≤ N →
        P 2 * P 3 * (P (m + 2) * P (m - 1) ^ 2 + P (m - 2) * P (m + 1) ^ 2 + P 2 ^ 2 * P m ^ 3) =
          (P 4 + P 2 ^ 5) * P m * P (m - 1) * P (m + 1) :=
      eds_B_of_A P h0 h1 hne N ih
    -- Strong induction on `d = (u - v).toNat` for all `(u, v)` with `u + v ≤ N + 1`.
    suffices hD : ∀ d : ℕ, ∀ u v : ℤ, 0 ≤ v → v ≤ u → u + v ≤ (N + 1 : ℕ) → u - v = d →
        P (u + v) * P (u - v) = F P u v by
      intro u v hv hvu huv
      exact hD (u - v).toNat u v hv hvu huv (by omega)
    intro d
    induction d using Nat.strong_induction_on with
    | h d ihd =>
      intro u v hv hvu huv hd
      by_cases hle : u + v ≤ N
      · exact ih u v hv hvu hle
      have heqN : u + v = (N : ℤ) + 1 := by omega
      by_cases hd0 : d = 0
      · have huv_eq : u = v := by omega
        subst huv_eq
        simp [h0, F_self]
      by_cases hv0 : v = 0
      · subst hv0
        simp [F_zero_right P h0 h1 hneg, sq]
      by_cases hv1 : v = 1
      · subst hv1
        rw [F_one_right P h0 h1]
      by_cases hd1 : d = 1
      · have hu_eq : u = v + 1 := by omega
        subst hu_eq
        have hodd' := hodd v
        unfold F D
        rw [show v + 1 + v = 2 * v + 1 by ring, show v + 1 - v = 1 by ring,
          show v + 1 + 1 = v + 2 by ring, show v + 1 - 1 = v by ring, h1, mul_one, hodd']
        ring
      by_cases hd2 : d = 2
      · have hu_eq : u = v + 2 := by omega
        subst hu_eq
        have hev' := heven (v + 1)
        unfold F D
        rw [show v + 2 + v = 2 * (v + 1) by ring, show v + 2 - v = 2 by ring,
          show v + 2 + 1 = (v + 1) + 2 by ring, show v + 2 - 1 = v + 1 by ring]
        rw [show v + 1 - 2 = v - 1 by ring, show v + 1 - 1 = v by ring,
          show v + 1 + 1 = v + 2 by ring] at hev'
        linear_combination hev'
      -- Now `v ≥ 2` and `d = u - v ≥ 3`.
      have hprev : P (u + v) * P (u - v - 2) = F P (u - 1) (v + 1) := by
        have h := ihd (d - 2) (by omega) (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega)
        simpa [show (u - 1) + (v + 1) = u + v by ring,
               show (u - 1) - (v + 1) = u - v - 2 by ring] using h
      have h1_ih : P (u + v - 2) * P (u - v - 2) = F P (u - 2) v := by
        have h := ih (u - 2) v (by omega) (by omega) (by omega)
        simpa [show (u - 2) + v = u + v - 2 by ring,
               show (u - 2) - v = u - v - 2 by ring] using h
      have h2_ih : P (u + v - 2) * P (u - v) = F P (u - 1) (v - 1) := by
        have h := ih (u - 1) (v - 1) (by omega) (by omega) (by omega)
        simpa [show (u - 1) + (v - 1) = u + v - 2 by ring,
               show (u - 1) - (v - 1) = u - v by ring] using h
      have hAu : P (u + 1) * P (u - 3) = F P (u - 1) 2 := by
        have h := ih (u - 1) 2 (by omega) (by omega) (by omega)
        simpa [show (u - 1) + 2 = u + 1 by ring, show (u - 1) - 2 = u - 3 by ring] using h
      have hAv : P (v + 2) * P (v - 2) = F P v 2 :=
        ih v 2 (by omega) (by omega) (by omega)
      have hBu := hB (u - 1) (by omega) (by omega)
      simp only [show u - 1 + 2 = u + 1 by ring, show u - 1 - 1 = u - 2 by ring,
        show u - 1 - 2 = u - 3 by ring, show u - 1 + 1 = u by ring] at hBu
      have hBv := hB v (by omega) (by omega)
      have hsymm := eds_F_symm_step P h1 hAu hAv hBu hBv
      have hnz : P 2 * P 3 * P (u + v - 2) * P (u - v - 2) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
        · exact hne 2 (by omega)
        · exact hne 3 (by omega)
        · exact hne (u + v - 2) (by omega)
        · exact hne (u - v - 2) (by omega)
      apply mul_left_cancel₀ hnz
      linear_combination
        P 2 * P 3 * P (u + v - 2) * P (u - v) * hprev
        + P 2 * P 3 * F P (u - 1) (v + 1) * h2_ih
        - P 2 * P 3 * F P u v * h1_ih
        - hsymm

end EDS

section Ladder

variable {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K)

omit [CharZero K] in
private lemma mk_C_eq_zero_iff (p : K[X]) :
    CoordinateRing.mk W.toAffine (C p) = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h' : p • (1 : W.toAffine.CoordinateRing) +
        (0 : K[X]) • CoordinateRing.mk W.toAffine X = 0 := by
      rw [CoordinateRing.smul, CoordinateRing.smul, map_zero, map_zero, zero_mul, add_zero, mul_one]
      exact h
    exact (CoordinateRing.smul_basis_eq_zero h').1
  · rintro rfl
    simp

omit [CharZero K] in
private lemma mk_C_injective :
    Function.Injective (fun p : K[X] => CoordinateRing.mk W.toAffine (C p)) := by
  intro p q h
  dsimp only at h
  have hsub : CoordinateRing.mk W.toAffine (C (p - q)) = 0 := by
    rw [map_sub, map_sub, h, sub_self]
  exact sub_eq_zero.mp ((mk_C_eq_zero_iff W (p - q)).mp hsub)

private lemma mk_Ψ_ne_zero (n : ℤ) (hn : n ≠ 0) :
    CoordinateRing.mk W.toAffine (W.Ψ n) ≠ 0 := by
  intro h0
  have hsq : CoordinateRing.mk W.toAffine (C (W.ΨSq n)) = 0 := by
    rw [← CoordinateRing.mk_Ψ_sq, h0, zero_pow two_ne_zero]
  have hΨSq0 : W.ΨSq n = 0 := (mk_C_eq_zero_iff W (W.ΨSq n)).mp hsq
  have hnK : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  exact W.ΨSq_ne_zero hnK hΨSq0

omit [CharZero K] in
private lemma preΨ₄_add_Ψ₂Sq_sq :
    W.preΨ₄ + W.Ψ₂Sq ^ 2 = (6 * X ^ 2 + C W.b₂ * X + C W.b₄) * W.Ψ₃ := by
  unfold WeierstrassCurve.preΨ₄ WeierstrassCurve.Ψ₂Sq WeierstrassCurve.Ψ₃
    WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

omit [CharZero K] in
private lemma mk_C_Φ (n : ℤ) :
    CoordinateRing.mk W.toAffine (C (W.Φ n)) =
      CoordinateRing.mk W.toAffine (C X) * CoordinateRing.mk W.toAffine (W.Ψ n) ^ 2 -
        CoordinateRing.mk W.toAffine (W.Ψ (n + 1)) * CoordinateRing.mk W.toAffine (W.Ψ (n - 1)) := by
  rw [WeierstrassCurve.Φ, map_sub, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul,
    CoordinateRing.mk_Ψ_sq]
  congr 1
  simp only [WeierstrassCurve.Ψ, map_mul, apply_ite C, apply_ite (CoordinateRing.mk W.toAffine),
    Int.even_add, Int.even_sub, Int.not_even_one, iff_false]
  split_ifs
  · simp [map_one]
  · rw [mul_mul_mul_comm, ← sq, CoordinateRing.mk_ψ₂_sq]

omit [CharZero K] in
private lemma Phi_sub_X_ΨSq_sq (m : ℤ) :
    (W.Φ m - X * W.ΨSq m) ^ 2 = W.ΨSq (m + 1) * W.ΨSq (m - 1) := by
  apply mk_C_injective W
  simp only [map_pow, map_sub, map_mul, mk_C_Φ, ← CoordinateRing.mk_Ψ_sq]
  ring

private lemma Phi_ΨSq_ladder (m : ℤ) (hm : 2 ≤ m) :
    W.Φ (m + 1) * W.ΨSq (m - 1) + W.Φ (m - 1) * W.ΨSq (m + 1) =
      2 * W.Φ m * X * (W.Φ m + X * W.ΨSq m) + C W.b₂ * W.Φ m * X * W.ΨSq m +
        C W.b₄ * (W.Φ m + X * W.ΨSq m) * W.ΨSq m + C W.b₆ * W.ΨSq m ^ 2 := by
  let P : ℤ → W.toAffine.CoordinateRing := fun n => CoordinateRing.mk W.toAffine (W.Ψ n)
  have hP0 : P 0 = 0 := by simp [P]
  have hP1 : P 1 = 1 := by simp [P]
  have hPneg : ∀ n, P (-n) = -P n := fun n => by simp [P]
  have hPne : ∀ n : ℤ, n ≠ 0 → P n ≠ 0 := mk_Ψ_ne_zero W
  have hPeven : ∀ k : ℤ, P (2 * k) * P 2 =
      P (k - 1) ^ 2 * P k * P (k + 2) - P (k - 2) * P k * P (k + 1) ^ 2 := by
    intro k
    dsimp only [P]
    rw [W.Ψ_two, ← map_mul, W.Ψ_even]
    simp only [map_sub, map_mul, map_pow]
  have hPodd : ∀ k : ℤ, P (2 * k + 1) =
      P (k + 2) * P k ^ 3 - P (k - 1) * P (k + 1) ^ 3 := by
    intro k
    dsimp only [P]
    rw [W.Ψ_odd]
    have hpoly : CoordinateRing.mk W.toAffine W.toAffine.polynomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simp only [map_add, map_sub, map_mul, map_pow, hpoly, zero_mul, add_zero]
  have hA := eds_main P hP0 hP1 hPneg hPne hPeven hPodd (m + 2).toNat
  have hB := eds_B_of_A P hP0 hP1 hPne (m + 2).toNat hA m hm (by omega)
  have hP2_eq : P 2 = CoordinateRing.mk W.toAffine W.ψ₂ :=
    congrArg (CoordinateRing.mk W.toAffine) W.Ψ_two
  have hsq : P 2 ^ 2 = CoordinateRing.mk W.toAffine (C W.Ψ₂Sq) := by
    rw [hP2_eq]
    exact CoordinateRing.mk_ψ₂_sq W
  have hP4 : P 4 + P 2 ^ 5 =
      CoordinateRing.mk W.toAffine (C (6 * X ^ 2 + C W.b₂ * X + C W.b₄)) * P 2 * P 3 := by
    have h4 : P 4 = CoordinateRing.mk W.toAffine (C W.preΨ₄) * P 2 := by
      dsimp only [P]
      rw [W.Ψ_four, W.Ψ_two, map_mul]
    have h3 : P 3 = CoordinateRing.mk W.toAffine (C W.Ψ₃) := by
      dsimp only [P]
      rw [W.Ψ_three]
    have h5 : P 2 ^ 5 = CoordinateRing.mk W.toAffine (C (W.Ψ₂Sq ^ 2)) * P 2 := by
      calc P 2 ^ 5 = (P 2 ^ 2) ^ 2 * P 2 := by ring
        _ = CoordinateRing.mk W.toAffine (C (W.Ψ₂Sq ^ 2)) * P 2 := by
          rw [hsq, ← map_pow, ← map_pow]
    rw [h4, h5, h3, ← add_mul, ← map_add, ← map_add, preΨ₄_add_Ψ₂Sq_sq W, map_mul, map_mul]
    ring
  have hB_simp :
      P (m + 2) * P (m - 1) ^ 2 + P (m - 2) * P (m + 1) ^ 2 + P 2 ^ 2 * P m ^ 3 =
        CoordinateRing.mk W.toAffine (C (6 * X ^ 2 + C W.b₂ * X + C W.b₄)) *
          P m * P (m - 1) * P (m + 1) := by
    apply mul_left_cancel₀ (mul_ne_zero (hPne 2 (by omega)) (hPne 3 (by omega)))
    rw [hB, hP4]
    ring
  set xr : W.toAffine.CoordinateRing := CoordinateRing.mk W.toAffine (C X)
  set b2r : W.toAffine.CoordinateRing := CoordinateRing.mk W.toAffine (C (C W.b₂))
  set b4r : W.toAffine.CoordinateRing := CoordinateRing.mk W.toAffine (C (C W.b₄))
  set b6r : W.toAffine.CoordinateRing := CoordinateRing.mk W.toAffine (C (C W.b₆))
  have hΨ₂ : P 2 ^ 2 = 4 * xr ^ 3 + b2r * xr ^ 2 + 2 * b4r * xr + b6r := by
    rw [hsq, WeierstrassCurve.Ψ₂Sq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    rfl
  have h6 : CoordinateRing.mk W.toAffine (C (6 * X ^ 2 + C W.b₂ * X + C W.b₄)) =
      6 * xr ^ 2 + b2r * xr + b4r := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    rfl
  rw [h6] at hB_simp
  have hmkΨ : ∀ k : ℤ, CoordinateRing.mk W.toAffine (W.Ψ k) = P k := fun _ => rfl
  have hxr : CoordinateRing.mk W.toAffine (C X) = xr := rfl
  have hb2r : CoordinateRing.mk W.toAffine (C (C W.b₂)) = b2r := rfl
  have hb4r : CoordinateRing.mk W.toAffine (C (C W.b₄)) = b4r := rfl
  have hb6r : CoordinateRing.mk W.toAffine (C (C W.b₆)) = b6r := rfl
  apply mk_C_injective W
  simp only [map_add, map_mul, map_pow, map_ofNat, mk_C_Φ, ← CoordinateRing.mk_Ψ_sq,
    hmkΨ, hxr, hb2r, hb4r, hb6r]
  rw [show m + 1 + 1 = m + 2 by ring, show m + 1 - 1 = m by ring,
    show m - 1 + 1 = m by ring, show m - 1 - 1 = m - 2 by ring]
  linear_combination -P m * hB_simp + P m ^ 4 * hΨ₂

end Ladder

section TorsionBound

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] (W : WeierstrassCurve K)

omit [CharZero K] [DecidableEq K] in
private lemma two_mul_add_eq_sq_Ψ₂Sq {x y : K} (heq : W.toAffine.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = W.Ψ₂Sq.eval x := by
  have heq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using heq
  unfold WeierstrassCurve.Ψ₂Sq WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination 4 * heq'

omit [CharZero K] in
private lemma double_x_eq {x y : K} {h : W.toAffine.Nonsingular x y}
    (h2 : 2 • (Point.some (W' := W.toAffine) x y h) ≠ 0) :
    (W.ΨSq 2).eval x ≠ 0 ∧
      ∃ x₂ y₂ h₂, 2 • (Point.some (W' := W.toAffine) x y h) = Point.some (W' := W.toAffine) x₂ y₂ h₂ ∧
        x₂ = (W.Φ 2).eval x / (W.ΨSq 2).eval x := by
  have hP2 : 2 • (Point.some (W' := W.toAffine) x y h) =
      Point.some (W' := W.toAffine) x y h + Point.some (W' := W.toAffine) x y h := two_nsmul _
  have hy : y ≠ W.toAffine.negY x y := by
    intro heq
    apply h2
    rw [hP2, Point.add_of_Y_eq rfl heq]
  have hdenom : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0
    apply hy
    rw [WeierstrassCurve.Affine.negY]
    change y = -y - W.a₁ * x - W.a₃
    linear_combination h0
  have hΨ₂ : (W.ΨSq 2).eval x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [W.ΨSq_two, two_mul_add_eq_sq_Ψ₂Sq W h.1]
  have hΨ₂_ne : (W.ΨSq 2).eval x ≠ 0 := by
    rw [hΨ₂]
    exact pow_ne_zero 2 hdenom
  refine ⟨hΨ₂_ne, ?_⟩
  rw [hP2, Point.add_of_Y_ne hy]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
  have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h.1
  rw [hΨ₂, W.Φ_two]
  unfold WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  have hden2 : (y - W.toAffine.negY x y) = 2 * y + W.a₁ * x + W.a₃ := by
    rw [WeierstrassCurve.Affine.negY]
    change y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃
    ring
  rw [hden2]
  set d : K := 2 * y + W.a₁ * x + W.a₃ with hd_def
  set num : K := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y with hnum_def
  change (num / d) ^ 2 + W.a₁ * (num / d) - W.a₂ - x - x = _
  rw [eq_div_iff (pow_ne_zero 2 hdenom)]
  have h1 : (num / d) ^ 2 * d ^ 2 = num ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdenom)]
  have h2' : W.a₁ * (num / d) * d ^ 2 = W.a₁ * num * d := by
    calc W.a₁ * (num / d) * d ^ 2 = W.a₁ * ((num / d) * d) * d := by ring
      _ = W.a₁ * num * d := by rw [div_mul_cancel₀ _ hdenom]
  have hlhs : ((num / d) ^ 2 + W.a₁ * (num / d) - W.a₂ - x - x) * d ^ 2 =
      num ^ 2 + W.a₁ * num * d - (W.a₂ + 2 * x) * d ^ 2 := by
    linear_combination h1 + h2'
  rw [hlhs, hd_def, hnum_def]
  linear_combination -(4 * (2 * x + W.a₂) + W.a₁ ^ 2) * heq

omit [CharZero K] in
private lemma add_sub_x_sum {u v x y : K}
    {hQ : W.toAffine.Nonsingular u v} {hP : W.toAffine.Nonsingular x y}
    (hux : u ≠ x) :
    ∃ x₁ y₁ h₁ x₂ y₂ h₂,
      Point.some (W' := W.toAffine) u v hQ + Point.some (W' := W.toAffine) x y hP =
        Point.some (W' := W.toAffine) x₁ y₁ h₁ ∧
      Point.some (W' := W.toAffine) u v hQ - Point.some (W' := W.toAffine) x y hP =
        Point.some (W' := W.toAffine) x₂ y₂ h₂ ∧
      x₁ + x₂ = (2 * u * x * (u + x) + W.b₂ * u * x + W.b₄ * (u + x) + W.b₆) / (u - x) ^ 2 := by
  have hadd : Point.some (W' := W.toAffine) u v hQ + Point.some (W' := W.toAffine) x y hP =
      Point.some (W' := W.toAffine)
        (W.toAffine.addX u x (W.toAffine.slope u x v y))
        (W.toAffine.addY u x v (W.toAffine.slope u x v y))
        (nonsingular_add hQ hP (fun h => hux h.1)) :=
    Point.add_of_X_ne hux
  have hsub : Point.some (W' := W.toAffine) u v hQ - Point.some (W' := W.toAffine) x y hP =
      Point.some (W' := W.toAffine)
        (W.toAffine.addX u x (W.toAffine.slope u x v (W.toAffine.negY x y)))
        (W.toAffine.addY u x v (W.toAffine.slope u x v (W.toAffine.negY x y)))
        (nonsingular_add hQ ((nonsingular_neg x y).mpr hP) (fun h => hux h.1)) := by
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hux]
  refine ⟨_, _, _, _, _, _, hadd, hsub, ?_⟩
  rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_X_ne hux, WeierstrassCurve.Affine.slope_of_X_ne hux,
    WeierstrassCurve.Affine.negY]
  have heqQ : v ^ 2 + W.a₁ * u * v + W.a₃ * v = u ^ 3 + W.a₂ * u ^ 2 + W.a₄ * u + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hQ.1
  have heqP : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hP.1
  have hux' : u - x ≠ 0 := sub_ne_zero.mpr hux
  unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  change (((v - y) / (u - x)) ^ 2 + W.a₁ * ((v - y) / (u - x)) - W.a₂ - u - x) +
      (((v - (-y - W.a₁ * x - W.a₃)) / (u - x)) ^ 2 +
        W.a₁ * ((v - (-y - W.a₁ * x - W.a₃)) / (u - x)) - W.a₂ - u - x) = _
  field_simp [hux']
  linear_combination 2 * heqQ + 2 * heqP

private lemma nsmul_x_eq_div {x y : K} {h : W.toAffine.Nonsingular x y} :
    ∀ k : ℕ, 1 ≤ k →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → j • Point.some (W' := W.toAffine) x y h ≠ 0) →
      (W.ΨSq k).eval x ≠ 0 ∧
        ∃ xk yk hk, k • Point.some (W' := W.toAffine) x y h = Point.some (W' := W.toAffine) xk yk hk ∧
          xk = (W.Φ k).eval x / (W.ΨSq k).eval x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk1 hnz
    by_cases hk_1 : k = 1
    · subst hk_1
      refine ⟨by simp, x, y, h, one_nsmul _, by simp⟩
    by_cases hk_2 : k = 2
    · subst hk_2
      exact double_x_eq W (hnz 2 (by omega) le_rfl)
    -- Now `k ≥ 3`; let `m = k - 1 ≥ 2`.
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hm2 : 2 ≤ m := by omega
    obtain ⟨hΨm, xm, ym, hmP, hP_m, hxm⟩ :=
      ihk m (by omega) (by omega) (fun j hj1 hjm => hnz j hj1 (by omega))
    obtain ⟨hΨm1, xm1, ym1, hm1P, hP_m1, hxm1⟩ :=
      ihk (m - 1) (by omega) (by omega) (fun j hj1 hjm => hnz j hj1 (by omega))
    -- Show `xm ≠ x`, because `m • P = ±P` would give `(m - 1) • P = 0` or `(m + 1) • P = 0`.
    have hxm_ne : xm ≠ x := by
      intro hxeq
      have hcases := WeierstrassCurve.Affine.Y_eq_of_X_eq hmP.1 h.1 hxeq
      rcases hcases with hyeq | hyneg
      · apply hnz (m - 1) (by omega) (by omega)
        have hEq : m • Point.some (W' := W.toAffine) x y h = Point.some (W' := W.toAffine) x y h := by
          rw [hP_m]
          simp [hxeq, hyeq]
        have : (m - 1) • Point.some (W' := W.toAffine) x y h + 1 • Point.some (W' := W.toAffine) x y h =
            Point.some (W' := W.toAffine) x y h := by
          rw [← add_nsmul, Nat.sub_add_cancel (by omega), hEq]
        rw [one_nsmul] at this
        exact add_right_cancel (this.trans (zero_add _).symm)
      · apply hnz (m + 1) (by omega) le_rfl
        have hEq : m • Point.some (W' := W.toAffine) x y h = -(Point.some (W' := W.toAffine) x y h) := by
          rw [hP_m, Point.neg_some]
          simp [hxeq, hyneg]
        rw [add_nsmul, one_nsmul, hEq, neg_add_cancel]
    -- Show `(W.ΨSq (m + 1)).eval x ≠ 0` using `(Φ_m - X ΨSq_m)^2 = ΨSq_{m+1} * ΨSq_{m-1}`.
    have hsq_id := congrArg (Polynomial.eval x) (Phi_sub_X_ΨSq_sq W m)
    simp only [eval_pow, eval_sub, eval_mul, eval_X] at hsq_id
    have hdiff_ne : (W.Φ m).eval x - x * (W.ΨSq m).eval x ≠ 0 := by
      intro h0
      apply hxm_ne
      rw [hxm, div_eq_iff hΨm]
      linear_combination h0
    have hΨm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hΨmp1_cast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    have hΨmp1_ne : (W.ΨSq ((m + 1 : ℕ) : ℤ)).eval x ≠ 0 := by
      intro h0
      rw [hΨmp1_cast] at h0
      rw [h0, zero_mul] at hsq_id
      exact pow_ne_zero 2 hdiff_ne hsq_id
    refine ⟨hΨmp1_ne, ?_⟩
    -- Compute `(m + 1) • P` and `(m - 1) • P` via `add_sub_x_sum`.
    obtain ⟨x₁, y₁, h₁, x₂, y₂, h₂, hadd, hsub, hsum⟩ :=
      add_sub_x_sum W (hQ := hmP) (hP := h) hxm_ne
    have hP_mp1 : (m + 1) • Point.some (W' := W.toAffine) x y h = Point.some (W' := W.toAffine) x₁ y₁ h₁ := by
      rw [add_nsmul, one_nsmul, hP_m, hadd]
    have hP_mm1 : (m - 1) • Point.some (W' := W.toAffine) x y h = Point.some (W' := W.toAffine) x₂ y₂ h₂ := by
      have hm_eq : (m - 1) • Point.some (W' := W.toAffine) x y h =
          m • Point.some (W' := W.toAffine) x y h - Point.some (W' := W.toAffine) x y h := by
        apply eq_sub_of_add_eq
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [hm_eq, hP_m, hsub]
    have hx₂_eq : x₂ = xm1 := by
      have hEq : Point.some (W' := W.toAffine) x₂ y₂ h₂ = Point.some (W' := W.toAffine) xm1 ym1 hm1P :=
        hP_mm1.symm.trans hP_m1
      exact (Point.some.inj hEq).1
    refine ⟨x₁, y₁, h₁, hP_mp1, ?_⟩
    have hlad := congrArg (Polynomial.eval x) (Phi_ΨSq_ladder W m (by omega))
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hlad
    rw [hΨmp1_cast]
    rw [hΨm1_cast] at hΨm1 hxm1
    rw [hΨmp1_cast] at hΨmp1_ne
    have hsum_mul : (x₁ + xm1) * (xm - x) ^ 2 =
        2 * xm * x * (xm + x) + W.b₂ * xm * x + W.b₄ * (xm + x) + W.b₆ := by
      rw [← hx₂_eq, hsum, div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hxm_ne))]
    rw [hxm, hxm1] at hsum_mul
    have hcleared :
        (x₁ * (W.ΨSq ((m : ℤ) - 1)).eval x + (W.Φ ((m : ℤ) - 1)).eval x) *
          ((W.Φ m).eval x - x * (W.ΨSq m).eval x) ^ 2 =
        (W.ΨSq ((m : ℤ) - 1)).eval x *
          (2 * (W.Φ m).eval x * x * ((W.Φ m).eval x + x * (W.ΨSq m).eval x) +
            W.b₂ * (W.Φ m).eval x * x * (W.ΨSq m).eval x +
            W.b₄ * ((W.Φ m).eval x + x * (W.ΨSq m).eval x) * (W.ΨSq m).eval x +
            W.b₆ * (W.ΨSq m).eval x ^ 2) := by
      have htmp := congrArg (fun t => t * (W.ΨSq m).eval x ^ 2 * (W.ΨSq ((m : ℤ) - 1)).eval x) hsum_mul
      field_simp [hΨm, hΨm1] at htmp
      linear_combination htmp
    rw [hsq_id, ← hlad] at hcleared
    have hfinal :
        (W.ΨSq ((m : ℤ) - 1)).eval x ^ 2 *
          (x₁ * (W.ΨSq ((m : ℤ) + 1)).eval x - (W.Φ ((m : ℤ) + 1)).eval x) = 0 := by
      linear_combination hcleared
    have hlin : x₁ * (W.ΨSq ((m : ℤ) + 1)).eval x - (W.Φ ((m : ℤ) + 1)).eval x = 0 :=
      (mul_eq_zero.mp hfinal).resolve_left (pow_ne_zero 2 hΨm1)
    exact (eq_div_iff hΨmp1_ne).mpr (sub_eq_zero.mp hlin)

private lemma odd_prime_torsion_root {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x y : K} {h : W.toAffine.Nonsingular x y}
    (htors : p • Point.some (W' := W.toAffine) x y h = 0) :
    (W.preΨ' p).eval x = 0 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hord : addOrderOf (Point.some (W' := W.toAffine) x y h) = p := by
    have hdvd : addOrderOf (Point.some (W' := W.toAffine) x y h) ∣ p :=
      addOrderOf_dvd_of_nsmul_eq_zero htors
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso
      have h0 := addOrderOf_nsmul_eq_zero (Point.some (W' := W.toAffine) x y h)
      rw [h1, one_nsmul] at h0
      exact Point.some_ne_zero _ h0
    · exact hp_eq
  have hnz : ∀ j : ℕ, 1 ≤ j → j ≤ p - 1 → j • Point.some (W' := W.toAffine) x y h ≠ 0 := by
    intro j hj1 hjp h0
    have hdvd : p ∣ j := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨hΨpm1, xpm1, ypm1, hpm1, hPpm1, hxpm1⟩ := nsmul_x_eq_div W (p - 1) (by omega) hnz
  obtain ⟨hΨpm2, _, _, _, _, _⟩ :=
    nsmul_x_eq_div W (p - 2) (by omega) (fun j hj1 hj2 => hnz j hj1 (by omega))
  have hneg_eq : (p - 1) • Point.some (W' := W.toAffine) x y h = -(Point.some (W' := W.toAffine) x y h) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
    exact htors
  have hx_eq : xpm1 = x := by
    have hEq : Point.some (W' := W.toAffine) xpm1 ypm1 hpm1 = Point.some (W' := W.toAffine) x (W.toAffine.negY x y)
        ((nonsingular_neg x y).mpr h) := by
      rw [← hPpm1, hneg_eq, Point.neg_some]
    exact (Point.some.inj hEq).1
  have hzero_diff : (W.Φ ((p - 1 : ℕ) : ℤ)).eval x - x * (W.ΨSq ((p - 1 : ℕ) : ℤ)).eval x = 0 := by
    rw [hx_eq] at hxpm1
    have := (eq_div_iff hΨpm1).mp hxpm1
    linear_combination -this
  have hsq_id := congrArg (Polynomial.eval x) (Phi_sub_X_ΨSq_sq W ((p - 1 : ℕ) : ℤ))
  simp only [eval_pow, eval_sub, eval_mul, eval_X] at hsq_id
  rw [hzero_diff, zero_pow two_ne_zero] at hsq_id
  have hcast1 : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by omega
  have hcast2 : ((p - 1 : ℕ) : ℤ) - 1 = ((p - 2 : ℕ) : ℤ) := by omega
  rw [hcast1, hcast2] at hsq_id
  have hΨp0 : (W.ΨSq (p : ℤ)).eval x = 0 :=
    (mul_eq_zero.mp hsq_id.symm).resolve_right hΨpm2
  have hodd : ¬ Even p := by
    intro hev
    obtain ⟨k, hk⟩ := hev
    have h2dvd : 2 ∣ p := ⟨k, by omega⟩
    rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd with rfl
    exact hp2 rfl
  rw [W.ΨSq_ofNat, if_neg hodd, mul_one, eval_pow] at hΨp0
  exact sq_eq_zero_iff.mp hΨp0

private lemma card_two_torsion_le :
    {P : W.toAffine.Point | 2 • P = 0}.Finite ∧
      {P : W.toAffine.Point | 2 • P = 0}.ncard ≤ 2 ^ 2 := by
  classical
  let S : Finset K := W.Ψ₂Sq.roots.toFinset
  have hS_card : S.card ≤ 3 := by
    have h1 : S.card ≤ W.Ψ₂Sq.roots.card := Multiset.toFinset_card_le _
    have h2 : W.Ψ₂Sq.roots.card ≤ W.Ψ₂Sq.natDegree := Polynomial.card_roots' _
    have h3 : W.Ψ₂Sq.natDegree ≤ 3 := W.natDegree_Ψ₂Sq_le
    omega
  let f : {P : W.toAffine.Point | 2 • P = 0} → Option S := fun ⟨P, hP⟩ =>
    match P, hP with
    | .zero, _ => none
    | .some x y h, hP =>
      some ⟨x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (W.Ψ₂Sq_ne_zero (by exact_mod_cast (by norm_num : (4 : ℕ) ≠ 0)))).mpr (by
        have hy : y = W.toAffine.negY x y := by
          by_contra hne
          change 2 • Point.some (W' := W.toAffine) x y h = 0 at hP
          have h2 : 2 • Point.some (W' := W.toAffine) x y h =
              Point.some (W' := W.toAffine) x y h + Point.some (W' := W.toAffine) x y h := two_nsmul _
          rw [h2, Point.add_of_Y_ne hne] at hP
          exact Point.some_ne_zero _ hP
        have hlin : 2 * y + W.a₁ * x + W.a₃ = 0 := by
          rw [WeierstrassCurve.Affine.negY] at hy
          change y = -y - W.a₁ * x - W.a₃ at hy
          linear_combination hy
        rw [Polynomial.IsRoot, ← two_mul_add_eq_sq_Ψ₂Sq W h.1, hlin, zero_pow two_ne_zero]))⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hfeq
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [f] at hfeq
    · simp [f] at hfeq
    · simp only [f, Option.some.injEq, Subtype.mk.injEq] at hfeq
      subst hfeq
      have hy₁ : y₁ = W.toAffine.negY x₁ y₁ := by
        by_contra hne
        change 2 • Point.some (W' := W.toAffine) x₁ y₁ h₁ = 0 at hP₁
        have h2 : 2 • Point.some (W' := W.toAffine) x₁ y₁ h₁ =
            Point.some (W' := W.toAffine) x₁ y₁ h₁ + Point.some (W' := W.toAffine) x₁ y₁ h₁ := two_nsmul _
        rw [h2, Point.add_of_Y_ne hne] at hP₁
        exact Point.some_ne_zero _ hP₁
      have hy₂ : y₂ = W.toAffine.negY x₁ y₂ := by
        by_contra hne
        change 2 • Point.some (W' := W.toAffine) x₁ y₂ h₂ = 0 at hP₂
        have h2 : 2 • Point.some (W' := W.toAffine) x₁ y₂ h₂ =
            Point.some (W' := W.toAffine) x₁ y₂ h₂ + Point.some (W' := W.toAffine) x₁ y₂ h₂ := two_nsmul _
        rw [h2, Point.add_of_Y_ne hne] at hP₂
        exact Point.some_ne_zero _ hP₂
      have hy_eq : y₁ = y₂ := by
        rw [WeierstrassCurve.Affine.negY] at hy₁ hy₂
        change y₁ = -y₁ - W.a₁ * x₁ - W.a₃ at hy₁
        change y₂ = -y₂ - W.a₁ * x₁ - W.a₃ at hy₂
        linear_combination (1 / 2 : K) * (hy₁ - hy₂)
      subst hy_eq
      rfl
  have hfin : Finite {P : W.toAffine.Point | 2 • P = 0} := Finite.of_injective f hf_inj
  have hsetfin : {P : W.toAffine.Point | 2 • P = 0}.Finite := Set.toFinite _
  refine ⟨hsetfin, ?_⟩
  have hle : Nat.card {P : W.toAffine.Point | 2 • P = 0} ≤ Nat.card (Option S) :=
    Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Option S),
    Fintype.card_option, Fintype.card_coe] at hle
  omega

private lemma card_odd_prime_torsion_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    {P : W.toAffine.Point | p • P = 0}.Finite ∧
      {P : W.toAffine.Point | p • P = 0}.ncard ≤ p ^ 2 := by
  classical
  have hodd : ¬ Even p := by
    intro ⟨k, hk⟩
    have h2 : 2 ∣ p := ⟨k, by omega⟩
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
  let S : Finset K := (W.preΨ' p).roots.toFinset
  have hS_card : S.card ≤ (p ^ 2 - 1) / 2 := by
    have h1 : S.card ≤ (W.preΨ' p).roots.card := Multiset.toFinset_card_le _
    have h2 : (W.preΨ' p).roots.card ≤ (W.preΨ' p).natDegree := Polynomial.card_roots' _
    have h3 : (W.preΨ' p).natDegree ≤ (p ^ 2 - if Even p then 4 else 1) / 2 :=
      W.natDegree_preΨ'_le p
    rw [if_neg hodd] at h3
    omega
  -- Choose a canonical `y₀ x` for each `x` with `∃ y, W.toAffine.Equation x y`.
  let y₀ : K → K := fun x =>
    if hex : ∃ y : K, W.toAffine.Equation x y then hex.choose else 0
  let f : {P : W.toAffine.Point | p • P = 0} → Option (S × Bool) := fun ⟨P, hP⟩ =>
    match P, hP with
    | .zero, _ => none
    | .some x y h, hP =>
      let hx : x ∈ S := Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (W.preΨ'_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero))).mpr
          (odd_prime_torsion_root W hp hp2 hP))
      some (⟨x, hx⟩, decide (y = y₀ x))
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hfeq
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [f] at hfeq
    · simp [f] at hfeq
    · simp only [f, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hfeq
      obtain ⟨hx, hb⟩ := hfeq
      subst hx
      have hex : ∃ y : K, W.toAffine.Equation x₁ y := ⟨y₁, h₁.1⟩
      have hy₀_eq : W.toAffine.Equation x₁ (y₀ x₁) := by
        dsimp only [y₀]
        rw [dif_pos hex]
        exact hex.choose_spec
      have h1_cases := WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hy₀_eq rfl
      have h2_cases := WeierstrassCurve.Affine.Y_eq_of_X_eq h₂.1 hy₀_eq rfl
      have hy_eq : y₁ = y₂ := by
        by_cases h1y : y₁ = y₀ x₁
        · have h2y : y₂ = y₀ x₁ := by
            have : decide (y₁ = y₀ x₁) = true := decide_eq_true h1y
            rw [this] at hb
            exact of_decide_eq_true hb.symm
          exact h1y.trans h2y.symm
        · have h2y : y₂ ≠ y₀ x₁ := by
            have : decide (y₁ = y₀ x₁) = false := decide_eq_false h1y
            rw [this] at hb
            exact of_decide_eq_false hb.symm
          exact (h1_cases.resolve_left h1y).trans (h2_cases.resolve_left h2y).symm
      subst hy_eq
      rfl
  have hfin : Finite {P : W.toAffine.Point | p • P = 0} := Finite.of_injective f hf_inj
  have hsetfin : {P : W.toAffine.Point | p • P = 0}.Finite := Set.toFinite _
  refine ⟨hsetfin, ?_⟩
  have hle : Nat.card {P : W.toAffine.Point | p • P = 0} ≤ Nat.card (Option (S × Bool)) :=
    Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Option (S × Bool)),
    Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hle
  have hp_odd_sq : 1 + 2 * ((p ^ 2 - 1) / 2) = p ^ 2 := by
    have h1 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
    have h2 : Even (p ^ 2 - 1) := by
      have hpodd : Odd p := Nat.not_even_iff_odd.mp hodd
      obtain ⟨k, rfl⟩ := hpodd
      exact ⟨2 * k ^ 2 + 2 * k, by ring_nf; omega⟩
    obtain ⟨m, hm⟩ := h2
    omega
  omega

private lemma card_prime_torsion_le {p : ℕ} (hp : p.Prime) :
    {P : W.toAffine.Point | p • P = 0}.Finite ∧
      {P : W.toAffine.Point | p • P = 0}.ncard ≤ p ^ 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact card_two_torsion_le W
  · exact card_odd_prime_torsion_le W hp hp2

private lemma card_mul_ker_le {G : Type*} [AddCommGroup G] {a b : ℕ}
    (ha : {x : G | a • x = 0}.Finite) (hb : {x : G | b • x = 0}.Finite) :
    {x : G | (a * b) • x = 0}.Finite ∧
      {x : G | (a * b) • x = 0}.ncard ≤
        {x : G | a • x = 0}.ncard * {x : G | b • x = 0}.ncard := by
  classical
  -- Map `x ∈ G[a * b]` to `(a • x ∈ G[b], x - rep (a • x) ∈ G[a])`.
  let rep : G → G := fun y =>
    if hex : ∃ z : G, a • z = y then hex.choose else 0
  let φ : {x : G | (a * b) • x = 0} → {y : G | b • y = 0} × {z : G | a • z = 0} :=
    fun ⟨x, hx⟩ =>
      have hy : b • (a • x) = 0 := by
        rw [← mul_nsmul]
        exact hx
      have hex : ∃ z : G, a • z = a • x := ⟨x, rfl⟩
      have hrep : a • rep (a • x) = a • x := by
        dsimp only [rep]
        rw [dif_pos hex]
        exact hex.choose_spec
      have hz : a • (x - rep (a • x)) = 0 := by
        rw [smul_sub, hrep, sub_self]
      (⟨a • x, hy⟩, ⟨x - rep (a • x), hz⟩)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at hEq
    obtain ⟨hy, hz⟩ := hEq
    rw [hy] at hz
    exact Subtype.ext (sub_left_inj.mp hz)
  have _ : Finite {y : G | b • y = 0} := hb.to_subtype
  have _ : Finite {z : G | a • z = 0} := ha.to_subtype
  have hfin : Finite {x : G | (a * b) • x = 0} := Finite.of_injective φ hφ_inj
  have hsetfin : {x : G | (a * b) • x = 0}.Finite := Set.toFinite _
  refine ⟨hsetfin, ?_⟩
  have hle : Nat.card {x : G | (a * b) • x = 0} ≤
      Nat.card ({y : G | b • y = 0} × {z : G | a • z = 0}) :=
    Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  exact hle.trans_eq (mul_comm _ _)

private lemma card_torsion_le :
    ∀ N : ℕ, 0 < N →
      {P : W.toAffine.Point | N • P = 0}.Finite ∧
        {P : W.toAffine.Point | N • P = 0}.ncard ≤ N ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ihN =>
    intro hN
    by_cases h1 : N = 1
    · subst h1
      have heq : {P : W.toAffine.Point | 1 • P = 0} = {0} := by
        ext P; simp
      rw [heq]
      exact ⟨Set.finite_singleton 0, by simp⟩
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m, rfl⟩ := hdvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by simp [hm0] at hN
    have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
    obtain ⟨hfin_p, hcard_p⟩ := card_prime_torsion_le W hp
    obtain ⟨hfin_m, hcard_m⟩ := ihN m hm_lt hm_pos
    obtain ⟨hfin_pm, hcard_pm⟩ := card_mul_ker_le hfin_p hfin_m
    refine ⟨hfin_pm, le_trans hcard_pm ?_⟩
    calc {P : W.toAffine.Point | p • P = 0}.ncard * {P : W.toAffine.Point | m • P = 0}.ncard
        ≤ p ^ 2 * m ^ 2 := Nat.mul_le_mul hcard_p hcard_m
      _ = (p * m) ^ 2 := by ring

end TorsionBound

end Mo434278H2Proof

theorem OMA.solution : OMA.R_mo_434278_R1.H2 := by
  classical
  intro K _ _ E _ N hN
  exact Mo434278H2Proof.card_torsion_le E N hN
