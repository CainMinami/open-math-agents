import OMAStatements.S_oeis_a368773_c2
/-
# Proof sketch

Write `T` for A059450 and `a` for its antidiagonal sums (A368773).

1. Local rules. For `k ≤ n`, `n ≥ 1`, reindexing the second sum gives the partial-sum form
   `T(n,k) = Sum_{j<k} T(n,j) + Sum_{i<n} T(i,k)` (the terms with `i < k` vanish).
   Subtracting such identities gives
   (R0) `T(n+1,0) = 2^n`;
   (R1) `T(m+1,k+1) + 3 T(m,k) = 2 T(m+1,k) + 2 T(m,k+1)` for `k+1 ≤ m`;
   (R2) `T(n+1,n+1) + T(n,n) = 2 T(n+1,n)`.
2. Diagonal generating functions (kernel method, verified by induction). Let `D ∈ ℚ⟦X⟧` be
   defined by `d₀ = 1`, `d_{j+1} = 4 Sum_{i≤j} d_i d_{j-i} - 3 d_j`, so that
   `Q := 4XD² - (1+3X)D + 1 = 0`. Put `M = D(2D-1)`, `L₀ = D`, `L_{d+1} = (2D)^d M`.
   Using `Q = 0`: `L₀ = X(2L₁ - L₀) + 1`, `L₁ = X(2L₂ - 3L₁) + 2L₀ - 1`, and
   `L_{e+2} = X(2L_{e+3} - 3L_{e+2}) + 2L_{e+1}`. Taking coefficients, `U(d,k) = [X^k] L_d`
   satisfies the same rules as `T(d+k,k)` with the same initial values, so by induction on `k`
   and then on `d`, `T(d+k,k) = [X^k] L_d`.
3. Antidiagonals. With `G = (2D)²` and `B = M (1 - XG)⁻¹`, expanding the geometric series
   gives `[X^J] (F (1 - XG)⁻¹) = Sum_{i≤J} [X^{J-i}] (F G^i)`. Since `L_{2i+1} = M G^i` and
   `L_{2i+2} = 2DM G^i`, this yields `a(2J+1) = [X^J] B` and
   `a(2J+2) = [X^J](2DB) + [X^{J+1}] D`. The identity `D + 2XDB = 1 + 3XB` (from `Q = 0`)
   then gives `a(2J+2) = 3 a(2J+1)`.
4. Differential equation. `Q = 0` gives `B(1-9X) = 3 - 2D`, hence for `g = 1 + 4XB`,
   `g(1-9X) = 1 + 3X - 8XD` and `g²(1-9X)² = (1-X)(1-9X) + 16X·Q`, so `g²(1-9X) = 1 - X`.
   Differentiating and cancelling the unit `g`: `(1-X)(1-9X) g' = 4g`. In coefficients, with
   `b_J = [X^J] B = a(2J+1)`: `b₁ = 7b₀` and
   `(J+3) b_{J+2} - (10J+24) b_{J+1} + 9(J+1) b_J = 0`.
5. Substituting `a(2J+1) = b_J`, `a(2J+2) = 3b_J` into Mathar's left side gives
   `2·(step 4 relation)` for odd `n ≥ 5`, and `6·(step 4 relation)` (or `12(b₁ - 7b₀)` at
   `n = 4`, where the `a(0)` term has coefficient 0) for even `n ≥ 4`.

Prior work: R. J. Mathar (the conjecture); M. Somos (bivariate g.f. of A059450, OEIS);
C. Coker, "Enumerating a class of lattice paths", Discrete Math. 271 (2003) (diagonal g.f.s,
the same kernel-method structure as step 2); J.-L. Baril and J. L. Ramírez, arXiv:2511.13446
(the link to hexagonal-packing paths). The proof here is self-contained.
Proof by @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_oeis_a368773_c2_aux

open OMA.S_oeis_a368773_c2 Finset

lemma T_gt {n k : ℕ} (h : n < k) : T n k = 0 := by
  rw [T]; simp [h]

lemma T_00 : T 0 0 = 1 := by
  rw [T]; simp

lemma col_sum (k m : ℕ) :
    ∑ i ∈ range (m + k), T i k = ∑ j ∈ range m, T (m + k - (j + 1)) k := by
  induction m with
  | zero =>
    simp only [zero_add, range_zero, sum_empty]
    exact sum_eq_zero fun i hi => T_gt (mem_range.mp hi)
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega, sum_range_succ, ih, sum_range_succ']
    simp only [show m + k + 1 - (0 + 1) = m + k by omega]
    congr 1
    exact sum_congr rfl fun j _ => by congr 1; omega

lemma T_rec {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    T n k = (∑ j ∈ range k, T n j) + ∑ i ∈ range n, T i k := by
  rw [T, if_neg (by omega), if_neg (by omega),
    Fin.sum_univ_eq_sum_range (fun j => T n j) k,
    Fin.sum_univ_eq_sum_range (fun j => T (n - (j + 1)) k) (n - k)]
  congr 1
  have := col_sum k (n - k)
  rw [show n - k + k = n by omega] at this
  rw [this]

lemma col_zero {n k : ℕ} (h : n ≤ k) : ∑ i ∈ range n, T i k = 0 :=
  sum_eq_zero fun i hi => T_gt (by have := mem_range.mp hi; omega)

lemma R0 (n : ℕ) : T (n + 1) 0 = 2 ^ n := by
  have key : ∀ n, T (n + 1) 0 = ∑ i ∈ range (n + 1), T i 0 := fun n => by
    rw [T_rec (by omega) (by omega)]; simp
  induction n with
  | zero => rw [key]; simp [T_00]
  | succ n ih =>
    rw [key, sum_range_succ, ← key, ih]; ring

lemma R1 {m k : ℕ} (h : k + 1 ≤ m) :
    T (m + 1) (k + 1) + 3 * T m k = 2 * T (m + 1) k + 2 * T m (k + 1) := by
  have e1 := T_rec (n := m + 1) (k := k + 1) (by omega) (by omega)
  have e2 := T_rec (n := m + 1) (k := k) (by omega) (by omega)
  have e3 := T_rec (n := m) (k := k + 1) (by omega) (by omega)
  have e4 := T_rec (n := m) (k := k) (by omega) (by omega)
  rw [sum_range_succ (fun j => T (m + 1) j), sum_range_succ (fun i => T i (k + 1))] at e1
  rw [sum_range_succ (fun i => T i k)] at e2
  rw [sum_range_succ (fun j => T m j)] at e3
  omega

lemma R2 (n : ℕ) : T (n + 1) (n + 1) + T n n = 2 * T (n + 1) n := by
  have e1 := T_rec (n := n + 1) (k := n + 1) (by omega) (by omega)
  have e2 := T_rec (n := n + 1) (k := n) (by omega) (by omega)
  rw [sum_range_succ (fun j => T (n + 1) j), col_zero le_rfl] at e1
  rw [sum_range_succ (fun i => T i n), col_zero le_rfl] at e2
  omega

open PowerSeries

def dd : ℕ → ℚ
  | 0 => 1
  | j + 1 => 4 * ∑ i : Fin (j + 1), dd i * dd (j - i) - 3 * dd j
decreasing_by
  all_goals omega

@[simp] lemma coeff_ofNat_mul' (c : ℕ) [c.AtLeastTwo] (n : ℕ) (F : ℚ⟦X⟧) :
    coeff n ((no_index (OfNat.ofNat c : ℚ⟦X⟧)) * F) = (OfNat.ofNat c : ℚ) * coeff n F := by
  rw [show (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c : ℚ) from (map_ofNat C c).symm, coeff_C_mul]

noncomputable def D : ℚ⟦X⟧ := PowerSeries.mk dd

lemma hQ : 4 * X * D ^ 2 - (1 + 3 * X) * D + 1 = 0 := by
  ext n
  rcases n with _ | j
  · simp [D, dd]
  · have h : dd (j + 1) = 4 * ∑ i ∈ range (j + 1), dd i * dd (j - i) - 3 * dd j := by
      rw [dd, Fin.sum_univ_eq_sum_range (fun i => dd i * dd (j - i)) (j + 1)]
    have h2 : coeff j (D ^ 2) = ∑ i ∈ range (j + 1), dd i * dd (j - i) := by
      rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [D]
    simp only [map_add, map_sub, coeff_one, add_mul, one_mul, mul_assoc]
    rw [show (4 : ℚ⟦X⟧) * (X * D ^ 2) = X * (4 * D ^ 2) by ring,
      show (3 : ℚ⟦X⟧) * (X * D) = X * (3 * D) by ring, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [coeff_ofNat_mul', h2, map_zero]
    simp [D, h]


noncomputable def M : ℚ⟦X⟧ := D * (2 * D - 1)

noncomputable def L : ℕ → ℚ⟦X⟧
  | 0 => D
  | d + 1 => (2 * D) ^ d * M

lemma iL0 : L 0 = X * (2 * L 1 - L 0) + 1 := by
  simp only [L, M, pow_zero, one_mul]
  linear_combination (-1 : ℚ⟦X⟧) * hQ

lemma iL1 : L 1 = X * (2 * L 2 - 3 * L 1) + 2 * L 0 - 1 := by
  simp only [L, M, pow_zero, one_mul, pow_one]
  linear_combination (1 - 2 * D) * hQ

lemma iL2 (e : ℕ) : L (e + 2) = X * (2 * L (e + 3) - 3 * L (e + 2)) + 2 * L (e + 1) := by
  simp only [L, M]
  linear_combination (-2 : ℚ⟦X⟧) * (2 * D) ^ e * (D * (2 * D - 1)) * hQ

lemma U00 : coeff 0 (L 0) = 1 := by simp [L, D, dd]

lemma Ud0 (d : ℕ) : coeff 0 (L (d + 1)) = 2 ^ d := by
  simp [L, M, D, dd, map_ofNat constantCoeff 2]
  norm_num

lemma U0s (k : ℕ) : coeff (k + 1) (L 0) = 2 * coeff k (L 1) - coeff k (L 0) := by
  conv_lhs => rw [iL0]
  simp [coeff_succ_X_mul, coeff_one]

lemma Us (d k : ℕ) : coeff (k + 1) (L (d + 1)) =
    2 * coeff k (L (d + 2)) - 3 * coeff k (L (d + 1)) + 2 * coeff (k + 1) (L d) := by
  rcases d with _ | e
  · conv_lhs => rw [iL1]
    simp [coeff_succ_X_mul, coeff_one]
  · conv_lhs => rw [show e + 1 + 1 = e + 2 by rfl, iL2]
    simp [coeff_succ_X_mul]


lemma TU : ∀ k d, (T (d + k) k : ℚ) = coeff k (L d) := by
  intro k
  induction k with
  | zero =>
    intro d
    rcases d with _ | d
    · simp [T_00, U00]
    · simp [R0, Ud0]
  | succ k ih =>
    intro d
    induction d with
    | zero =>
      have h := R2 k
      have h1 := ih 1
      have h0 := ih 0
      rw [show 1 + k = k + 1 by omega] at h1
      rw [zero_add] at h0 ⊢
      rw [U0s, ← h1, ← h0]
      have h' : ((T (k + 1) (k + 1) + T k k : ℕ) : ℚ) = ((2 * T (k + 1) k : ℕ) : ℚ) := by rw [h]
      push_cast at h'
      linarith
    | succ d ihd =>
      have h := R1 (m := d + 1 + k) (k := k) (by omega)
      have h1 := ih (d + 1)
      have h2 := ih (d + 2)
      rw [show d + 1 + (k + 1) = d + 1 + k + 1 by omega, Us, ← h1, ← h2, ← ihd,
        show d + 2 + k = d + 1 + k + 1 by omega, show d + (k + 1) = d + 1 + k by omega]
      have h' : ((T (d + 1 + k + 1) (k + 1) + 3 * T (d + 1 + k) k : ℕ) : ℚ) =
          ((2 * T (d + 1 + k + 1) k + 2 * T (d + 1 + k) (k + 1) : ℕ) : ℚ) := by rw [h]
      push_cast at h'
      linarith


noncomputable def G : ℚ⟦X⟧ := (2 * D) ^ 2

noncomputable def B : ℚ⟦X⟧ := M * (1 - X * G)⁻¹

lemma hu : (1 - X * G) * (1 - X * G)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma geom (F : ℚ⟦X⟧) (J : ℕ) :
    coeff J (F * (1 - X * G)⁻¹) = ∑ i ∈ range (J + 1), coeff (J - i) (F * G ^ i) := by
  have hg := geom_sum_mul_neg (X * G) (J + 1)
  have key : F * (1 - X * G)⁻¹ = ∑ i ∈ range (J + 1), X ^ i * (F * G ^ i) +
      X ^ (J + 1) * (F * G ^ (J + 1) * (1 - X * G)⁻¹) := by
    have e : ∑ i ∈ range (J + 1), X ^ i * (F * G ^ i) = F * ∑ i ∈ range (J + 1), (X * G) ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    linear_combination (-F * (1 - X * G)⁻¹) * hg + (F * ∑ i ∈ range (J + 1), (X * G) ^ i) * hu
  rw [key, map_add, map_sum, coeff_X_pow_mul', if_neg (by omega), add_zero]
  exact sum_congr rfl fun i hi => by
    rw [coeff_X_pow_mul', if_pos (by have := mem_range.mp hi; omega)]

lemma L_odd (i : ℕ) : L (2 * i + 1) = M * G ^ i := by
  simp only [L, G, pow_mul]; ring

lemma L_even (i : ℕ) : L (2 * i + 2) = (2 * D * M) * G ^ i := by
  simp only [L, G, pow_succ, pow_mul]; ring

lemma a_odd (J : ℕ) : (a (2 * J + 1) : ℚ) = coeff J B := by
  rw [B, geom, a, show (2 * J + 1) / 2 = J by omega, Nat.cast_sum]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [show 2 * J + 1 - (J + 1 - 1 - i) = (2 * i + 1) + (J - i) by omega,
    show J + 1 - 1 - i = J - i by omega, TU, L_odd]

lemma a_even (J : ℕ) : (a (2 * J + 2) : ℚ) = coeff J (2 * D * B) + coeff (J + 1) D := by
  rw [show 2 * D * B = (2 * D * M) * (1 - X * G)⁻¹ by rw [B]; ring, geom, a,
    show (2 * J + 2) / 2 = J + 1 by omega, Nat.cast_sum, sum_range_succ]
  congr 1
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [show 2 * J + 2 - (J + 1 - 1 - i) = (2 * i + 2) + (J - i) by omega,
      show J + 1 - 1 - i = J - i by omega, TU, L_even]
  · have := TU (J + 1) 0
    rw [show 0 + (J + 1) = J + 1 by omega] at this
    rw [show 2 * J + 2 - (J + 1) = J + 1 by omega, this]
    rfl

lemma hE : D + X * (2 * D * B) = 1 + 3 * X * B := by
  have hu' := hu
  simp only [B, M, G] at hu' ⊢
  linear_combination (-(D - 1)) * hu' + (-(1 - X * (2 * D) ^ 2)⁻¹) * hQ

lemma a_even' (J : ℕ) : (a (2 * J + 2) : ℚ) = 3 * a (2 * J + 1) := by
  rw [a_even, a_odd]
  have := congrArg (coeff (J + 1)) hE
  simp only [map_add, coeff_succ_X_mul, coeff_one, mul_assoc] at this
  simp at this
  rw [mul_assoc, coeff_ofNat_mul']
  linarith


lemma hB9 : B * (1 - 9 * X) = 3 - 2 * D := by
  have hu' := hu
  simp only [B, M, G] at hu' ⊢
  linear_combination (3 - 2 * D) * hu' - (1 - X * (2 * D) ^ 2)⁻¹ * (3 + 2 * D) * hQ

noncomputable def g : ℚ⟦X⟧ := 1 + 4 * X * B

lemma hg2 : g ^ 2 * (1 - 9 * X) = 1 - X := by
  have h1 : (g ^ 2 * (1 - 9 * X)) * (1 - 9 * X) = (1 - X) * (1 - 9 * X) := by
    simp only [g]
    linear_combination (4 * X * ((1 + 4 * X * B) * (1 - 9 * X) + 1 + 3 * X - 8 * X * D)) * hB9 +
      16 * X * hQ
  exact mul_right_cancel₀ (by
    intro h
    have := congrArg constantCoeff h
    simp at this) h1

lemma d_ofNat (c : ℕ) [c.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧) (n := c)]
  exact Derivation.map_natCast _ _

lemma hode : 2 * ((1 - X) * (1 - 9 * X) * derivative ℚ g) = 2 * (4 * g) := by
  have hd := congrArg (derivative ℚ) hg2
  simp [d_ofNat] at hd
  have hg0 : g ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [g] at this
  have key : g * (2 * ((1 - X) * (1 - 9 * X) * derivative ℚ g)) = g * (2 * (4 * g)) := by
    linear_combination (1 - X) * hd + hg2
  exact mul_left_cancel₀ hg0 key


lemma cg (m : ℕ) : coeff (m + 1) g = 4 * coeff m B := by
  simp [g, mul_assoc, coeff_succ_X_mul]

lemma cdg (m : ℕ) : coeff m (derivative ℚ g) = 4 * ((m : ℚ) + 1) * coeff m B := by
  rw [coeff_derivative, cg]; ring

lemma hrec (J : ℕ) : ((J : ℚ) + 3) * coeff (J + 2) B - 10 * ((J : ℚ) + 2) * coeff (J + 1) B +
    9 * ((J : ℚ) + 1) * coeff J B = 4 * coeff (J + 1) B := by
  have h := congrArg (coeff (J + 2)) hode
  rw [show (2 : ℚ⟦X⟧) * ((1 - X) * (1 - 9 * X) * derivative ℚ g) = 2 * derivative ℚ g -
      X * (20 * derivative ℚ g) + X * (X * (18 * derivative ℚ g)) by ring,
    show (2 : ℚ⟦X⟧) * (4 * g) = 8 * g by ring] at h
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_ofNat_mul', cdg, cg] at h
  push_cast at h
  linear_combination h / 8

lemma hrec1 : coeff 1 B = 7 * coeff 0 B := by
  have h := congrArg (coeff (0 + 1)) hode
  rw [show (2 : ℚ⟦X⟧) * ((1 - X) * (1 - 9 * X) * derivative ℚ g) = 2 * derivative ℚ g -
      X * (20 * derivative ℚ g) + X * (X * (18 * derivative ℚ g)) by ring,
    show (2 : ℚ⟦X⟧) * (4 * g) = 8 * g by ring] at h
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_zero_X_mul, coeff_ofNat_mul', cdg, cg,
    add_zero] at h
  push_cast at h
  linear_combination h / 16

theorem main_aux : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 1) * a n + 3 * (-1) * a (n - 1) + (-10 * (n : ℤ) + 11) * a (n - 2) +
      3 * a (n - 3) + 9 * ((n : ℤ) - 4) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  suffices h : (((m + 4 : ℕ) : ℚ) + 1) * a (m + 4) + 3 * (-1) * a (m + 4 - 1) +
      (-10 * ((m + 4 : ℕ) : ℚ) + 11) * a (m + 4 - 2) + 3 * a (m + 4 - 3) +
      9 * (((m + 4 : ℕ) : ℚ) - 4) * a (m + 4 - 4) = 0 by exact_mod_cast h
  rcases Nat.even_or_odd' m with ⟨J, rfl | rfl⟩
  · rcases J with _ | J
    · simp only [show 2 * 0 + 4 = 2 * 1 + 2 from rfl, show 2 * 1 + 2 - 1 = 2 * 1 + 1 from rfl,
        show 2 * 1 + 2 - 2 = 2 * 0 + 2 from rfl, show 2 * 1 + 2 - 3 = 2 * 0 + 1 from rfl,
        a_even', a_odd, hrec1]
      push_cast; ring
    · rw [show 2 * (J + 1) + 4 = 2 * (J + 2) + 2 by omega,
        show 2 * (J + 2) + 2 - 1 = 2 * (J + 2) + 1 by omega,
        show 2 * (J + 2) + 2 - 2 = 2 * (J + 1) + 2 by omega,
        show 2 * (J + 2) + 2 - 3 = 2 * (J + 1) + 1 by omega,
        show 2 * (J + 2) + 2 - 4 = 2 * J + 2 by omega]
      simp only [a_even', a_odd]
      have := hrec J
      push_cast
      linear_combination 6 * this
  · rw [show 2 * J + 1 + 4 = 2 * (J + 2) + 1 by omega,
      show 2 * (J + 2) + 1 - 1 = 2 * (J + 1) + 2 by omega,
      show 2 * (J + 2) + 1 - 2 = 2 * (J + 1) + 1 by omega,
      show 2 * (J + 2) + 1 - 3 = 2 * J + 2 by omega,
      show 2 * (J + 2) + 1 - 4 = 2 * J + 1 by omega]
    simp only [a_even', a_odd]
    have := hrec J
    push_cast
    linear_combination 2 * this


end OMA_oeis_a368773_c2_aux

theorem OMA.solution : type_of% @OMA.S_oeis_a368773_c2.main :=
  OMA_oeis_a368773_c2_aux.main_aux
