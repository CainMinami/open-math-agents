import OMAStatements.S_arxiv_1805_06062_c2
import Mathlib

/-!
Proof of arxiv-1805.06062-c2. Source of the result: R. P. Bakshi, S. Mukherjee, J. H. Przytycki, M. Silvero,
X. Wang, https://arxiv.org/abs/1805.06062 (Theorems 3.5 and 3.6, and the PSL(2,ℤ) action of Section 4).
The argument for the second family is a shorter one, avoiding the closed formula.

Plan. `FS α β y' L R M D p q r` records the product rules between the curves `L, R, M, D` of two vectors with
determinant one, their sum and their difference. It holds for the generators (`FS.init`), passes to both
children in the Farey diagram by associativity (`FS.left`, `FS.right`), hence holds for all pairs of
determinant one (`tree`, `good`). For a fixed pair `u, w` put `X = c(u)`, `c k = c(k u + w)`. Then
`c (b+n) * c b - A⁴ c (b+n-1) * c (b+1)` has an explicit positive form (`W_aux`), which gives positivity of
`c (b+n) * c b` by induction on `n` in steps of two (`fam2`); the first family is `fam1`.
-/


section abstract
variable {K S : Type} [CommRing K] [Ring S] [Algebra K S]

/-- state -/
structure FS (α β y' : K) (L R M D : S) (p q r : K) : Prop where
  a : L * R = α • M + β • D + r • (1 : S)
  b : R * L = β • M + α • D + r • (1 : S)
  c : M * D = α ^ 2 • (R * R) + β ^ 2 • (L * L) + (α * q) • R + (β * p) • L + y' • (1 : S)
  d : D * M = α ^ 2 • (L * L) + β ^ 2 • (R * R) + (α * p) • L + (β * q) • R + y' • (1 : S)
  e2 : M * L = β • (β • (L * M - β • R - q • (1 : S))) + α • R + q • (1 : S)
  e3 : R * M = β • (β • (M * R - β • L - p • (1 : S))) + α • L + p • (1 : S)

theorem FS.left {α β y' : K} (h : α * β = 1) {L R M D : S} {p q r : K} (s : FS α β y' L R M D p q r) :
    FS α β y' L M (β • (L * M - β • R - q • (1 : S))) R p r q := by
  obtain ⟨a, b, c, d, e2, e3⟩ := s
  set N := β • (L * M - β • R - q • (1 : S)) with hN
  set N2 := β • (M * R - β • L - p • (1 : S)) with hN2
  have a2 : L * M = α • N + β • R + q • (1 : S) := by
    rw [hN]; match_scalars <;> clear * - h <;> grind
  have a3 : M * R = α • N2 + β • L + p • (1 : S) := by
    rw [hN2]; match_scalars <;> clear * - h <;> grind
  have t1 : L * M * L = L * (M * L) := mul_assoc _ _ _
  have t2 : M * L * M = M * (L * M) := mul_assoc _ _ _
  have t3 : M * L * R = M * (L * R) := mul_assoc _ _ _
  have t4 : R * L * M = R * (L * M) := mul_assoc _ _ _
  rw [a2, e2] at t1 t2
  rw [e2, a] at t3
  rw [b, a2] at t4
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul] at t1 t2 t3 t4
  rw [a, b] at t1
  rw [e3, a3] at t2
  rw [c] at t3
  rw [d] at t4
  refine ⟨a2, e2, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) α • t3
    match_scalars <;> clear * - h <;> grind
  · linear_combination (norm := skip) (-β) • t4
    match_scalars <;> clear * - h <;> grind
  · linear_combination (norm := skip) β • t1
    match_scalars <;> clear * - h <;> grind
  · linear_combination (norm := skip) (-β) • t2
    match_scalars <;> clear * - h <;> grind

theorem FS.right {α β y' : K} (h : α * β = 1) {L R M D : S} {p q r : K} (s : FS α β y' L R M D p q r) :
    FS α β y' M R (β • (M * R - β • L - p • (1 : S))) L r q p := by
  obtain ⟨a, b, c, d, e2, e3⟩ := s
  set N := β • (L * M - β • R - q • (1 : S)) with hN
  set N2 := β • (M * R - β • L - p • (1 : S)) with hN2
  have a2 : L * M = α • N + β • R + q • (1 : S) := by
    rw [hN]; match_scalars <;> clear * - h <;> grind
  have a3 : M * R = α • N2 + β • L + p • (1 : S) := by
    rw [hN2]; match_scalars <;> clear * - h <;> grind
  have t1 : M * R * M = M * (R * M) := mul_assoc _ _ _
  have t2 : R * M * R = R * (M * R) := mul_assoc _ _ _
  have t3 : M * R * L = M * (R * L) := mul_assoc _ _ _
  have t4 : L * R * M = L * (R * M) := mul_assoc _ _ _
  rw [a3, e3] at t1 t2
  rw [a3, b] at t3
  rw [a, e3] at t4
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul] at t1 t2 t3 t4
  rw [a2, e2] at t1
  rw [a, b] at t2
  rw [c] at t3
  rw [d] at t4
  refine ⟨a3, e3, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) β • t3
    match_scalars <;> clear * - h <;> grind
  · linear_combination (norm := skip) (-α) • t4
    match_scalars <;> clear * - h <;> grind
  · linear_combination (norm := skip) β • t1
    match_scalars <;> clear * - h <;> grind
  · linear_combination (norm := skip) (-β) • t2
    match_scalars <;> clear * - h <;> grind

theorem FS.init {α β y' : K} (h : α * β = 1) {X Y Z : S} {p q r : K}
    (r1 : α • (X * Y) - β • (Y * X) = (α ^ 2 - β ^ 2) • Z + ((α - β) * r) • (1 : S))
    (r2 : α • (Y * Z) - β • (Z * Y) = (α ^ 2 - β ^ 2) • X + ((α - β) * p) • (1 : S))
    (r3 : α • (Z * X) - β • (X * Z) = (α ^ 2 - β ^ 2) • Y + ((α - β) * q) • (1 : S))
    (r4 : α • (X * Y * Z) = α ^ 2 • (Z * Z + X * X) + β ^ 2 • (Y * Y) + α • (p • X + r • Z)
      + (β * q) • Y + y' • (1 : S)) :
    FS α β y' X Y Z (α • (X * Y - α • Z - r • (1 : S))) p q r ∧
    FS α β y' Y X (α • (X * Y - α • Z - r • (1 : S))) Z q p r := by
  have hY : Y * X = α ^ 2 • (X * Y) - α • ((α ^ 2 - β ^ 2) • Z + ((α - β) * r) • (1 : S)) := by
    rw [← r1]; match_scalars <;> clear * - h <;> grind
  have hZY : Z * Y = α ^ 2 • (Y * Z) - α • ((α ^ 2 - β ^ 2) • X + ((α - β) * p) • (1 : S)) := by
    rw [← r2]; match_scalars <;> clear * - h <;> grind
  have hYZ : Y * Z = β ^ 2 • (Z * Y) + β • ((α ^ 2 - β ^ 2) • X + ((α - β) * p) • (1 : S)) := by
    rw [← r2]; match_scalars <;> clear * - h <;> grind
  have hZX : Z * X = β ^ 2 • (X * Z) + β • ((α ^ 2 - β ^ 2) • Y + ((α - β) * q) • (1 : S)) := by
    rw [← r3]; match_scalars <;> clear * - h <;> grind
  set D := α • (X * Y - α • Z - r • (1 : S)) with hD
  have a : X * Y = α • Z + β • D + r • (1 : S) := by
    rw [hD]; match_scalars <;> clear * - h <;> grind
  have b : Y * X = β • Z + α • D + r • (1 : S) := by
    rw [hD, hY]; match_scalars <;> clear * - h <;> grind
  have d : D * Z = α ^ 2 • (X * X) + β ^ 2 • (Y * Y) + (α * p) • X + (β * q) • Y + y' • (1 : S) := by
    rw [hD]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    linear_combination (norm := skip) r4
    match_scalars <;> clear * - h <;> grind
  have t : α • (Z * X * Y) = α ^ 2 • (Z * Z) + α ^ 2 • (Y * Y) + β ^ 2 • (X * X) + (β * p) • X
      + (α * q) • Y + (α * r) • Z + y' • (1 : S) := by
    have : Z * X * Y = X * Y * Z + β ^ 2 • ((β - α ^ 3) • (X * X) + ((1 - α ^ 2) * p) • X)
        + (α - β ^ 3) • (Y * Y) + ((1 - β ^ 2) * q) • Y := by
      rw [hZX]
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      rw [mul_assoc X Z Y, hZY]
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
        ← mul_assoc]
      match_scalars <;> clear * - h <;> grind
    rw [this]
    linear_combination (norm := skip) r4
    match_scalars <;> clear * - h <;> grind
  have c : Z * D = α ^ 2 • (Y * Y) + β ^ 2 • (X * X) + (α * q) • Y + (β * p) • X + y' • (1 : S) := by
    rw [hD]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      ← mul_assoc]
    linear_combination (norm := skip) t
    match_scalars <;> clear * - h <;> grind
  have t1 : Y * X * Y = Y * (X * Y) := mul_assoc _ _ _
  have t2 : X * Y * X = X * (Y * X) := mul_assoc _ _ _
  rw [a, b] at t1 t2
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul] at t1 t2
  refine ⟨⟨a, b, c, d, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hZX]; match_scalars <;> clear * - h <;> grind
  · rw [hYZ]; match_scalars <;> clear * - h <;> grind
  · rw [b]; abel
  · rw [a]; abel
  · rw [d]
  · rw [c]
  · linear_combination (norm := skip) β • t1 + β • r2
    match_scalars <;> clear * - h <;> grind
  · linear_combination (norm := skip) (-β) • t2 + β • r3
    match_scalars <;> clear * - h <;> grind
end abstract

section ladder
open Finset
variable {K S : Type} [CommRing K] [Ring S] [Algebra K S]

noncomputable def Tx (X : S) (n : ℕ) : S := Polynomial.aeval X (Polynomial.Chebyshev.C ℤ (n : ℤ))
noncomputable def Sx (X : S) (n : ℕ) : S := Polynomial.aeval X (Polynomial.Chebyshev.S ℤ (n : ℤ))

theorem Tx_zero (X : S) : Tx X 0 = 2 := by
  simpa [Tx] using map_ofNat (Polynomial.aeval (R := ℤ) X) 2
theorem Tx_one (X : S) : Tx X 1 = X := by simp [Tx]
theorem Tx_rec (X : S) (n : ℕ) : Tx X (n + 2) = X * Tx X (n + 1) - Tx X n := by
  have := Polynomial.Chebyshev.C_add_two ℤ (n : ℤ)
  simp only [Tx]; push_cast; rw [this]; simp
theorem Sx_zero (X : S) : Sx X 0 = 1 := by simp [Sx]
theorem Sx_one (X : S) : Sx X 1 = X := by simp [Sx]
theorem Sx_rec (X : S) (n : ℕ) : Sx X (n + 2) = X * Sx X (n + 1) - Sx X n := by
  have := Polynomial.Chebyshev.S_add_two ℤ (n : ℤ)
  simp only [Sx]; push_cast; rw [this]; simp

noncomputable def conv (X : S) (γ : K) (κ : ℕ → K) (n : ℕ) : S :=
  ∑ i ∈ range n, (κ i * γ ^ (n - 1 - i)) • Sx X (n - 1 - i)

theorem conv_rec (X : S) (γ : K) (κ : ℕ → K) (n : ℕ) :
    conv X γ κ (n + 2) = γ • (X * conv X γ κ (n + 1)) - γ ^ 2 • conv X γ κ n + κ (n + 1) • (1 : S) := by
  have key : ∑ i ∈ range n, (κ i * γ ^ (n + 2 - 1 - i)) • Sx X (n + 2 - 1 - i)
      = γ • (X * ∑ i ∈ range n, (κ i * γ ^ (n + 1 - 1 - i)) • Sx X (n + 1 - 1 - i))
        - γ ^ 2 • ∑ i ∈ range n, (κ i * γ ^ (n - 1 - i)) • Sx X (n - 1 - i) := by
    rw [mul_sum, smul_sum, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - (i + 1), by have := mem_range.1 hi; omega⟩
    rw [show i + 1 + j + 2 - 1 - i = j + 2 by omega, show i + 1 + j + 1 - 1 - i = j + 1 by omega,
      show i + 1 + j - 1 - i = j by omega, Sx_rec]
    simp only [mul_smul_comm, smul_sub, pow_succ]
    module
  simp only [conv]
  rw [sum_range_succ, sum_range_succ, key, sum_range_succ _ n]
  rw [show n + 2 - 1 - (n + 1) = 0 by omega, show n + 2 - 1 - n = 1 by omega,
    show n + 1 - 1 - n = 0 by omega, Sx_zero, Sx_one]
  simp only [mul_add, mul_smul_comm, smul_add, pow_zero, pow_one, mul_one]
  module

theorem conv_zero (X : S) (γ : K) (κ : ℕ → K) : conv X γ κ 0 = 0 := by simp [conv]
theorem conv_one (X : S) (γ : K) (κ : ℕ → K) : conv X γ κ 1 = κ 0 • (1 : S) := by simp [conv, Sx_zero]

def Vs (r : ℕ → K) (d : ℕ → S) (n : ℕ) : S := ∑ i ∈ range n, r (n - i) • d (i + 1)
def Ks (r : ℕ → K) (n : ℕ) : K := ∑ i ∈ range n, r (n - i) * r i

theorem Vs_rec {α β : K} {X : S} {r : ℕ → K} {d : ℕ → S}
    (hl : ∀ i, X * d (i + 1) = α • d (i + 2) + β • d i + r i • (1 : S)) (n : ℕ) :
    X * Vs r d (n + 1) = α • Vs r d (n + 2) - (α * r (n + 2)) • d 1 + (β * r (n + 1)) • d 0
      + β • Vs r d n + Ks r (n + 1) • (1 : S) := by
  have e1 : Vs r d (n + 2) = ∑ i ∈ range (n + 1), r (n + 1 - i) • d (i + 2) + r (n + 2) • d 1 := by
    rw [Vs, sum_range_succ']
    simp
  have e2 : ∑ i ∈ range (n + 1), r (n + 1 - i) • d i = Vs r d n + r (n + 1) • d 0 := by
    rw [Vs, sum_range_succ']
    simp
  have e3 : X * Vs r d (n + 1) = α • ∑ i ∈ range (n + 1), r (n + 1 - i) • d (i + 2)
      + β • ∑ i ∈ range (n + 1), r (n + 1 - i) • d i + Ks r (n + 1) • (1 : S) := by
    rw [Vs, Ks, mul_sum, smul_sum, smul_sum, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, hl]
    module
  rw [e3, e2, e1]
  module

def kap (ρ y : K) (r : ℕ → K) : ℕ → K
  | 0 => ρ
  | 1 => y
  | 2 => ρ + Ks r 1
  | k + 3 => Ks r (k + 2)

theorem W_aux {α β ρ y : K} (h : α * β = 1) {X : S} {r : ℕ → K} {d : ℕ → S} {e : S}
    (hr : ∀ i, r (i + 2) = r i)
    (hl : ∀ i, X * d (i + 1) = α • d (i + 2) + β • d i + r i • (1 : S))
    (h1 : d 1 * d 0 = α • e + β • X + ρ • (1 : S))
    (h1' : d 0 * d 1 = β • e + α • X + ρ • (1 : S))
    (h2 : d 2 * d 0 = α ^ 2 • (d 1 * d 1) + β ^ 2 • (X * X) + (α * r 1) • d 1 + (β * ρ) • X
      + (y - 2 * (α ^ 2 + β ^ 2)) • (1 : S)) :
    ∀ n : ℕ, d (n + 2) * d 0 = α ^ 2 • (d (n + 1) * d 1) + β ^ (n + 2) • Tx X (n + 2)
      - (α ^ 2 * β ^ n) • Tx X n + α • Vs r d (n + 1) + conv X β (kap ρ y r) (n + 2)
  | 0 => by
    have hV : Vs r d 1 = r 1 • d 1 := by simp [Vs]
    rw [Tx_rec, conv_rec, conv_zero, conv_one, Tx_zero, zero_add, Tx_one, hV, h2]
    simp only [kap, mul_smul_comm, mul_one, show (2 : S) = (2 : K) • (1 : S) by
      rw [ofNat_smul_eq_nsmul, two_nsmul, one_add_one_eq_two]]
    match_scalars <;> clear * - h <;> grind
  | 1 => by
    have w0 := W_aux h hr hl h1 h1' h2 0
    have l1 := congrArg (· * d 0) (hl 1)
    have l2 := congrArg (· * d 1) (hl 0)
    have w0' := congrArg (X * ·) w0
    have hV := Vs_rec hl 0
    have hV0 : Vs r d 0 = 0 := by simp [Vs]
    have hT := Tx_rec X 1
    have hT0 : X * Tx X 0 = (2 : K) • X := by
      rw [Tx_zero, ofNat_smul_eq_nsmul, two_nsmul, mul_two]
    have hC := conv_rec X β (kap ρ y r) 1
    simp only [Nat.reduceAdd, zero_add, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc] at *
    rw [h1] at l1
    rw [h1'] at l2
    rw [l1, l2, hV, hV0, hT0] at w0'
    rw [conv_one] at hC
    rw [hT, hC]
    simp only [kap, Tx_one, pow_zero, hr] at *
    linear_combination (norm := skip) β • w0'
    match_scalars <;> clear * - h hr <;> grind
  | n + 2 => by
    have w0 := W_aux h hr hl h1 h1' h2 n
    have w1 := W_aux h hr hl h1 h1' h2 (n + 1)
    have l1 := congrArg (· * d 0) (hl (n + 2))
    have l2 := congrArg (· * d 1) (hl (n + 1))
    have w1' := congrArg (X * ·) w1
    have hV := Vs_rec hl (n + 1)
    have hT := Tx_rec X (n + 2)
    have hT' := Tx_rec X n
    have hC := conv_rec X β (kap ρ y r) (n + 2)
    have hk : kap ρ y r (n + 2 + 1) = Ks r (n + 2) := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc] at *
    rw [l1, l2, hV] at w1'
    rw [hT, hC, hk]
    have hr1 : r (n + 3) = r (n + 1) := hr (n + 1)
    rw [hr1] at w1'
    rw [w0] at w1'
    simp only [pow_succ, pow_zero, one_mul] at *
    generalize β ^ n = t at *
    linear_combination (norm := skip) β • w1' + (α ^ 2 * t * β * β) • hT'
    match_scalars <;> clear * - h <;> grind

/-- cone -/
def Cone (N : Subsemiring K) (X : S) (c : ℤ → S) : AddSubmonoid S :=
  AddSubmonoid.closure ({z | ∃ k ∈ N, ∃ j : ℕ, z = k • Sx X j} ∪ {z | ∃ k ∈ N, ∃ i : ℤ, z = k • c i})

theorem Cone.sx {N : Subsemiring K} (X : S) (c : ℤ → S) {k : K} (hk : k ∈ N) (j : ℕ) :
    k • Sx X j ∈ Cone N X c := AddSubmonoid.subset_closure (Or.inl ⟨k, hk, j, rfl⟩)
theorem Cone.cx {N : Subsemiring K} (X : S) (c : ℤ → S) {k : K} (hk : k ∈ N) (j : ℤ) :
    k • c j ∈ Cone N X c := AddSubmonoid.subset_closure (Or.inr ⟨k, hk, j, rfl⟩)
theorem Cone.smul {N : Subsemiring K} {X : S} {c : ℤ → S} {k : K} (hk : k ∈ N) {z : S}
    (hz : z ∈ Cone N X c) : k • z ∈ Cone N X c := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    rcases hz with ⟨l, hl, j, rfl⟩ | ⟨l, hl, j, rfl⟩
    · rw [smul_smul]; exact Cone.sx X c (N.mul_mem hk hl) j
    · rw [smul_smul]; exact Cone.cx X c (N.mul_mem hk hl) j
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
theorem Cone.conv {N : Subsemiring K} (X : S) (c : ℤ → S) {γ : K} (hγ : γ ∈ N) {κ : ℕ → K}
    (hκ : ∀ i, κ i ∈ N) (n : ℕ) : conv X γ κ n ∈ Cone N X c :=
  sum_mem fun i _ => Cone.sx X c (N.mul_mem (hκ i) (N.pow_mem hγ _)) _

theorem fam2 {N : Subsemiring K} {α β ρ y : K} (h : α * β = 1) (hα : α ∈ N) (hβ : β ∈ N) (hρ : ρ ∈ N)
    (hy : y ∈ N) {X : S} {R : ℤ → K} (hRN : ∀ k, R k ∈ N) {c E : ℤ → S}
    (hR : ∀ k, R (k + 2) = R k)
    (hl : ∀ k, X * c k = α • c (k + 1) + β • c (k - 1) + R (k + 1) • (1 : S))
    (hE : ∀ k, c k * c k = E (2 * k) + 2)
    (h1 : ∀ k, c (k + 1) * c k = α • E (2 * k + 1) + β • X + ρ • (1 : S))
    (h1' : ∀ k, c k * c (k + 1) = β • E (2 * k + 1) + α • X + ρ • (1 : S))
    (h2 : ∀ k, c (k + 1) * c (k - 1) = α ^ 2 • (c k * c k) + β ^ 2 • (X * X) + (α * R k) • c k
      + (β * ρ) • X + (y - 2 * (α ^ 2 + β ^ 2)) • (1 : S)) :
    ∀ (n : ℕ) (b : ℤ), ∃ Q ∈ Cone N X c, c (b + n) * c b = α ^ n • E (2 * b + n) + β ^ n • Tx X n + Q
  | 0, b => ⟨0, zero_mem _, by simp [hE, Tx_zero]⟩
  | 1, b => ⟨ρ • Sx X 0, Cone.sx X c hρ 0, by simp [h1, Tx_one, Sx_zero]⟩
  | n + 2, b => by
    obtain ⟨Q, hQ, hQe⟩ := fam2 h hα hβ hρ hy hRN hR hl hE h1 h1' h2 n (b + 1)
    have w := W_aux (d := fun i : ℕ => c (b + i)) (r := fun i : ℕ => R (b + i)) (X := X) (ρ := ρ) (y := y)
      (e := E (2 * b + 1)) h
      (fun i => by simpa [add_assoc] using hR (b + i))
      (fun i => by
        have := hl (b + i + 1)
        rw [show b + (i : ℤ) + 1 + 1 = b + i + 2 by ring, hR, show b + (i : ℤ) + 1 - 1 = b + i by ring] at this
        simpa [add_assoc] using this)
      (by simpa using h1 b) (by simpa using h1' b)
      (by
        have := h2 (b + 1)
        rw [show b + 1 + 1 = b + 2 by ring, show b + 1 - 1 = b by ring] at this
        simpa using this) n
    have hN : ∀ k, Ks (fun i : ℕ => R (b + i)) k ∈ N := fun k =>
      sum_mem fun i _ => N.mul_mem (hRN _) (hRN _)
    refine ⟨α ^ 2 • Q + (α • Vs (fun i : ℕ => R (b + i)) (fun i : ℕ => c (b + i)) (n + 1)
      + conv X β (kap ρ y fun i : ℕ => R (b + i)) (n + 2)), ?_, ?_⟩
    · refine add_mem (Cone.smul (N.pow_mem hα 2) hQ) (add_mem (Cone.smul hα ?_) (Cone.conv X c hβ ?_ _))
      · exact sum_mem fun i _ => Cone.cx X c (hRN _) _
      · rintro (_ | _ | _ | k)
        · exact hρ
        · exact hy
        · exact N.add_mem hρ (hN 1)
        · exact hN _
    · simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero] at w
      rw [show b + ((n : ℤ) + 1) = b + 1 + n by ring, hQe] at w
      rw [show 2 * (b + 1) + (n : ℤ) = 2 * b + (n + 2) by ring] at w
      push_cast
      rw [w]
      simp only [pow_succ, pow_zero, one_mul]
      generalize β ^ n = t
      generalize α ^ n = t'
      match_scalars <;> clear * - h <;> grind

theorem fam1 {N : Subsemiring K} {α β : K} (h : α * β = 1) (hα : α ∈ N) (hβ : β ∈ N)
    {X : S} {R : ℤ → K} (hRN : ∀ k, R k ∈ N) {c : ℤ → S}
    (hR : ∀ k, R (k + 2) = R k)
    (hl : ∀ k, X * c k = α • c (k + 1) + β • c (k - 1) + R (k + 1) • (1 : S)) (m : ℕ) :
    ∃ Q ∈ Cone N X c, Tx X m * c 0 = α ^ m • c m + β ^ m • c (-m) + Q := by
  have hR' : ∀ (j : ℕ) (k : ℤ), R (k + 2 * j) = R k := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      have := hR (k + 2 * j)
      rw [ih] at this
      rw [← this]; congr 1; push_cast; ring
  let κ : ℕ → K := fun i => if i = 0 then R 1 else (α ^ i + β ^ i) * R (i + 1)
  have key : ∀ m : ℕ, Tx X m * c 0 = α ^ m • c m + β ^ m • c (-m) + conv X 1 κ m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [Tx_zero, conv_zero, two_mul]
    | one =>
      have := hl 0
      simp only [zero_add, zero_sub] at this
      simp [Tx_one, conv_one, κ, this]
    | more n i0 i1 =>
      have l1 := hl (n + 1)
      have l2 := hl (-(n + 1))
      have e1 : R (-((n : ℤ) + 1) + 1) = R n := by
        rw [← hR' n (-((n : ℤ) + 1) + 1)]; congr 1; ring
      have e2 : R ((n : ℤ) + 1 + 1) = R n := (congrArg R (by ring)).trans (hR n)
      rw [e2, show (n : ℤ) + 1 + 1 = n + 2 by ring, show (n : ℤ) + 1 - 1 = n by ring] at l1
      rw [e1, show -((n : ℤ) + 1) + 1 = -n by ring, show -((n : ℤ) + 1) - 1 = -(n + 2) by ring] at l2
      have i1' := congrArg (X * ·) i1
      have hk : κ (n + 1) = (α ^ (n + 1) + β ^ (n + 1)) * R n := by
        simp only [κ, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
        push_cast
        rw [e2]
      rw [Tx_rec, conv_rec, hk, sub_mul, mul_assoc]
      push_cast at i1' ⊢
      simp only [mul_add, mul_smul_comm] at i1'
      rw [l1, l2] at i1'
      rw [i1', i0]
      simp only [pow_succ, pow_zero, one_mul]
      generalize β ^ n = t
      generalize α ^ n = t'
      match_scalars <;> clear * - h <;> grind
  refine ⟨_, Cone.conv X c N.one_mem (κ := κ) ?_ m, key m⟩
  intro i
  by_cases hi : i = 0
  · simp [κ, hi, hRN]
  · simp only [κ, hi, if_false]
    exact N.mul_mem (N.add_mem (N.pow_mem hα _) (N.pow_mem hβ _)) (hRN _)
end ladder

open OMA.S_arxiv_1805_06062_c2

theorem A_mul (i j : ℤ) : A i * A j = A (i + j) := by
  simp only [A, ← map_mul, ← LaurentPolynomial.T_add]
theorem A_zero : A 0 = 1 := by simp [A]
theorem A_inv : A 2 * A (-2) = 1 := by rw [A_mul]; simpa using A_zero
theorem A_four : A 4 = A 2 ^ 2 := by rw [sq, A_mul]; norm_num
theorem A_neg_four : A (-4) = A (-2) ^ 2 := by rw [sq, A_mul]; norm_num
theorem A_pow (i : ℤ) (n : ℕ) : A i ^ n = A (i * n) := by
  induction n with
  | zero => simp [A_zero]
  | succ n ih => rw [pow_succ, ih, A_mul]; congr 1; push_cast; ring

noncomputable def proj : Free →ₐ[K] Skein := RingQuot.mkAlgHom K Rel
theorem proj_g (i : Fin 3) : proj (g i) = gen i := rfl
theorem proj_rel {x z : Free} (h : Rel x z) : proj x = proj z := RingQuot.mkAlgHom_rel K h

theorem rel_xy : A 2 • (gen 0 * gen 1) - A (-2) • (gen 1 * gen 0)
    = (A 2 ^ 2 - A (-2) ^ 2) • gen 2 + ((A 2 - A (-2)) * R11) • (1 : Skein) := by
  have := proj_rel Rel.xy
  rw [A_four, A_neg_four] at this
  simpa only [map_sub, map_add, map_smul, map_mul, map_one, proj_g] using this
theorem rel_yz : A 2 • (gen 1 * gen 2) - A (-2) • (gen 2 * gen 1)
    = (A 2 ^ 2 - A (-2) ^ 2) • gen 0 + ((A 2 - A (-2)) * R10) • (1 : Skein) := by
  have := proj_rel Rel.yz
  rw [A_four, A_neg_four] at this
  simpa only [map_sub, map_add, map_smul, map_mul, map_one, proj_g] using this
theorem rel_zx : A 2 • (gen 2 * gen 0) - A (-2) • (gen 0 * gen 2)
    = (A 2 ^ 2 - A (-2) ^ 2) • gen 1 + ((A 2 - A (-2)) * R01) • (1 : Skein) := by
  have := proj_rel Rel.zx
  rw [A_four, A_neg_four] at this
  simpa only [map_sub, map_add, map_smul, map_mul, map_one, proj_g] using this
theorem rel_long : A 2 • (gen 0 * gen 1 * gen 2)
    = A 2 ^ 2 • (gen 2 * gen 2 + gen 0 * gen 0) + A (-2) ^ 2 • (gen 1 * gen 1)
      + A 2 • (R10 • gen 0 + R11 • gen 2) + (A (-2) * R01) • gen 1
      + (y - 2 * (A 2 ^ 2 + A (-2) ^ 2)) • (1 : Skein) := by
  have := proj_rel Rel.long
  rw [A_four, A_neg_four] at this
  simpa only [map_sub, map_add, map_smul, map_mul, map_one, sq (g _), proj_g] using this

theorem farey_zero (L R M : Skein) (p q r : K) (i : ℕ) : farey L R M p q r i 0 = L := by
  cases i <;> rw [farey]
theorem farey_zero' (L R M : Skein) (p q r : K) (j : ℕ) (hj : 0 < j) : farey L R M p q r 0 j = R := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [farey]
theorem farey_left (L R M : Skein) (p q r : K) (i j : ℕ) (h : j ≤ i) :
    farey L R M p q r i j
      = farey L M (A (-2) • (L * M - A (-2) • R - q • (1 : Skein))) p r q (i - j) j := by
  rcases j with _ | j
  · rw [farey_zero, farey_zero]
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [farey, if_pos (by omega), Nat.add_sub_add_right]
theorem farey_right (L R M : Skein) (p q r : K) (i j : ℕ) (h : i ≤ j) (hj : 0 < j) :
    farey L R M p q r i j
      = farey M R (A (-2) • (M * R - A (-2) • L - p • (1 : Skein))) r q p i (j - i) := by
  rcases i with _ | i
  · rw [farey_zero' _ _ _ _ _ _ _ hj, farey_zero' _ _ _ _ _ _ _ (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases Nat.lt_or_ge i j with hij | hij
    · rw [farey, if_neg (by omega), Nat.add_sub_add_right]
    · obtain rfl : i = j := by omega
      rw [farey, if_pos le_rfl, Nat.sub_self, farey_zero' _ _ _ _ _ _ _ (by omega), Nat.sub_self,
        farey_zero]
theorem farey_smul (k : ℕ) (hk : 0 < k) : ∀ (N : ℕ) (L R M : Skein) (p q r : K) (i j : ℕ), i + j ≤ N →
    farey L R M p q r (k * i) (k * j) = farey L R M p q r i j := by
  intro N
  induction N with
  | zero =>
    intro L R M p q r i j h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp
  | succ N ih =>
    intro L R M p q r i j h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [mul_zero, farey_zero, farey_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [mul_zero, farey_zero' _ _ _ _ _ _ _ hj, farey_zero' _ _ _ _ _ _ _ (Nat.mul_pos hk hj)]
    rcases Nat.le_total j i with hij | hij
    · rw [farey_left _ _ _ _ _ _ _ _ hij, farey_left _ _ _ _ _ _ _ _ (Nat.mul_le_mul_left k hij),
        ← Nat.mul_sub, ih _ _ _ _ _ _ _ _ (by omega)]
    · rw [farey_right _ _ _ _ _ _ _ _ hij hj,
        farey_right _ _ _ _ _ _ _ _ (Nat.mul_le_mul_left k hij) (Nat.mul_pos hk hj),
        ← Nat.mul_sub, ih _ _ _ _ _ _ _ _ (by omega)]

noncomputable def y1 : K := y - 2 * (A 2 ^ 2 + A (-2) ^ 2)

theorem tree (P : ℕ → ℕ → K) (hP : ∀ a b a' b', P (a + 2 * a') (b + 2 * b') = P a b) {L R M D : Skein}
    (s : FS (A 2) (A (-2)) y1 L R M D (P 1 0) (P 0 1) (P 1 1)) :
    ∀ (N a b a' b' : ℕ), a + b + a' + b' ≤ N → a * b' = b * a' + 1 → ∃ L2 R2 M2 D2 : Skein,
      FS (A 2) (A (-2)) y1 L2 R2 M2 D2 (P a b) (P a' b') (P (a + a') (b + b')) ∧
      (∀ i j, 0 < i + j → farey L R M (P 1 0) (P 0 1) (P 1 1) (i * a + j * a') (i * b + j * b')
        = farey L2 R2 M2 (P a b) (P a' b') (P (a + a') (b + b')) i j) ∧
      ((a = 1 ∧ b = 0 ∧ a' = 0 ∧ b' = 1 ∧ D2 = D) ∨
       (∃ t u, a = t + a' ∧ b = u + b' ∧ D2 = farey L R M (P 1 0) (P 0 1) (P 1 1) t u) ∨
       (∃ t u, a' = t + a ∧ b' = u + b ∧ D2 = farey L R M (P 1 0) (P 0 1) (P 1 1) t u)) := by
  intro N
  induction N with
  | zero =>
    intro a b a' b' h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ a' = 0 ∧ b' = 0 := by omega
    simp at h2
  | succ N ih =>
    intro a b a' b' hN hd
    have hb' : 0 < b' := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    by_cases c1 : a' ≤ a ∧ b' ≤ b
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' c1.1
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' c1.2
      obtain ⟨L2, R2, M2, D2, hs, hf, -⟩ := ih t u a' b' (by omega) (by nlinarith)
      have e : P (t + a' + a') (u + b' + b') = P t u := by rw [← hP t u a' b']; congr 1 <;> ring
      refine ⟨M2, R2, _, L2, by rw [e]; exact hs.right A_inv, ?_, Or.inr (Or.inl ⟨t, u, rfl, rfl, ?_⟩)⟩
      · intro i j hij
        rw [e, show i * (t + a') + j * a' = i * t + (i + j) * a' by ring,
          show i * (u + b') + j * b' = i * u + (i + j) * b' by ring, hf i (i + j) (by omega),
          farey_right _ _ _ _ _ _ _ _ (by omega) hij, Nat.add_sub_cancel_left]
      · have := hf 1 0 (by omega)
        rw [farey_zero] at this
        rw [← this]; simp
    by_cases c2 : a ≤ a' ∧ b ≤ b'
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' c2.1
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' c2.2
      obtain ⟨L2, R2, M2, D2, hs, hf, -⟩ := ih a b t u (by omega) (by nlinarith)
      have e : P (a + (t + a)) (b + (u + b)) = P t u := by rw [← hP t u a b]; congr 1 <;> ring
      have e' : P (t + a) (u + b) = P (a + t) (b + u) := by rw [add_comm t, add_comm u]
      refine ⟨L2, M2, _, R2, by rw [e, e']; exact hs.left A_inv, ?_,
        Or.inr (Or.inr ⟨t, u, rfl, rfl, ?_⟩)⟩
      · intro i j hij
        rw [e, e', show i * a + j * (t + a) = (i + j) * a + j * t by ring,
          show i * b + j * (u + b) = (i + j) * b + j * u by ring, hf (i + j) j (by omega),
          farey_left _ _ _ _ _ _ _ _ (by omega), Nat.add_sub_cancel]
      · have := hf 0 1 (by omega)
        rw [farey_zero' _ _ _ _ _ _ _ (by omega)] at this
        rw [← this]; simp
    have hbase : a = 1 ∧ b = 0 ∧ a' = 0 ∧ b' = 1 := by
      rcases Nat.lt_or_ge a a' with h | h
      · have h' : b' + 1 ≤ b := by
          by_contra hh; exact c2 ⟨h.le, by omega⟩
        nlinarith
      · have h' : b + 1 ≤ b' := by
          by_contra hh; exact c1 ⟨h, by omega⟩
        have h'' : a' + 1 ≤ a := by
          by_contra hh; exact c2 ⟨by omega, by omega⟩
        have h3 : (a' + 1) * (b + 1) ≤ a * b' := Nat.mul_le_mul h'' h'
        have h4 : a' = 0 ∧ b = 0 := by constructor <;> nlinarith
        obtain ⟨rfl, rfl⟩ := h4
        have : a * b' = 1 := by omega
        have t1 := Nat.dvd_one.1 ⟨b', this.symm⟩
        have t2 := Nat.dvd_one.1 ⟨a, by rw [mul_comm]; exact this.symm⟩
        omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hbase
    exact ⟨L, R, M, D, s, fun i j _ => by simp, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem farey_one_one (L R M : Skein) (p q r : K) : farey L R M p q r 1 1 = M := by
  rw [farey_left _ _ _ _ _ _ _ _ le_rfl, Nat.sub_self, farey_zero' _ _ _ _ _ _ _ (by omega)]

noncomputable def Rp (v : ℤ × ℤ) : K := if v.1 % 2 = 0 then R01 else if v.2 % 2 = 0 then R10 else R11

theorem Rp_congr {v w : ℤ × ℤ} (h1 : v.1 % 2 = w.1 % 2) (h2 : v.2 % 2 = w.2 % 2) : Rp v = Rp w := by
  simp only [Rp, h1, h2]

theorem curve_neg (v : ℤ × ℤ) : curve (-v) = curve v := by
  simp only [curve, Prod.fst_neg, Prod.snd_neg, neg_mul_neg, Int.natAbs_neg]

structure Good (v w : ℤ × ℤ) : Prop where
  a : curve v * curve w = A 2 • curve (v + w) + A (-2) • curve (v - w) + Rp (v + w) • (1 : Skein)
  b : curve w * curve v = A (-2) • curve (v + w) + A 2 • curve (v - w) + Rp (v + w) • (1 : Skein)
  c : curve (v + w) * curve (v - w) = A 2 ^ 2 • (curve w * curve w) + A (-2) ^ 2 • (curve v * curve v)
    + (A 2 * Rp w) • curve w + (A (-2) * Rp v) • curve v + y1 • (1 : Skein)
  d : curve (v - w) * curve (v + w) = A 2 ^ 2 • (curve v * curve v) + A (-2) ^ 2 • (curve w * curve w)
    + (A 2 * Rp v) • curve v + (A (-2) * Rp w) • curve w + y1 • (1 : Skein)

theorem Good.rot {v w : ℤ × ℤ} (h : Good v w) : Good w (-v) := by
  have e1 : w + -v = -(v - w) := by abel
  have e2 : w - -v = v + w := by abel
  have e3 : Rp (-(v - w)) = Rp (v + w) := by
    apply Rp_congr <;> simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add] <;> omega
  have e4 : Rp (-v) = Rp v := by
    apply Rp_congr <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega
  constructor <;> simp only [e1, e2, e3, e4, curve_neg]
  · rw [h.b]; abel
  · rw [h.a]; abel
  · rw [h.d]
  · rw [h.c]

theorem good_aux (φ : ℤ → ℤ → ℤ × ℤ)
    (hφ : ∀ a b a' b', φ a b + φ a' b' = φ (a + a') (b + b'))
    (hφn : ∀ a b, -φ a b = φ (-a) (-b)) {L R M D : Skein} (P : ℕ → ℕ → K)
    (hP : ∀ a b a' b', P (a + 2 * a') (b + 2 * b') = P a b)
    (hPφ : ∀ a b : ℕ, Rp (φ a b) = P a b)
    (s : FS (A 2) (A (-2)) y1 L R M D (P 1 0) (P 0 1) (P 1 1))
    (hc : ∀ a b : ℕ, 0 < a + b → curve (φ a b) = farey L R M (P 1 0) (P 0 1) (P 1 1) a b)
    (hD : curve (φ 1 (-1)) = D) (a b a' b' : ℕ) (hd : a * b' = b * a' + 1) :
    Good (φ a b) (φ a' b') := by
  obtain ⟨L2, R2, M2, D2, hs, hf, hD2⟩ := tree P hP s _ a b a' b' le_rfl hd
  have hb' : 0 < b' := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h1 : curve (φ a b) = L2 := by
    rw [hc _ _ (by omega)]
    have := hf 1 0 (by omega)
    rw [farey_zero] at this
    simpa using this
  have h2 : curve (φ a' b') = R2 := by
    rw [hc _ _ (by omega)]
    have := hf 0 1 (by omega)
    rw [farey_zero' _ _ _ _ _ _ _ (by omega)] at this
    simpa using this
  have h3' : φ a b + φ a' b' = φ ((a + a' : ℕ) : ℤ) ((b + b' : ℕ) : ℤ) := by
    rw [hφ]; push_cast; rfl
  have h3 : curve (φ a b + φ a' b') = M2 := by
    rw [h3', hc _ _ (by omega)]
    have := hf 1 1 (by omega)
    rw [farey_one_one] at this
    simpa using this
  have h4 : curve (φ a b - φ a' b') = D2 := by
    have e : φ a b - φ a' b' = φ ((a : ℤ) - a') ((b : ℤ) - b') := by
      rw [sub_eq_add_neg, hφn, hφ]; rfl
    rw [e]
    rcases hD2 with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨t, u, rfl, rfl, rfl⟩ | ⟨t, u, rfl, rfl, rfl⟩
    · rw [← hD]; norm_num
    · have htu : 0 < t + u := by
        rcases Nat.eq_zero_or_pos (t + u) with h | h
        · obtain ⟨rfl, rfl⟩ : t = 0 ∧ u = 0 := by omega
          exfalso; nlinarith
        · exact h
      rw [← hc _ _ htu]; congr 2 <;> push_cast <;> ring
    · have htu : 0 < t + u := by
        rcases Nat.eq_zero_or_pos (t + u) with h | h
        · obtain ⟨rfl, rfl⟩ : t = 0 ∧ u = 0 := by omega
          exfalso; nlinarith
        · exact h
      rw [← hc _ _ htu, ← curve_neg, hφn]; congr 2 <;> push_cast <;> ring
  rw [← hPφ, ← hPφ, ← hPφ, ← h3'] at hs
  constructor <;> rw [h1, h2, h3, h4]
  · exact hs.a
  · exact hs.b
  · exact hs.c
  · exact hs.d

theorem init_states :
    FS (A 2) (A (-2)) y1 (gen 0) (gen 1) (gen 2)
      (A 2 • (gen 0 * gen 1 - A 2 • gen 2 - R11 • (1 : Skein))) R10 R01 R11 ∧
    FS (A 2) (A (-2)) y1 (gen 1) (gen 0)
      (A 2 • (gen 0 * gen 1 - A 2 • gen 2 - R11 • (1 : Skein))) (gen 2) R01 R10 R11 :=
  FS.init A_inv rel_xy rel_yz rel_zx rel_long

theorem good1 (a b a' b' : ℕ) (hd : a * b' = b * a' + 1) :
    Good ((a : ℤ), (b : ℤ)) ((a' : ℤ), (b' : ℤ)) := by
  have p1 : Rp (((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = R10 := by norm_num [Rp]
  have p2 : Rp (((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) = R01 := by norm_num [Rp]
  have p3 : Rp (((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) = R11 := by norm_num [Rp]
  refine good_aux (fun a b => (a, b)) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (D := A 2 • (gen 0 * gen 1 - A 2 • gen 2 - R11 • (1 : Skein))) (L := gen 0) (R := gen 1) (M := gen 2)
    (fun a b => Rp ((a : ℤ), (b : ℤ))) ?_ (fun _ _ => rfl) ?_ ?_ ?_ a b a' b' hd
  · intro a b a' b'
    apply Rp_congr <;> push_cast <;> omega
  · simp only [p1, p2, p3]; exact init_states.1
  · intro a b _
    simp only [p1, p2, p3]
    rw [curve, if_pos (by positivity)]
    simp
  · rw [curve, if_neg (by norm_num)]
    exact farey_one_one _ _ _ _ _ _

theorem good2 (a b a' b' : ℕ) (hd : a * b' = b * a' + 1) :
    Good (-(b : ℤ), (a : ℤ)) (-(b' : ℤ), (a' : ℤ)) := by
  have p1 : Rp (-((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) = R01 := by norm_num [Rp]
  have p2 : Rp (-((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = R10 := by norm_num [Rp]
  have p3 : Rp (-((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) = R11 := by norm_num [Rp]
  refine good_aux (fun a b => (-b, a)) (fun a b a' b' => by ext <;> simp; ring) (fun _ _ => rfl)
    (D := gen 2) (L := gen 1) (R := gen 0)
    (M := A 2 • (gen 0 * gen 1 - A 2 • gen 2 - R11 • (1 : Skein)))
    (fun a b => Rp (-(b : ℤ), (a : ℤ))) ?_ (fun _ _ => rfl) ?_ ?_ ?_ a b a' b' hd
  · intro a b a' b'
    apply Rp_congr <;> push_cast <;> omega
  · simp only [p1, p2, p3]; exact init_states.2
  · intro a b hab
    simp only [p1, p2, p3]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [curve, if_pos (by simp)]
      simp only [Nat.cast_zero, neg_zero, Int.natAbs_zero, Int.natAbs_natCast]
      rw [farey_zero' _ _ _ _ _ _ _ (by omega), farey_zero]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [curve, if_pos (by simp)]
      simp only [Nat.cast_zero, Int.natAbs_zero, Int.natAbs_natCast, Int.natAbs_neg]
      rw [farey_zero' _ _ _ _ _ _ _ (by omega), farey_zero]
    have : ¬ (0 : ℤ) ≤ -(b : ℤ) * a := by
      have : (0 : ℤ) < (b : ℤ) * a := by positivity
      linarith
    rw [curve, if_neg this]
    simp
  · rw [curve, if_pos (by norm_num)]
    exact farey_one_one _ _ _ _ _ _

theorem good1' {v w : ℤ × ℤ} (h : det v w = 1) (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) (h3 : 0 ≤ w.1)
    (h4 : 0 ≤ w.2) : Good v w := by
  obtain ⟨d, n⟩ := v
  obtain ⟨d', n'⟩ := w
  simp only [det] at *
  lift d to ℕ using h1
  lift n to ℕ using h2
  lift d' to ℕ using h3
  lift n' to ℕ using h4
  exact good1 _ _ _ _ (by zify; linarith)

theorem good2' {v w : ℤ × ℤ} (h : det v w = 1) (h1 : v.1 ≤ 0) (h2 : 0 ≤ v.2) (h3 : w.1 ≤ 0)
    (h4 : 0 ≤ w.2) : Good v w := by
  obtain ⟨d, n⟩ := v
  obtain ⟨d', n'⟩ := w
  simp only [det] at *
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d = -(b : ℤ) := ⟨d.natAbs, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b : ℕ, d' = -(b : ℤ) := ⟨d'.natAbs, by omega⟩
  lift n to ℕ using h2
  lift n' to ℕ using h4
  exact good2 _ _ _ _ (by zify; linarith)

theorem signs (d n d' n' : ℤ) (h : d * n' - n * d' = 1) :
    (0 ≤ d ∧ 0 ≤ n ∧ 0 ≤ d' ∧ 0 ≤ n') ∨ (0 ≤ d ∧ 0 ≤ n ∧ d' ≤ 0 ∧ n' ≤ 0) ∨
    (d ≤ 0 ∧ n ≤ 0 ∧ d' ≤ 0 ∧ n' ≤ 0) ∨ (d ≤ 0 ∧ n ≤ 0 ∧ 0 ≤ d' ∧ 0 ≤ n') ∨
    (d ≤ 0 ∧ 0 ≤ n ∧ d' ≤ 0 ∧ 0 ≤ n') ∨ (d ≤ 0 ∧ 0 ≤ n ∧ 0 ≤ d' ∧ n' ≤ 0) ∨
    (0 ≤ d ∧ n ≤ 0 ∧ 0 ≤ d' ∧ n' ≤ 0) ∨ (0 ≤ d ∧ n ≤ 0 ∧ d' ≤ 0 ∧ 0 ≤ n') := by
  rcases lt_trichotomy d 0 with h1 | h1 | h1 <;> rcases lt_trichotomy n 0 with h2 | h2 | h2 <;>
  rcases lt_trichotomy d' 0 with h3 | h3 | h3 <;> rcases lt_trichotomy n' 0 with h4 | h4 | h4 <;>
  first
  | omega
  | (exfalso; nlinarith)

theorem good {v w : ℤ × ℤ} (h : det v w = 1) : Good v w := by
  have r1 : ∀ {v w : ℤ × ℤ}, det v w = 1 → det w (-v) = 1 := by
    intro v w h; simp only [det, Prod.fst_neg, Prod.snd_neg] at *; linarith
  have h2 := r1 h
  have h3 := r1 h2
  have h4 := r1 h3
  rw [neg_neg] at h4
  have g2 : Good w (-v) → Good v w := fun g => by simpa using g.rot.rot.rot
  have g3 : Good (-v) (-w) → Good v w := fun g => by simpa using g.rot.rot
  have g4 : Good (-w) v → Good v w := fun g => by simpa using g.rot
  rcases signs v.1 v.2 w.1 w.2 h with h' | h' | h' | h' | h' | h' | h' | h'
  · exact good1' h (by omega) (by omega) (by omega) (by omega)
  · refine g4 (good1' (by simpa using h4) ?_ ?_ ?_ ?_) <;> (try simp) <;> omega
  · refine g3 (good1' h3 ?_ ?_ ?_ ?_) <;> (try simp) <;> omega
  · refine g2 (good1' h2 ?_ ?_ ?_ ?_) <;> (try simp) <;> omega
  · exact good2' h (by omega) (by omega) (by omega) (by omega)
  · refine g4 (good2' (by simpa using h4) ?_ ?_ ?_ ?_) <;> (try simp) <;> omega
  · refine g3 (good2' h3 ?_ ?_ ?_ ?_) <;> (try simp) <;> omega
  · refine g2 (good2' h2 ?_ ?_ ?_ ?_) <;> (try simp) <;> omega

theorem gcd_one {v t : ℤ × ℤ} (h : det v t = 1) : Int.gcd v.1 v.2 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.1 ⟨t.2, -t.1, by simp only [det] at h; linarith⟩

theorem curve_smul (v : ℤ × ℤ) (m : ℕ) (hm : 0 < m) : curve ((m : ℤ) • v) = curve v := by
  have e1 : ((m : ℤ) • v).1.natAbs = m * v.1.natAbs := by simp [Int.natAbs_mul]
  have e2 : ((m : ℤ) • v).2.natAbs = m * v.2.natAbs := by simp [Int.natAbs_mul]
  have e3 : 0 ≤ ((m : ℤ) • v).1 * ((m : ℤ) • v).2 ↔ 0 ≤ v.1 * v.2 := by
    have hm' : (0 : ℤ) < (m : ℤ) * m := by positivity
    have : ((m : ℤ) • v).1 * ((m : ℤ) • v).2 = ((m : ℤ) * m) * (v.1 * v.2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this]
    exact mul_nonneg_iff_of_pos_left hm'
  simp only [curve, e1, e2, e3]
  rw [farey_smul m hm _ _ _ _ _ _ _ _ _ le_rfl, farey_smul m hm _ _ _ _ _ _ _ _ _ le_rfl]

theorem gcd_smul {v t : ℤ × ℤ} (h : det v t = 1) (m : ℕ) :
    Int.gcd ((m : ℤ) • v).1 ((m : ℤ) • v).2 = m := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [Int.gcd_mul_left, gcd_one h]; simp

theorem curveT_smul {v t : ℤ × ℤ} (h : det v t = 1) (m : ℕ) :
    curveT ((m : ℤ) • v) = Tx (curve v) m := by
  rw [curveT, gcd_smul h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Tx_zero]; exact Tx_zero _
  · rw [curve_smul _ _ hm]; rfl
theorem curveS_smul {v t : ℤ × ℤ} (h : det v t = 1) (m : ℕ) :
    curveS ((m : ℤ) • v) = Sx (curve v) m := by
  rw [curveS, gcd_smul h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Sx_zero]; exact Sx_zero _
  · rw [curve_smul _ _ hm]; rfl
theorem curveT_prim {v t : ℤ × ℤ} (h : det v t = 1) : curveT v = curve v := by
  simpa [Tx_one] using curveT_smul h 1
theorem curveS_prim {v t : ℤ × ℤ} (h : det v t = 1) : curveS v = curve v := by
  simpa [Sx_one] using curveS_smul h 1
theorem curveT_neg (v : ℤ × ℤ) : curveT (-v) = curveT v := by
  simp only [curveT, curve_neg, Prod.fst_neg, Prod.snd_neg, Int.gcd_neg, Int.neg_gcd]

theorem nn_A2 : A 2 ∈ Nonneg := by
  have h : A 1 ∈ Nonneg := Subsemiring.subset_closure (by simp)
  have := Nonneg.mul_mem h h
  rwa [A_mul] at this
theorem nn_A2' : A (-2) ∈ Nonneg := by
  have h : A (-1) ∈ Nonneg := Subsemiring.subset_closure (by simp)
  have := Nonneg.mul_mem h h
  rwa [A_mul] at this
theorem nn_y : y ∈ Nonneg := Subsemiring.subset_closure (by simp)
theorem nn_Rp (v : ℤ × ℤ) : Rp v ∈ Nonneg := by
  unfold Rp
  split_ifs <;> exact Subsemiring.subset_closure (by simp)

theorem cone_finsupp {u w : ℤ × ℤ} (hd : det u w = 1) {Q : Skein}
    (hQ : Q ∈ Cone Nonneg (curve u) (fun k : ℤ => curve (k • u + w))) :
    ∃ f : (ℤ × ℤ) →₀ K, (∀ v, f v ∈ Nonneg) ∧ Q = f.sum fun v k => k • curveS v := by
  have single : ∀ (k : K) (v : ℤ × ℤ), k ∈ Nonneg → ∃ f : (ℤ × ℤ) →₀ K, (∀ v, f v ∈ Nonneg) ∧
      k • curveS v = f.sum fun v k => k • curveS v := by
    intro k v hk
    refine ⟨Finsupp.single v k, fun x => ?_, ?_⟩
    · rw [Finsupp.single_apply]; split_ifs
      · exact hk
      · exact zero_mem _
    · exact (Finsupp.sum_single_index (h := fun v k => k • curveS v) (zero_smul K (curveS v))).symm
  induction hQ using AddSubmonoid.closure_induction with
  | mem z hz =>
    rcases hz with ⟨k, hk, j, rfl⟩ | ⟨k, hk, i, rfl⟩
    · rw [← curveS_smul hd]; exact single _ _ hk
    · have : det (i • u + w) (-u) = 1 := by
        simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg,
          Prod.snd_neg] at *
        linear_combination hd
      change ∃ f : (ℤ × ℤ) →₀ K, (∀ v, f v ∈ Nonneg) ∧
        k • curve (i • u + w) = f.sum fun v k => k • curveS v
      change ∃ f : (ℤ × ℤ) →₀ K, (∀ v, f v ∈ Nonneg) ∧
        k • curve (i • u + w) = f.sum fun v k => k • curveS v
      change ∃ f : (ℤ × ℤ) →₀ K, (∀ v, f v ∈ Nonneg) ∧
        k • curve (i • u + w) = f.sum fun v k => k • curveS v
      rw [← curveS_prim this]; exact single _ _ hk
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨f, hf, rfl⟩ := hp
    obtain ⟨f', hf', rfl⟩ := hq
    exact ⟨f + f', fun v => add_mem (hf v) (hf' v),
      (Finsupp.sum_add_index' (h := fun v k => k • curveS v) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _)).symm⟩


section opposite
open MulOpposite
variable {K S : Type} [CommRing K] [Ring S] [Algebra K S]

theorem Sx_comm (X : S) (n : ℕ) : Sx X n * X = X * Sx X n := by
  have h : ∀ p : Polynomial ℤ, Polynomial.aeval X p * X = X * Polynomial.aeval X p := by
    intro p
    have := congrArg (Polynomial.aeval X) (mul_comm p Polynomial.X)
    simpa using this
  exact h _
theorem Tx_comm (X : S) (n : ℕ) : Tx X n * X = X * Tx X n := by
  have h : ∀ p : Polynomial ℤ, Polynomial.aeval X p * X = X * Polynomial.aeval X p := by
    intro p
    have := congrArg (Polynomial.aeval X) (mul_comm p Polynomial.X)
    simpa using this
  exact h _
theorem Sx_op (X : S) (n : ℕ) : Sx (op X) n = op (Sx X n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Sx_zero]
  | one => simp [Sx_one]
  | more n h0 h1 => rw [Sx_rec, Sx_rec, h0, h1, ← op_mul, Sx_comm, op_sub]
theorem Tx_op (X : S) (n : ℕ) : Tx (op X) n = op (Tx X n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Tx_zero, Tx_zero]; rfl
  | one => simp [Tx_one]
  | more n h0 h1 => rw [Tx_rec, Tx_rec, h0, h1, ← op_mul, Tx_comm, op_sub]

theorem Cone.unop {N : Subsemiring K} {X : S} {c : ℤ → S} {z : Sᵐᵒᵖ}
    (hz : z ∈ Cone N (op X) (fun k => op (c k))) : unop z ∈ Cone N X c := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    rcases hz with ⟨k, hk, j, rfl⟩ | ⟨k, hk, i, rfl⟩
    · rw [Sx_op]; exact Cone.sx X c hk j
    · exact Cone.cx X c hk i
  | zero => exact zero_mem _
  | add p q _ _ hp hq => exact add_mem hp hq
end opposite

theorem PositiveProduct.neg_left {v w : ℤ × ℤ} (h : PositiveProduct v w) : PositiveProduct (-v) w := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, ?_⟩
  have e1 : det (-v) w = -det v w := by simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
  have e2 : -v + w = -(v - w) := by abel
  have e3 : -v - w = -(v + w) := by abel
  rw [e1, e2, e3, curveT_neg, curveT_neg, curveT_neg, he, mul_neg, neg_neg]
  abel
theorem PositiveProduct.neg_right {v w : ℤ × ℤ} (h : PositiveProduct v w) : PositiveProduct v (-w) := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, ?_⟩
  have e1 : det v (-w) = -det v w := by simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
  have e2 : v + -w = v - w := by abel
  have e3 : v - -w = v + w := by abel
  rw [e1, e2, e3, curveT_neg, he, mul_neg, neg_neg]
  abel

theorem final (u w : ℤ × ℤ) (hd : det u w = 1) (m : ℕ) :
    (PositiveProduct (m • u) w ∧ PositiveProduct (m • u + w) w) ∧
      PositiveProduct w (m • u) ∧ PositiveProduct w (m • u + w) := by
  have hds : ∀ k l : ℤ, det (k • u + w) (l • u + w) = k - l := by
    intro k l
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    linear_combination (k - l) * hd
  have hdu : ∀ k : ℤ, det u (k • u + w) = 1 := by
    intro k
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    linear_combination hd
  have hdu' : ∀ k : ℤ, det (k • u + w) (-u) = 1 := by
    intro k
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg,
      Prod.snd_neg] at *
    linear_combination hd
  have hR : ∀ k : ℤ, Rp ((k + 2) • u + w) = Rp (k • u + w) := by
    intro k
    apply Rp_congr
    · have : ((k + 2) • u + w).1 = (k • u + w).1 + 2 * u.1 := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      omega
    · have : ((k + 2) • u + w).2 = (k • u + w).2 + 2 * u.2 := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      omega
  have s1 : ∀ k : ℤ, u + (k • u + w) = (k + 1) • u + w := fun k => by module
  have s2 : ∀ k : ℤ, u - (k • u + w) = -((k - 1) • u + w) := fun k => by module
  have hl : ∀ k : ℤ, curve u * curve (k • u + w) = A 2 • curve ((k + 1) • u + w)
      + A (-2) • curve ((k - 1) • u + w) + Rp ((k + 1) • u + w) • (1 : Skein) := by
    intro k
    have := (good (hdu k)).a
    rwa [s1, s2, curve_neg] at this
  have h2 : ∀ k : ℤ, curve ((k + 1) • u + w) * curve ((k - 1) • u + w)
      = A 2 ^ 2 • (curve (k • u + w) * curve (k • u + w)) + A (-2) ^ 2 • (curve u * curve u)
        + (A 2 * Rp (k • u + w)) • curve (k • u + w) + (A (-2) * Rp u) • curve u
        + (y - 2 * (A 2 ^ 2 + A (-2) ^ 2)) • (1 : Skein) := by
    intro k
    have := (good (hdu k)).c
    rwa [s1, s2, curve_neg] at this
  let E : ℤ → Skein := fun j => curveT (j • u + (2 : ℤ) • w)
  have hE : ∀ k : ℤ, curve (k • u + w) * curve (k • u + w) = E (2 * k) + 2 := by
    intro k
    have e : (2 * k) • u + (2 : ℤ) • w = ((2 : ℕ) : ℤ) • (k • u + w) := by push_cast; module
    simp only [E]
    rw [e, curveT_smul (hdu' k), Tx_rec, Tx_one, Tx_zero]; abel
  have hsum : ∀ k : ℤ, ((k + 1) • u + w) + (k • u + w) = (2 * k + 1) • u + (2 : ℤ) • w :=
    fun k => by module
  have hE1 : ∀ k : ℤ, E (2 * k + 1) = curve ((2 * k + 1) • u + (2 : ℤ) • w) := by
    intro k
    refine curveT_prim (t := k • u + w) ?_
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    linear_combination hd
  have hRs : ∀ k : ℤ, Rp ((2 * k + 1) • u + (2 : ℤ) • w) = Rp u := by
    intro k
    apply Rp_congr
    · have : ((2 * k + 1) • u + (2 : ℤ) • w).1 = u.1 + 2 * (k * u.1 + w.1) := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      omega
    · have : ((2 * k + 1) • u + (2 : ℤ) • w).2 = u.2 + 2 * (k * u.2 + w.2) := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      omega
  have hdiff : ∀ k : ℤ, ((k + 1) • u + w) - (k • u + w) = u := fun k => by module
  have hg : ∀ k : ℤ, Good ((k + 1) • u + w) (k • u + w) := fun k => good (by rw [hds]; ring)
  have h1 : ∀ k : ℤ, curve ((k + 1) • u + w) * curve (k • u + w)
      = A 2 • E (2 * k + 1) + A (-2) • curve u + Rp u • (1 : Skein) := by
    intro k
    have := (hg k).a
    rwa [hsum, hdiff, hRs, ← hE1] at this
  have h1' : ∀ k : ℤ, curve (k • u + w) * curve ((k + 1) • u + w)
      = A (-2) • E (2 * k + 1) + A 2 • curve u + Rp u • (1 : Skein) := by
    intro k
    have := (hg k).b
    rwa [hsum, hdiff, hRs, ← hE1] at this
  have c0 : (0 : ℤ) • u + w = w := by module
  have hw : curveT w = curve w := by
    have := curveT_prim (hdu' 0)
    rwa [c0] at this
  have hm : m • u = (m : ℤ) • u := (natCast_zsmul u m).symm
  have pw : ∀ i : ℤ, A i ^ m = A (i * m) := fun i => A_pow i m
  rw [hm]
  have hl' : ∀ k : ℤ, curve (k • u + w) * curve u = A (-2) • curve ((k + 1) • u + w)
      + A 2 • curve ((k - 1) • u + w) + Rp ((k + 1) • u + w) • (1 : Skein) := by
    intro k
    have := (good (hdu k)).b
    rwa [s1, s2, curve_neg] at this
  have h2' : ∀ k : ℤ, curve ((k - 1) • u + w) * curve ((k + 1) • u + w)
      = A (-2) ^ 2 • (curve (k • u + w) * curve (k • u + w)) + A 2 ^ 2 • (curve u * curve u)
        + (A (-2) * Rp (k • u + w)) • curve (k • u + w) + (A 2 * Rp u) • curve u
        + (y - 2 * (A (-2) ^ 2 + A 2 ^ 2)) • (1 : Skein) := by
    intro k
    have := (good (hdu k)).d
    rw [s1, s2, curve_neg] at this
    rw [this, y1, add_comm (A (-2) ^ 2) (A 2 ^ 2)]; abel
  have A_inv' : A (-2) * A 2 = 1 := by rw [mul_comm]; exact A_inv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨Q, hQ, hQe⟩ := fam1 (N := Nonneg) A_inv nn_A2 nn_A2' (X := curve u)
      (R := fun k => Rp (k • u + w)) (fun k => nn_Rp _) (c := fun k => curve (k • u + w)) hR hl m
    obtain ⟨f, hf, rfl⟩ := cone_finsupp hd hQ
    refine ⟨f, hf, ?_⟩
    have hdet : det ((m : ℤ) • u) w = m := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
      linear_combination (m : ℤ) * hd
    have e : (m : ℤ) • u - w = -((-(m : ℤ)) • u + w) := by module
    simp only [c0] at hQe
    rw [curveT_smul hd, hw, hQe, hdet, e, curveT_neg, curveT_prim (hdu' m), curveT_prim (hdu' (-m)), pw, pw,
      neg_mul]
  · obtain ⟨Q, hQ, hQe⟩ := fam2 (N := Nonneg) A_inv nn_A2 nn_A2' (nn_Rp u) nn_y (X := curve u)
      (R := fun k => Rp (k • u + w)) (fun k => nn_Rp _) (c := fun k => curve (k • u + w)) (E := E)
      hR hl hE h1 h1' h2 m 0
    obtain ⟨f, hf, rfl⟩ := cone_finsupp hd hQ
    refine ⟨f, hf, ?_⟩
    have hdet : det ((m : ℤ) • u + w) w = m := by
      have := hds m 0
      rw [c0] at this
      simpa using this
    have e1 : (m : ℤ) • u + w + w = (m : ℤ) • u + (2 : ℤ) • w := by module
    have e2 : (m : ℤ) • u + w - w = (m : ℤ) • u := by module
    simp only [c0, zero_add, mul_zero] at hQe
    rw [curveT_prim (hdu' m), hw, hQe, hdet, e1, e2, curveT_smul hd, pw, pw, neg_mul]
  · obtain ⟨Q, hQ, hQe⟩ := fam1 (S := Skeinᵐᵒᵖ) (N := Nonneg) A_inv' nn_A2' nn_A2
      (X := MulOpposite.op (curve u))
      (R := fun k => Rp (k • u + w)) (fun k => nn_Rp _) (c := fun k => MulOpposite.op (curve (k • u + w))) hR
      (fun k => congrArg MulOpposite.op (hl' k)) m
    obtain ⟨f, hf, hfe⟩ := cone_finsupp hd (Cone.unop hQ)
    refine ⟨f, hf, ?_⟩
    have hdet : det w ((m : ℤ) • u) = -m := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
      linear_combination -(m : ℤ) * hd
    have e : w - (m : ℤ) • u = (-(m : ℤ)) • u + w := by module
    have e' : w + (m : ℤ) • u = (m : ℤ) • u + w := by module
    rw [Tx_op] at hQe
    have hQe' := congrArg MulOpposite.unop hQe
    simp only [c0, MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_smul, MulOpposite.unop_op]
      at hQe'
    rw [curveT_smul hd, hw, hQe', hdet, e, e', curveT_prim (hdu' m), curveT_prim (hdu' (-m)), pw, pw, ← hfe,
      mul_neg, neg_neg, neg_mul]
  · obtain ⟨Q, hQ, hQe⟩ := fam2 (S := Skeinᵐᵒᵖ) (N := Nonneg) A_inv' nn_A2' nn_A2 (nn_Rp u) nn_y
      (X := MulOpposite.op (curve u))
      (R := fun k => Rp (k • u + w)) (fun k => nn_Rp _) (c := fun k => MulOpposite.op (curve (k • u + w)))
      (E := fun k => MulOpposite.op (E k)) hR
      (fun k => congrArg MulOpposite.op (hl' k)) (fun k => congrArg MulOpposite.op (hE k))
      (fun k => congrArg MulOpposite.op (h1' k)) (fun k => congrArg MulOpposite.op (h1 k))
      (fun k => congrArg MulOpposite.op (h2' k)) m 0
    obtain ⟨f, hf, hfe⟩ := cone_finsupp hd (Cone.unop hQ)
    refine ⟨f, hf, ?_⟩
    have hdet : det w ((m : ℤ) • u + w) = -m := by
      have := hds 0 m
      rw [c0] at this
      simpa using this
    have e1 : w + ((m : ℤ) • u + w) = (m : ℤ) • u + (2 : ℤ) • w := by module
    have e2 : w - ((m : ℤ) • u + w) = -((m : ℤ) • u) := by module
    rw [Tx_op] at hQe
    have hQe' := congrArg MulOpposite.unop hQe
    simp only [c0, zero_add, mul_zero, MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_smul,
      MulOpposite.unop_op] at hQe'
    rw [curveT_prim (hdu' m), hw, hQe', hdet, e1, e2, curveT_neg, curveT_smul hd, pw, pw, ← hfe, mul_neg,
      neg_neg, neg_mul]

theorem final' (u w : ℤ × ℤ) (hd : det u w = 1 ∨ det u w = -1) (m : ℕ) :
    PositiveProduct (m • u) w ∧ PositiveProduct w (m • u) ∧
      PositiveProduct (m • u + w) w ∧ PositiveProduct w (m • u + w) := by
  rcases hd with hd | hd
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := final u w hd m
    exact ⟨h1, h3, h2, h4⟩
  · have hd1 : det (-u) w = 1 := by
      simp only [det, Prod.fst_neg, Prod.snd_neg] at *; linarith
    have hd2 : det (-u) (m • u + w) = 1 := by
      simp only [det, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd] at *
      simp only [nsmul_eq_mul]
      linear_combination -hd
    obtain ⟨⟨h1, -⟩, h3, -⟩ := final (-u) w hd1 m
    obtain ⟨⟨-, h2⟩, -, h4⟩ := final (-u) (m • u + w) hd2 m
    have e1 : -(m • -u) = m • u := by rw [smul_neg, neg_neg]
    have e2 : m • -u + (m • u + w) = w := by rw [smul_neg, neg_add_cancel_left]
    rw [e2] at h2 h4
    have h1' := PositiveProduct.neg_left h1
    have h3' := PositiveProduct.neg_right h3
    rw [e1] at h1' h3'
    exact ⟨h1', h3', h4, h2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062_c2.main := by
  intro u w hd m
  exact final' u w hd m
