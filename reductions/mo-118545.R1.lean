import OMAStatements.S_mo_118545

-- Reduction mo-118545.R1 of mo-118545 (major open problems in design theory).
-- Credit: @PaulClark4AWC
--
-- The target is the conjunction of five open problems: (a) the Hadamard conjecture, (b) for each
-- λ > 1 symmetric (v, k, λ) designs with v arbitrarily large, (c) universal cycles for k-subsets,
-- (d) Hamiltonicity of the 1-block-intersection graphs of large BIBDs, (e) the same for the
-- {1,2}-block-intersection graphs.
--
-- What is proved here, with no gaps:
-- * Kronecker products: Hadamard matrices of orders a and b give one of order a * b; with the 2 x 2
--   matrix this gives Sylvester's family of all orders 2^a.
-- * Paley I: for every prime power q ≡ 3 (mod 4) a Hadamard matrix of order q + 1 (Jacobsthal
--   matrix of the quadratic character of GF(q), bordered, plus the identity).
-- * Paley II: for every prime power q ≡ 1 (mod 4) a Hadamard matrix of order 2(q + 1) (the
--   symmetric conference matrix C of GF(q) and the block matrix [[C+I, C-I], [C-I, -C-I]]).
--   Both rest on the character sum  Σ_x χ(x) χ(x + d) = -1  for d ≠ 0, from Mathlib's Jacobi sums.
-- * Hence (a) for every order 2^a * 4m, m odd, with 4m - 1 or 2m - 1 a prime power; in particular
--   every multiple of 4 below 92 has a Hadamard matrix, and (a) reduces to the orders 4m (m odd)
--   that neither Paley construction reaches: 92, 116, 156, 172, 188, 236, ...
-- * (d) implies (e): the 1-block-intersection graph is a spanning subgraph of the
--   {1,2}-block-intersection graph, so a Hamiltonian cycle of the first is one of the second.
--
-- What is left: H1 (Hadamard matrices of the orders 4m, m odd, 4m - 1 and 2m - 1 not prime powers),
-- H2 (conjunct (b)), H3 (conjunct (c)), H4 (conjunct (d)).

namespace OMA.R_mo_118545_R1

open OMA.S_mo_118545

/-- The Hadamard conjecture for the orders `4 * m` with `m` odd (orders `≡ 4 (mod 8)`) that neither
Paley construction reaches: `4 * m - 1` and `2 * m - 1` are not prime powers. The first such
order is `92`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → ¬ IsPrimePow (4 * m - 1) → ¬ IsPrimePow (2 * m - 1) →
    ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, IsHadamard H

/-- Godsil's question: for each `λ > 1` there are symmetric `(v, k, λ)` designs with `v`
arbitrarily large. -/
def H2 : Prop :=
  ∀ lam : ℕ, 1 < lam → ∀ bound : ℕ,
    ∃ v k : ℕ, bound < v ∧ Nonempty (SymmetricBIBD v k lam)

/-- Universal cycles for `k`-subsets of an `n`-set exist for all large `n` with
`k ∣ C(n-1, k-1)` (the Chung–Diaconis–Graham conjecture). -/
def H3 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
    ∀ (hkn : k ≤ n), k ∣ Nat.choose (n - 1) (k - 1) →
    HasUniversalCycle n k (Nat.choose_pos hkn)

/-- The `1`-block-intersection graph of every `BIBD(v, k, λ)` with `v` large is Hamiltonian. -/
def H4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c : ℕ, ∀ v : ℕ, c ≤ v →
    ∀ lam : ℕ, 1 ≤ lam → ∀ blocks : Finset (Finset (Fin v)),
    IsBIBD blocks k lam → HasHamCycle (blockGraph blocks (· = 1))


section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem chi_neg_one (h3 : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
  omega

omit [DecidableEq F] in
theorem ringChar_ne_two (h3 : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h
  have := (FiniteField.even_card_iff_char_two (F := F)).mp h
  omega

theorem chi_sum_mul_shift (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + d) = -1 := by
  have hJ : ∑ y : F, quadraticChar F y * quadraticChar F (1 - y) = -quadraticChar F (-1) := by
    have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic F).inv] at h
    simpa [jacobiSum] using h
  have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-d) hnd)]
  simp only [Equiv.mulLeft₀_apply]
  have : ∀ y : F, quadraticChar F (-d * y) * quadraticChar F (-d * y + d)
      = quadraticChar F (-1) * (quadraticChar F d * quadraticChar F d) *
        (quadraticChar F y * quadraticChar F (1 - y)) := by
    intro y
    have e1 : -d * y = (-1) * d * y := by ring
    have e2 : -d * y + d = d * (1 - y) := by ring
    rw [e2, e1, map_mul, map_mul, map_mul]
    ring
  simp_rw [this]
  rw [← Finset.mul_sum, hJ, ← sq, quadraticChar_sq_one hd]
  have h1 : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  linear_combination (-1 : ℤ) * h1

theorem chi_sum_sub (hF : ringChar F ≠ 2) (a : F) :
    ∑ b : F, quadraticChar F (a - b) = 0 := by
  have := Equiv.sum_comp (Equiv.subLeft a) (fun x => quadraticChar F x)
  simp only [Equiv.subLeft_apply] at this
  rw [this]
  exact quadraticChar_sum_zero hF

theorem chi_sum_sq :
    ∑ x : F, quadraticChar F x * quadraticChar F x = ((Finset.univ.erase (0 : F)).card : ℤ) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]
  simp only [quadraticChar_zero, mul_zero, add_zero]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← sq, quadraticChar_sq_one (Finset.ne_of_mem_erase hx)]
  simp

theorem chi_sum_pair (hF : ringChar F ≠ 2) (a c : F) :
    ∑ b : F, quadraticChar F (a - b) * quadraticChar F (c - b) =
      if a = c then ((Finset.univ.erase (0 : F)).card : ℤ) else -1 := by
  have : ∀ b : F, quadraticChar F (a - b) * quadraticChar F (c - b) =
      (fun x => quadraticChar F x * quadraticChar F (x + (c - a))) ((Equiv.subLeft a) b) := by
    intro b
    simp only [Equiv.subLeft_apply]
    congr 2
    ring
  simp_rw [this]
  rw [Equiv.sum_comp (Equiv.subLeft a) (fun x => quadraticChar F x * quadraticChar F (x + (c - a)))]
  split_ifs with h
  · subst h; simpa using chi_sum_sq
  · exact chi_sum_mul_shift hF (sub_ne_zero.mpr (Ne.symm h))

theorem paley (h3 : Fintype.card F % 4 = 3) :
    ∃ H : Matrix (Option F) (Option F) ℤ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = ((Fintype.card F + 1 : ℕ) : ℤ) • 1 := by
  have hF := ringChar_ne_two h3
  refine ⟨Matrix.of fun i j => match i, j with
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some a, some b => (if a = b then 1 else 0) + quadraticChar F (a - b), ?_, ?_⟩
  · rintro (_ | a) (_ | b)
    · simp
    · simp
    · simp
    · simp only [Matrix.of_apply]
      split_ifs with h
      · subst h; simp
      · simpa using quadraticChar_dichotomy (sub_ne_zero.mpr h)
  · have hcard : ((Finset.univ.erase (0 : F)).card : ℤ) = (Fintype.card F : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have : 0 < Fintype.card F := Fintype.card_pos
      omega
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    rcases i with _ | a <;> rcases j with _ | c
    · simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, if_true, nsmul_eq_mul]
      push_cast; ring
    · simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        one_mul, Finset.sum_add_distrib, chi_sum_sub hF, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, reduceCtorEq, if_false, smul_zero]
      norm_num
    · simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        mul_one, Finset.sum_add_distrib, chi_sum_sub hF, reduceCtorEq, if_false, smul_zero]
      norm_num
    · simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        add_mul, mul_add, Finset.sum_add_distrib, chi_sum_pair hF, Option.some.injEq]
      simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      split_ifs with h
      · subst h
        rw [hcard, sub_self, quadraticChar_zero]
        push_cast; ring
      · have hneg : quadraticChar F (c - a) = - quadraticChar F (a - c) := by
          rw [show c - a = (-1) * (a - c) by ring, map_mul, chi_neg_one h3]; ring
        rw [hneg]; simp

theorem conference (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) :
    ∃ C : Matrix (Option F) (Option F) ℤ, (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      C.transpose = C ∧ C * C = (Fintype.card F : ℤ) • 1 := by
  have hsymm : ∀ a b : F, quadraticChar F (b - a) = quadraticChar F (a - b) := by
    intro a b
    rw [show b - a = (-1) * (a - b) by ring, map_mul, h1, one_mul]
  have hcard : ((Finset.univ.erase (0 : F)).card : ℤ) = (Fintype.card F : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 0 < Fintype.card F := Fintype.card_pos
    omega
  refine ⟨Matrix.of fun i j => match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => quadraticChar F (a - b), ?_, ?_, ?_, ?_⟩
  · rintro (_ | a) <;> simp
  · rintro (_ | a) (_ | b) h
    · exact absurd rfl h
    · simp
    · simp
    · have hab : a ≠ b := fun e => h (e ▸ rfl)
      simpa using quadraticChar_dichotomy (sub_ne_zero.mpr hab)
  · ext (_ | a) (_ | b)
    · simp
    · simp
    · simp
    · simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact hsymm a b
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    rcases i with _ | a <;> rcases j with _ | c
    · simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, mul_one,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, if_true, nsmul_eq_mul]
      push_cast; ring
    · simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, one_mul, zero_mul,
        zero_add, reduceCtorEq, if_false, smul_zero]
      rw [← chi_sum_sub hF c]
      exact Finset.sum_congr rfl fun i _ => (hsymm i c).symm
    · simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, mul_one, mul_zero,
        zero_add, reduceCtorEq, if_false, smul_zero]
      exact chi_sum_sub hF a
    · simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, mul_one,
        Option.some.injEq]
      rw [show (∑ x : F, quadraticChar F (a - x) * quadraticChar F (x - c))
        = ∑ x : F, quadraticChar F (a - x) * quadraticChar F (c - x) by
          refine Finset.sum_congr rfl fun x _ => ?_; rw [hsymm c x]]
      rw [chi_sum_pair hF a c]
      split_ifs
      · rw [hcard]; ring
      · ring

theorem paley_two (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) :
    ∃ H : Matrix (Option F ⊕ Option F) (Option F ⊕ Option F) ℤ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = ((2 * (Fintype.card F + 1) : ℕ) : ℤ) • 1 := by
  obtain ⟨C, hdiag, hoff, hT, hC2⟩ := conference hF h1
  refine ⟨Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1), ?_, ?_⟩
  · have key : ∀ i j, (C + 1) i j = 1 ∨ (C + 1) i j = -1 := by
      intro i j
      by_cases h : i = j
      · subst h; simp [hdiag]
      · simpa [Matrix.one_apply, h] using hoff i j h
    have key2 : ∀ i j, (C - 1) i j = 1 ∨ (C - 1) i j = -1 := by
      intro i j
      by_cases h : i = j
      · subst h; simp [hdiag]
      · simpa [Matrix.one_apply, h] using hoff i j h
    rintro (i | i) (j | j)
    · exact key i j
    · exact key2 i j
    · exact key2 i j
    · rcases key i j with h | h
      · right; simp only [Matrix.fromBlocks_apply₂₂]
        rw [show (-C - 1) = -(C + 1) by abel, Matrix.neg_apply, h]
      · left; simp only [Matrix.fromBlocks_apply₂₂]
        rw [show (-C - 1) = -(C + 1) by abel, Matrix.neg_apply, h, neg_neg]
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_one, hT]
    have e1 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
        ((2 * (Fintype.card F + 1) : ℕ) : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hC2]
      push_cast; module
    have e2 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = 0 := by
      simp only [add_mul, sub_mul, mul_sub, one_mul, mul_one, mul_neg, hC2]
      abel
    have e3 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = 0 := by
      simp only [mul_add, sub_mul, mul_sub, one_mul, mul_one, neg_mul, hC2]
      abel
    have e4 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) =
        ((2 * (Fintype.card F + 1) : ℕ) : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
      simp only [mul_add, sub_mul, mul_sub, one_mul, mul_one, neg_mul, mul_neg, hC2]
      push_cast; module
    rw [e1, e2, e3, e4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

end Paley

/-- A `±1` matrix on any index type of size `n` with `H * Hᵀ = n • 1` gives a Hadamard matrix of
order `n`. -/
theorem hadamard_of_index {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hn : Fintype.card ι = n) (H : Matrix ι ι ℤ) (h1 : ∀ i j, H i j = 1 ∨ H i j = -1)
    (h2 : H * H.transpose = (n : ℤ) • 1) :
    ∃ H' : Matrix (Fin n) (Fin n) ℤ, IsHadamard H' := by
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hn
  refine ⟨Matrix.reindex e e H, fun i j => h1 _ _, ?_⟩
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, h2]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq]

theorem exists_field_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  exact ⟨GaloisField p k, inferInstance, inferInstance, by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']⟩

/-- Paley I: a Hadamard matrix of order `q + 1` for every prime power `q ≡ 3 (mod 4)`. -/
theorem hadamard_paley_one {q : ℕ} (hq : IsPrimePow q) (h3 : q % 4 = 3) :
    ∃ H : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ, IsHadamard H := by
  classical
  obtain ⟨F, _, _, rfl⟩ := exists_field_of_isPrimePow hq
  obtain ⟨H, h1, h2⟩ := paley h3
  exact hadamard_of_index (by simp) H h1 h2

/-- Paley II: a Hadamard matrix of order `2 * (q + 1)` for every prime power `q ≡ 1 (mod 4)`. -/
theorem hadamard_paley_two {q : ℕ} (hq : IsPrimePow q) (h1 : q % 4 = 1) :
    ∃ H : Matrix (Fin (2 * (q + 1))) (Fin (2 * (q + 1))) ℤ, IsHadamard H := by
  classical
  obtain ⟨F, _, _, rfl⟩ := exists_field_of_isPrimePow hq
  have hF : ringChar F ≠ 2 := by
    intro h
    have := (FiniteField.even_card_iff_char_two (F := F)).mp h
    omega
  have hm1 : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff]
    omega
  obtain ⟨H, hH1, hH2⟩ := paley_two hF hm1
  exact hadamard_of_index (by simp [Fintype.card_sum]; ring) H hH1 hH2

/-- Kronecker product: Hadamard matrices of orders `a` and `b` give one of order `a * b`. -/
theorem hadamard_kron {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℤ} {B : Matrix (Fin b) (Fin b) ℤ}
    (hA : IsHadamard A) (hB : IsHadamard B) :
    ∃ C : Matrix (Fin (a * b)) (Fin (a * b)) ℤ, IsHadamard C := by
  refine ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B),
    ?_, ?_⟩
  · intro i j
    have h1 := hA.1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    have h2 := hB.1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> rw [h, h'] <;> norm_num
  · rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      hA.2, hB.2, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      smul_smul, ← Nat.cast_mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]

theorem hadamard_one : ∃ H : Matrix (Fin 1) (Fin 1) ℤ, IsHadamard H := by
  refine ⟨!![1], ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

theorem hadamard_two : ∃ H : Matrix (Fin 2) (Fin 2) ℤ, IsHadamard H := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem hadamard_cast {n m : ℕ} (h : n = m)
    (hn : ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard H) :
    ∃ H : Matrix (Fin m) (Fin m) ℤ, IsHadamard H := by
  subst h; exact hn

/-- Sylvester's family: a Hadamard matrix of every order `2 ^ a`. -/
theorem hadamard_pow_two (a : ℕ) : ∃ H : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℤ, IsHadamard H := by
  induction a with
  | zero => simpa using hadamard_one
  | succ a ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := hadamard_two
    exact hadamard_cast (n := 2 ^ a * 2) (by ring) (hadamard_kron hA hB)

/-- Every order `2 ^ a * (4 * m)` has a Hadamard matrix once order `4 * m` has one. -/
theorem hadamard_pow_two_mul {a m : ℕ}
    (hm : ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, IsHadamard H) :
    ∃ H : Matrix (Fin (2 ^ a * (4 * m))) (Fin (2 ^ a * (4 * m))) ℤ, IsHadamard H := by
  obtain ⟨A, hA⟩ := hadamard_pow_two a
  obtain ⟨B, hB⟩ := hm
  exact hadamard_kron hA hB

/-- The Hadamard conjecture follows from its case of the orders `4 * m`, `m` odd. -/
theorem hadamard_of_H1 (h₁ : H1) :
    ∀ n : ℕ, n ≠ 0 → 4 ∣ n → ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard H := by
  intro n hn h4
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have ha : 2 ≤ a := by
    by_contra hlt
    obtain ⟨t, rfl⟩ := hm
    interval_cases a <;> simp at h4 <;> omega
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have h4m : ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, IsHadamard H := by
    obtain ⟨t, rfl⟩ := hm
    by_cases hp1 : IsPrimePow (4 * (2 * t + 1) - 1)
    · exact hadamard_cast (by omega) (hadamard_paley_one hp1 (by omega))
    by_cases hp2 : IsPrimePow (2 * (2 * t + 1) - 1)
    · exact hadamard_cast (by omega) (hadamard_paley_two hp2 (by omega))
    exact h₁ _ ⟨t, rfl⟩ hp1 hp2
  exact hadamard_cast (n := 2 ^ b * (4 * m)) (by ring) (hadamard_pow_two_mul h4m)

/-- A Hamiltonian cycle of the `1`-block-intersection graph is one of the
`{1,2}`-block-intersection graph. -/
theorem hamCycle_one_two {v : ℕ} (blocks : Finset (Finset (Fin v)))
    (h : HasHamCycle (blockGraph blocks (· = 1))) :
    HasHamCycle (blockGraph blocks (fun t => t = 1 ∨ t = 2)) := by
  obtain ⟨hpos, f, hadj, hsurj, hinj, hlast⟩ := h
  exact ⟨hpos, f, fun i => ⟨(hadj i).1, Or.inl (hadj i).2⟩, hsurj, hinj,
    ⟨hlast.1, Or.inl hlast.2⟩⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_118545.main := by
  intro h₁ h₂ h₃ h₄
  refine ⟨hadamard_of_H1 h₁, h₂, h₃, h₄, ?_⟩
  intro k hk
  obtain ⟨c, hc⟩ := h₄ k hk
  exact ⟨c, fun v hv lam hlam blocks hB => hamCycle_one_two blocks (hc v hv lam hlam blocks hB)⟩

end OMA.R_mo_118545_R1
