import FormalConjectures.Wikipedia.ButsonHadamardMatrix

/-
# Reduction of the Quaternary Butson-Hadamard Conjecture via Kronecker Power-of-2 Stripping and Paley Splitting

Unconditionally proves in `main`:
1. Reindexing invariance (`isButsonHadamard_reindex_r5`) for any finite index type `α ≃ Fin n`.
2. Kronecker product closure (`isButsonHadamard_kronecker_r5`): `H(4, a)` and `H(4, b)` yield
   `H(4, a * b)`.
3. Unconditional `2`-factor stripping via the Sylvester matrix `H(4, 2)` and strong induction on `m`,
   closing `m = 1` and all powers of `2`, reducing `butson_hadamard_fourth_roots_conjecture` to
   odd `m ≥ 3`.
4. Public finite-field quadratic-character correlation identity (`paley_correlation_r5`) for odd
   characteristic finite fields.

Splits the remaining odd `m ≥ 3` with zero over-strengthening into:
- `H1`: Paley Type I family `2 * m = p^k + 1` with `p^k ≡ 3 (mod 4)` (Paley 1933).
- `H2`: Paley-Turyn complex family `2 * m = p^k + 1` with `p^k ≡ 1 (mod 4)` (Turyn 1970).
- `H3`: The open core: odd `m ≥ 3` such that `2 * m - 1` is not an odd prime power.
-/

open ButsonHadamardMatrix

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R5

/-- Paley Type I quaternary Hadamard matrices: odd `m ≥ 3` with `2 * m = p^k + 1` and `p^k ≡ 3 (mod 4)`. -/
def H1 : Prop :=
  ∀ (m : ℕ), Odd m → 3 ≤ m →
    (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k % 4 = 3 ∧ 2 * m = p ^ k + 1) →
      ∃ M, IsButsonHadamard (n := 2 * m) 4 M

/-- Paley-Turyn complex quaternary Hadamard matrices: odd `m ≥ 3` with `2 * m = p^k + 1` and `p^k ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ (m : ℕ), Odd m → 3 ≤ m →
    (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k % 4 = 1 ∧ 2 * m = p ^ k + 1) →
      ∃ M, IsButsonHadamard (n := 2 * m) 4 M

/-- Open core: odd `m ≥ 3` where `2 * m - 1` is not an odd prime power. -/
def H3 : Prop :=
  ∀ (m : ℕ), Odd m → 3 ≤ m →
    ¬ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ 2 * m = p ^ k + 1) →
      ∃ M, IsButsonHadamard (n := 2 * m) 4 M

lemma isButsonHadamard_reindex_r5 {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (e : α ≃ Fin n) (A : Matrix α α ℂ)
    (hpow : ∀ i j, A i j ^ 4 = 1)
    (horth : ∀ i j, ∑ t : α, A i t * star (A j t) = if i = j then (n : ℂ) else 0) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => A (e.symm i) (e.symm j)
  refine ⟨M, by omega, fun i j => hpow (e.symm i) (e.symm j), ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : ∑ x : Fin n, M i x * M.conjTranspose x j =
      ∑ t : α, A (e.symm i) t * star (A (e.symm j) t) := by
    refine Fintype.sum_equiv e.symm _ _ fun x => ?_
    rfl
  rw [hsum, horth (e.symm i) (e.symm j)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp [hij, hne]

lemma isButsonHadamard_kronecker_r5 {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℂ}
    {B : Matrix (Fin b) (Fin b) ℂ}
    (hA : IsButsonHadamard (n := a) 4 A) (hB : IsButsonHadamard (n := b) 4 B) :
    ∃ M, IsButsonHadamard (n := a * b) 4 M := by
  let K : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
    fun p q => A p.1 q.1 * B p.2 q.2
  refine isButsonHadamard_reindex_r5 finProdFinEquiv K ?_ ?_
  · intro p q
    dsimp only [K]
    rw [mul_pow, hA.2.1 p.1 q.1, hB.2.1 p.2 q.2, one_mul]
  · intro p q
    have hA_orth : ∀ i j : Fin a, ∑ t : Fin a, A i t * star (A j t) =
        if i = j then (a : ℂ) else 0 := by
      intro i j
      have h := congr_fun (congr_fun hA.2.2 i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hB_orth : ∀ i j : Fin b, ∑ t : Fin b, B i t * star (B j t) =
        if i = j then (b : ℂ) else 0 := by
      intro i j
      have h := congr_fun (congr_fun hB.2.2 i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    calc ∑ t : Fin a × Fin b, K p t * star (K q t)
        = ∑ i : Fin a, ∑ j : Fin b, (A p.1 i * star (A q.1 i)) * (B p.2 j * star (B q.2 j)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [K]
          rw [star_mul']
          ring
      _ = (∑ i : Fin a, A p.1 i * star (A q.1 i)) * (∑ j : Fin b, B p.2 j * star (B q.2 j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = (if p.1 = q.1 then (a : ℂ) else 0) * (if p.2 = q.2 then (b : ℂ) else 0) := by
          rw [hA_orth, hB_orth]
      _ = if p = q then ((a * b : ℕ) : ℂ) else 0 := by
          by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
          · have hpq : p = q := Prod.ext h1 h2
            simp [h1, h2, hpq]
          · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
            simp [h2, hpq]
          · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
            simp [h1, hpq]
          · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
            simp [h1, hpq]

lemma paley_correlation_r5 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x y : F) :
    (∑ t : F, quadraticChar F (x - t) * quadraticChar F (y - t)) =
      if x = y then (Fintype.card F : ℤ) - 1 else -1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hterm : ∀ t : F, quadraticChar F (x - t) * quadraticChar F (x - t) =
        if t = x then 0 else 1 := by
      intro t
      by_cases ht : t = x
      · subst ht; simp
      · rw [if_neg ht, ← pow_two]
        exact quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm ht))
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun t : F => t ≠ x).card = Fintype.card F - 1 := by
      have hfilt : (Finset.univ.filter fun t : F => t ≠ x) = Finset.univ.erase x := by
        ext t; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    rw [hcard]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  · rw [if_neg hxy]
    have hsplit : ∑ t : F, quadraticChar F (x - t) * quadraticChar F (y - t) =
        ∑ t ∈ Finset.univ.erase y, quadraticChar F (x - t) * quadraticChar F (y - t) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      simp
    rw [hsplit]
    -- Reindex via bijection t ↦ (x - y) * (y - t)⁻¹ + 1 from (univ.erase y) to (univ.erase 1)
    have hbij : ∑ t ∈ Finset.univ.erase y, quadraticChar F (x - t) * quadraticChar F (y - t) =
        ∑ z ∈ Finset.univ.erase (1 : F), quadraticChar F z := by
      refine Finset.sum_bij (fun t _ => (x - y) * (y - t)⁻¹ + 1) ?_ ?_ ?_ ?_
      · intro t ht
        have hty : t ≠ y := (Finset.mem_erase.mp ht).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h1
        have h0 : (x - y) * (y - t)⁻¹ = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h0 with hxy0 | hyt0
        · exact hxy (sub_eq_zero.mp hxy0)
        · exact (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hty))) hyt0
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : (x - y) * (y - t₁)⁻¹ = (x - y) * (y - t₂)⁻¹ := by linear_combination heq
        have hinv : (y - t₁)⁻¹ = (y - t₂)⁻¹ :=
          mul_left_cancel₀ (sub_ne_zero.mpr hxy) h1
        have hsub : y - t₁ = y - t₂ := inv_injective hinv
        linear_combination -hsub
      · intro z hz
        have hz1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
        let t : F := y - (x - y) * (z - 1)⁻¹
        have hty : t ≠ y := by
          intro h
          have h0 : (x - y) * (z - 1)⁻¹ = 0 := by linear_combination -h
          rcases mul_eq_zero.mp h0 with hxy0 | hz0
          · exact hxy (sub_eq_zero.mp hxy0)
          · exact (inv_ne_zero (sub_ne_zero.mpr hz1)) hz0
        refine ⟨t, Finset.mem_erase.mpr ⟨hty, Finset.mem_univ t⟩, ?_⟩
        have hyt : y - t = (x - y) * (z - 1)⁻¹ := by dsimp only [t]; ring
        rw [hyt, mul_inv, inv_inv]
        have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        field_simp [hxy_ne]
        ring
      · intro t ht
        have hty : t ≠ y := (Finset.mem_erase.mp ht).1
        have hyt_ne : y - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hty)
        have hinv_eq : quadraticChar F (y - t) = quadraticChar F (y - t)⁻¹ := by
          have h1 : quadraticChar F (y - t) * quadraticChar F (y - t)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hyt_ne, map_one]
          have h2 : quadraticChar F (y - t) * quadraticChar F (y - t) = 1 := by
            rw [← pow_two]; exact quadraticChar_sq_one hyt_ne
          have hne0 : quadraticChar F (y - t) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at h2; exact zero_ne_one h2
          exact mul_left_cancel₀ hne0 (h2.trans h1.symm)
        rw [hinv_eq, ← map_mul]
        congr 1
        field_simp [hyt_ne]
        ring
    rw [hbij]
    have hsum0 : ∑ z : F, quadraticChar F z = 0 := quadraticChar_sum_zero hF
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : F))] at hsum0
    have hone : quadraticChar F 1 = 1 := map_one _
    omega

theorem main : H1 → H2 → H3 →
    type_of% @ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture := by
  intro h1 h2 h3 m hm
  -- Strong induction on m to strip all powers of 2 using H(4, 2)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      exact exists_isButsonHadamard_four_two
    · by_cases heven : m % 2 = 0
      · have hhalf_pos : 1 ≤ m / 2 := by omega
        have hhalf_lt : m / 2 < m := by omega
        obtain ⟨M₂, hM₂⟩ := exists_isButsonHadamard_four_two
        obtain ⟨M₁, hM₁⟩ := ih (m / 2) hhalf_lt hhalf_pos
        have hord : 2 * (2 * (m / 2)) = 2 * m := by omega
        have h := isButsonHadamard_kronecker_r5 hM₂ hM₁
        rwa [hord] at h
      · have hodd : Odd m := Nat.odd_iff.mpr (by omega)
        have hm3 : 3 ≤ m := by omega
        by_cases hpaley : ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ 2 * m = p ^ k + 1
        · rcases hpaley with ⟨p, k, hp, hp_odd, hk, h2m⟩
          have hpk_odd : Odd (p ^ k) := hp_odd.pow
          have hmod4 : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by
            rcases hpk_odd with ⟨t, ht⟩
            omega
          rcases hmod4 with hmod1 | hmod3
          · exact h2 m hodd hm3 ⟨p, k, hp, hk, hmod1, h2m⟩
          · exact h1 m hodd hm3 ⟨p, k, hp, hk, hmod3, h2m⟩
        · exact h3 m hodd hm3 hpaley

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R5
