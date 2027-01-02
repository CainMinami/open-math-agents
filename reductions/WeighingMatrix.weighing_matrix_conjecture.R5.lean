import FormalConjectures.Wikipedia.WeighingMatrix
import Mathlib

/-
# Weighing matrix conjecture: skew-symmetric doubling engine and Paley Type-I / Type-II split

The Geramita-Seberry weighing matrix conjecture (Wallis 1972; Geramita-Seberry 1979) asserts that
for every `m ≥ 1` and every `w ≤ 4 * m`, there exists a weighing matrix `W(4 * m, w)`.

In the glue of this reduction we prove unconditionally:
1. Structural combinators: index transport `pack_iso`, direct sum `directSum`, block repetition
   `blockRepeat`, and quadratic-character correlation `paley_corr` over `ZMod p`.
2. **Skew-symmetric doubling engine**: for any skew-symmetric weighing matrix `A` of order `n` and
   weight `u` (`Aᵀ = -A`, `A * Aᵀ = u • 1`):
   - `[[A, A], [A, -A]]` is a skew-symmetric `W(2 * n, 2 * u)`.
   - `[[A, A + 1], [A - 1, -A]]` is a skew-symmetric `W(2 * n, 2 * u + 1)`.
   - `A + 1` is a `W(n, u + 1)`.
3. **Full power-of-two and 2-adic weight closure**: by induction on `a`, every weight `w ≤ 2 ^ a`
   admits a `W(2 ^ a, w)`. Via `blockRepeat`, this unconditionally closes EVERY pair `(m, w)` with
   `w ≤ 2 ^ ((4 * m).factorization 2)` — including ALL weights at ALL power-of-two orders `4 * m = 2 ^ a`
   (e.g. `m = 1, 2, 4, 8, ...`).

We then split the remaining range `2 ^ ((4 * m).factorization 2) < w ≤ 4 * m` cleanly with zero
over-strengthening:
* `H1`: Paley Type-I family — prime `p ≡ 3 (mod 4)`, `(p + 1) ∣ 4 * m`, `w ∈ {p, p + 1}`.
* `H2`: Paley Type-II family — prime `p ≡ 1 (mod 4)`, `2 * (p + 1) ∣ 4 * m`,
  `w ∈ {p, p + 1, 2 * p, 2 * p + 2}`.
* `H3`: The open core outside the 2-adic doubling range and both Paley families.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R5

open WeighingMatrix Matrix

/-- Paley Type-I skew-Hadamard & Hadamard family (`p ≡ 3 mod 4`, `(p + 1) ∣ 4 * m`,
`w = p` or `w = p + 1`). -/
def H1 : Prop :=
  ∀ m w : ℕ, 1 ≤ m → w ≤ 4 * m →
    (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p + 1) ∣ 4 * m ∧ (w = p ∨ w = p + 1)) →
    ∃ W, IsWeighingMatrix (n := 4 * m) w W

/-- Paley Type-II symmetric conference & doubling family (`p ≡ 1 mod 4`, `2 * (p + 1) ∣ 4 * m`,
`w ∈ {p, p + 1, 2 * p, 2 * p + 2}`). -/
def H2 : Prop :=
  ∀ m w : ℕ, 1 ≤ m → w ≤ 4 * m →
    (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ 2 * (p + 1) ∣ 4 * m ∧
      (w = p ∨ w = p + 1 ∨ w = 2 * p ∨ w = 2 * p + 2)) →
    ∃ W, IsWeighingMatrix (n := 4 * m) w W

/-- Open core of the weighing matrix conjecture outside the 2-adic skew-doubling bound and both
Paley prime families. -/
def H3 : Prop :=
  ∀ m w : ℕ, 1 ≤ m →
    2 ^ ((4 * m).factorization 2) < w →
    w ≤ 4 * m →
    ¬ (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p + 1) ∣ 4 * m ∧ (w = p ∨ w = p + 1)) →
    ¬ (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ 2 * (p + 1) ∣ 4 * m ∧
      (w = p ∨ w = p + 1 ∨ w = 2 * p ∨ w = 2 * p + 2)) →
    ∃ W, IsWeighingMatrix (n := 4 * m) w W

lemma pack_iso {ι : Type} [Fintype ι] [DecidableEq ι] {n w : ℕ}
    (e : Fin n ≃ ι) (M : Matrix ι ι ℤ)
    (hent : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (hgram : M * M.transpose = (w : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := n) w W := by
  refine ⟨M.submatrix e e, fun i j => hent (e i) (e j), ?_⟩
  change M.submatrix e e * M.transpose.submatrix e e = _
  rw [Matrix.submatrix_mul_equiv, hgram]
  change (w : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e = _
  rw [Matrix.submatrix_one_equiv]

lemma directSum {a b w : ℕ} {A : Matrix (Fin a) (Fin a) ℤ} {B : Matrix (Fin b) (Fin b) ℤ}
    (hA : IsWeighingMatrix w A) (hB : IsWeighingMatrix w B) :
    ∃ W, IsWeighingMatrix (n := a + b) w W := by
  refine pack_iso finSumFinEquiv.symm (Matrix.fromBlocks A 0 0 B) ?_ ?_
  · rintro (i | i) (j | j)
    · exact hA.1 i j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact hB.1 i j
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hA.2, hB.2,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]

lemma blockRepeat {d k w : ℕ} (h : ∃ W, IsWeighingMatrix (n := d) w W) :
    ∃ W, IsWeighingMatrix (n := k * d) w W := by
  obtain ⟨A, hA⟩ := h
  induction k with
  | zero =>
    refine ⟨0, fun i _ => False.elim (by have := i.isLt; simp at this), ?_⟩
    ext i _
    exact False.elim (by have := i.isLt; simp at this)
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    have hsum := directSum hB hA
    have heq : k * d + d = (k + 1) * d := by ring
    exact heq ▸ hsum

lemma blockRepeat_of_dvd {d n w : ℕ} (hdvd : d ∣ n)
    (h : ∃ W, IsWeighingMatrix (n := d) w W) :
    ∃ W, IsWeighingMatrix (n := n) w W := by
  rcases hdvd with ⟨k, rfl⟩
  rw [mul_comm]
  exact blockRepeat h

lemma skew_diag_zero {ι : Type*} {A : Matrix ι ι ℤ} (hskew : A.transpose = -A) (i : ι) :
    A i i = 0 := by
  have h := congrFun (congrFun hskew i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  omega

lemma weighing_succ_of_skew {ι : Type} [Fintype ι] [DecidableEq ι] {n u : ℕ}
    (e : Fin n ≃ ι) {A : Matrix ι ι ℤ}
    (hent : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (hskew : A.transpose = -A)
    (hgram : A * A.transpose = (u : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := n) (u + 1) W := by
  refine pack_iso e (A + 1) ?_ ?_
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp [skew_diag_zero hskew i]
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, add_zero]
      exact hent i j
  · have hmul : (A + 1) * (A + 1).transpose = A * A.transpose + 1 := by
      rw [Matrix.transpose_add, Matrix.transpose_one, hskew]
      calc (A + 1) * (-A + 1) = A * (-A) + A * 1 + 1 * (-A) + 1 * 1 := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
            abel
        _ = A * (-A) + 1 := by simp [add_assoc]
    rw [hmul, hgram]
    push_cast
    rw [add_smul, one_smul]

lemma exists_skew_two_pow :
    ∀ a u : ℕ, u < 2 ^ a →
      ∃ A : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℤ,
        (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
        A.transpose = -A ∧
        A * A.transpose = (u : ℤ) • 1 := by
  intro a
  induction a with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact ⟨0, fun _ _ => Or.inr (Or.inl rfl), by simp, by simp⟩
  | succ a ih =>
    intro u hu
    let e : Fin (2 ^ (a + 1)) ≃ Fin (2 ^ a) ⊕ Fin (2 ^ a) :=
      (finCongr (show 2 ^ (a + 1) = 2 ^ a + 2 ^ a by rw [pow_succ]; ring)).trans
        finSumFinEquiv.symm
    have hdiv : u / 2 < 2 ^ a := by rw [pow_succ] at hu; omega
    obtain ⟨A, hA_ent, hA_skew, hA_gram⟩ := ih (u / 2) hdiv
    have hA_sq : A * A = -((u / 2 : ℕ) : ℤ) • 1 := by
      have h1 : A * (-A) = ((u / 2 : ℕ) : ℤ) • 1 := by rw [← hA_skew, hA_gram]
      rw [Matrix.mul_neg] at h1
      have h2 := congrArg Neg.neg h1
      simpa using h2
    by_cases hpar : u % 2 = 0
    · let M : Matrix (Fin (2 ^ a) ⊕ Fin (2 ^ a)) (Fin (2 ^ a) ⊕ Fin (2 ^ a)) ℤ :=
        Matrix.fromBlocks A A A (-A)
      refine ⟨M.submatrix e e, ?_, ?_, ?_⟩
      · intro i j
        change M (e i) (e j) = -1 ∨ M (e i) (e j) = 0 ∨ M (e i) (e j) = 1
        rcases e i with i1 | i2 <;> rcases e j with j1 | j2
        · exact hA_ent i1 j1
        · exact hA_ent i1 j2
        · exact hA_ent i2 j1
        · change -A i2 j2 = -1 ∨ -A i2 j2 = 0 ∨ -A i2 j2 = 1
          rcases hA_ent i2 j2 with h | h | h <;> simp [h]
      · have hM_skew : M.transpose = -M := by
          dsimp [M]
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, hA_skew, Matrix.fromBlocks_neg]
        ext i j
        change M.transpose (e i) (e j) = -M (e i) (e j)
        rw [hM_skew]
        rfl
      · have hM_gram : M * M.transpose = (u : ℤ) • 1 := by
          have hM_skew : M.transpose = -M := by
            dsimp [M]
            rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, hA_skew, Matrix.fromBlocks_neg]
          rw [hM_skew, Matrix.mul_neg]
          dsimp [M]
          rw [Matrix.fromBlocks_multiply]
          have hu_eq : (u : ℤ) = 2 * ((u / 2 : ℕ) : ℤ) := by omega
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hA_sq, neg_smul,
            neg_add_cancel, Matrix.fromBlocks_neg, neg_zero]
          have h2 : -(-(((u / 2 : ℕ) : ℤ) • (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℤ)) +
              -(((u / 2 : ℕ) : ℤ) • (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℤ))) =
              (u : ℤ) • (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℤ) := by
            rw [hu_eq, two_mul, add_smul]
            abel
          rw [h2, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
        change M.submatrix e e * M.transpose.submatrix e e = _
        rw [Matrix.submatrix_mul_equiv, hM_gram]
        change (u : ℤ) • (1 : Matrix (Fin (2 ^ a) ⊕ Fin (2 ^ a)) _ ℤ).submatrix e e = _
        rw [Matrix.submatrix_one_equiv]
    · let M : Matrix (Fin (2 ^ a) ⊕ Fin (2 ^ a)) (Fin (2 ^ a) ⊕ Fin (2 ^ a)) ℤ :=
        Matrix.fromBlocks A (A + 1) (A - 1) (-A)
      refine ⟨M.submatrix e e, ?_, ?_, ?_⟩
      · intro i j
        change M (e i) (e j) = -1 ∨ M (e i) (e j) = 0 ∨ M (e i) (e j) = 1
        rcases e i with i1 | i2 <;> rcases e j with j1 | j2
        · exact hA_ent i1 j1
        · change (A + 1) i1 j2 = -1 ∨ (A + 1) i1 j2 = 0 ∨ (A + 1) i1 j2 = 1
          by_cases hij : i1 = j2
          · subst hij; simp [skew_diag_zero hA_skew i1]
          · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, add_zero]
            exact hA_ent i1 j2
        · change (A - 1) i2 j1 = -1 ∨ (A - 1) i2 j1 = 0 ∨ (A - 1) i2 j1 = 1
          by_cases hij : i2 = j1
          · subst hij; simp [skew_diag_zero hA_skew i2]
          · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
            exact hA_ent i2 j1
        · change -A i2 j2 = -1 ∨ -A i2 j2 = 0 ∨ -A i2 j2 = 1
          rcases hA_ent i2 j2 with h | h | h <;> simp [h]
      · have hM_skew : M.transpose = -M := by
          dsimp [M]
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub,
            Matrix.transpose_one, Matrix.transpose_neg, hA_skew, Matrix.fromBlocks_neg]
          congr 1 <;> abel
        ext i j
        change M.transpose (e i) (e j) = -M (e i) (e j)
        rw [hM_skew]
        rfl
      · have hM_gram : M * M.transpose = (u : ℤ) • 1 := by
          have hM_skew : M.transpose = -M := by
            dsimp [M]
            rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub,
              Matrix.transpose_one, Matrix.transpose_neg, hA_skew, Matrix.fromBlocks_neg]
            congr 1 <;> abel
          rw [hM_skew, Matrix.mul_neg]
          dsimp [M]
          rw [Matrix.fromBlocks_multiply]
          have h11 : A * A + (A + 1) * (A - 1) = -((u : ℤ) • (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℤ)) := by
            have hexp : (A + 1) * (A - 1) = A * A - 1 := by
              rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
              simp [sub_eq_add_neg, add_assoc]
            rw [hexp, hA_sq]
            have hu_eq : (u : ℤ) = 2 * ((u / 2 : ℕ) : ℤ) + 1 := by omega
            rw [hu_eq, two_mul, add_smul, add_smul, one_smul]
            simp only [neg_smul]
            abel
          have h12 : A * (A + 1) + (A + 1) * (-A) = 0 := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul]
            abel
          have h21 : (A - 1) * A + (-A) * (A - 1) = 0 := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.neg_mul, Matrix.one_mul,
              Matrix.mul_one]
            abel
          have h22 : (A - 1) * (A + 1) + (-A) * (-A) =
              -((u : ℤ) • (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℤ)) := by
            have hexp : (A - 1) * (A + 1) = A * A - 1 := by
              rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
              simp [sub_eq_add_neg, add_assoc]
            rw [hexp, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hA_sq]
            have hu_eq : (u : ℤ) = 2 * ((u / 2 : ℕ) : ℤ) + 1 := by omega
            rw [hu_eq, two_mul, add_smul, add_smul, one_smul]
            simp only [neg_smul]
            abel
          rw [h11, h12, h21, h22, Matrix.fromBlocks_neg, neg_neg, neg_zero,
            ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
        change M.submatrix e e * M.transpose.submatrix e e = _
        rw [Matrix.submatrix_mul_equiv, hM_gram]
        change (u : ℤ) • (1 : Matrix (Fin (2 ^ a) ⊕ Fin (2 ^ a)) _ ℤ).submatrix e e = _
        rw [Matrix.submatrix_one_equiv]

lemma exists_weighing_two_pow (a w : ℕ) (hw : w ≤ 2 ^ a) :
    ∃ W, IsWeighingMatrix (n := 2 ^ a) w W := by
  by_cases hlt : w < 2 ^ a
  · obtain ⟨A, hent, _, hgram⟩ := exists_skew_two_pow a w hlt
    exact ⟨A, hent, hgram⟩
  · have hweq : w = 2 ^ a := by omega
    subst hweq
    have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    obtain ⟨A, hent, hskew, hgram⟩ := exists_skew_two_pow a (2 ^ a - 1) (by omega)
    have hsucc := weighing_succ_of_skew (Equiv.refl (Fin (2 ^ a))) hent hskew hgram
    rwa [Nat.sub_add_cancel hpos] at hsucc

lemma paley_corr {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    (∑ t : ZMod p, quadraticChar (ZMod p) (x - t) * quadraticChar (ZMod p) (y - t)) =
      if x = y then (p : ℤ) - 1 else -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hterm : ∀ t : ZMod p,
        quadraticChar (ZMod p) (x - t) * quadraticChar (ZMod p) (x - t) =
          1 - (if t = x then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = x
      · subst ht; simp
      · have hne : x - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsq := quadraticChar_sq_one (F := ZMod p) hne
        rw [if_neg ht, sub_zero, ← sq]
        exact hsq
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
  · rw [if_neg hxy]
    let e : ZMod p ≃ ZMod p :=
      ((Equiv.subLeft y).trans (Equiv.divLeft₀ (x - y) (sub_ne_zero.mpr hxy))).trans
        (Equiv.addLeft (1 : ZMod p))
    have he_apply : ∀ t : ZMod p, e t = 1 + (x - y) / (y - t) := fun _ => rfl
    have hterm : ∀ t : ZMod p,
        quadraticChar (ZMod p) (x - t) * quadraticChar (ZMod p) (y - t) =
          quadraticChar (ZMod p) (e t) - (if t = y then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = y
      · subst ht
        simp [he_apply]
      · have hz : y - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hmul : (x - t) * (y - t) = e t * (y - t) ^ 2 := by
          rw [he_apply]
          field_simp [hz]
          ring
        rw [if_neg ht, sub_zero, ← map_mul, hmul, map_mul, quadraticChar_sq_one' hz, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp e (fun u => quadraticChar (ZMod p) u),
      quadraticChar_sum_zero hchar, Finset.sum_ite_eq', if_pos (Finset.mem_univ y), zero_sub]

theorem main : H1 → H2 → H3 → type_of% @WeighingMatrix.weighing_matrix_conjecture := by
  intro h1 h2 h3 m w hm hw
  by_cases h2adic : w ≤ 2 ^ ((4 * m).factorization 2)
  · have hdvd : 2 ^ ((4 * m).factorization 2) ∣ 4 * m := Nat.ordProj_dvd (4 * m) 2
    exact blockRepeat_of_dvd hdvd (exists_weighing_two_pow _ w h2adic)
  · by_cases hp1 : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p + 1) ∣ 4 * m ∧ (w = p ∨ w = p + 1)
    · exact h1 m w hm hw hp1
    · by_cases hp2 : ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ 2 * (p + 1) ∣ 4 * m ∧
          (w = p ∨ w = p + 1 ∨ w = 2 * p ∨ w = 2 * p + 2)
      · exact h2 m w hm hw hp2
      · exact h3 m w hm (by omega) hw hp1 hp2

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R5
