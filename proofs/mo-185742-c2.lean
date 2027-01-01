import OMAStatements.S_mo_185742_c2

open OMA.S_mo_185742_c2
open scoped Matrix BigOperators Polynomial DirectSum

namespace OMA.P_mo_185742_c2

/-! ### Part A: Small counts (`n = 2, 3`), symmetric lower bounds, affine transfer -/

private def row2Bool (r : Fin 4) (c : Fin 2) : Bool := r.val.testBit c.val

private def isNorm2Rows (r0 r1 : Fin 4) : Bool :=
  let b : ℕ → ℕ → ℤ := fun i j =>
    let r := if i == 0 then r0.val else r1.val
    if r.testBit j then 1 else 0
  let ok := fun i j =>
    (b i 0 * b j 0 + b i 1 * b j 1) == (b 0 i * b 0 j + b 1 i * b 1 j)
  ok 0 0 && ok 0 1 && ok 1 0 && ok 1 1

private def row3Bool (r : Fin 8) (c : Fin 3) : Bool := r.val.testBit c.val

private def isNorm3Rows (r0 r1 r2 : Fin 8) : Bool :=
  let b : ℕ → ℕ → ℤ := fun i j =>
    let r := if i == 0 then r0.val else if i == 1 then r1.val else r2.val
    if r.testBit j then 1 else 0
  let ok := fun i j =>
    (b i 0 * b j 0 + b i 1 * b j 1 + b i 2 * b j 2) ==
    (b 0 i * b 0 j + b 1 i * b 1 j + b 2 i * b 2 j)
  ok 0 0 && ok 0 1 && ok 0 2 &&
  ok 1 0 && ok 1 1 && ok 1 2 &&
  ok 2 0 && ok 2 1 && ok 2 2

private def encRow2 (r : Fin 4) (c : Fin 2) : Bool := r.val.testBit c.val
private def encRow3 (r : Fin 8) (c : Fin 3) : Bool := r.val.testBit c.val

private lemma normalCount_2_eq : normalCount 2 = 8 := by
  have hsurj : ∀ b0 b1 : Bool, ∃ r : Fin 4, encRow2 r 0 = b0 ∧ encRow2 r 1 = b1 := by decide
  have hinj : ∀ r₁ r₂ : Fin 4, (∀ c : Fin 2, encRow2 r₁ c = encRow2 r₂ c) → r₁ = r₂ := by decide
  let dec2 : Fin 4 × Fin 4 → (Fin 2 → Fin 2 → Bool) := fun ⟨r0, r1⟩ i j =>
    if i = 0 then encRow2 r0 j else encRow2 r1 j
  have hcard : normalCount 2 =
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => isNorm2Rows p.1 p.2 = true)).card := by
    unfold normalCount; symm
    refine Finset.card_bij (fun p _ => dec2 p) ?_ ?_ ?_
    · intro ⟨r0, r1⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      unfold isNorm2Rows at hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, toMat,
          Matrix.of_apply, dec2, ↓reduceIte, Fin.one_eq_zero_iff,
          encRow2, Fin.val_zero, Fin.val_one]
      · exact hp.1.1.1
      · exact hp.1.1.2
      · exact hp.1.2
      · exact hp.2
    · intro ⟨a0, a1⟩ _ ⟨b0, b1⟩ _ heq
      exact Prod.ext
        (hinj a0 b0 fun c => by simpa [dec2] using congrFun (congrFun heq 0) c)
        (hinj a1 b1 fun c => by simpa [dec2] using congrFun (congrFun heq 1) c)
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      obtain ⟨r0, hr0a, hr0b⟩ := hsurj (B 0 0) (B 0 1)
      obtain ⟨r1, hr1a, hr1b⟩ := hsurj (B 1 0) (B 1 1)
      have hdec : dec2 (r0, r1) = B := by
        funext i j; fin_cases i <;> fin_cases j <;>
          simp [dec2, hr0a, hr0b, hr1a, hr1b]
      refine ⟨(r0, r1), ?_, hdec⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hent : ∀ i j : Fin 2,
          (toMat (dec2 (r0, r1)) * (toMat (dec2 (r0, r1))).transpose) i j =
          ((toMat (dec2 (r0, r1))).transpose * toMat (dec2 (r0, r1))) i j := fun i j => by
        rw [hdec]; exact congrFun (congrFun hB i) j
      unfold isNorm2Rows; simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, toMat, dec2, encRow2] using hent 0 0,
               by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, toMat, dec2, encRow2] using hent 0 1⟩,
               by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, toMat, dec2, encRow2] using hent 1 0⟩,
               by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, toMat, dec2, encRow2] using hent 1 1⟩
  rw [hcard]; decide

private lemma normalCount_3_eq : normalCount 3 = 68 := by
  have hsurj : ∀ b0 b1 b2 : Bool,
      ∃ r : Fin 8, encRow3 r 0 = b0 ∧ encRow3 r 1 = b1 ∧ encRow3 r 2 = b2 := by decide
  have hinj : ∀ r₁ r₂ : Fin 8, (∀ c : Fin 3, encRow3 r₁ c = encRow3 r₂ c) → r₁ = r₂ := by decide
  let dec3 : Fin 8 × Fin 8 × Fin 8 → (Fin 3 → Fin 3 → Bool) := fun ⟨r0, r1, r2⟩ i j =>
    if i = 0 then encRow3 r0 j else if i = 1 then encRow3 r1 j else encRow3 r2 j
  have hcard : normalCount 3 =
      (Finset.univ.filter (fun p : Fin 8 × Fin 8 × Fin 8 => isNorm3Rows p.1 p.2.1 p.2.2 = true)).card := by
    unfold normalCount; symm
    refine Finset.card_bij (fun p _ => dec3 p) ?_ ?_ ?_
    · intro ⟨r0, r1, r2⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      unfold isNorm3Rows at hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat,
          Matrix.of_apply, dec3, ↓reduceIte, Fin.one_eq_zero_iff,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          encRow3, Fin.val_zero, Fin.val_one, Fin.val_two]
      · exact hp.1.1.1.1.1.1.1.1
      · exact hp.1.1.1.1.1.1.1.2
      · exact hp.1.1.1.1.1.1.2
      · exact hp.1.1.1.1.1.2
      · exact hp.1.1.1.1.2
      · exact hp.1.1.1.2
      · exact hp.1.1.2
      · exact hp.1.2
      · exact hp.2
    · intro ⟨a0, a1, a2⟩ _ ⟨b0, b1, b2⟩ _ heq
      exact Prod.ext
        (hinj a0 b0 fun c => by simpa [dec3] using congrFun (congrFun heq 0) c)
        (Prod.ext
          (hinj a1 b1 fun c => by simpa [dec3] using congrFun (congrFun heq 1) c)
          (hinj a2 b2 fun c => by simpa [dec3, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] using congrFun (congrFun heq 2) c))
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      obtain ⟨r0, hr0a, hr0b, hr0c⟩ := hsurj (B 0 0) (B 0 1) (B 0 2)
      obtain ⟨r1, hr1a, hr1b, hr1c⟩ := hsurj (B 1 0) (B 1 1) (B 1 2)
      obtain ⟨r2, hr2a, hr2b, hr2c⟩ := hsurj (B 2 0) (B 2 1) (B 2 2)
      have hdec : dec3 (r0, r1, r2) = B := by
        funext i j; fin_cases i <;> fin_cases j <;>
          simp [dec3, hr0a, hr0b, hr0c, hr1a, hr1b, hr1c, hr2a, hr2b, hr2c]
      refine ⟨(r0, r1, r2), ?_, hdec⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hent : ∀ i j : Fin 3,
          (toMat (dec3 (r0, r1, r2)) * (toMat (dec3 (r0, r1, r2))).transpose) i j =
          ((toMat (dec3 (r0, r1, r2))).transpose * toMat (dec3 (r0, r1, r2))) i j := fun i j => by
        rw [hdec]; exact congrFun (congrFun hB i) j
      unfold isNorm3Rows; simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 0 0,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 0 1⟩,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 0 2⟩,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 1 0⟩,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 1 1⟩,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 1 2⟩,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 2 0⟩,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 2 1⟩,
                     by simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat, dec3, encRow3] using hent 2 2⟩
  rw [hcard]
  have hsum : (Finset.univ.filter (fun p : Fin 8 × Fin 8 × Fin 8 => isNorm3Rows p.1 p.2.1 p.2.2 = true)).card =
      ∑ r0 : Fin 8, ∑ r1 : Fin 8, ∑ r2 : Fin 8, if isNorm3Rows r0 r1 r2 then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  rw [hsum]
  have hrow : ∀ r0 : Fin 8,
      (∑ r1 : Fin 8, ∑ r2 : Fin 8, if isNorm3Rows r0 r1 r2 then 1 else 0) =
      match r0.val with
      | 0 => 8 | 1 => 8 | 2 => 9 | 3 => 9 | 4 => 9 | 5 => 9 | 6 => 8 | _ => 8 := by
    decide
  simp_rw [hrow]; decide

private lemma card_upper_tri_le (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n.choose 2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Fintype.card {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} =
        Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} + (n + 1) := by
      let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ≃
          {p : Fin n × Fin n // p.1 ≤ p.2} ⊕ Fin (n + 1) :=
        { toFun := fun ⟨(i, j), hij⟩ =>
            if hj : j.val < n then
              Sum.inl ⟨(⟨i.val, lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩), hij⟩
            else Sum.inr i
          invFun := fun s => match s with
            | Sum.inl ⟨(i, j), hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
            | Sum.inr i => ⟨(i, Fin.last n), Fin.le_last i⟩
          left_inv := fun ⟨(i, j), hij⟩ => by
            by_cases hj : j.val < n
            · simp [hj]
            · simp only [dif_neg hj]; ext <;> simp [Fin.last]; omega
          right_inv := fun s => match s with
            | Sum.inl ⟨(i, j), hij⟩ => by simp [j.isLt]
            | Sum.inr i => by simp [Fin.last] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    rw [hsplit, ih, Nat.choose_succ_succ, Nat.choose_one_right]; ring

private lemma symm_lower_bound (n : ℕ) :
    2 ^ (n.choose 2 + n) ≤ normalCount n ∧ 2 ^ (n.choose 2 + n) ≤ normalSignCount n := by
  let U := {p : Fin n × Fin n // p.1 ≤ p.2}
  let mkSym : (U → Bool) → (Fin n → Fin n → Bool) := fun f i j =>
    if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), (not_le.mp h).le⟩
  have hinj : Function.Injective mkSym := by
    intro f g hfg; funext ⟨(i, j), hij⟩
    simpa [mkSym, hij] using congrFun (congrFun hfg i) j
  have hsym : ∀ f i j, mkSym f i j = mkSym f j i := fun f i j => by
    simp only [mkSym]
    by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
    · have : i = j := le_antisymm h1 h2; subst this; rfl
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (le_total i j) (by simp [h1, h2])
  have hcardU : Fintype.card (U → Bool) = 2 ^ (n.choose 2 + n) := by
    rw [Fintype.card_fun, Fintype.card_bool, card_upper_tri_le]
  constructor
  · rw [← hcardU, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn mkSym (fun f _ => ?_) (fun _ _ _ _ h => hinj h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have ht : (toMat (mkSym f)).transpose = toMat (mkSym f) := by
      ext i j; simp [toMat, hsym f j i]
    rw [ht]
  · rw [← hcardU, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn mkSym (fun f _ => ?_) (fun _ _ _ _ h => hinj h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have ht : (toSignMat (mkSym f)).transpose = toSignMat (mkSym f) := by
      ext i j; simp [toSignMat, hsym f j i]
    rw [ht]

private lemma affine_transfer (n : ℕ) : normalCount n ≤ normalSignCount n := by
  unfold normalCount normalSignCount
  refine Finset.card_le_card_of_injOn id (fun B hB => ?_) (fun _ _ _ _ h => h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
  let U := toMat B; let M := toSignMat B
  have hU_sq : ∀ i j, U i j * U i j = U i j := fun i j => by
    change (if B i j then (1 : ℤ) else 0) * (if B i j then 1 else 0) = if B i j then 1 else 0
    cases B i j <;> norm_num
  have hrc : ∀ i : Fin n, (∑ k : Fin n, U i k) = ∑ k : Fin n, U k i := fun i => by
    have hd := congrFun (congrFun hB i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hd
    calc ∑ k, U i k = ∑ k, U i k * U i k := Finset.sum_congr rfl fun k _ => (hU_sq i k).symm
      _ = ∑ k, U k i * U k i := hd
      _ = ∑ k, U k i := Finset.sum_congr rfl fun k _ => hU_sq k i
  have hM_eq : ∀ i j, M i j = 2 * U i j - 1 := fun i j => by
    change (if B i j then (1 : ℤ) else -1) = 2 * (if B i j then 1 else 0) - 1
    cases B i j <;> norm_num
  ext i j
  have hUij := congrFun (congrFun hB i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hUij ⊢
  change (∑ k : Fin n, M i k * M j k) = ∑ k : Fin n, M k i * M k j
  have hL : (∑ k : Fin n, M i k * M j k) =
      4 * (∑ k, U i k * U j k) - 2 * (∑ k, U i k) - 2 * (∑ k, U j k) + n := by
    calc ∑ k, M i k * M j k
        = ∑ k, (4 * (U i k * U j k) - 2 * U i k - 2 * U j k + 1) :=
          Finset.sum_congr rfl fun k _ => by rw [hM_eq, hM_eq]; ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : (∑ k : Fin n, M k i * M k j) =
      4 * (∑ k, U k i * U k j) - 2 * (∑ k, U k i) - 2 * (∑ k, U k j) + n := by
    calc ∑ k, M k i * M k j
        = ∑ k, (4 * (U k i * U k j) - 2 * U k i - 2 * U k j + 1) :=
          Finset.sum_congr rfl fun k _ => by rw [hM_eq, hM_eq]; ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hL, hR, hUij, hrc i, hrc j]

private lemma witness_U :
    let U : Fin 2 → Fin 2 → Bool := fun i j => i = 1 && j = 0
    toMat U * (toMat U).transpose ≠ (toMat U).transpose * toMat U ∧
    toSignMat U * (toSignMat U).transpose = (toSignMat U).transpose * toSignMat U := by
  dsimp only
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, toMat] at h00
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, toSignMat]

open scoped Classical

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by revert x; decide
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma zmod2_eq_iff (x y : ZMod 2) : x = y ↔ x + y = 0 := by revert x y; decide
private lemma zmod2_recover_b (x y : ZMod 2) : y = x + (x + y) := by revert x y; decide
private lemma zmod2_recover_a (x y : ZMod 2) : x = y + (x + y) := by revert x y; decide
private lemma zmod2_ne_zero_eq_one (x : ZMod 2) : x ≠ 0 → x = 1 := by revert x; decide
private lemma zmod2_sub_eq_zero_of_mul2 (x y : ZMod 2) :
    (2 * (x.val : ZMod 4)) = (2 * (y.val : ZMod 4)) → x - y = 0 := by revert x y; decide
private lemma zmod2_2add (x y : ZMod 2) :
    (2 * ((x + y).val : ZMod 4)) = 2 * (x.val : ZMod 4) + 2 * (y.val : ZMod 4) := by revert x y; decide

/-! ### Part B: Mod-4 linear filter & rank duality (Corollary 4.2 of `arXiv:2607.15294`) -/

private abbrev PairIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def symFromPair {n : ℕ} (f : PairIdx n → ZMod 2) (i j : Fin n) : ZMod 2 :=
  if h1 : i < j then f ⟨(i, j), h1⟩
  else if h2 : j < i then f ⟨(j, i), h2⟩
  else 0

private lemma symFromPair_symm {n : ℕ} (f : PairIdx n → ZMod 2) (i j : Fin n) :
    symFromPair f i j = symFromPair f j i := by
  unfold symFromPair
  by_cases h1 : i < j
  · simp [h1, not_lt.mpr h1.le]
  · by_cases h2 : j < i <;> simp [h1, h2]

private lemma symFromPair_diag {n : ℕ} (f : PairIdx n → ZMod 2) (i : Fin n) :
    symFromPair f i i = 0 := by simp [symFromPair]

private lemma symFromPair_lt {n : ℕ} (f : PairIdx n → ZMod 2) {i j : Fin n} (h : i < j) :
    symFromPair f i j = f ⟨(i, j), h⟩ := by simp [symFromPair, h]

private def laplacian {n : ℕ} (h : PairIdx n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then ∑ c : Fin n, symFromPair h i c else symFromPair h i j

private lemma laplacian_isSymm {n : ℕ} (h : PairIdx n → ZMod 2) : (laplacian h).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, laplacian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, symFromPair_symm]

private lemma laplacian_injective {n : ℕ} : Function.Injective (laplacian (n := n)) := by
  intro h₁ h₂ heq; funext ⟨(i, j), hij⟩
  simpa [laplacian, Matrix.of_apply, hij.ne, symFromPair_lt _ hij] using congrFun (congrFun heq i) j

private def Rlin {n : ℕ} (t : PairIdx n → ZMod 2) :
    ((PairIdx n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] (PairIdx n → ZMod 2) where
  toFun := fun (x, z) ⟨(i, j), _⟩ =>
    (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
      (symFromPair t i k + symFromPair t j k) * (symFromPair x i k + symFromPair x j k)
    else 0) + symFromPair t i j * (z i + z j)
  map_add' := fun (x₁, z₁) (x₂, z₂) => by
    funext ⟨(i, j), _⟩
    have hs : ∀ a b, symFromPair (x₁ + x₂) a b = symFromPair x₁ a b + symFromPair x₂ a b := by
      intro a b; unfold symFromPair; split_ifs <;> simp
    simp only [Prod.mk_add_mk, Pi.add_apply, hs]
    have hsum : (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          (symFromPair t i k + symFromPair t j k) *
            (symFromPair x₁ i k + symFromPair x₂ i k + (symFromPair x₁ j k + symFromPair x₂ j k))
        else 0) =
      (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          (symFromPair t i k + symFromPair t j k) * (symFromPair x₁ i k + symFromPair x₁ j k)
        else 0) +
      (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          (symFromPair t i k + symFromPair t j k) * (symFromPair x₂ i k + symFromPair x₂ j k)
        else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hsum]; ring
  map_smul' := fun c (x, z) => by
    funext ⟨(i, j), _⟩
    have hs : ∀ a b, symFromPair (c • x) a b = c * symFromPair x a b := by
      intro a b; unfold symFromPair; split_ifs <;> simp
    simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hs, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    · ring

private def Rdual {n : ℕ} (t : PairIdx n → ZMod 2) :
    (PairIdx n → ZMod 2) →ₗ[ZMod 2] ((PairIdx n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun := fun h =>
    (fun ⟨(a, b), _⟩ =>
      (∑ k : Fin n, if k ≠ a ∧ k ≠ b then
        symFromPair h a k * (symFromPair t a b + symFromPair t b k) +
        symFromPair h b k * (symFromPair t a k + symFromPair t a b)
      else 0),
     fun a => ∑ b : Fin n, symFromPair h a b * symFromPair t a b)
  map_add' := fun h₁ h₂ => by
    have hs : ∀ a b, symFromPair (h₁ + h₂) a b = symFromPair h₁ a b + symFromPair h₂ a b := by
      intro a b; unfold symFromPair; split_ifs <;> simp
    apply Prod.ext
    · funext ⟨(a, b), _⟩
      simp only [Prod.fst_add, Pi.add_apply, hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    · funext a
      simp only [Prod.snd_add, Pi.add_apply, hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
  map_smul' := fun c h => by
    have hs : ∀ a b, symFromPair (c • h) a b = c * symFromPair h a b := by
      intro a b; unfold symFromPair; split_ifs <;> simp
    apply Prod.ext
    · funext ⟨(a, b), _⟩
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    · funext a
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring

private lemma sum_pairIdx_eq {α : Type} [AddCommMonoid α] {n : ℕ}
    (f : Fin n → Fin n → α) :
    (∑ p : PairIdx n, f p.1.1 p.1.2) = ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  rw [← Fintype.sum_prod_type']
  trans (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2), f q.1 q.2)
  · refine Finset.sum_bij (fun (p : PairIdx n) _ => p.1)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ he => Subtype.ext he)
      (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · rw [Finset.sum_filter]

private lemma sum_pairIdx_swap_eq {α : Type} [AddCommMonoid α] {n : ℕ}
    (f : Fin n → Fin n → α) :
    (∑ p : PairIdx n, f p.1.2 p.1.1) = ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by
  rw [← Fintype.sum_prod_type']
  trans (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1), f q.1 q.2)
  · refine Finset.sum_bij (fun (p : PairIdx n) _ => (p.1.2, p.1.1))
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun ⟨(i₁, j₁), _⟩ _ ⟨(i₂, j₂), _⟩ _ he =>
        Subtype.ext (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)))
      (fun ⟨i, j⟩ hq => ⟨⟨(j, i), (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · rw [Finset.sum_filter]

private lemma dot_Rlin_eq_Rdual {n : ℕ} (t h x : PairIdx n → ZMod 2) (z : Fin n → ZMod 2) :
    (∑ p : PairIdx n, h p * Rlin t (x, z) p) =
    (∑ p : PairIdx n, (Rdual t h).1 p * x p) + ∑ a : Fin n, (Rdual t h).2 a * z a := by
  have hsum_z : (∑ p : PairIdx n, h p * (symFromPair t p.1.1 p.1.2 * (z p.1.1 + z p.1.2))) =
      ∑ a : Fin n, (∑ b : Fin n, symFromPair h a b * symFromPair t a b) * z a := by
    have hsplit : (∑ p : PairIdx n, h p * (symFromPair t p.1.1 p.1.2 * (z p.1.1 + z p.1.2))) =
        (∑ p : PairIdx n, symFromPair h p.1.1 p.1.2 * symFromPair t p.1.1 p.1.2 * z p.1.1) +
        (∑ p : PairIdx n, symFromPair h p.1.2 p.1.1 * symFromPair t p.1.2 p.1.1 * z p.1.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨(i, j), hij⟩ _ => ?_
      change h ⟨(i, j), hij⟩ * (symFromPair t i j * (z i + z j)) =
        symFromPair h i j * symFromPair t i j * z i + symFromPair h j i * symFromPair t j i * z j
      rw [symFromPair_symm h j i, symFromPair_symm t j i, symFromPair_lt h hij]
      ring
    rw [hsplit,
      sum_pairIdx_eq (fun a b => symFromPair h a b * symFromPair t a b * z a),
      sum_pairIdx_swap_eq (fun a b => symFromPair h a b * symFromPair t a b * z a),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp [hab, not_lt.mpr hab.le]
    · by_cases hba : b < a
      · simp [hab, hba]
      · have he : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst he; simp [symFromPair_diag]
  have hsum_x :
      (∑ p : PairIdx n, h p * ∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
        (symFromPair t p.1.1 k + symFromPair t p.1.2 k) *
        (symFromPair x p.1.1 k + symFromPair x p.1.2 k) else 0) =
      ∑ p : PairIdx n, (∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
        symFromPair h p.1.1 k * (symFromPair t p.1.1 p.1.2 + symFromPair t p.1.2 k) +
        symFromPair h p.1.2 k * (symFromPair t p.1.1 k + symFromPair t p.1.1 p.1.2) else 0) * x p := by
    have htrip_l :
        (∑ p : PairIdx n, h p * ∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
          (symFromPair t p.1.1 k + symFromPair t p.1.2 k) *
          (symFromPair x p.1.1 k + symFromPair x p.1.2 k) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i ≠ j ∧ k ≠ i ∧ k ≠ j then
            symFromPair h i j * (symFromPair t i k + symFromPair t j k) * symFromPair x i k
          else 0 := by
      let fl (i j : Fin n) : ZMod 2 := ∑ k : Fin n, if k ≠ i ∧ k ≠ j then
        symFromPair h i j * (symFromPair t i k + symFromPair t j k) * symFromPair x i k else 0
      have hsym_p : (∑ p : PairIdx n, h p * ∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
          (symFromPair t p.1.1 k + symFromPair t p.1.2 k) *
          (symFromPair x p.1.1 k + symFromPair x p.1.2 k) else 0) =
          (∑ p : PairIdx n, fl p.1.1 p.1.2) + (∑ p : PairIdx n, fl p.1.2 p.1.1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ⟨(i, j), hij⟩ _ => ?_
        dsimp only [fl]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ≠ i ∧ k ≠ j
        · have hk' : k ≠ j ∧ k ≠ i := ⟨hk.2, hk.1⟩
          simp only [if_pos hk, if_pos hk', symFromPair_symm h j i, symFromPair_lt h hij]; ring
        · have hk' : ¬ (k ≠ j ∧ k ≠ i) := fun hc => hk ⟨hc.2, hc.1⟩
          simp only [if_neg hk, if_neg hk']; ring
      rw [hsym_p, sum_pairIdx_eq fl, sum_pairIdx_swap_eq fl, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : i < j
        · simp only [if_pos h1, if_neg (not_lt.mpr h1.le), add_zero, fl]
          refine Finset.sum_congr rfl fun k _ => by simp only [h1.ne, ne_eq, not_false_eq_true, true_and]
        · by_cases h2 : j < i
          · simp only [if_neg h1, if_pos h2, zero_add, fl]
            refine Finset.sum_congr rfl fun k _ => by simp only [h2.ne.symm, ne_eq, not_false_eq_true, true_and]
          · have he : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst he; simp
    have htrip_r :
        (∑ p : PairIdx n, (∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
          symFromPair h p.1.1 k * (symFromPair t p.1.1 p.1.2 + symFromPair t p.1.2 k) +
          symFromPair h p.1.2 k * (symFromPair t p.1.1 k + symFromPair t p.1.1 p.1.2) else 0) * x p) =
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          if j ≠ i ∧ k ≠ i ∧ k ≠ j then
            symFromPair h i j * (symFromPair t i k + symFromPair t k j) * symFromPair x i k
          else 0 := by
      let fr (i k : Fin n) : ZMod 2 := ∑ j : Fin n, if j ≠ i ∧ j ≠ k then
        symFromPair h i j * (symFromPair t i k + symFromPair t k j) * symFromPair x i k else 0
      have hsym_p : (∑ p : PairIdx n, (∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
            symFromPair h p.1.1 k * (symFromPair t p.1.1 p.1.2 + symFromPair t p.1.2 k) +
            symFromPair h p.1.2 k * (symFromPair t p.1.1 k + symFromPair t p.1.1 p.1.2) else 0) * x p) =
          (∑ p : PairIdx n, fr p.1.1 p.1.2) + (∑ p : PairIdx n, fr p.1.2 p.1.1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ⟨(i, k), hik⟩ _ => ?_
        dsimp only [fr]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ≠ i ∧ j ≠ k
        · have hj' : j ≠ k ∧ j ≠ i := ⟨hj.2, hj.1⟩
          simp only [if_pos hj, if_pos hj', symFromPair_symm x k i, symFromPair_lt x hik, symFromPair_symm t k i]; ring
        · have hj' : ¬ (j ≠ k ∧ j ≠ i) := fun hc => hj ⟨hc.2, hc.1⟩
          simp only [if_neg hj, if_neg hj']; ring
      rw [hsym_p, sum_pairIdx_eq fr, sum_pairIdx_swap_eq fr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : i < k
        · simp only [if_pos h1, if_neg (not_lt.mpr h1.le), add_zero, fr]
          refine Finset.sum_congr rfl fun j _ => by
            by_cases h : j ≠ i ∧ j ≠ k
            · simp only [if_pos h, if_pos (show j ≠ i ∧ k ≠ i ∧ k ≠ j from ⟨h.1, h1.ne.symm, h.2.symm⟩)]
            · have : ¬ (j ≠ i ∧ k ≠ i ∧ k ≠ j) := fun hc => h ⟨hc.1, hc.2.2.symm⟩
              simp only [if_neg h, if_neg this]
        · by_cases h2 : k < i
          · simp only [if_neg h1, if_pos h2, zero_add, fr]
            refine Finset.sum_congr rfl fun j _ => by
              by_cases h : j ≠ i ∧ j ≠ k
              · simp only [if_pos h, if_pos (show j ≠ i ∧ k ≠ i ∧ k ≠ j from ⟨h.1, h2.ne, h.2.symm⟩)]
              · have : ¬ (j ≠ i ∧ k ≠ i ∧ k ≠ j) := fun hc => h ⟨hc.1, hc.2.2.symm⟩
                simp only [if_neg h, if_neg this]
          · have he : i = k := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst he; simp
    rw [htrip_l, htrip_r]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i ≠ j ∧ k ≠ i ∧ k ≠ j
      · have h' : j ≠ i ∧ k ≠ i ∧ k ≠ j := ⟨h.1.symm, h.2.1, h.2.2⟩
        simp only [if_pos h, if_pos h', symFromPair_symm t j k]
      · have h' : ¬ (j ≠ i ∧ k ≠ i ∧ k ≠ j) := fun hc => h ⟨hc.1.symm, hc.2.1, hc.2.2⟩
        simp only [if_neg h, if_neg h']
  have hl : (∑ p : PairIdx n, h p * Rlin t (x, z) p) =
      (∑ p : PairIdx n, h p * ∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
        (symFromPair t p.1.1 k + symFromPair t p.1.2 k) *
        (symFromPair x p.1.1 k + symFromPair x p.1.2 k) else 0) +
      (∑ p : PairIdx n, h p * (symFromPair t p.1.1 p.1.2 * (z p.1.1 + z p.1.2))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ⟨(i, j), _⟩ _ => by
      simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk]; ring
  rw [hl, hsum_x, hsum_z]
  rfl

private lemma ker_Rdual_comm {n : ℕ} (t h : PairIdx n → ZMod 2) (hh : h ∈ LinearMap.ker (Rdual t)) :
    laplacian h * Matrix.of (symFromPair t) = Matrix.of (symFromPair t) * laplacian h := by
  have hker := LinearMap.mem_ker.mp hh
  have h1 : ∀ a b : Fin n, (hab : a < b) → (Rdual t h).1 ⟨(a, b), hab⟩ = 0 := fun a b hab =>
    congrFun (congrArg Prod.fst hker) ⟨(a, b), hab⟩
  have hcomm_lt : ∀ a b : Fin n, a < b →
      (laplacian h * Matrix.of (symFromPair t)) a b =
      (Matrix.of (symFromPair t) * laplacian h) a b := by
    intro a b hab
    have hz : (Rdual t h).1 ⟨(a, b), hab⟩ = 0 := h1 a b hab
    simp only [Rdual, LinearMap.coe_mk, AddHom.coe_mk] at hz
    have hchar : ∀ u v : ZMod 2, u = v ↔ u + v = 0 := by decide
    rw [hchar]; simp only [Matrix.mul_apply, laplacian, Matrix.of_apply]
    have hs1 : (∑ c : Fin n, (if a = c then ∑ k, symFromPair h a k else symFromPair h a c) * symFromPair t c b) =
        (∑ k, symFromPair h a k) * symFromPair t a b +
        ∑ c : Fin n, if c ≠ a ∧ c ≠ b then symFromPair h a c * symFromPair t b c else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; simp only [↓reduceIte]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩)]
      simp only [if_neg hab.ne, symFromPair_diag, mul_zero, add_zero]
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩)]; simp only [not_true_eq_false, and_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun c hc => by
        have hcb := (Finset.mem_erase.mp hc).1
        have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [hca.symm, hca, hcb, symFromPair_symm t c b]
    have hs2 : (∑ c : Fin n, symFromPair t a c * (if c = b then ∑ k, symFromPair h c k else symFromPair h c b)) =
        symFromPair t a b * (∑ k, symFromPair h b k) +
        ∑ c : Fin n, if c ≠ a ∧ c ≠ b then symFromPair h b c * symFromPair t a c else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]; simp only [↓reduceIte]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩)]
      simp only [if_neg hab.ne, symFromPair_diag, zero_mul, add_zero]
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩)]; simp only [not_true_eq_false, false_and, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun c hc => by
        have hca := (Finset.mem_erase.mp hc).1
        have hcb := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [hcb, hca, symFromPair_symm h c b, mul_comm]
    have hda : ∑ k : Fin n, symFromPair h a k =
        symFromPair h a b + ∑ k : Fin n, if k ≠ a ∧ k ≠ b then symFromPair h a k else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), symFromPair_diag, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩)]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩)]; simp only [not_true_eq_false, and_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    have hdb : ∑ k : Fin n, symFromPair h b k =
        symFromPair h a b + ∑ k : Fin n, if k ≠ a ∧ k ≠ b then symFromPair h b k else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), symFromPair_diag, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩), symFromPair_symm h b a]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩)]; simp only [not_true_eq_false, false_and, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hs1, hs2, hda, hdb]
    have htwo : symFromPair h a b * symFromPair t a b + symFromPair t a b * symFromPair h a b = 0 := by
      have : ∀ u : ZMod 2, u + u = 0 := by decide
      rw [mul_comm (symFromPair t a b), this]
    conv_rhs => rw [← hz]
    trans ((symFromPair h a b * symFromPair t a b + symFromPair t a b * symFromPair h a b) +
        (((∑ k, if k ≠ a ∧ k ≠ b then symFromPair h a k else 0) * symFromPair t a b +
          (∑ k, if k ≠ a ∧ k ≠ b then symFromPair h a k * symFromPair t b k else 0)) +
         ((∑ k, if k ≠ a ∧ k ≠ b then symFromPair h b k else 0) * symFromPair t a b +
          (∑ k, if k ≠ a ∧ k ≠ b then symFromPair h b k * symFromPair t a k else 0))))
    · ring
    rw [htwo, zero_add, Finset.sum_mul, Finset.sum_mul]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ≠ a ∧ k ≠ b
    · simp only [if_pos hk]; ring
    · simp only [if_neg hk]; ring
  have hsT : (Matrix.of (symFromPair t)).IsSymm := by ext i j; simp [symFromPair_symm]
  have hsL := laplacian_isSymm h
  ext a b
  by_cases hab : a < b
  · exact hcomm_lt a b hab
  · by_cases hba : b < a
    · have hc := hcomm_lt b a hba
      have hT1 : (laplacian h * Matrix.of (symFromPair t)).transpose =
          Matrix.of (symFromPair t) * laplacian h := by rw [Matrix.transpose_mul, hsT.eq, hsL.eq]
      have hT2 : (Matrix.of (symFromPair t) * laplacian h).transpose =
          laplacian h * Matrix.of (symFromPair t) := by rw [Matrix.transpose_mul, hsL.eq, hsT.eq]
      have h1' := congrFun (congrFun hT1 a) b
      have h2' := congrFun (congrFun hT2 a) b
      simp only [Matrix.transpose_apply] at h1' h2'
      rw [← h1', hc, h2']
    · have : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab); subst this
      have hT1 : (laplacian h * Matrix.of (symFromPair t)).transpose =
          Matrix.of (symFromPair t) * laplacian h := by rw [Matrix.transpose_mul, hsT.eq, hsL.eq]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT1 a) a

private lemma finrank_ker_Rlin_eq {n : ℕ} (t : PairIdx n → ZMod 2) :
    Fintype.card (LinearMap.ker (Rlin t)) = 2 ^ n * Fintype.card (LinearMap.ker (Rdual t)) := by
  have hrank : Module.finrank (ZMod 2) (LinearMap.range (Rlin t)) =
      Module.finrank (ZMod 2) (LinearMap.range (Rdual t)) := by
    let ev : (PairIdx n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (PairIdx n → ZMod 2) :=
      { toFun := fun h => ∑ p : PairIdx n, h p • LinearMap.proj p
        map_add' := fun h₁ h₂ => by apply LinearMap.ext; intro w; simp [Finset.sum_add_distrib, add_mul]
        map_smul' := fun c h => by apply LinearMap.ext; intro w; simp [Finset.mul_sum, mul_assoc] }
    have hev_bij : Function.Bijective ev := by
      constructor
      · intro h₁ h₂ heq; funext p
        simpa [ev, Pi.single_apply] using congrArg (fun f => f (Pi.single p 1)) heq
      · intro α; refine ⟨fun p => α (Pi.single p 1), ?_⟩; apply LinearMap.ext; intro v
        have hv : v = ∑ p : PairIdx n, v p • Pi.single p (1 : ZMod 2) := by
          funext q; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv, map_sum]
        simp [ev, map_smul, mul_comm]
    let φ := (Rlin t).dualMap.comp ev
    have hker_eq : LinearMap.ker φ = LinearMap.ker (Rdual t) := by
      ext h; simp only [LinearMap.mem_ker]
      constructor
      · intro hh; ext p
        · have hv := congrArg (fun f => f (Pi.single p 1, 0)) hh
          simp only [φ, ev, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
            smul_eq_mul, LinearMap.zero_apply] at hv
          rw [dot_Rlin_eq_Rdual] at hv; simpa [Pi.single_apply] using hv
        · have hv := congrArg (fun f => f (0, Pi.single p 1)) hh
          simp only [φ, ev, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
            smul_eq_mul, LinearMap.zero_apply] at hv
          rw [dot_Rlin_eq_Rdual] at hv; simpa [Pi.single_apply] using hv
      · intro hh; apply LinearMap.ext; rintro ⟨x, z⟩
        simp only [φ, ev, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul, LinearMap.zero_apply]
        rw [dot_Rlin_eq_Rdual, hh]; simp
    have hrange_eq : Module.finrank (ZMod 2) (LinearMap.range φ) =
        Module.finrank (ZMod 2) (LinearMap.range (Rlin t)) := by
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hev_bij.2)]
      exact LinearMap.finrank_range_dualMap_eq_finrank_range (Rlin t)
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := LinearMap.finrank_range_add_finrank_ker (Rdual t)
    rw [hker_eq] at h1; rw [← hrange_eq]; omega
  have h1 := LinearMap.finrank_range_add_finrank_ker (Rlin t)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Rdual t)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (Rlin t)) =
      n + Module.finrank (ZMod 2) (LinearMap.ker (Rdual t)) := by omega
  have hc1 : Fintype.card (LinearMap.ker (Rlin t)) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (Rlin t)) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (Rlin t))
  have hc2 : Fintype.card (LinearMap.ker (Rdual t)) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (Rdual t)) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (Rdual t))
  rw [hc1, hc2, hker_dim, pow_add]

private lemma mod4_filter_const {n : ℕ} (t : PairIdx n → ZMod 2)
    (B₁ B₂ : Fin n → Fin n → Bool)
    (hB₁ : toSignMat B₁ * (toSignMat B₁).transpose = (toSignMat B₁).transpose * toSignMat B₁)
    (hB₂ : toSignMat B₂ * (toSignMat B₂).transpose = (toSignMat B₂).transpose * toSignMat B₂)
    (ht₁ : ∀ p : PairIdx n, ((if B₁ p.1.1 p.1.2 then (0 : ZMod 2) else 1) +
        (if B₁ p.1.2 p.1.1 then 0 else 1)) = t p)
    (ht₂ : ∀ p : PairIdx n, ((if B₂ p.1.1 p.1.2 then (0 : ZMod 2) else 1) +
        (if B₂ p.1.2 p.1.1 then 0 else 1)) = t p) :
    let enc := fun (B : Fin n → Fin n → Bool) =>
      ((fun p : PairIdx n => if B p.1.1 p.1.2 then (0 : ZMod 2) else 1),
       (fun i : Fin n => if B i i then (0 : ZMod 2) else 1))
    enc B₁ - enc B₂ ∈ LinearMap.ker (Rlin t) := by
  intro enc; rw [LinearMap.mem_ker]
  have hmod : ∀ (B : Fin n → Fin n → Bool),
      toSignMat B * (toSignMat B).transpose = (toSignMat B).transpose * toSignMat B →
      (∀ p : PairIdx n, ((if B p.1.1 p.1.2 then (0 : ZMod 2) else 1) +
          (if B p.1.2 p.1.1 then 0 else 1)) = t p) →
      ∀ p : PairIdx n,
        (2 * (Rlin t (enc B) p).val : ZMod 4) =
        -(∑ k : Fin n, if k ≠ p.1.1 ∧ k ≠ p.1.2 then
            (if symFromPair t p.1.1 k = symFromPair t p.1.2 k then (0 : ZMod 4)
             else if (if symFromPair t p.1.1 k = 1 then p.1.1 < k else p.1.2 < k) then 1 else 3)
          else 0) := by
    intro B hB ht ⟨(i, j), hij⟩
    let u : Fin n → Fin n → ZMod 2 := fun a b => if B a b then 0 else 1
    have hu_sym : ∀ a b, u a b + u b a = symFromPair t a b := by
      intro a b; unfold symFromPair
      by_cases h1 : a < b
      · simp only [dif_pos h1]; simpa [u] using ht ⟨(a, b), h1⟩
      · by_cases h2 : b < a
        · simp only [dif_neg h1, dif_pos h2]; rw [add_comm]; simpa [u] using ht ⟨(b, a), h2⟩
        · have : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          subst this; simp only [dif_neg h1, dif_neg h2]; exact zmod2_add_self (u a a)
    have hM_eq : ∀ a b, (toSignMat B a b : ℤ) = 1 - 2 * ((u a b).val : ℤ) := by
      intro a b; cases hB_ab : B a b <;> simp [toSignMat, u, hB_ab] <;> decide
    have hpair_eq : ∀ a b : Fin n, a ≠ b →
        (toSignMat B a b : ℤ) = (1 - 2 * ((symFromPair (enc B).1 a b).val : ℤ)) *
          (if a < b then 1 else 1 - 2 * ((symFromPair t a b).val : ℤ)) ∧
        (toSignMat B b a : ℤ) = (1 - 2 * ((symFromPair (enc B).1 a b).val : ℤ)) *
          (if a < b then 1 - 2 * ((symFromPair t a b).val : ℤ) else 1) := by
      intro a b hab
      by_cases h1 : a < b
      · have he : u a b = symFromPair (enc B).1 a b := by simp [symFromPair, h1, enc, u]
        have he' : u b a = u a b + symFromPair t a b := by
          rw [← hu_sym a b]; generalize u a b = x1; generalize u b a = x2; revert x1 x2; decide
        constructor
        · simp only [if_pos h1, mul_one, hM_eq, he]
        · simp only [if_pos h1, hM_eq, he', he]
          generalize symFromPair (enc B).1 a b = u1; generalize symFromPair t a b = u2; revert u1 u2; decide
      · have h2 : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
        have he : u b a = symFromPair (enc B).1 a b := by simp [symFromPair, h1, h2, enc, u]
        have he' : u a b = u b a + symFromPair t a b := by
          rw [← hu_sym a b]; generalize u a b = x1; generalize u b a = x2; revert x1 x2; decide
        constructor
        · simp only [if_neg h1, hM_eq, he', he]
          generalize symFromPair (enc B).1 a b = u1; generalize symFromPair t a b = u2; revert u1 u2; decide
        · simp only [if_neg h1, mul_one, hM_eq, he]
    have hAB_z : (∑ k : Fin n, (toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j)) = 0 := by
      have hd := congrFun (congrFun hB i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hd
      rw [Finset.sum_sub_distrib, hd, sub_self]
    have h2e : ∀ k : Fin n,
        2 * ((toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j) / 2) =
        toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [hM_eq]
        generalize u k k = z1; generalize u j k = z2; generalize u k j = z3; revert z1 z2 z3; decide
      · by_cases hkj : k = j
        · subst hkj; simp only [hM_eq]
          generalize u k k = z1; generalize u i k = z2; generalize u k i = z3; revert z1 z2 z3; decide
        · have h1 := hpair_eq i k (Ne.symm hki); have h2 := hpair_eq j k (Ne.symm hkj)
          rw [h1.1, h1.2, h2.1, h2.2]
          by_cases h1k : i < k <;> by_cases h2k : j < k <;>
            (simp only [h1k, h2k, ↓reduceIte]; generalize symFromPair (enc B).1 i k = u1;
             generalize symFromPair (enc B).1 j k = u2; generalize symFromPair t i k = v1;
             generalize symFromPair t j k = v2; revert u1 u2 v1 v2; decide)
    have hdiv : (∑ k : Fin n, (toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j) / 2) = 0 := by
      have hmul : 2 * ∑ k : Fin n,
          (toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j) / 2 = 0 := by
        rw [Finset.mul_sum]; simpa only [h2e] using hAB_z
      omega
    have hdiv4 : (∑ k : Fin n,
        (((toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j) / 2 : ℤ) : ZMod 4)) = 0 := by
      simpa using congrArg (fun x : ℤ => (x : ZMod 4)) hdiv
    have hoff4 : ∀ k : Fin n, k ≠ i → k ≠ j →
        (((toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j) / 2 : ℤ) : ZMod 4) =
        2 * (((symFromPair t i k + symFromPair t j k) *
            (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) +
        (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
         else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3) := by
      intro k hki hkj
      have h1 := hpair_eq i k (Ne.symm hki); have h2 := hpair_eq j k (Ne.symm hkj)
      rw [h1.1, h1.2, h2.1, h2.2]
      by_cases h1k : i < k <;> by_cases h2k : j < k <;>
        (simp only [h1k, h2k, ↓reduceIte]; generalize symFromPair (enc B).1 i k = u1;
         generalize symFromPair (enc B).1 j k = u2; generalize symFromPair t i k = v1;
         generalize symFromPair t j k = v2; revert u1 u2 v1 v2; decide)
    have hdiag4 :
        (((toSignMat B i i * toSignMat B j i - toSignMat B i i * toSignMat B i j) / 2 : ℤ) : ZMod 4) +
        (((toSignMat B i j * toSignMat B j j - toSignMat B j i * toSignMat B j j) / 2 : ℤ) : ZMod 4) =
        2 * ((symFromPair t i j * ((enc B).2 i + (enc B).2 j)).val : ZMod 4) := by
      have hp := hpair_eq i j hij.ne; simp only [if_pos hij] at hp
      rw [hM_eq i i, hM_eq j j, hp.1, hp.2]
      have hui : u i i = (enc B).2 i := rfl
      have huj : u j j = (enc B).2 j := rfl
      rw [hui, huj]
      generalize (enc B).2 i = z1; generalize (enc B).2 j = z2;
      generalize symFromPair (enc B).1 i j = u1; generalize symFromPair t i j = v1;
      revert z1 z2 u1 v1; decide
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdiv4
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩)] at hdiv4
    have hr : (∑ k ∈ (Finset.univ.erase i).erase j,
        (((toSignMat B i k * toSignMat B j k - toSignMat B k i * toSignMat B k j) / 2 : ℤ) : ZMod 4)) =
        ∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          (2 * (((symFromPair t i k + symFromPair t j k) *
            (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) +
           (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
            else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3)) else 0 := by
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩)]; simp only [not_true_eq_false, and_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj := (Finset.mem_erase.mp hk).1
      have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [hki, hkj, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact (hoff4 k hki hkj).symm
    rw [hr] at hdiv4
    have h2sum : ∀ (S : Finset (Fin n)) (f : Fin n → ZMod 2),
        (2 * ((∑ k ∈ S, f k).val : ZMod 4)) = ∑ k ∈ S, 2 * ((f k).val : ZMod 4) := by
      intro S f; induction S using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        generalize f a = u1; generalize ∑ k ∈ s, f k = u2; revert u1 u2; decide
    have h2add : ∀ u v : ZMod 2, (2 * ((u + v).val : ZMod 4)) = 2 * (u.val : ZMod 4) + 2 * (v.val : ZMod 4) := by decide
    have hR_val : 2 * ((Rlin t (enc B) ⟨(i, j), hij⟩).val : ZMod 4) =
        (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          2 * (((symFromPair t i k + symFromPair t j k) *
            (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) else 0) +
        2 * ((symFromPair t i j * ((enc B).2 i + (enc B).2 j)).val : ZMod 4) := by
      simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, h2add, h2sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    have hsplit4 : (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          (2 * (((symFromPair t i k + symFromPair t j k) *
            (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) +
           (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
            else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3)) else 0) =
        (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          2 * (((symFromPair t i k + symFromPair t j k) *
            (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) else 0) +
        (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
           else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by
        by_cases hk : k ≠ i ∧ k ≠ j
        · simp only [if_pos hk]
        · simp only [if_neg hk, add_zero]
    rw [hsplit4] at hdiv4
    have hZ : 2 * ((Rlin t (enc B) ⟨(i, j), hij⟩).val : ZMod 4) +
        (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
          (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
           else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3) else 0) = 0 := by
      dsimp only at hdiv4

      rw [hR_val]
      rw [show (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
            2 * (((symFromPair t i k + symFromPair t j k) *
              (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) else 0) +
          2 * ((symFromPair t i j * ((enc B).2 i + (enc B).2 j)).val : ZMod 4) +
          (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
            (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
             else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3) else 0) =
          2 * ((symFromPair t i j * ((enc B).2 i + (enc B).2 j)).val : ZMod 4) +
          ((∑ k : Fin n, if k ≠ i ∧ k ≠ j then
            2 * (((symFromPair t i k + symFromPair t j k) *
              (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) else 0) +
          (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
            (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
             else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3) else 0)) by abel]
      rw [← hdiag4]
      calc ((((toSignMat B i i * toSignMat B j i - toSignMat B i i * toSignMat B i j) / 2 : ℤ) : ZMod 4) +
            (((toSignMat B i j * toSignMat B j j - toSignMat B j i * toSignMat B j j) / 2 : ℤ) : ZMod 4)) +
            ((∑ k : Fin n, if k ≠ i ∧ k ≠ j then
              2 * (((symFromPair t i k + symFromPair t j k) *
                (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) else 0) +
            (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
              (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
               else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3) else 0))
          = ((((toSignMat B i i * toSignMat B j i - toSignMat B i i * toSignMat B i j) / 2 : ℤ) : ZMod 4) +
            ((((toSignMat B i j * toSignMat B j j - toSignMat B j i * toSignMat B j j) / 2 : ℤ) : ZMod 4) +
            ((∑ k : Fin n, if k ≠ i ∧ k ≠ j then
              2 * (((symFromPair t i k + symFromPair t j k) *
                (symFromPair (enc B).1 i k + symFromPair (enc B).1 j k)).val : ZMod 4) else 0) +
            (∑ k : Fin n, if k ≠ i ∧ k ≠ j then
              (if symFromPair t i k = symFromPair t j k then (0 : ZMod 4)
               else if (if symFromPair t i k = 1 then i < k else j < k) then 1 else 3) else 0)))) := by abel
        _ = 0 := hdiv4
    exact eq_neg_of_add_eq_zero_left hZ
  funext p; rw [map_sub, Pi.sub_apply]
  have hsub : ∀ u v : ZMod 2, (2 * (u.val : ZMod 4)) = (2 * (v.val : ZMod 4)) → u - v = 0 := by decide
  exact hsub _ _ ((hmod B₁ hB₁ ht₁ p).trans (hmod B₂ hB₂ ht₂ p).symm)

private lemma rank_duality_bound (n : ℕ) : normalSignCount n ≤ 2 ^ n * symCommCount n := by
  let pat : (Fin n → Fin n → Bool) → (PairIdx n → ZMod 2) := fun B p =>
    (if B p.1.1 p.1.2 then 0 else 1) + (if B p.1.2 p.1.1 then 0 else 1)
  let enc : (Fin n → Fin n → Bool) → ((PairIdx n → ZMod 2) × (Fin n → ZMod 2)) := fun B =>
    (fun p => if B p.1.1 p.1.2 then 0 else 1, fun i => if B i i then 0 else 1)
  let S := Finset.univ.filter (fun B : Fin n → Fin n → Bool =>
    toSignMat B * (toSignMat B).transpose = (toSignMat B).transpose * toSignMat B)
  have hpart : S.card = ∑ t : PairIdx n → ZMod 2, (S.filter (fun B => pat B = t)).card :=
    Finset.card_eq_sum_card_fiberwise (f := pat) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hbool : ∀ b₁ b₂ : Bool, (if b₁ then (0 : ZMod 2) else 1) = (if b₂ then 0 else 1) → b₁ = b₂ := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
  have hfiber : ∀ t : PairIdx n → ZMod 2,
      (S.filter (fun B => pat B = t)).card ≤ 2 ^ n * Fintype.card (LinearMap.ker (Rdual t)) := by
    intro t
    by_cases hne : (S.filter (fun B => pat B = t)).Nonempty
    · obtain ⟨B₀, hB₀⟩ := hne
      rw [← finrank_ker_Rlin_eq t, ← Finset.card_univ]
      let emb : (Fin n → Fin n → Bool) → LinearMap.ker (Rlin t) := fun B =>
        if hB : B ∈ S.filter (fun B => pat B = t) then
          ⟨enc B - enc B₀, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hB hB₀
            exact mod4_filter_const t B B₀ hB.1 hB₀.1 (fun p => congrFun hB.2 p) (fun p => congrFun hB₀.2 p)⟩
        else 0
      refine Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _) (fun B₁ h₁ B₂ h₂ heq => ?_)
      have h1 : B₁ ∈ S.filter (fun B => pat B = t) := Finset.mem_coe.mp h₁
      have h2 : B₂ ∈ S.filter (fun B => pat B = t) := Finset.mem_coe.mp h₂
      have hs := congrArg Subtype.val heq
      simp only [emb, dif_pos h1, dif_pos h2] at hs
      have henc : enc B₁ = enc B₂ := sub_left_inj.mp hs
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      funext i j
      by_cases hij : i < j
      · exact hbool _ _ (congrFun (congrArg Prod.fst henc) ⟨(i, j), hij⟩)
      · by_cases hji : j < i
        · have hf := hbool _ _ (congrFun (congrArg Prod.fst henc) ⟨(j, i), hji⟩)
          have hpe : pat B₁ ⟨(j, i), hji⟩ = pat B₂ ⟨(j, i), hji⟩ := congrFun (hp1.trans hp2.symm) _
          simp only [pat, hf] at hpe
          exact hbool _ _ (add_left_cancel hpe)
        · have : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij); subst this
          exact hbool _ _ (congrFun (congrArg Prod.snd henc) i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hsum_comm : (∑ t : PairIdx n → ZMod 2, Fintype.card (LinearMap.ker (Rdual t))) ≤ symCommCount n := by
    let P := (Σ t : PairIdx n → ZMod 2, LinearMap.ker (Rdual t))
    rw [(Fintype.card_sigma (α := fun t : PairIdx n → ZMod 2 => LinearMap.ker (Rdual t))).symm, ← Finset.card_univ]
    unfold symCommCount
    refine Finset.card_le_card_of_injOn
      (fun ⟨t, h⟩ => (Matrix.of (symFromPair t), laplacian h.1))
      (fun ⟨t, h⟩ _ => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by ext i j; simp [symFromPair_symm], laplacian_isSymm h.1, (ker_Rdual_comm t h.1 h.2).symm⟩)
      (fun ⟨t₁, h₁⟩ _ ⟨t₂, h₂⟩ _ heq => by
        have ht : Matrix.of (symFromPair t₁) = Matrix.of (symFromPair t₂) := congrArg Prod.fst heq
        have hh : laplacian h₁.1 = laplacian h₂.1 := congrArg Prod.snd heq
        have ht' : t₁ = t₂ := by
          funext ⟨(i, j), hij⟩
          simpa [symFromPair_lt _ hij] using congrFun (congrFun ht i) j
        have hh' : h₁.1 = h₂.1 := laplacian_injective hh
        subst ht'; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hh')))
  calc normalSignCount n = S.card := rfl
    _ = ∑ t : PairIdx n → ZMod 2, (S.filter (fun B => pat B = t)).card := hpart
    _ ≤ ∑ t : PairIdx n → ZMod 2, 2 ^ n * Fintype.card (LinearMap.ker (Rdual t)) :=
        Finset.sum_le_sum fun t _ => hfiber t
    _ = 2 ^ n * ∑ t : PairIdx n → ZMod 2, Fintype.card (LinearMap.ker (Rdual t)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ n * symCommCount n := Nat.mul_le_mul_left _ hsum_comm

/-! ### Part C: Primary cyclic decomposition, balanced forms, and `2 * s = n + c` -/

private abbrev F2 := ZMod 2
private abbrev F2X := Polynomial (ZMod 2)

private lemma poly_f2_unit_eq_one (u : F2Xˣ) : (u : F2X) = 1 := by
  have hd : (u : F2X).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have he := Polynomial.eq_C_of_natDegree_eq_zero hd
  have h0 : (u : F2X).coeff 0 ≠ 0 := fun hz => u.ne_zero (by rw [he, hz, map_zero])
  have h1 : ∀ c : F2, c ≠ 0 → c = 1 := by decide
  rw [he, h1 _ h0, map_one]

private lemma poly_f2_deg_pos_of_irred {p : F2X} (hp : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra h0; push Not at h0
  have hd0 : p.natDegree = 0 := by omega
  have he := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc0 : p.coeff 0 ≠ 0 := fun hz => hp.ne_zero (by rw [he, hz, map_zero])
  exact hp.not_isUnit (by rw [he]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))

private lemma poly_f2_coprime_pow {p q : F2X} (hp : Irreducible p) (hq : Irreducible q)
    (hne : p ≠ q) (a b : ℕ) : IsCoprime (p ^ a) (q ^ b) := by
  classical
  have hcp : IsCoprime p q := by
    let g := EuclideanDomain.gcd p q
    obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left p q
    rcases hp.isUnit_or_isUnit hu with hgu | huu
    · have hcd : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
        EuclideanDomain.gcd_eq_gcd_ab p q
      obtain ⟨v, hv⟩ := hgu
      have hg1 : g = 1 := by rw [show g = (v : F2X) from hv.symm, poly_f2_unit_eq_one v]
      exact ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, by
        rw [mul_comm _ p, mul_comm _ q, ← hcd, hg1]⟩
    · exfalso
      have hpg : p ∣ g := ⟨((huu.unit⁻¹ : F2Xˣ) : F2X), by
        calc g = g * 1 := (mul_one g).symm
          _ = g * ((huu.unit : F2X) * ((huu.unit⁻¹ : F2Xˣ) : F2X)) := by rw [Units.mul_inv]
          _ = g * (u * ((huu.unit⁻¹ : F2Xˣ) : F2X)) := by rw [huu.unit_spec]
          _ = p * ((huu.unit⁻¹ : F2Xˣ) : F2X) := by rw [← mul_assoc, ← hu]⟩
      obtain ⟨w, hw⟩ := hpg.trans (EuclideanDomain.gcd_dvd_right p q)
      rcases hq.isUnit_or_isUnit hw with hpu | hwu
      · exact hp.not_isUnit hpu
      · exact hne (by rw [hw, ← hwu.unit_spec, poly_f2_unit_eq_one, mul_one])
  exact hcp.pow

private lemma finrank_quot_poly_pow (p : F2X) (a : ℕ) :
    Module.finrank F2 (F2X ⧸ Ideal.span ({p ^ a} : Set F2X)) = p.natDegree * a := by
  rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow, mul_comm]

/-- `F2X`-balanced `F2`-bilinear forms `M × M' → F2`. -/
private def BalForm (M M' : Type) [AddCommGroup M] [Module F2X M] [Module F2 M] [IsScalarTower F2 F2X M]
    [AddCommGroup M'] [Module F2X M'] [Module F2 M'] [IsScalarTower F2 F2X M'] :
    Submodule F2 (M →ₗ[F2] M' →ₗ[F2] F2) where
  carrier := {B | ∀ (r : F2X) (x : M) (y : M'), B (r • x) y = B x (r • y)}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun h1 h2 r x y => by simp [h1 r x y, h2 r x y]
  smul_mem' := fun _ _ h r x y => by simp [h r x y]

/-- Symmetric `F2X`-balanced `F2`-bilinear forms `M × M → F2`. -/
private def SymBalForm (M : Type) [AddCommGroup M] [Module F2X M] [Module F2 M] [IsScalarTower F2 F2X M] :
    Submodule F2 (M →ₗ[F2] M →ₗ[F2] F2) where
  carrier := {B | (∀ x y : M, B x y = B y x) ∧ (∀ (r : F2X) (x y : M), B (r • x) y = B x (r • y))}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun h1 h2 => ⟨fun x y => by simp [h1.1 x y, h2.1 x y],
    fun r x y => by simp [h1.2 r x y, h2.2 r x y]⟩
  smul_mem' := fun _ _ h => ⟨fun x y => by simp [h.1 x y], fun r x y => by simp [h.2 r x y]⟩

private noncomputable def symBalFormEquiv {M₁ M₂ : Type}
    [AddCommGroup M₁] [Module F2X M₁] [Module F2 M₁] [IsScalarTower F2 F2X M₁]
    [AddCommGroup M₂] [Module F2X M₂] [Module F2 M₂] [IsScalarTower F2 F2X M₂]
    (e : M₁ ≃ₗ[F2X] M₂) : SymBalForm M₁ ≃ₗ[F2] SymBalForm M₂ :=
  let ef : M₁ ≃ₗ[F2] M₂ := e.restrictScalars F2
  { toFun := fun B => ⟨B.1.compl₁₂ ef.symm.toLinearMap ef.symm.toLinearMap,
      fun x y => B.2.1 _ _,
      fun s x y => by
        change B.1 (e.symm (s • x)) (e.symm y) = B.1 (e.symm x) (e.symm (s • y))
        rw [e.symm.map_smul s x, e.symm.map_smul s y, B.2.2 s]⟩
    invFun := fun B => ⟨B.1.compl₁₂ ef.toLinearMap ef.toLinearMap,
      fun x y => B.2.1 _ _,
      fun s x y => by
        change B.1 (e (s • x)) (e y) = B.1 (e x) (e (s • y))
        rw [e.map_smul s x, e.map_smul s y, B.2.2 s]⟩
    left_inv := fun B => by
      apply Subtype.ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change B.1 (e.symm (e x)) (e.symm (e y)) = B.1 x y
      rw [e.symm_apply_apply, e.symm_apply_apply]
    right_inv := fun B => by
      apply Subtype.ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change B.1 (e (e.symm x)) (e (e.symm y)) = B.1 x y
      rw [e.apply_symm_apply, e.apply_symm_apply]
    map_add' := fun _ _ => by
      apply Subtype.ext; apply LinearMap.ext; intro _; apply LinearMap.ext; intro _; rfl
    map_smul' := fun _ _ => by
      apply Subtype.ext; apply LinearMap.ext; intro _; apply LinearMap.ext; intro _; rfl }

private noncomputable def endEquiv {M₁ M₂ : Type}
    [AddCommGroup M₁] [Module F2X M₁] [Module F2 M₁] [IsScalarTower F2 F2X M₁] [SMulCommClass F2X F2 M₁]
    [AddCommGroup M₂] [Module F2X M₂] [Module F2 M₂] [IsScalarTower F2 F2X M₂] [SMulCommClass F2X F2 M₂]
    (e : M₁ ≃ₗ[F2X] M₂) : (M₁ →ₗ[F2X] M₁) ≃ₗ[F2] (M₂ →ₗ[F2X] M₂) where
  toFun g := e.toLinearMap.comp (g.comp e.symm.toLinearMap)
  invFun g := e.symm.toLinearMap.comp (g.comp e.toLinearMap)
  left_inv g := by apply LinearMap.ext; intro x; simp
  right_inv g := by apply LinearMap.ext; intro x; simp
  map_add' _ _ := by apply LinearMap.ext; intro x; simp
  map_smul' c g := by
    apply LinearMap.ext; intro x
    change e (c • g (e.symm x)) = c • e (g (e.symm x))
    exact (e.restrictScalars F2).map_smul c (g (e.symm x))

private lemma finite_bilin_f2 {A B : Type} [AddCommGroup A] [Module F2 A] [Finite A]
    [AddCommGroup B] [Module F2 B] [Finite B] : Finite (A →ₗ[F2] B →ₗ[F2] F2) :=
  Finite.of_injective (fun f a b => f a b) fun f g h => by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact congrFun (congrFun h a) b

private lemma module_finite_symBalForm {M : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M] [Module.Finite F2 M] :
    Module.Finite F2 (SymBalForm M) := by
  haveI : Finite M := Module.finite_of_finite F2
  haveI : Finite (M →ₗ[F2] M →ₗ[F2] F2) := finite_bilin_f2
  haveI : Finite (SymBalForm M) := Subtype.finite
  exact Module.Finite.of_finite

private lemma module_finite_balForm {M M' : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M] [Module.Finite F2 M]
    [AddCommGroup M'] [Module F2X M'] [Module F2 M'] [IsScalarTower F2 F2X M'] [Module.Finite F2 M'] :
    Module.Finite F2 (BalForm M M') := by
  haveI : Finite M := Module.finite_of_finite F2
  haveI : Finite M' := Module.finite_of_finite F2
  haveI : Finite (M →ₗ[F2] M' →ₗ[F2] F2) := finite_bilin_f2
  haveI : Finite (BalForm M M') := Subtype.finite
  exact Module.Finite.of_finite

private lemma neg_mem_sym {M : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M] (B : SymBalForm M) : -B.1 ∈ SymBalForm M :=
  ⟨fun x y => by simp [B.2.1 x y], fun r x y => by simp [B.2.2 r x y]⟩

private lemma sub_mem_sym {M : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M] (A B : SymBalForm M) : A.1 - B.1 ∈ SymBalForm M :=
  ⟨fun x y => by simp [A.2.1 x y, B.2.1 x y], fun r x y => by simp [A.2.2 r x y, B.2.2 r x y]⟩

private lemma neg_mem_bal {M M' : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M]
    [AddCommGroup M'] [Module F2X M'] [Module F2 M'] [IsScalarTower F2 F2X M']
    (B : BalForm M M') : -B.1 ∈ BalForm M M' :=
  fun r x y => by simp [B.2 r x y]

private lemma sub_mem_bal {M M' : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M]
    [AddCommGroup M'] [Module F2X M'] [Module F2 M'] [IsScalarTower F2 F2X M']
    (A B : BalForm M M') : A.1 - B.1 ∈ BalForm M M' :=
  fun r x y => by simp [A.2 r x y, B.2 r x y]

private noncomputable abbrev addCommGroupSym {M : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M] : AddCommGroup ↥(SymBalForm M) :=
  { toAddCommMonoid := (SymBalForm M).addCommMonoid
    neg := fun B => ⟨-B.1, neg_mem_sym B⟩
    sub := fun A B => ⟨A.1 - B.1, sub_mem_sym A B⟩
    zsmul := fun n B => ⟨n • B.1, by
      have h := (SymBalForm M).smul_mem (n : F2) B.2
      have heq : (n : F2) • B.1 = n • B.1 := by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change (n : F2) * B.1 x y = n • B.1 x y
        exact (zsmul_eq_mul (B.1 x y) n).symm
      rwa [heq] at h⟩
    neg_add_cancel := fun B => Subtype.ext (neg_add_cancel B.1)
    sub_eq_add_neg := fun A B => Subtype.ext (sub_eq_add_neg A.1 B.1)
    zsmul_zero' := fun B => Subtype.ext (zero_zsmul B.1)
    zsmul_succ' := fun n B => Subtype.ext (SubNegMonoid.zsmul_succ' n B.1)
    zsmul_neg' := fun n B => Subtype.ext (SubNegMonoid.zsmul_neg' n B.1) }

private noncomputable abbrev addCommGroupBal {M M' : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M]
    [AddCommGroup M'] [Module F2X M'] [Module F2 M'] [IsScalarTower F2 F2X M'] :
    AddCommGroup ↥(BalForm M M') :=
  { toAddCommMonoid := (BalForm M M').addCommMonoid
    neg := fun B => ⟨-B.1, neg_mem_bal B⟩
    sub := fun A B => ⟨A.1 - B.1, sub_mem_bal A B⟩
    zsmul := fun n B => ⟨n • B.1, by
      have h := (BalForm M M').smul_mem (n : F2) B.2
      have heq : (n : F2) • B.1 = n • B.1 := by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change (n : F2) * B.1 x y = n • B.1 x y
        exact (zsmul_eq_mul (B.1 x y) n).symm
      rwa [heq] at h⟩
    neg_add_cancel := fun B => Subtype.ext (neg_add_cancel B.1)
    sub_eq_add_neg := fun A B => Subtype.ext (sub_eq_add_neg A.1 B.1)
    zsmul_zero' := fun B => Subtype.ext (zero_zsmul B.1)
    zsmul_succ' := fun n B => Subtype.ext (SubNegMonoid.zsmul_succ' n B.1)
    zsmul_neg' := fun n B => Subtype.ext (SubNegMonoid.zsmul_neg' n B.1) }

private lemma free_symBalForm {M : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M] :
    Module.Free F2 (SymBalForm M) := by
  letI : AddCommGroup ↥(SymBalForm M) := addCommGroupSym
  exact Module.Free.of_divisionRing F2 ↥(SymBalForm M)

private lemma free_balForm {M M' : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M]
    [AddCommGroup M'] [Module F2X M'] [Module F2 M'] [IsScalarTower F2 F2X M'] :
    Module.Free F2 (BalForm M M') := by
  letI : AddCommGroup ↥(BalForm M M') := addCommGroupBal
  exact Module.Free.of_divisionRing F2 ↥(BalForm M M')

private lemma card_symBalForm_eq_pow {M : Type} [AddCommGroup M] [Module F2X M]
    [Module F2 M] [IsScalarTower F2 F2X M] [Fintype (SymBalForm M)] :
    Fintype.card (SymBalForm M) = 2 ^ Module.finrank F2 (SymBalForm M) := by
  letI : AddCommGroup ↥(SymBalForm M) := addCommGroupSym
  simpa [ZMod.card] using Module.card_eq_pow_finrank (K := F2) (V := ↥(SymBalForm M))

private abbrev CycMod (p : F2X) (a : ℕ) := F2X ⧸ Ideal.span ({p ^ a} : Set F2X)

private def castCycP {q₁ q₂ : F2X} {m₁ m₂ : ℕ} (hq : q₁ = q₂) (hm : m₁ = m₂) :
    CycMod q₁ m₁ ≃ₗ[F2X] CycMod q₂ m₂ :=
  { toFun := fun x => by subst hq; subst hm; exact x
    invFun := fun x => by subst hq; subst hm; exact x
    left_inv := fun x => by subst hq; subst hm; rfl
    right_inv := fun x => by subst hq; subst hm; rfl
    map_add' := fun _ _ => by subst hq; subst hm; rfl
    map_smul' := fun _ _ => by subst hq; subst hm; rfl }

private lemma castCycP_mk {q₁ q₂ : F2X} {m₁ m₂ : ℕ} (hq : q₁ = q₂) (hm : m₁ = m₂) (r : F2X) :
    castCycP hq hm (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r := by
  subst hq; subst hm; rfl

private lemma castCycP_trans {q₁ q₂ q₃ : F2X} {m₁ m₂ m₃ : ℕ}
    (hq1 : q₁ = q₂) (hm1 : m₁ = m₂) (hq2 : q₂ = q₃) (hm2 : m₂ = m₃) (x : CycMod q₁ m₁) :
    castCycP hq2 hm2 (castCycP hq1 hm1 x) = castCycP (hq1.trans hq2) (hm1.trans hm2) x := by
  subst hq1; subst hm1; subst hq2; subst hm2; rfl

private lemma castCycP_refl {q : F2X} {m : ℕ} (hq : q = q) (hm : m = m) (x : CycMod q m) :
    castCycP hq hm x = x := rfl

private lemma ds_eq_sum_lof {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module F2X (M i)] (x : ⨁ i, M i) :
    x = ∑ i : ι, DirectSum.lof F2X ι M i (x i) := by
  ext j
  rw [DFinsupp.finset_sum_apply, Finset.sum_eq_single j]
  · rw [DirectSum.lof_eq_of]; exact (DirectSum.of_eq_same j (x j)).symm
  · intro i _ hi; rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne i j (x i) hi.symm
  · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma lof_castCycP {ι : Type} [DecidableEq ι] (p : ι → F2X) (a : ι → ℕ)
    {i j : ι} (hij : i = j) (hp : p i = p j) (ha : a i = a j) (x : CycMod (p i) (a i)) :
    DirectSum.lof F2X ι (fun k => CycMod (p k) (a k)) i x =
    DirectSum.lof F2X ι (fun k => CycMod (p k) (a k)) j (castCycP hp ha x) := by
  subst hij; rfl

private lemma poly_hom_finrank (p q : F2X) (hp : Irreducible p) (hq : Irreducible q) (a b : ℕ) :
    Module.finrank F2 (CycMod p a →ₗ[F2X] CycMod q b) =
    if p = q then p.natDegree * min a b else 0 := by
  let ann : Submodule F2 (CycMod q b) :=
    { carrier := {y | p ^ a • y = 0}
      zero_mem' := smul_zero _
      add_mem' := fun {y₁ y₂} h1 h2 => by change p ^ a • (y₁ + y₂) = 0; rw [smul_add, h1, h2, add_zero]
      smul_mem' := fun c y hy => by change p ^ a • (c • y) = 0; rw [← smul_comm, hy, smul_zero] }
  let e : (CycMod p a →ₗ[F2X] CycMod q b) ≃ₗ[F2] ann :=
    { toFun := fun f => ⟨f (Ideal.Quotient.mk _ (1 : F2X)), by
        change p ^ a • f (Ideal.Quotient.mk _ (1 : F2X)) = 0; rw [← map_smul]
        have hz : p ^ a • (Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) (1 : F2X)) = 0 := by
          change Ideal.Quotient.mk _ (p ^ a * 1) = 0; rw [mul_one]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        rw [hz, map_zero]⟩
      invFun := fun ⟨y, hy⟩ =>
        { toFun := Quotient.lift (fun r => r • y) (fun r₁ r₂ hr => by
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hr))
            have : (r₁ - r₂) • y = 0 := by rw [hc, mul_comm, mul_smul, hy, smul_zero]
            exact sub_eq_zero.mp (by rw [← sub_smul, this]))
          map_add' := fun x₁ x₂ => by
            obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
            obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
            exact add_smul r₁ r₂ y
          map_smul' := fun r x => by
            obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact mul_smul r r₁ y }
      left_inv := fun f => by
        apply LinearMap.ext; intro x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change r • f (Ideal.Quotient.mk _ (1 : F2X)) = f (Ideal.Quotient.mk _ r)
        rw [← map_smul]; congr 1; change Ideal.Quotient.mk _ (r * (1 : F2X)) = _; rw [mul_one]
      right_inv := fun ⟨y, _⟩ => Subtype.ext (one_smul _ y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq]
  by_cases hpq : p = q
  · subst hpq; rw [if_pos rfl]
    have hmul_mem : ∀ r : F2X,
        Ideal.Quotient.mk (Ideal.span ({p ^ b} : Set F2X)) (p ^ (b - min a b) * r) ∈ ann := fun r => by
      change Ideal.Quotient.mk _ (p ^ a * (p ^ (b - min a b) * r)) = 0
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show b ≤ a + (b - min a b) by omega)
      exact ⟨p ^ d * r, by
        calc p ^ a * (p ^ (b - min a b) * r) = p ^ (a + (b - min a b)) * r := by rw [pow_add]; ring
          _ = p ^ (b + d) * r := by rw [hd]
          _ = p ^ b * (p ^ d * r) := by rw [pow_add]; ring⟩
    let φ : CycMod p (min a b) →ₗ[F2] ann :=
      { toFun := Quotient.lift (fun r => ⟨Ideal.Quotient.mk _ (p ^ (b - min a b) * r), hmul_mem r⟩)
          (fun r₁ r₂ hr => by
            apply Subtype.ext
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hr))
            refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, ?_⟩)
            calc p ^ (b - min a b) * r₁ - p ^ (b - min a b) * r₂
                = p ^ (b - min a b) * (r₁ - r₂) := by ring
              _ = p ^ (b - min a b) * (p ^ min a b * c) := by rw [hc]
              _ = p ^ b * c := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.min_le_right a b)])
        map_add' := fun x₁ x₂ => by
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
          apply Subtype.ext; change Ideal.Quotient.mk _ (p ^ (b - min a b) * (r₁ + r₂)) = _
          rw [mul_add, map_add]; rfl
        map_smul' := fun c x => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          apply Subtype.ext
          have hsm1 : c • Ideal.Quotient.mk (Ideal.span ({p ^ min a b} : Set F2X)) r =
              Ideal.Quotient.mk (Ideal.span ({p ^ min a b} : Set F2X)) (Polynomial.C c * r) := by
            rw [← algebraMap_smul F2X c, show algebraMap F2 F2X c = Polynomial.C c from rfl]; rfl
          rw [hsm1]
          change Ideal.Quotient.mk (Ideal.span ({p ^ b} : Set F2X)) (p ^ (b - min a b) * (Polynomial.C c * r)) =
            c • Ideal.Quotient.mk (Ideal.span ({p ^ b} : Set F2X)) (p ^ (b - min a b) * r)
          rw [← algebraMap_smul F2X c, show algebraMap F2 F2X c = Polynomial.C c from rfl]
          have : p ^ (b - min a b) * (Polynomial.C c * r) = Polynomial.C c * (p ^ (b - min a b) * r) := by ring
          rw [this]; rfl }
    have hbij : Function.Bijective φ := by
      constructor
      · intro x₁ x₂ heq
        obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        have hmem : p ^ (b - min a b) * (r₁ - r₂) ∈ Ideal.span ({p ^ b} : Set F2X) := by
          have := Ideal.Quotient.eq.mp (congrArg Subtype.val heq); rwa [← mul_sub] at this
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
        have hpow : p ^ b = p ^ (b - min a b) * p ^ min a b := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.min_le_right a b)]
        rw [hpow, mul_assoc] at hc
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
          ⟨c, mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hc⟩)
      · rintro ⟨y, hy⟩; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
        have hdvd : p ^ (b - min a b) ∣ r := by
          by_cases hab : a ≤ b
          · rw [Nat.min_eq_left hab]
            have hpow : p ^ b = p ^ a * p ^ (b - a) := by
              rw [← pow_add, Nat.add_sub_cancel' hab]
            rw [hpow, mul_assoc] at hc
            exact ⟨c, mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hc⟩
          · rw [Nat.min_eq_right (le_of_not_ge hab), Nat.sub_self, pow_zero]; exact one_dvd r
        obtain ⟨s, rfl⟩ := hdvd
        exact ⟨Ideal.Quotient.mk _ s, rfl⟩
    rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq]
    exact finrank_quot_poly_pow p (min a b)
  · rw [if_neg hpq]
    have hsub : Subsingleton ann := ⟨fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ => by
      have hz : ∀ y : CycMod q b, p ^ a • y = 0 → y = 0 := fun y hy => by
        obtain ⟨c, d, hcd⟩ := poly_f2_coprime_pow hp hq hpq a b
        have : (1 : F2X) • y = 0 := by
          rw [← hcd, add_smul, mul_smul, mul_smul, hy, smul_zero, zero_add]
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (d * (q ^ b * r)) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨d * r, by ring⟩)
        simpa [one_smul] using this
      exact Subtype.ext ((hz y₁ h₁).trans (hz y₂ h₂).symm)⟩
    exact Module.finrank_zero_of_subsingleton

private lemma poly_bal_finrank_eq_hom (p q : F2X) (hq : q ≠ 0) (a b : ℕ) :
    Module.finrank F2 (BalForm (CycMod p a) (CycMod q b)) =
    Module.finrank F2 (CycMod p a →ₗ[F2X] CycMod q b) := by
  let M := CycMod p a; let M' := CycMod q b
  let mu : M' →ₗ[F2] M' :=
    { toFun := fun y => p ^ a • y
      map_add' := fun y₁ y₂ => smul_add _ y₁ y₂
      map_smul' := fun c y => smul_comm (p ^ a) c y }
  let mkRowB (α : Module.Dual F2 M') (hα : α ∈ LinearMap.ker mu.dualMap) : M →ₗ[F2] M' →ₗ[F2] F2 :=
    { toFun := Quotient.lift (fun r =>
        { toFun := fun y => α (r • y)
          map_add' := fun y₁ y₂ => by rw [smul_add, map_add]
          map_smul' := fun c y => by
            change α (r • (c • y)) = c • α (r • y); rw [← smul_comm, map_smul] })
        (fun r₁ r₂ hr => by
          apply LinearMap.ext; intro y
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hr))
          have hz : α ((r₁ - r₂) • y) = 0 := by
            rw [hc, mul_comm, mul_smul]
            have h2 : p ^ a • (c • y) = c • (p ^ a • y) := smul_comm _ _ _
            rw [← h2]; exact congrArg (fun f => f (c • y)) (LinearMap.mem_ker.mp hα)
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          exact sub_eq_zero.mp (by rw [← map_sub, ← sub_smul, hz]))
      map_add' := fun x₁ x₂ => by
        obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        apply LinearMap.ext; intro y
        change α ((r₁ + r₂) • y) = α (r₁ • y) + α (r₂ • y); rw [add_smul, map_add]
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        apply LinearMap.ext; intro y
        have hsm : c • Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) r =
            Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) (Polynomial.C c * r) := by
          rw [← algebraMap_smul F2X c]; rfl
        have hlin : Quotient.lift (fun r : F2X =>
            ({ toFun := fun y => α (r • y)
               map_add' := fun y₁ y₂ => by rw [smul_add, map_add]
               map_smul' := fun d y => by
                 change α (r • (d • y)) = d • α (r • y); rw [← smul_comm, map_smul] } : M' →ₗ[F2] F2))
            (fun r₁ r₂ hr => by
              apply LinearMap.ext; intro y
              obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hr))
              have hz : α ((r₁ - r₂) • y) = 0 := by
                rw [hd, mul_comm, mul_smul]
                have h2 : p ^ a • (d • y) = d • (p ^ a • y) := smul_comm _ _ _
                rw [← h2]; exact congrArg (fun f => f (d • y)) (LinearMap.mem_ker.mp hα)
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
              exact sub_eq_zero.mp (by rw [← map_sub, ← sub_smul, hz]))
            (c • Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) r) y =
            α ((Polynomial.C c * r) • y) := by
          rw [hsm]; rfl
        change _ = c • α (r • y)
        rw [hlin, mul_smul, show Polynomial.C c • (r • y) = c • (r • y) from algebraMap_smul F2X c (r • y), map_smul] }
  have hmkRowB_mk : ∀ α hα r y, mkRowB α hα (Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) r) y = α (r • y) :=
    fun _ _ _ _ => rfl
  have hB_ker : ∀ B : BalForm M M', B.1 (Ideal.Quotient.mk _ (1 : F2X)) ∈ LinearMap.ker mu.dualMap := fun B => by
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro y
    change B.1 (Ideal.Quotient.mk _ (1 : F2X)) (p ^ a • y) = 0
    rw [← B.2 (p ^ a)]
    have hz : p ^ a • (Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) (1 : F2X)) = 0 := by
      change Ideal.Quotient.mk _ (p ^ a * 1) = 0; rw [mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hz, map_zero]; rfl
  let e1 : BalForm M M' ≃ₗ[F2] LinearMap.ker mu.dualMap :=
    { toFun := fun B => ⟨B.1 (Ideal.Quotient.mk _ (1 : F2X)), hB_ker B⟩
      invFun := fun ⟨α, hα⟩ =>
        ⟨mkRowB α hα,
         fun s x y => by
           obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
           change mkRowB α hα (Ideal.Quotient.mk _ (s * r)) y = mkRowB α hα (Ideal.Quotient.mk _ r) (s • y)
           rw [hmkRowB_mk α hα, hmkRowB_mk α hα, mul_comm, mul_smul]⟩
      left_inv := fun B => by
        apply Subtype.ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change mkRowB (B.1 (Ideal.Quotient.mk _ (1 : F2X))) (hB_ker B) (Ideal.Quotient.mk _ r) y =
          B.1 (Ideal.Quotient.mk _ r) y
        rw [hmkRowB_mk _ (hB_ker B), ← B.2 r]
        exact congrArg (fun u => B.1 u y) (show Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) (r * (1 : F2X)) =
          Ideal.Quotient.mk _ r by rw [mul_one])
      right_inv := fun ⟨α, hα⟩ => by
        apply Subtype.ext; apply LinearMap.ext; intro y
        change mkRowB α hα (Ideal.Quotient.mk _ (1 : F2X)) y = α y
        rw [hmkRowB_mk α hα, one_smul]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e_hom : (M →ₗ[F2X] M') ≃ₗ[F2] LinearMap.ker mu :=
    { toFun := fun f => ⟨f (Ideal.Quotient.mk _ (1 : F2X)), by
        rw [LinearMap.mem_ker]; change p ^ a • f (Ideal.Quotient.mk _ (1 : F2X)) = 0; rw [← map_smul]
        have hz : p ^ a • (Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) (1 : F2X)) = 0 := by
          change Ideal.Quotient.mk _ (p ^ a * 1) = 0; rw [mul_one]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        rw [hz, map_zero]⟩
      invFun := fun ⟨y, hy⟩ =>
        { toFun := Quotient.lift (fun r => r • y) (fun r₁ r₂ hr => by
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hr))
            have hmy : p ^ a • y = 0 := LinearMap.mem_ker.mp hy
            have : (r₁ - r₂) • y = 0 := by
              rw [hc, mul_comm, mul_smul, hmy, smul_zero]
            exact sub_eq_zero.mp (by rw [← sub_smul, this]))
          map_add' := fun x₁ x₂ => by
            obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
            obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
            exact add_smul r₁ r₂ y
          map_smul' := fun r x => by
            obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact mul_smul r r₁ y }
      left_inv := fun f => by
        apply LinearMap.ext; intro x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change r • f (Ideal.Quotient.mk _ (1 : F2X)) = f (Ideal.Quotient.mk _ r)
        rw [← map_smul]
        exact congrArg f (show Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) (r * (1 : F2X)) =
          Ideal.Quotient.mk _ r by rw [mul_one])
      right_inv := fun ⟨y, _⟩ => Subtype.ext (one_smul _ y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : Module.Finite F2 M' := by
    have h0 : q ^ b ≠ 0 := pow_ne_zero b hq
    by_cases hd : (q ^ b).natDegree = 0
    · have hunit : IsUnit (q ^ b) := by
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact (Polynomial.degree_eq_iff_natDegree_eq h0).mpr hd
      haveI : Subsingleton M' := by
        change Subsingleton (F2X ⧸ Ideal.span ({q ^ b} : Set F2X))
        rw [Ideal.span_singleton_eq_top.mpr hunit]; infer_instance
      exact Module.Finite.of_finite
    · exact Module.finite_of_finrank_pos (by
        rw [finrank_quot_poly_pow, mul_comm, ← Polynomial.natDegree_pow]
        exact Nat.pos_of_ne_zero hd)
  rw [e1.finrank_eq, e_hom.finrank_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker mu
  have h2 := LinearMap.finrank_range_add_finrank_ker mu.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range mu, Subspace.dual_finrank_eq] at h2
  omega

private lemma poly_symbal_self_finrank' (p : F2X) (hp : Irreducible p) (a : ℕ) :
    Module.finrank F2 (SymBalForm (CycMod p a)) = p.natDegree * a := by
  let M := CycMod p a
  have hsym : ∀ B : BalForm M M, ∀ x y : M, B.1 x y = B.1 y x := by
    intro B x y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) r = r • (Ideal.Quotient.mk _ (1 : F2X)) := by
      change Ideal.Quotient.mk _ r = Ideal.Quotient.mk _ (r * (1 : F2X)); rw [mul_one]
    have h2 : Ideal.Quotient.mk (Ideal.span ({p ^ a} : Set F2X)) s = s • Ideal.Quotient.mk _ (1 : F2X) := by
      change Ideal.Quotient.mk _ s = Ideal.Quotient.mk _ (s * 1); rw [mul_one]
    rw [h1, h2, B.2 r, B.2 s, smul_smul, smul_smul, mul_comm]
  let e : SymBalForm M ≃ₗ[F2] BalForm M M :=
    { toFun := fun B => ⟨B.1, B.2.2⟩
      invFun := fun B => ⟨B.1, hsym B, B.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, poly_bal_finrank_eq_hom p p hp.ne_zero a a, poly_hom_finrank p p hp hp a a]
  simp

set_option maxHeartbeats 800000 in
private lemma directSum_bal_dim_eq {r : ℕ} (p : Fin r → F2X) (hp : ∀ i, Irreducible (p i))
    (a : Fin r → ℕ) :
    let N : Fin r → Type := fun i => CycMod (p i) (a i)
    let D := ⨁ i : Fin r, N i
    2 * Module.finrank F2 (SymBalForm D) =
    Module.finrank F2 D + Module.finrank F2 (D →ₗ[F2X] D) := by
  classical
  intro N D
  -- End_{F2X}(D) ≃ₗ[F2] ∀ i j : Fin r, N i →ₗ[F2X] N j
  let e_end : (D →ₗ[F2X] D) ≃ₗ[F2] (∀ i j : Fin r, N i →ₗ[F2X] N j) :=
    { toFun := fun f i j => (DirectSum.component F2X (Fin r) N j).comp
        (f.comp (DirectSum.lof F2X (Fin r) N i))
      invFun := fun g => DirectSum.toModule F2X (Fin r) D (fun i =>
        ∑ j : Fin r, (DirectSum.lof F2X (Fin r) N j).comp (g i j))
      left_inv := fun f => by
        apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof,
          LinearMap.sum_apply, DirectSum.component.of]
        exact (ds_eq_sum_lof N (f (DirectSum.lof F2X (Fin r) N i x))).symm
      right_inv := fun g => by
        funext i j; apply LinearMap.ext; intro x
        rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.sum_apply]
        change (∑ k : Fin r, DirectSum.lof F2X (Fin r) N k (g i k x)) j = g i j x
        rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · intro k _ hk; rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k j _ hk.symm]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      map_add' := fun f₁ f₂ => by funext i j; apply LinearMap.ext; intro x; simp
      map_smul' := fun c f => by funext i j; apply LinearMap.ext; intro x; simp }
  -- SymBalForm D ≃ₗ[F2] (∀ i, SymBalForm (N i)) × (∀ q : PairIdx r, BalForm (N q.1.1) (N q.1.2))
  let lofF2 (i : Fin r) : N i →ₗ[F2] D := (DirectSum.lof F2X (Fin r) N i).restrictScalars F2
  let mkPairOf (d : ∀ i : Fin r, SymBalForm (N i)) (o : ∀ q : PairIdx r, BalForm (N q.1.1) (N q.1.2)) :
      ∀ i j : Fin r, N i →ₗ[F2] N j →ₗ[F2] F2 := fun i j =>
    if h1 : i < j then (o ⟨(i, j), h1⟩).1
    else if h2 : j < i then (o ⟨(j, i), h2⟩).1.flip
    else if h3 : i = j then h3 ▸ (d i).1
    else 0
  let mkRowOf (d : ∀ i : Fin r, SymBalForm (N i)) (o : ∀ q : PairIdx r, BalForm (N q.1.1) (N q.1.2))
      (i : Fin r) : N i →ₗ[F2] D →ₗ[F2] F2 :=
    { toFun := fun x => DirectSum.toModule F2 (Fin r) F2 (fun j => mkPairOf d o i j x)
      map_add' := fun x₁ x₂ => by
        apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro y
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof, map_add]
      map_smul' := fun c x => by
        apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro y
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, DirectSum.toModule_lof, map_smul] }
  let toBOf (d : ∀ i : Fin r, SymBalForm (N i)) (o : ∀ q : PairIdx r, BalForm (N q.1.1) (N q.1.2)) :
      D →ₗ[F2] D →ₗ[F2] F2 :=
    DirectSum.toModule F2 (Fin r) (D →ₗ[F2] F2) (mkRowOf d o)
  have htoBOf_lof : ∀ d o i j x y,
      toBOf d o (DirectSum.lof F2 (Fin r) N i x) (DirectSum.lof F2 (Fin r) N j y) =
      mkPairOf d o i j x y := fun d o i j x y => by
    dsimp only [toBOf]; rw [DirectSum.toModule_lof]
    dsimp only [mkRowOf, LinearMap.coe_mk, AddHom.coe_mk]; rw [DirectSum.toModule_lof]
  have hmp_sym : ∀ d o i j x y, mkPairOf d o i j x y = mkPairOf d o j i y x := by
    intro d o i j x y; unfold mkPairOf
    by_cases h1 : i < j
    · simp [h1, not_lt.mpr h1.le]
    · by_cases h2 : j < i
      · simp [h1, h2]
      · have he : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst he; simp [(d i).2.1]
  have hmp_bal : ∀ d o i j (s : F2X) x y, mkPairOf d o i j (s • x) y = mkPairOf d o i j x (s • y) := by
    intro d o i j s x y; unfold mkPairOf
    by_cases h1 : i < j
    · simp only [dif_pos h1]; exact (o ⟨(i, j), h1⟩).2 s x y
    · by_cases h2 : j < i
      · simp only [dif_neg h1, dif_pos h2, LinearMap.flip_apply]
        exact ((o ⟨(j, i), h2⟩).2 s y x).symm
      · have he : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst he; simp only [lt_self_iff_false, ↓reduceDIte]
        exact (d i).2.2 s x y
  have hdecomp : ∀ u : D, u = ∑ i : Fin r, DirectSum.lof F2 (Fin r) N i (u i) := fun u =>
    ds_eq_sum_lof N u
  let e_sym : SymBalForm D ≃ₗ[F2]
      ((∀ i : Fin r, SymBalForm (N i)) × (∀ q : PairIdx r, BalForm (N q.1.1) (N q.1.2))) :=
    { toFun := fun B =>
        (fun i => ⟨B.1.compl₁₂ (lofF2 i) (lofF2 i),
                   fun x y => B.2.1 _ _,
                   fun s x y => by
                     change B.1 (DirectSum.lof F2X (Fin r) N i (s • x)) (DirectSum.lof F2X (Fin r) N i y) =
                       B.1 (DirectSum.lof F2X (Fin r) N i x) (DirectSum.lof F2X (Fin r) N i (s • y))
                     rw [(DirectSum.lof F2X (Fin r) N i).map_smul s x,
                         (DirectSum.lof F2X (Fin r) N i).map_smul s y, B.2.2 s]⟩,
         fun ⟨(i, j), _⟩ =>
           ⟨B.1.compl₁₂ (lofF2 i) (lofF2 j),
            fun s x y => by
              change B.1 (DirectSum.lof F2X (Fin r) N i (s • x)) (DirectSum.lof F2X (Fin r) N j y) =
                B.1 (DirectSum.lof F2X (Fin r) N i x) (DirectSum.lof F2X (Fin r) N j (s • y))
              rw [(DirectSum.lof F2X (Fin r) N i).map_smul s x,
                  (DirectSum.lof F2X (Fin r) N j).map_smul s y, B.2.2 s]⟩)
      invFun := fun (d, o) =>
        ⟨toBOf d o,
         fun u v => by
           conv_lhs => rw [hdecomp u, hdecomp v]
           conv_rhs => rw [hdecomp v, hdecomp u]
           simp only [map_sum, LinearMap.sum_apply, htoBOf_lof]
           rw [Finset.sum_comm]
           exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hmp_sym d o j i (u j) (v i),
         fun s u v => by
           conv_lhs => rw [hdecomp u, hdecomp v]
           conv_rhs => rw [hdecomp u, hdecomp v]
           simp only [Finset.smul_sum, map_sum, LinearMap.sum_apply]
           refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
           have hs1 : s • DirectSum.lof F2 (Fin r) N i (u i) = DirectSum.lof F2 (Fin r) N i (s • u i) := by
             change s • DirectSum.lof F2X (Fin r) N i (u i) = DirectSum.lof F2X (Fin r) N i (s • u i)
             exact ((DirectSum.lof F2X (Fin r) N i).map_smul s (u i)).symm
           have hs2 : s • DirectSum.lof F2 (Fin r) N j (v j) = DirectSum.lof F2 (Fin r) N j (s • v j) := by
             change s • DirectSum.lof F2X (Fin r) N j (v j) = DirectSum.lof F2X (Fin r) N j (s • v j)
             exact ((DirectSum.lof F2X (Fin r) N j).map_smul s (v j)).symm
           rw [hs1, hs2, htoBOf_lof, htoBOf_lof, hmp_bal]⟩
      left_inv := fun B => by
        apply Subtype.ext; apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
        conv_lhs => rw [hdecomp u, hdecomp v]
        conv_rhs => rw [hdecomp u, hdecomp v]
        simp only [map_sum, LinearMap.sum_apply, htoBOf_lof]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        unfold mkPairOf
        by_cases h1 : i < j
        · rw [dif_pos h1, LinearMap.compl₁₂_apply]; rfl
        · by_cases h2 : j < i
          · rw [dif_neg h1, dif_pos h2, LinearMap.flip_apply, LinearMap.compl₁₂_apply]
            exact B.2.1 _ _
          · have he : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst he
            rw [dif_neg h1, dif_neg h2, dif_pos rfl, LinearMap.compl₁₂_apply]; rfl
      right_inv := fun p => by
        rcases p with ⟨d, o⟩
        apply Prod.ext
        · funext i; apply Subtype.ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
          change toBOf d o (DirectSum.lof F2 (Fin r) N i x) (DirectSum.lof F2 (Fin r) N i y) = (d i).1 x y
          rw [htoBOf_lof]; unfold mkPairOf
          rw [dif_neg (lt_irrefl i), dif_neg (lt_irrefl i), dif_pos rfl]
        · funext q; rcases q with ⟨⟨i, j⟩, hij⟩
          apply Subtype.ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
          change toBOf d o (DirectSum.lof F2 (Fin r) N i x) (DirectSum.lof F2 (Fin r) N j y) = (o ⟨(i, j), hij⟩).1 x y
          rw [htoBOf_lof]; unfold mkPairOf; rw [dif_pos hij]
      map_add' := fun _ _ => by
        apply Prod.ext <;> (funext _; apply Subtype.ext; apply LinearMap.ext; intro _; apply LinearMap.ext; intro _; rfl)
      map_smul' := fun _ _ => by
        apply Prod.ext <;> (funext _; apply Subtype.ext; apply LinearMap.ext; intro _; apply LinearMap.ext; intro _; rfl) }
  haveI : ∀ i : Fin r, Module.Finite F2 (N i) := fun i => by
    by_cases ha0 : a i = 0
    · haveI : Subsingleton (N i) := by
        change Subsingleton (F2X ⧸ Ideal.span ({p i ^ a i} : Set F2X))
        rw [ha0, pow_zero, Ideal.span_singleton_one]; infer_instance
      exact Module.Finite.of_finite
    · exact Module.finite_of_finrank_pos (by
        rw [finrank_quot_poly_pow]; exact Nat.mul_pos (poly_f2_deg_pos_of_irred (hp i)) (Nat.pos_of_ne_zero ha0))
  have hfin_D : Module.finrank F2 D = ∑ i : Fin r, (p i).natDegree * a i := by
    let eD : D ≃ₗ[F2] (∀ i : Fin r, N i) :=
      (DirectSum.linearEquivFunOnFintype F2 (Fin r) N)
    rw [eD.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => finrank_quot_poly_pow (p i) (a i)
  haveI : ∀ i j : Fin r, Module.Finite F2 (N i →ₗ[F2X] N j) := fun i j => by
    haveI : Finite (N i) := Module.finite_of_finite F2
    haveI : Finite (N j) := Module.finite_of_finite F2
    haveI : Finite (N i →ₗ[F2X] N j) := Finite.of_injective (fun f => (f : N i → N j)) DFunLike.coe_injective
    exact Module.Finite.of_finite
  haveI : ∀ i j : Fin r, Module.Free F2 (N i →ₗ[F2X] N j) := fun _ _ => Module.Free.of_divisionRing F2 _
  haveI : ∀ i : Fin r, Module.Finite F2 (∀ j : Fin r, N i →ₗ[F2X] N j) := fun _ => Module.Finite.pi
  haveI : ∀ i : Fin r, Module.Free F2 (∀ j : Fin r, N i →ₗ[F2X] N j) := fun i =>
    @Module.Free.of_divisionRing F2 (∀ j : Fin r, N i →ₗ[F2X] N j) _ _
      (Pi.module (Fin r) (fun j => N i →ₗ[F2X] N j) F2)
  have hfin_end : Module.finrank F2 (D →ₗ[F2X] D) =
      ∑ i : Fin r, ∑ j : Fin r, (if p i = p j then (p i).natDegree * min (a i) (a j) else 0) := by
    rw [e_end.finrank_eq, Module.finrank_pi_fintype (R := F2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi_fintype (R := F2)]
    exact Finset.sum_congr rfl fun j _ => poly_hom_finrank (p i) (p j) (hp i) (hp j) (a i) (a j)
  haveI : ∀ i : Fin r, Module.Finite F2 (SymBalForm (N i)) := fun _ => module_finite_symBalForm
  haveI : ∀ i : Fin r, Module.Free F2 (SymBalForm (N i)) := fun _ => free_symBalForm
  haveI : ∀ q : PairIdx r, Module.Finite F2 (BalForm (N q.1.1) (N q.1.2)) := fun _ => module_finite_balForm
  haveI : ∀ q : PairIdx r, Module.Free F2 (BalForm (N q.1.1) (N q.1.2)) := fun _ => free_balForm
  have hfin_sym : Module.finrank F2 (SymBalForm D) =
      (∑ i : Fin r, (p i).natDegree * a i) +
      ∑ q : PairIdx r, (if p q.1.1 = p q.1.2 then (p q.1.1).natDegree * min (a q.1.1) (a q.1.2) else 0) := by
    rw [e_sym.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype (R := F2), Module.finrank_pi_fintype (R := F2)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => poly_symbal_self_finrank' (p i) (hp i) (a i)
    · exact Finset.sum_congr rfl fun ⟨(i, j), _⟩ _ => by
        rw [poly_bal_finrank_eq_hom (p i) (p j) (hp j).ne_zero (a i) (a j), poly_hom_finrank (p i) (p j) (hp i) (hp j) (a i) (a j)]
  rw [hfin_D, hfin_end, hfin_sym]
  let f : Fin r → Fin r → ℕ := fun i j => if p i = p j then (p i).natDegree * min (a i) (a j) else 0
  have hfsym : ∀ i j, f i j = f j i := fun i j => by
    simp only [f]; by_cases h : p i = p j
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  have hdiag : ∀ i, f i i = (p i).natDegree * a i := fun i => by simp [f]
  have hsum_split : (∑ i : Fin r, ∑ j : Fin r, f i j) =
      (∑ i : Fin r, f i i) + 2 * (∑ q : PairIdx r, f q.1.1 q.1.2) := by
    have hlt_gt : (∑ i : Fin r, ∑ j : Fin r, f i j) =
        (∑ i : Fin r, f i i) +
        (∑ i : Fin r, ∑ j : Fin r, if i < j then f i j else 0) +
        (∑ i : Fin r, ∑ j : Fin r, if j < i then f i j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : ∑ j : Fin r, (if i < j then f i j else 0) =
          ∑ j ∈ Finset.univ.erase i, if i < j then f i j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
      have h2 : ∑ j : Fin r, (if j < i then f i j else 0) =
          ∑ j ∈ Finset.univ.erase i, if j < i then f i j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
      rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj).symm with h | h <;>
        simp [h, not_lt.mpr (le_of_lt _)]
    have hswap : (∑ i : Fin r, ∑ j : Fin r, if j < i then f i j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i < j then f i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        split_ifs <;> [exact hfsym j i; rfl]
    have hp_eq : (∑ i : Fin r, ∑ j : Fin r, if i < j then f i j else 0) =
        ∑ q : PairIdx r, f q.1.1 q.1.2 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨p, hp⟩ _ => ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hlt_gt, hswap, hp_eq]; ring
  have hdiag_eq : (∑ i : Fin r, (p i).natDegree * a i) = ∑ i : Fin r, f i i :=
    Finset.sum_congr rfl fun i _ => (hdiag i).symm
  rw [hdiag_eq]
  change 2 * ((∑ i, f i i) + ∑ q : PairIdx r, f q.1.1 q.1.2) =
    (∑ i, f i i) + ∑ i, ∑ j, f i j
  rw [hsum_split]; ring

/-! ### Part D: Orthogonal group, `GL_n` centralizer lower bound, and `S(Λ) * 2^s ≤ 2^(N + 2n)` -/

private lemma orth_card_le (n : ℕ) :
    Fintype.card {U : Matrix (Fin n) (Fin n) F2 //
      U * U.transpose = 1 ∧ U.transpose * U = 1} ≤ 2 ^ n.choose 2 := by
  let dot : (Fin n → F2) → (Fin n → F2) → F2 := fun u v => ∑ a : Fin n, u a * v a
  let Ortho (k : ℕ) := {f : Fin k → (Fin n → F2) //
    ∀ i j : Fin k, dot (f i) (f j) = if i = j then 1 else 0}
  have hstep : ∀ k : ℕ, k < n →
      Fintype.card (Ortho (k + 1)) ≤ 2 ^ (n - 1 - k) * Fintype.card (Ortho k) := by
    intro k hk
    let proj : Ortho (k + 1) → Ortho k := fun ⟨f, hf⟩ =>
      ⟨fun i => f i.castSucc, fun i j => by simpa [Fin.castSucc_inj] using hf i.castSucc j.castSucc⟩
    rw [show Fintype.card (Ortho (k + 1)) = (Finset.univ : Finset (Ortho (k + 1))).card from rfl]
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc ∑ g : Ortho k, ((Finset.univ : Finset (Ortho (k + 1))).filter (fun x => proj x = g)).card
        ≤ ∑ _g : Ortho k, 2 ^ (n - 1 - k) := Finset.sum_le_sum fun g _ => ?_
      _ = Fintype.card (Ortho k) * 2 ^ (n - 1 - k) := by simp
      _ = 2 ^ (n - 1 - k) * Fintype.card (Ortho k) := mul_comm _ _
    let φ : (Fin n → F2) →ₗ[F2] (Fin k → F2) :=
      { toFun := fun x i => dot x (g.1 i)
        map_add' := fun x₁ x₂ => by funext i; simp [dot, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by funext i; simp [dot, Finset.mul_sum, mul_assoc] }
    have hsurj : Function.Surjective φ := fun y =>
      ⟨∑ j : Fin k, y j • g.1 j, by
        funext i
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dot, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul, Finset.sum_comm (f := fun a j => y j * g.1 j a * g.1 i a)]
        rw [Finset.sum_eq_single i]
        · have : ∑ a : Fin n, y i * g.1 i a * g.1 i a = y i * dot (g.1 i) (g.1 i) := by
            simp [dot, Finset.mul_sum, mul_assoc]
          rw [this, g.2 i i]; simp
        · intro j _ hj
          have : ∑ a : Fin n, y j * g.1 j a * g.1 i a = y j * dot (g.1 j) (g.1 i) := by
            simp [dot, Finset.mul_sum, mul_assoc]
          rw [this, g.2 j i, if_neg hj, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm⟩
    have hker_dim : Module.finrank F2 (LinearMap.ker φ) = n - k := by
      have hr := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin] at hr
      omega
    let L : LinearMap.ker φ →ₗ[F2] F2 :=
      { toFun := fun x => ∑ a : Fin n, x.1 a
        map_add' := fun x₁ x₂ => by simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.mul_sum] }
    have hdot_self : ∀ x : Fin n → F2, dot x x = ∑ a : Fin n, x a := fun x =>
      Finset.sum_congr rfl fun a _ => by exact zmod2_mul_self (x a)
    have hL_card : (Finset.univ.filter (fun x : LinearMap.ker φ => L x = 1)).card ≤ 2 ^ (n - 1 - k) := by
      by_cases hne : (Finset.univ.filter (fun x : LinearMap.ker φ => L x = 1)).Nonempty
      · obtain ⟨w, hw⟩ := hne
        have hw1 : L w = 1 := (Finset.mem_filter.mp hw).2
        have hsurjL : Function.Surjective L := fun y => ⟨y • w, by rw [map_smul, hw1, smul_eq_mul, mul_one]⟩
        have hkerL : Module.finrank F2 (LinearMap.ker L) = n - 1 - k := by
          have hr := LinearMap.finrank_range_add_finrank_ker L
          rw [LinearMap.range_eq_top.mpr hsurjL, finrank_top, Module.finrank_self, hker_dim] at hr
          omega
        have hcard_eq : (Finset.univ.filter (fun x : LinearMap.ker φ => L x = 1)).card =
            Fintype.card (LinearMap.ker L) := by
          refine Finset.card_bij (fun x hx => ⟨x - w, by
            rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hw1, sub_self]⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
            (fun ⟨y, hy⟩ _ => ⟨y + w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [map_add, LinearMap.mem_ker.mp hy, hw1, zero_add]⟩, Subtype.ext (add_sub_cancel_right y w)⟩)
        rw [hcard_eq]
        exact le_of_eq (by simpa [ZMod.card, hkerL] using Module.card_eq_pow_finrank (K := F2) (V := LinearMap.ker L))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    calc ((Finset.univ : Finset (Ortho (k + 1))).filter (fun x => proj x = g)).card
        ≤ (Finset.univ.filter (fun x : LinearMap.ker φ => L x = 1)).card := by
          let emb : Ortho (k + 1) → LinearMap.ker φ := fun x =>
            if hpg : proj x = g then
              ⟨x.1 (Fin.last k), by
                rw [LinearMap.mem_ker]; funext i
                have hx := x.2 (Fin.last k) i.castSucc
                rw [if_neg (Fin.ne_of_gt (Fin.castSucc_lt_last i))] at hx
                simpa [φ, ← congrFun (congrArg Subtype.val hpg) i] using hx⟩
            else 0
          refine Finset.card_le_card_of_injOn emb (fun x hx => ?_) (fun x₁ h₁ x₂ h₂ heq => ?_)
          · have hpg : proj x = g := (Finset.mem_filter.mp hx).2
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, emb, dif_pos hpg]
            change ∑ a : Fin n, x.1 (Fin.last k) a = 1
            rw [← hdot_self]; simpa using x.2 (Fin.last k) (Fin.last k)
          · have h1 : proj x₁ = g := (Finset.mem_filter.mp h₁).2
            have h2 : proj x₂ = g := (Finset.mem_filter.mp h₂).2
            have hlast : x₁.1 (Fin.last k) = x₂.1 (Fin.last k) := by
              have := congrArg Subtype.val heq
              simpa [emb, dif_pos h1, dif_pos h2] using this
            apply Subtype.ext; funext i
            refine Fin.lastCases hlast (fun j => ?_) i
            exact congrFun (congrArg Subtype.val (h1.trans h2.symm)) j
      _ ≤ 2 ^ (n - 1 - k) := hL_card
  have hO0 : Fintype.card (Ortho 0) = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun b => Subtype.ext (funext fun i => i.elim0)⟩
  have hOn : ∀ k : ℕ, k ≤ n → Fintype.card (Ortho k) ≤ 2 ^ (∑ j ∈ Finset.range k, (n - 1 - j)) := by
    intro k; induction k with
    | zero => intro _; simp [hO0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, pow_add, mul_comm]
      exact (hstep k (by omega)).trans (Nat.mul_le_mul_left _ (ih (by omega)))
  have hsum_eq : ∑ j ∈ Finset.range n, (n - 1 - j) = n.choose 2 := by
    have h1 : ∑ j ∈ Finset.range n, (n - 1 - j) = ∑ j ∈ Finset.range n, j := by
      refine Finset.sum_bij (fun j _ => n - 1 - j)
        (fun j hj => by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j₁ h₁ j₂ h₂ h => by simp only [Finset.mem_range] at h₁ h₂; omega)
        (fun i hi => by simp only [Finset.mem_range] at hi; exact ⟨n - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  calc Fintype.card {U : Matrix (Fin n) (Fin n) F2 // U * U.transpose = 1 ∧ U.transpose * U = 1}
      ≤ Fintype.card (Ortho n) := by
        rw [← Finset.card_univ, ← Finset.card_univ]
        refine Finset.card_le_card_of_injOn
          (fun U => ⟨fun i j => U.1 j i, fun i j => by
            have := congrFun (congrFun U.2.2 i) j
            simpa [dot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun U₁ _ U₂ _ h => Subtype.ext (by ext i j; exact congrFun (congrFun (congrArg Subtype.val h) j) i))
    _ ≤ 2 ^ n.choose 2 := hsum_eq ▸ hOn n le_rfl


private lemma card_GL_ge_half_pow {F : Type} [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    Fintype.card (Matrix (Fin m) (Fin m) F) ≤ 2 ^ m * Nat.card (Matrix.GeneralLinearGroup (Fin m) F) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  rw [Matrix.card_GL_field]
  have hmat : Fintype.card (Matrix (Fin m) (Fin m) F) = q ^ (m * m) := by
    change Fintype.card (Fin m → Fin m → F) = q ^ (m * m)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  rw [hmat]
  calc q ^ (m * m)
      = ∏ _i : Fin m, q ^ m := by simp [← pow_mul, mul_comm]
    _ ≤ ∏ i : Fin m, (2 * (q ^ m - q ^ i.val)) :=
        Finset.prod_le_prod' fun i _ => by
          have hpow : 2 * q ^ i.val ≤ q ^ m := by
            calc 2 * q ^ i.val ≤ q * q ^ i.val := Nat.mul_le_mul_right _ hq2
              _ = q ^ (i.val + 1) := (pow_succ' q i.val).symm
              _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) i.isLt
          omega
    _ = 2 ^ m * ∏ i : Fin m, (q ^ m - q ^ i.val) := by
        rw [Finset.prod_mul_distrib]; simp

set_option maxHeartbeats 800000 in
private lemma single_prime_gl_lower (q : F2X) (hq : Irreducible q) {s : ℕ}
    (a : Fin s → ℕ) (ha : ∀ i, 1 ≤ a i) :
    let E := ⨁ i : Fin s, CycMod q (a i)
    Nat.card (E →ₗ[F2X] E) ≤ 2 ^ s * Nat.card (E →ₗ[F2X] E)ˣ := by
  classical
  intro E
  haveI : ∀ i : Fin s, Module.Finite F2 (CycMod q (a i)) := fun i =>
    Module.finite_of_finrank_pos (by
      rw [finrank_quot_poly_pow]
      exact Nat.mul_pos (poly_f2_deg_pos_of_irred hq) (ha i))
  haveI : Module.Finite F2 E := Module.Finite.equiv (DirectSum.linearEquivFunOnFintype F2 (Fin s) (fun i => CycMod q (a i))).symm
  haveI : Finite (E →ₗ[F2X] E) := by
    haveI : Finite E := Module.finite_of_finite F2
    exact Finite.of_injective (fun f : E →ₗ[F2X] E => (f : E → E)) DFunLike.coe_injective
  haveI : Fintype (E →ₗ[F2X] E) := Fintype.ofFinite _
  haveI : Fintype (E →ₗ[F2X] E)ˣ := Fintype.ofFinite _
  letI : Ring (E →ₗ[F2X] E) := @Module.End.instRing F2X E _ _ _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hmax : (Ideal.span ({q} : Set F2X)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hq
  letI : Field (F2X ⧸ Ideal.span ({q} : Set F2X)) := Ideal.Quotient.field _
  let Fq := F2X ⧸ Ideal.span ({q} : Set F2X)
  haveI : Module.Finite F2 Fq :=
    Module.finite_of_finrank_pos (by
      rw [finrank_quotient_span_eq_natDegree]
      exact poly_f2_deg_pos_of_irred hq)
  haveI : Finite Fq := Module.finite_of_finite F2
  haveI : Fintype Fq := Fintype.ofFinite Fq
  -- Distinct block sizes
  let A := Finset.univ.image a
  let Blk (b : A) := {i : Fin s // a i = b.1}
  let Cod := ∀ b : A, Matrix (Blk b) (Blk b) Fq

  have hdvd_q : ∀ b : ℕ, 1 ≤ b → Ideal.span ({q ^ b} : Set F2X) ≤ Ideal.span ({q} : Set F2X) :=
    fun b hb => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr (by simpa [pow_one] using pow_dvd_pow q hb)))
  let prj (b : ℕ) (hb : 1 ≤ b) : CycMod q b →+* Fq :=
    Ideal.Quotient.factor (hdvd_q b hb)
  have hprj_smul : ∀ (b : ℕ) (hb : 1 ≤ b) (r : F2X) (x : CycMod q b),
      prj b hb (r • x) = Ideal.Quotient.mk _ r * prj b hb x := by
    intro b hb r x; obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (r * t) = Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ t
    exact map_mul _ r t
  -- Key valuation lemma for Hom(CycMod q ai, CycMod q aj)
  have hhom_dvd : ∀ (i j : Fin s) (f : CycMod q (a j) →ₗ[F2X] CycMod q (a i)),
      ∀ (e : ℕ) (x : CycMod q (a j)),
        (∃ y, x = q ^ e • y) →
        ∃ z : CycMod q (a i),
          f x = q ^ (e + (a i - a j)) • z := by
    intro i j f e x ⟨y, hy⟩
    rw [hy, map_smul]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk _ (1 : F2X)))
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective y
    have hy_eq : f y = t • f (Ideal.Quotient.mk _ (1 : F2X)) := by
      rw [← ht, ← map_smul]; congr 1; change Ideal.Quotient.mk _ t = Ideal.Quotient.mk _ (t * 1); rw [mul_one]
    have hkill : q ^ a j • f (Ideal.Quotient.mk _ (1 : F2X)) = 0 := by
      rw [← map_smul]
      have hz : q ^ a j • (Ideal.Quotient.mk (Ideal.span ({q ^ a j} : Set F2X)) 1) = 0 := by
        change Ideal.Quotient.mk _ (q ^ a j * 1) = 0; rw [mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [hz, map_zero]
    rw [← hr] at hkill
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hkill)
    have hdiv : q ^ (a i - a j) ∣ r := by
      by_cases hij : a j ≤ a i
      · have hpow : q ^ a i = q ^ a j * q ^ (a i - a j) := by
          rw [← pow_add, Nat.add_sub_cancel' hij]
        rw [hpow, mul_assoc] at hc
        exact ⟨c, mul_left_cancel₀ (pow_ne_zero _ hq.ne_zero) hc⟩
      · have : a i - a j = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hij)
        rw [this, pow_zero]; exact one_dvd r
    obtain ⟨u, hu⟩ := hdiv
    refine ⟨Ideal.Quotient.mk _ (t * u), ?_⟩
    rw [hy_eq, ← hr, hu]
    change Ideal.Quotient.mk _ (q ^ e * (t * (q ^ (a i - a j) * u))) =
      Ideal.Quotient.mk _ (q ^ (e + (a i - a j)) * (t * u))
    rw [pow_add]; congr 1; ring
  -- Component helper
  let comp (f : E →ₗ[F2X] E) (i j : Fin s) : CycMod q (a j) →ₗ[F2X] CycMod q (a i) :=
    (DirectSum.component F2X (Fin s) (fun k => CycMod q (a k)) i).comp
      (f.comp (DirectSum.lof F2X (Fin s) (fun k => CycMod q (a k)) j))
  have hcomp_mul : ∀ (f g : E →ₗ[F2X] E) (i j : Fin s) (x : CycMod q (a j)),
      comp (f * g) i j x = ∑ k : Fin s, comp f i k (comp g k j x) := by
    intro f g i j x
    change ((f (g (DirectSum.lof F2X (Fin s) (fun k => CycMod q (a k)) j x))) i) = _
    have hg := ds_eq_sum_lof (fun k => CycMod q (a k)) (g (DirectSum.lof F2X (Fin s) (fun k => CycMod q (a k)) j x))
    rw [hg, map_sum, DFinsupp.finset_sum_apply]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hcomp_one : ∀ (i j : Fin s) (x : CycMod q (a j)),
      comp 1 i j x = if h : i = j then castCycP rfl (congrArg a h.symm) x else 0 := by
    intro i j x
    change (DirectSum.lof F2X (Fin s) (fun k => CycMod q (a k)) j x) i = _
    rw [DirectSum.lof_eq_of]
    by_cases h : i = j
    · subst h; rw [DirectSum.of_eq_same, dif_pos rfl, castCycP_refl]
    · rw [DirectSum.of_eq_of_ne (β := fun k => CycMod q (a k)) j i x h, dif_neg h]
  have hb_pos : ∀ b : A, 1 ≤ b.1 := fun ⟨b, hb⟩ => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb; exact ha i
  let Φ : (E →ₗ[F2X] E) →+* Cod :=
    { toFun := fun f b i j =>
        prj b.1 (hb_pos b) (castCycP rfl i.2 (comp f i.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))))
      map_one' := by
        funext b i j; simp only [hcomp_one]
        by_cases h : i = j
        · subst h; rw [dif_pos rfl, castCycP_mk, castCycP_mk, castCycP_mk]
          exact (map_one (prj b.1 (hb_pos b))).trans (by change (1 : Fq) = (1 : Matrix (Blk b) (Blk b) Fq) i i; simp)
        · have hv : i.1 ≠ j.1 := fun he => h (Subtype.ext he)
          rw [dif_neg hv, map_zero, map_zero]
          exact (Matrix.one_apply_ne h).symm
      map_mul' := fun f g => by
        funext b i j
        change prj b.1 (hb_pos b) (castCycP rfl i.2 (comp (f * g) i.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X))))) =
          ∑ k : Blk b, prj b.1 (hb_pos b) (castCycP rfl i.2 (comp f i.1 k.1 (castCycP rfl k.2.symm (Ideal.Quotient.mk _ (1 : F2X))))) *
            prj b.1 (hb_pos b) (castCycP rfl k.2 (comp g k.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))))
        rw [hcomp_mul, map_sum, map_sum]
        have hdrop : ∑ k : Fin s, prj b.1 (hb_pos b)
            (castCycP rfl i.2 (comp f i.1 k (comp g k j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))))) =
            ∑ k : Blk b, prj b.1 (hb_pos b)
            (castCycP rfl i.2 (comp f i.1 k.1 (comp g k.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))))) := by
          symm
          trans (∑ k ∈ Finset.univ.filter (fun k : Fin s => a k = b.1),
            prj b.1 (hb_pos b)
              (castCycP rfl i.2 (comp f i.1 k (comp g k j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))))))
          · refine Finset.sum_bij (fun k _ => k.1)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
              (fun _ _ _ _ he => Subtype.ext he)
              (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          have hne : a k ≠ b.1 := by simpa using hk
          by_cases hlt : a k < b.1
          · obtain ⟨z, hz⟩ := hhom_dvd i.1 k (comp f i.1 k) 0
              (comp g k j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))) ⟨_, (one_smul _ _).symm⟩
            have hge1 : 1 ≤ a i.1 - a k := by have := i.2; omega
            rw [zero_add] at hz
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge1
            rw [hz, hd, pow_add, pow_one, mul_smul, map_smul, hprj_smul b.1 (hb_pos b),
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), zero_mul]
          · have hgt : b.1 < a k := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
            obtain ⟨z, hz⟩ := hhom_dvd k j.1 (comp g k j.1) 0
              (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X))) ⟨_, (one_smul _ _).symm⟩
            have hge1 : 1 ≤ a k - a j.1 := by have := j.2; omega
            rw [zero_add] at hz
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge1
            rw [hz, hd, pow_add, pow_one, mul_smul, map_smul, map_smul, hprj_smul b.1 (hb_pos b),
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), zero_mul]
        rw [hdrop]
        refine Finset.sum_congr rfl fun k _ => ?_
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
          (castCycP rfl k.2 (comp g k.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))))
        have hg_eq : comp g k.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X))) =
            r • castCycP rfl k.2.symm (Ideal.Quotient.mk _ (1 : F2X)) := by
          apply (castCycP rfl k.2).injective
          rw [← hr, map_smul, castCycP_trans, castCycP_refl]
          change Ideal.Quotient.mk _ r = Ideal.Quotient.mk _ (r * (1 : F2X)); rw [mul_one]
        rw [hg_eq, map_smul, map_smul, hprj_smul b.1 (hb_pos b), mul_comm]; congr 1
        rw [map_smul, castCycP_trans, castCycP_refl, hprj_smul b.1 (hb_pos b), show prj b.1 (hb_pos b) (Ideal.Quotient.mk _ (1 : F2X)) = 1 from map_one _, mul_one]
      map_zero' := by funext b i j; simp only [comp, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, Pi.zero_apply, Matrix.zero_apply]; rfl
      map_add' := fun f g => by
        funext b i j
        change prj b.1 (hb_pos b) (castCycP rfl i.2 (comp f i.1 j.1 _ + comp g i.1 j.1 _)) = _
        rw [map_add, map_add]; rfl }
  -- Surjectivity of Φ
  have hsurj : Function.Surjective Φ := by
    intro M
    let lift (b : A) (i j : Blk b) : F2X := (Ideal.Quotient.mk_surjective (M b i j)).choose
    have hlift : ∀ b i j, Ideal.Quotient.mk (Ideal.span ({q} : Set F2X)) (lift b i j) = M b i j :=
      fun b i j => (Ideal.Quotient.mk_surjective (M b i j)).choose_spec
    let mkEnd : E →ₗ[F2X] E :=
      DirectSum.toModule F2X (Fin s) E fun j =>
        ∑ i : Fin s, if hij : a i = a j then
          (DirectSum.lof F2X (Fin s) (fun k => CycMod q (a k)) i).comp
            ((castCycP rfl hij.symm).toLinearMap.comp
              (LinearMap.lsmul F2X (CycMod q (a j))
                (lift ⟨a j, Finset.mem_image_of_mem a (Finset.mem_univ j)⟩ ⟨i, hij⟩ ⟨j, rfl⟩)))
        else 0
    refine ⟨mkEnd, ?_⟩
    funext b i j
    have hci : comp mkEnd i.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X))) =
        castCycP rfl i.2.symm (lift b i j • Ideal.Quotient.mk _ (1 : F2X)) := by
      dsimp only [comp, mkEnd]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.sum_apply]
      change (∑ k : Fin s, (if hkj : a k = a j.1 then (DirectSum.lof F2X (Fin s) (fun l => CycMod q (a l)) k).comp ((castCycP rfl hkj.symm).toLinearMap.comp (LinearMap.lsmul F2X (CycMod q (a j.1)) (lift ⟨a j.1, Finset.mem_image_of_mem a (Finset.mem_univ j.1)⟩ ⟨k, hkj⟩ ⟨j.1, rfl⟩))) else (0 : CycMod q (a j.1) →ₗ[F2X] E)) (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X)))) i.1 = _
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i.1]
      · have hij : a i.1 = a j.1 := i.2.trans j.2.symm
        rw [dif_pos hij, LinearMap.comp_apply, LinearMap.comp_apply,
          DirectSum.lof_eq_of, DirectSum.of_eq_same,
          LinearEquiv.coe_toLinearMap, LinearMap.lsmul_apply, castCycP_mk]
        change castCycP rfl hij.symm (Ideal.Quotient.mk _ (_ * 1)) = castCycP rfl i.2.symm (Ideal.Quotient.mk _ (_ * 1))
        rw [castCycP_mk, castCycP_mk, mul_one, mul_one]
        have hlift_eq : ∀ (b₁ b₂ : A) (hb : b₁ = b₂) (i₁ : Blk b₁) (i₂ : Blk b₂) (j₁ : Blk b₁) (j₂ : Blk b₂),
            i₁.1 = i₂.1 → j₁.1 = j₂.1 → lift b₁ i₁ j₁ = lift b₂ i₂ j₂ := by
          intro b₁ b₂ hb; subst hb; intro i₁ i₂ j₁ j₂ hi hj
          have h1 : i₁ = i₂ := Subtype.ext hi
          have h2 : j₁ = j₂ := Subtype.ext hj
          rw [h1, h2]
        exact congrArg (fun u => Ideal.Quotient.mk (Ideal.span ({q ^ a i.1} : Set F2X)) u)
          (hlift_eq ⟨a j.1, Finset.mem_image_of_mem a (Finset.mem_univ j.1)⟩ b (Subtype.ext j.2) ⟨i.1, hij⟩ i ⟨j.1, rfl⟩ j rfl rfl)
      · intro k _ hk
        split_ifs with hkj
        · rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne k i.1 _ hk.symm]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ i.1) hm
    change prj b.1 (hb_pos b) (castCycP rfl i.2 (comp mkEnd i.1 j.1 (castCycP rfl j.2.symm (Ideal.Quotient.mk _ (1 : F2X))))) = M b i j
    rw [hci, castCycP_trans, castCycP_refl]
    change Ideal.Quotient.mk _ (lift b i j * 1) = M b i j
    rw [mul_one, hlift]
  -- Every h ∈ ker Φ is nilpotent
  have hker_nil : ∀ h : E →ₗ[F2X] E, Φ h = 0 → IsNilpotent h := by
    intro h hh
    let B : ℕ := Finset.univ.sup a + 1
    have ha_lt : ∀ i : Fin s, a i < B := fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_univ i))
    have hstep_val : ∀ (i j : Fin s) (e : ℕ) (x : CycMod q (a j)),
        (∃ y, x = q ^ e • y) →
        ∃ (e' : ℕ) (z : CycMod q (a i)),
          2 * (e' : ℤ) ≥ 2 * (e : ℤ) + 1 + (a i : ℤ) - (a j : ℤ) ∧
          comp h i j x = q ^ e' • z := by
      intro i j e x hx
      by_cases hij : a i = a j
      · let b : A := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
        have h0 := congrFun (congrFun (congrFun hh b) ⟨i, rfl⟩) ⟨j, hij.symm⟩
        change prj b.1 (hb_pos b) (castCycP rfl rfl (comp h i j (castCycP rfl hij (Ideal.Quotient.mk _ (1 : F2X))))) = 0 at h0
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
          (comp h i j (castCycP rfl hij (Ideal.Quotient.mk _ (1 : F2X))))
        have hdvd : q ∣ r := by
          rw [← hr, castCycP_refl] at h0
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        obtain ⟨u, hu⟩ := hdvd
        obtain ⟨y, rfl⟩ := hx; obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨e + 1, Ideal.Quotient.mk _ (t * u), by omega, ?_⟩
        rw [map_smul, ← ht]
        have heq1 : Ideal.Quotient.mk (Ideal.span ({q ^ a j} : Set F2X)) t =
            t • castCycP rfl hij (Ideal.Quotient.mk _ (1 : F2X)) := by
          rw [castCycP_mk]; change Ideal.Quotient.mk _ t = Ideal.Quotient.mk _ (t * 1); rw [mul_one]
        rw [heq1, map_smul, ← hr, hu]
        change Ideal.Quotient.mk _ (q ^ e * (t * (q * u))) =
          Ideal.Quotient.mk _ (q ^ (e + 1) * (t * u))
        rw [pow_succ]; congr 1; ring
      · obtain ⟨z, hz⟩ := hhom_dvd i j (comp h i j) e x hx
        refine ⟨e + (a i - a j), z, ?_, hz⟩
        omega
    have hind : ∀ (k : ℕ) (i j : Fin s) (x : CycMod q (a j)),
        ∃ (z : CycMod q (a i)),
          comp (h ^ k) i j x = q ^ (((k : ℤ) + (a i : ℤ) - (a j : ℤ) + 1) / 2).toNat • z := by
      intro k
      induction k with
      | zero =>
        intro i j x
        rw [pow_zero, hcomp_one]
        by_cases hij : i = j
        · subst hij; refine ⟨x, by simp only [show ((0 : ℕ) : ℤ) + (a i : ℤ) - (a i : ℤ) + 1 = 1 by omega]; simp [castCycP_refl]⟩
        · refine ⟨0, by simp [hij]⟩
      | succ k ih =>
        intro i j x
        rw [pow_succ', hcomp_mul]
        let eTgt : ℕ := ((((k + 1 : ℕ) : ℤ) + (a i : ℤ) - (a j : ℤ) + 1) / 2).toNat
        have hterm : ∀ l : Fin s, ∃ z : CycMod q (a i),
            comp h i l (comp (h ^ k) l j x) = q ^ eTgt • z := by
          intro l
          obtain ⟨y, hy⟩ := ih l j x
          let e₁ : ℕ := (((k : ℤ) + (a l : ℤ) - (a j : ℤ) + 1) / 2).toNat
          obtain ⟨e', z', he', hz'⟩ := hstep_val i l e₁ _ ⟨y, hy⟩
          have hge : eTgt ≤ e' := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
          refine ⟨q ^ d • z', ?_⟩
          rw [hz', hd, pow_add, mul_smul]
        choose z hz using hterm
        refine ⟨∑ l : Fin s, z l, ?_⟩
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => hz l
    refine ⟨3 * B, ?_⟩
    apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro x
    ext i
    change comp (h ^ (3 * B)) i j x = 0
    obtain ⟨z, hz⟩ := hind (3 * B) i j x
    rw [hz]
    have hge : a i ≤ ((((3 * B : ℕ) : ℤ) + (a i : ℤ) - (a j : ℤ) + 1) / 2).toNat := by
      have := ha_lt i; have := ha_lt j; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, pow_add, mul_smul]
    obtain ⟨r, hr_eq⟩ := Ideal.Quotient.mk_surjective (q ^ d • z)
    rw [← hr_eq]
    change Ideal.Quotient.mk _ (q ^ a i * r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)
  -- Helper: Φ preserves subtraction without AddCommGroup diamond
  have hΦ_sub : ∀ x y : E →ₗ[F2X] E, Φ (x - y) = Φ x - Φ y := fun x y => by
    have hneg : Φ (-y) = -Φ y := eq_neg_of_add_eq_zero_left (by rw [← map_add, neg_add_cancel, map_zero])
    rw [sub_eq_add_neg, map_add, hneg, ← sub_eq_add_neg]
  -- Unit iff Φ-image is unit
  have hisUnit_iff' : ∀ f : E →ₗ[F2X] E, IsUnit f ↔ IsUnit (Φ f) := by
    intro f; constructor
    · exact fun hf => hf.map Φ
    · intro huf
      obtain ⟨u, hu⟩ := huf
      obtain ⟨g, hg⟩ := hsurj (u⁻¹ : Codˣ)
      let d1 : E →ₗ[F2X] E := LinearMap.id - g.comp f
      let d2 : E →ₗ[F2X] E := LinearMap.id - f.comp g
      have h1 : Φ d1 = 0 := by
        show Φ (LinearMap.id - g.comp f) = 0
        rw [hΦ_sub, show (LinearMap.id : E →ₗ[F2X] E) = 1 from rfl,
          show g.comp f = g * f from rfl, map_one, map_mul, hg, ← hu]; simp
      have h2 : Φ d2 = 0 := by
        show Φ (LinearMap.id - f.comp g) = 0
        rw [hΦ_sub, show (LinearMap.id : E →ₗ[F2X] E) = 1 from rfl,
          show f.comp g = f * g from rfl, map_one, map_mul, hg, ← hu]; simp
      have hv1u : IsUnit (g * f) := by
        have := (hker_nil d1 h1).isUnit_one_sub
        have he : (1 : E →ₗ[F2X] E) - d1 = g * f := by
          apply LinearMap.ext; intro x; change x - (x - g (f x)) = g (f x); abel
        rwa [he] at this
      have hv2u : IsUnit (f * g) := by
        have := (hker_nil d2 h2).isUnit_one_sub
        have he : (1 : E →ₗ[F2X] E) - d2 = f * g := by
          apply LinearMap.ext; intro x; change x - (x - f (g x)) = f (g x); abel
        rwa [he] at this
      obtain ⟨v₁, hv₁⟩ := hv1u
      obtain ⟨v₂, hv₂⟩ := hv2u
      have hl : (((v₁⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E) * g) * f = 1 := by
        rw [mul_assoc, ← hv₁]; simp
      have hr : f * (g * ((v₂⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E)) = 1 := by
        rw [← mul_assoc, ← hv₂]; simp
      have heq_inv : ((v₁⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E) * g =
          g * ((v₂⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E) := by
        calc _ = (((v₁⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E) * g) * (f * (g * ((v₂⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E))) := by rw [hr, mul_one]
          _ = ((((v₁⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E) * g) * f) * (g * ((v₂⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E)) := by simp only [mul_assoc]
          _ = g * ((v₂⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E) := by rw [hl, one_mul]
      exact ⟨⟨f, ((v₁⁻¹ : (E →ₗ[F2X] E)ˣ) : E →ₗ[F2X] E) * g, by rw [heq_inv, hr], hl⟩, rfl⟩
  -- Count fibers of surjective additive hom Φ without AddMonoidHom.ker diamond!
  let KerΦ := {f : E →ₗ[F2X] E // Φ f = 0}
  have hfib_card : ∀ y : Cod, (Finset.univ.filter (fun f : E →ₗ[F2X] E => Φ f = y)).card =
      Fintype.card KerΦ := by
    intro y; obtain ⟨f₀, hf₀⟩ := hsurj y
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf => ⟨f - f₀, by
      rw [hΦ_sub, (Finset.mem_filter.mp hf).2, hf₀, sub_self]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun ⟨d, hd⟩ _ => ⟨d + f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, hd, hf₀, zero_add]⟩, Subtype.ext (add_sub_cancel_right d f₀)⟩)
  have hcard_E : Fintype.card (E →ₗ[F2X] E) = Fintype.card KerΦ * Fintype.card Cod := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (E →ₗ[F2X] E)))
      (t := (Finset.univ : Finset Cod)) (f := Φ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, hfib_card, Finset.sum_const, smul_eq_mul] at this
    rw [this, mul_comm]
  have hcard_U : Fintype.card (E →ₗ[F2X] E)ˣ = Fintype.card KerΦ * Fintype.card Codˣ := by
    have heq1 : Fintype.card (E →ₗ[F2X] E)ˣ =
        (Finset.univ.filter (fun f : E →ₗ[F2X] E => IsUnit f)).card := by
      have hc := Fintype.card_congr (Equiv.ofBijective (fun u : (E →ₗ[F2X] E)ˣ =>
          (⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩ :
            {f : E →ₗ[F2X] E // f ∈ Finset.univ.filter (fun f => IsUnit f)}))
        ⟨fun _ _ h => Units.ext (congrArg Subtype.val h), fun ⟨f, hf⟩ =>
          ⟨(Finset.mem_filter.mp hf).2.unit, Subtype.ext rfl⟩⟩)
      simpa [Fintype.card_subtype] using hc
    have hfilt : (Finset.univ.filter (fun f : E →ₗ[F2X] E => IsUnit f)) =
        (Finset.univ.filter (fun f => Φ f ∈ Finset.univ.filter (fun y : Cod => IsUnit y))) := by
      ext f; simp [hisUnit_iff']
    rw [heq1, hfilt, Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter (fun f : E →ₗ[F2X] E => Φ f ∈ Finset.univ.filter (fun y : Cod => IsUnit y)))
      (f := Φ) (t := Finset.univ.filter (fun y : Cod => IsUnit y))
      (fun f hf => (Finset.mem_filter.mp hf).2)]
    have hfib_u : ∀ y ∈ Finset.univ.filter (fun y : Cod => IsUnit y),
        ((Finset.univ.filter (fun f : E →ₗ[F2X] E => Φ f ∈ Finset.univ.filter (fun y : Cod => IsUnit y))).filter (fun f => Φ f = y)).card =
        Fintype.card KerΦ := fun y hy => by
      have he : ((Finset.univ.filter (fun f : E →ₗ[F2X] E => Φ f ∈ Finset.univ.filter (fun y : Cod => IsUnit y))).filter (fun f => Φ f = y)) =
          Finset.univ.filter (fun f : E →ₗ[F2X] E => Φ f = y) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (Finset.mem_filter.mp hy).2, h⟩⟩
      rw [he, hfib_card]
    rw [Finset.sum_congr rfl hfib_u]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    haveI : Finite {y : Cod // IsUnit y} := Subtype.finite
    letI : Fintype {y : Cod // IsUnit y} := Fintype.ofFinite _
    have hc : Fintype.card Codˣ = Fintype.card {y : Cod // IsUnit y} :=
      Fintype.card_congr (Equiv.ofBijective (fun u : Codˣ => ⟨u.val, u.isUnit⟩)
        ⟨fun _ _ h => Units.ext (congrArg Subtype.val h), fun ⟨y, hy⟩ => ⟨hy.unit, Subtype.ext rfl⟩⟩)
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])).trans hc.symm
  have hcod_bound : Fintype.card Cod ≤ 2 ^ s * Fintype.card Codˣ := by
    have h1 : Fintype.card Cod = ∏ b : A, Fintype.card (Matrix (Blk b) (Blk b) Fq) :=
      Fintype.card_pi
    have h2 : Fintype.card Codˣ = ∏ b : A, Nat.card (Matrix.GeneralLinearGroup (Fin (Fintype.card (Blk b))) Fq) := by
      let eU : Codˣ ≃ ∀ b : A, (Matrix (Blk b) (Blk b) Fq)ˣ := MulEquiv.piUnits.toEquiv
      rw [Fintype.card_congr eU, Fintype.card_pi]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [Nat.card_eq_fintype_card]
      let eb : Blk b ≃ Fin (Fintype.card (Blk b)) := Fintype.equivFin (Blk b)
      exact Fintype.card_congr (Units.mapEquiv (Matrix.reindexAlgEquiv Fq Fq eb).toRingEquiv.toMulEquiv).toEquiv
    have hs_eq : s = ∑ b : A, Fintype.card (Blk b) := by
      symm
      calc ∑ b : A, Fintype.card (Blk b)
          = Fintype.card (Σ b : A, Blk b) := (Fintype.card_sigma).symm
        _ = Fintype.card (Fin s) := Fintype.card_congr
            { toFun := fun ⟨_, i⟩ => i.1
              invFun := fun i => ⟨⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩, ⟨i, rfl⟩⟩
              left_inv := fun ⟨⟨b, hb⟩, ⟨i, hi⟩⟩ => by dsimp at hi; subst hi; rfl
              right_inv := fun _ => rfl }
        _ = s := Fintype.card_fin s
    rw [h1, h2]
    have h2p : (2 : ℕ) ^ s = ∏ b : A, 2 ^ Fintype.card (Blk b) := by rw [Finset.prod_pow_eq_pow_sum, ← hs_eq]
    rw [h2p, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun b _ => ?_
    let eb : Blk b ≃ Fin (Fintype.card (Blk b)) := Fintype.equivFin (Blk b)
    have hmeq : Fintype.card (Matrix (Blk b) (Blk b) Fq) =
        Fintype.card (Matrix (Fin (Fintype.card (Blk b))) (Fin (Fintype.card (Blk b))) Fq) :=
      Fintype.card_congr (Matrix.reindexAlgEquiv Fq Fq eb).toEquiv
    rw [hmeq]
    exact card_GL_ge_half_pow (Fintype.card (Blk b))
  rw [hcard_E, hcard_U]
  calc Fintype.card KerΦ * Fintype.card Cod
      ≤ Fintype.card KerΦ * (2 ^ s * Fintype.card Codˣ) :=
        Nat.mul_le_mul_left _ hcod_bound
    _ = 2 ^ s * (Fintype.card KerΦ * Fintype.card Codˣ) := by ring

private lemma multi_prime_gl_lower {r : ℕ} (p : Fin r → F2X) (hp : ∀ i, Irreducible (p i))
    (a : Fin r → ℕ) (ha : ∀ i, 1 ≤ a i) :
    let D := ⨁ i : Fin r, CycMod (p i) (a i)
    Nat.card (D →ₗ[F2X] D) ≤ 2 ^ r * Nat.card (D →ₗ[F2X] D)ˣ := by
  classical
  intro D
  haveI : ∀ i : Fin r, Module.Finite F2 (CycMod (p i) (a i)) := fun i =>
    Module.finite_of_finrank_pos (by rw [finrank_quot_poly_pow]; exact Nat.mul_pos (poly_f2_deg_pos_of_irred (hp i)) (ha i))
  haveI : Module.Finite F2 D := Module.Finite.equiv (DirectSum.linearEquivFunOnFintype F2 (Fin r) (fun i => CycMod (p i) (a i))).symm
  haveI : Finite (D →ₗ[F2X] D) := by
    haveI : Finite D := Module.finite_of_finite F2
    exact Finite.of_injective (fun f : D →ₗ[F2X] D => (f : D → D)) DFunLike.coe_injective
  haveI : Fintype (D →ₗ[F2X] D) := Fintype.ofFinite _
  haveI : Fintype (D →ₗ[F2X] D)ˣ := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let P := Finset.univ.image p
  let Idx (q : P) := {i : Fin r // p i = q.1}
  let E (q : P) := ⨁ i : Idx q, CycMod q.1 (a i.1)
  have hhom_zero : ∀ i j : Fin r, p i ≠ p j →
      ∀ f : CycMod (p j) (a j) →ₗ[F2X] CycMod (p i) (a i), f = 0 := by
    intro i j hne f
    have hfr := poly_hom_finrank (p j) (p i) (hp j) (hp i) (a j) (a i)
    rw [if_neg hne.symm] at hfr
    haveI : Subsingleton (CycMod (p j) (a j) →ₗ[F2X] CycMod (p i) (a i)) :=
      Module.finrank_zero_iff.mp hfr
    exact Subsingleton.elim f 0
  have hD_eq : Nonempty (D ≃ₗ[F2X] ∀ q : P, E q) := by
    let fwd : D →ₗ[F2X] ∀ q : P, E q :=
      DirectSum.toModule F2X (Fin r) (∀ q : P, E q) fun i =>
        { toFun := fun x q =>
            if h : p i = q.1 then
              DirectSum.lof F2X (Idx q) (fun j => CycMod q.1 (a j.1)) ⟨i, h⟩ (castCycP h rfl x)
            else 0
          map_add' := fun x₁ x₂ => by
            funext q; by_cases h : p i = q.1
            · simp only [dif_pos h, Pi.add_apply, map_add]
            · simp [h]
          map_smul' := fun c x => by
            funext q; by_cases h : p i = q.1
            · simp only [dif_pos h, Pi.smul_apply, RingHom.id_apply, map_smul]
            · simp [h] }
    let bwdQ (q : P) : E q →ₗ[F2X] D :=
      DirectSum.toModule F2X (Idx q) D fun j =>
        (DirectSum.lof F2X (Fin r) (fun i => CycMod (p i) (a i)) j.1).comp
          (castCycP j.2.symm rfl).toLinearMap
    have hbwdQ_apply : ∀ (q : P) (x : E q),
        bwdQ q x = ∑ l : Idx q, DirectSum.lof F2X (Fin r) (fun i => CycMod (p i) (a i)) l.1 (castCycP l.2.symm rfl (x l)) := by
      intro q x
      have hx : x = ∑ l : Idx q, DirectSum.lof F2X (Idx q) (fun k => CycMod q.1 (a k.1)) l (x l) := by
        ext k; rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single k]
        · rw [DirectSum.lof_eq_of]; exact (DirectSum.of_eq_same (β := fun t => CycMod q.1 (a t.1)) k (x k)).symm
        · intro l _ hl; rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne (β := fun t => CycMod q.1 (a t.1)) l k (x l) hl.symm
        · intro hm; exact absurd (Finset.mem_univ k) hm
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [bwdQ]; rw [DirectSum.toModule_lof]; rfl
    let bwd : (∀ q : P, E q) →ₗ[F2X] D :=
      ∑ q : P, (bwdQ q).comp (LinearMap.proj q)
    refine ⟨LinearEquiv.ofLinear fwd bwd ?_ ?_⟩
    · apply LinearMap.ext; intro g; funext q; ext ⟨j, hj⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.sum_apply,
        LinearMap.proj_apply, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single q]
      · rw [hbwdQ_apply q (g q), map_sum, Finset.sum_apply, DFinsupp.finsetSum_apply,
            Finset.sum_eq_single ⟨j, hj⟩]
        · dsimp only [fwd]; rw [DirectSum.toModule_lof]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_pos hj, DirectSum.lof_eq_of, DirectSum.of_eq_same, castCycP_trans, castCycP_refl]
        · intro l _ hl
          dsimp only [fwd]; rw [DirectSum.toModule_lof]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_pos l.2, DirectSum.lof_eq_of]
          exact DirectSum.of_eq_of_ne l ⟨j, hj⟩ _ hl.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro q' _ hq'
        rw [hbwdQ_apply q' (g q'), map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hne : p l.1 ≠ q.1 := by rw [l.2]; exact fun he => hq' (Subtype.ext he)
        dsimp only [fwd]; rw [DirectSum.toModule_lof]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_neg hne]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    · apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.sum_apply,
        LinearMap.proj_apply, fwd, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
      let qi : P := ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
      rw [Finset.sum_eq_single qi]
      · dsimp only [qi, bwdQ]; rw [dif_pos rfl, DirectSum.toModule_lof]
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; exact congrArg _ (castCycP_refl rfl rfl x)
      · intro q' _ hq'
        have hne : p i ≠ q'.1 := fun he => hq' (Subtype.ext he.symm)
        simp only [dif_neg hne, map_zero]
      · intro hm; exact absurd (Finset.mem_univ qi) hm
  obtain ⟨eD⟩ := hD_eq
  -- RingEquiv (D →ₗ[F2X] D) ≃+* ∏ q : P, (E q →ₗ[F2X] E q)
  have hring : Nonempty ((D →ₗ[F2X] D) ≃+* ∀ q : P, E q →ₗ[F2X] E q) := by
    let conj : (D →ₗ[F2X] D) ≃+* ((∀ q : P, E q) →ₗ[F2X] (∀ q : P, E q)) :=
      { toFun := fun f => eD.toLinearMap.comp (f.comp eD.symm.toLinearMap)
        invFun := fun g => eD.symm.toLinearMap.comp (g.comp eD.toLinearMap)
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp
        map_mul' := fun f g => by ext x; simp
        map_add' := fun f g => by ext x; simp }
    let incl (q : P) : E q →ₗ[F2X] ∀ q' : P, E q' :=
      { toFun := fun x q' => if h : q' = q then h ▸ x else 0
        map_add' := fun _ _ => by funext q'; by_cases h : q' = q <;> [subst h; simp [h]]; simp
        map_smul' := fun _ _ => by funext q'; by_cases h : q' = q <;> [subst h; simp [h]]; simp }
    have hoff : ∀ (g : (∀ q : P, E q) →ₗ[F2X] (∀ q : P, E q)) (q₁ q₂ : P),
        q₁ ≠ q₂ → ∀ x : E q₂, g (incl q₂ x) q₁ = 0 := by
      intro g q₁ q₂ hne x
      ext i₁
      have hx : x = ∑ l : Idx q₂, DirectSum.lof F2X (Idx q₂) (fun k => CycMod q₂.1 (a k.1)) l (x l) := by
        ext k; rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single k]
        · rw [DirectSum.lof_eq_of]; exact (DirectSum.of_eq_same (β := fun t => CycMod q₂.1 (a t.1)) k (x k)).symm
        · intro l _ hl; rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne (β := fun t => CycMod q₂.1 (a t.1)) l k (x l) hl.symm
        · intro hm; exact absurd (Finset.mem_univ k) hm
      have hinc : incl q₂ x = ∑ i₂ : Idx q₂, incl q₂ (DirectSum.lof F2X (Idx q₂) (fun k => CycMod q₂.1 (a k.1)) i₂ (x i₂)) := by
        conv_lhs => rw [hx]
        rw [map_sum]
      rw [hinc, map_sum, Finset.sum_apply, DFinsupp.finset_sum_apply]
      refine Finset.sum_eq_zero fun i₂ _ => ?_
      let hmap : CycMod q₂.1 (a i₂.1) →ₗ[F2X] CycMod q₁.1 (a i₁.1) :=
        { toFun := fun y => g (incl q₂ (DirectSum.lof F2X (Idx q₂) (fun k => CycMod q₂.1 (a k.1)) i₂ y)) q₁ i₁
          map_add' := fun _ _ => by simp only [map_add, Pi.add_apply]; rfl
          map_smul' := fun _ _ => by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]; rfl }
      have hq2i : Irreducible q₂.1 := i₂.2 ▸ hp i₂.1
      have hq1i : Irreducible q₁.1 := i₁.2 ▸ hp i₁.1
      have hfr := poly_hom_finrank q₂.1 q₁.1 hq2i hq1i (a i₂.1) (a i₁.1)
      have hqne : q₂.1 ≠ q₁.1 := fun he => hne (Subtype.ext he.symm)
      rw [if_neg hqne] at hfr
      haveI : Module.Finite F2 (CycMod q₂.1 (a i₂.1)) :=
        Module.finite_of_finrank_pos (by rw [finrank_quot_poly_pow]; exact Nat.mul_pos (poly_f2_deg_pos_of_irred hq2i) (ha i₂.1))
      haveI : Module.Finite F2 (CycMod q₁.1 (a i₁.1)) :=
        Module.finite_of_finrank_pos (by rw [finrank_quot_poly_pow]; exact Nat.mul_pos (poly_f2_deg_pos_of_irred hq1i) (ha i₁.1))
      haveI : Module.Finite F2 (CycMod q₂.1 (a i₂.1) →ₗ[F2X] CycMod q₁.1 (a i₁.1)) := by
        haveI : Finite (CycMod q₂.1 (a i₂.1)) := Module.finite_of_finite F2
        haveI : Finite (CycMod q₁.1 (a i₁.1)) := Module.finite_of_finite F2
        haveI : Finite (CycMod q₂.1 (a i₂.1) →ₗ[F2X] CycMod q₁.1 (a i₁.1)) :=
          Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
        exact Module.Finite.of_finite
      haveI : Subsingleton (CycMod q₂.1 (a i₂.1) →ₗ[F2X] CycMod q₁.1 (a i₁.1)) :=
        Module.finrank_zero_iff.mp hfr
      have hz : hmap = 0 := Subsingleton.elim _ _
      exact congrArg (fun f => f (x i₂)) hz
    let split : ((∀ q : P, E q) →ₗ[F2X] (∀ q : P, E q)) ≃+* ∀ q : P, E q →ₗ[F2X] E q :=
      { toFun := fun g q => (LinearMap.proj q).comp (g.comp (incl q))
        invFun := fun f =>
          { toFun := fun v q => f q (v q)
            map_add' := fun _ _ => by funext q; simp
            map_smul' := fun _ _ => by funext q; simp }
        left_inv := fun g => by
          apply LinearMap.ext; intro v; funext q
          have hv : v = ∑ q' : P, incl q' (v q') := by
            funext q''; simp [Finset.sum_apply, incl]
          conv_rhs => rw [hv, map_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single q]
          · rfl
          · intro q' _ hq'; exact hoff g q q' hq'.symm (v q')
          · intro hm; exact absurd (Finset.mem_univ q) hm
        right_inv := fun f => by funext q; ext x; simp [incl]
        map_add' := fun _ _ => by funext q; ext x; simp
        map_mul' := fun g₁ g₂ => by
          funext q; apply LinearMap.ext; intro x
          have hv : g₂ (incl q x) = ∑ q' : P, incl q' (g₂ (incl q x) q') := by
            funext q''; simp [Finset.sum_apply, incl]
          change g₁ (g₂ (incl q x)) q = g₁ (incl q (g₂ (incl q x) q)) q
          conv_lhs => rw [hv]
          rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q]
          · intro q' _ hq'; exact hoff g₁ q q' hq'.symm _
          · intro hm; exact absurd (Finset.mem_univ q) hm }
    exact ⟨conj.trans split⟩
  obtain ⟨eR⟩ := hring
  haveI : ∀ q : P, ∀ j : Idx q, Module.Finite F2 (CycMod q.1 (a j.1)) := fun q j =>
    Module.finite_of_finrank_pos (by
      rw [finrank_quot_poly_pow, show q.1.natDegree = (p j.1).natDegree from congrArg Polynomial.natDegree j.2.symm]
      exact Nat.mul_pos (poly_f2_deg_pos_of_irred (hp j.1)) (ha j.1))
  haveI : ∀ q : P, Module.Finite F2 (E q) := fun q =>
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype F2 (Idx q) (fun j => CycMod q.1 (a j.1))).symm
  haveI : ∀ q : P, Finite (E q →ₗ[F2X] E q) := fun q => by
    haveI : Finite (E q) := Module.finite_of_finite F2
    exact Finite.of_injective (fun f : E q →ₗ[F2X] E q => (f : E q → E q)) DFunLike.coe_injective
  haveI : ∀ q : P, Fintype (E q →ₗ[F2X] E q) := fun _ => Fintype.ofFinite _
  haveI : ∀ q : P, Fintype (E q →ₗ[F2X] E q)ˣ := fun _ => Fintype.ofFinite _
  have hcard1 : Fintype.card (D →ₗ[F2X] D) = ∏ q : P, Fintype.card (E q →ₗ[F2X] E q) := by
    rw [Fintype.card_congr eR.toEquiv, Fintype.card_pi]
  have hcardU : Fintype.card (D →ₗ[F2X] D)ˣ = ∏ q : P, Fintype.card (E q →ₗ[F2X] E q)ˣ := by
    rw [Fintype.card_congr (Units.mapEquiv eR.toMulEquiv).toEquiv,
      Fintype.card_congr MulEquiv.piUnits.toEquiv, Fintype.card_pi]
  have hr_eq : r = ∑ q : P, Fintype.card (Idx q) := by
    symm
    calc ∑ q : P, Fintype.card (Idx q)
        = Fintype.card (Σ q : P, Idx q) := (Fintype.card_sigma).symm
      _ = Fintype.card (Fin r) := Fintype.card_congr
          { toFun := fun ⟨_, i⟩ => i.1
            invFun := fun i => ⟨⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩, ⟨i, rfl⟩⟩
            left_inv := fun ⟨⟨q, hq⟩, ⟨i, hi⟩⟩ => by dsimp at hi; subst hi; rfl
            right_inv := fun _ => rfl }
      _ = r := Fintype.card_fin r
  rw [hcard1, hcardU]
  have h2pow : (2 : ℕ) ^ r = ∏ q : P, 2 ^ Fintype.card (Idx q) := by
    rw [Finset.prod_pow_eq_pow_sum, ← hr_eq]
  rw [h2pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun q _ => ?_
  have hq_irr : Irreducible q.1 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp q.2; exact hi ▸ hp i
  let eqq : Idx q ≃ Fin (Fintype.card (Idx q)) := Fintype.equivFin (Idx q)
  let a' : Fin (Fintype.card (Idx q)) → ℕ := fun k => a (eqq.symm k).1
  let eE : E q ≃ₗ[F2X] ⨁ k : Fin (Fintype.card (Idx q)), CycMod q.1 (a' k) :=
    LinearEquiv.ofLinear
      (DirectSum.toModule F2X (Idx q) _ fun i =>
        (DirectSum.lof F2X (Fin (Fintype.card (Idx q))) (fun k => CycMod q.1 (a' k)) (eqq i)).comp
          (castCycP rfl (show a i.1 = a' (eqq i) by simp [a'])).toLinearMap)
      (DirectSum.toModule F2X (Fin (Fintype.card (Idx q))) _ fun k =>
        DirectSum.lof F2X (Idx q) (fun i => CycMod q.1 (a i.1)) (eqq.symm k))
      (by
        apply DirectSum.linearMap_ext; intro k; apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have heq_idx : eqq (eqq.symm k) = k := eqq.apply_symm_apply k
        rw [lof_castCycP (fun _ => q.1) a' heq_idx rfl (congrArg a' heq_idx), castCycP_trans, castCycP_refl])
      (by
        apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [DirectSum.toModule_lof]
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [DirectSum.toModule_lof]
        have heq_idx : eqq.symm (eqq i) = i := eqq.symm_apply_apply i
        rw [lof_castCycP (fun _ => q.1) (fun t => a t.1) heq_idx rfl (congrArg (fun t => a t.1) heq_idx),
            castCycP_trans, castCycP_refl])
  let FqE := ⨁ k : Fin (Fintype.card (Idx q)), CycMod q.1 (a' k)
  haveI : Fintype (FqE →ₗ[F2X] FqE) := Fintype.ofEquiv (E q →ₗ[F2X] E q)
    { toFun := fun f => eE.toLinearMap.comp (f.comp eE.symm.toLinearMap)
      invFun := fun g => eE.symm.toLinearMap.comp (g.comp eE.toLinearMap)
      left_inv := fun _ => by ext x; simp
      right_inv := fun _ => by ext x; simp }
  haveI : Fintype (FqE →ₗ[F2X] FqE)ˣ := Fintype.ofFinite _
  have hR_eq : Nonempty ((E q →ₗ[F2X] E q) ≃+* (FqE →ₗ[F2X] FqE)) :=
    ⟨{ toFun := fun f => eE.toLinearMap.comp (f.comp eE.symm.toLinearMap)
       invFun := fun g => eE.symm.toLinearMap.comp (g.comp eE.toLinearMap)
       left_inv := fun _ => by ext x; simp
       right_inv := fun _ => by ext x; simp
       map_mul' := fun _ _ => by ext x; simp
       map_add' := fun _ _ => by ext x; simp }⟩
  obtain ⟨eRq⟩ := hR_eq
  rw [Fintype.card_congr eRq.toEquiv, Fintype.card_congr (Units.mapEquiv eRq.toMulEquiv).toEquiv]
  simpa [Nat.card_eq_fintype_card] using single_prime_gl_lower q.1 hq_irr a' (fun k => ha _)

private lemma poly_f2_monic_of_irred {p : F2X} (hp : Irreducible p) : p.Monic := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  have h1 : ∀ c : F2, c ≠ 0 → c = 1 := by decide
  exact h1 _ hlc

private noncomputable instance instFintypeIrredLe (n : ℕ) :
    Fintype (Subtype fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) := by
  refine Fintype.ofInjective (fun p : Subtype (fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) =>
      (fun i : Fin (n + 1) => p.1.coeff i.val)) (fun p₁ p₂ heq => ?_)
  apply Subtype.ext; ext k
  by_cases hk : k < n + 1
  · exact congrFun heq ⟨k, hk⟩
  · have hgt : n < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p₁.2.2 hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p₂.2.2 hgt)]

private lemma poly_f2_irred_card_eq (n d : ℕ) :
    (Finset.univ.filter (fun p : Subtype (fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) =>
      p.1.natDegree = d)).card ≤ 2 ^ d := by
  let emb : Subtype (fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) → (Fin d → F2) :=
    fun p i => p.1.coeff i.val
  rw [show 2 ^ d = Fintype.card (Fin d → F2) by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin],
    ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
  have hd1 : p₁.1.natDegree = d := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
  have hd2 : p₂.1.natDegree = d := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
  have hm1 : p₁.1.Monic := poly_f2_monic_of_irred p₁.2.1
  have hm2 : p₂.1.Monic := poly_f2_monic_of_irred p₂.2.1
  apply Subtype.ext; ext k
  by_cases hk : k < d
  · exact congrFun heq ⟨k, hk⟩
  · by_cases hkd : k = d
    · subst hkd
      rw [show p₁.1.coeff k = p₁.1.leadingCoeff by rw [← hd1]; rfl, hm1.leadingCoeff,
          show p₂.1.coeff k = p₂.1.leadingCoeff by rw [← hd2]; rfl, hm2.leadingCoeff]
    · have hgt : d < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd1 ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hd2 ▸ hgt)]

/-- Finite bound on rational canonical types of size `n` over `ZMod 2`: `k_n ≤ 2 ^ (2 * n + 5)`. -/
private lemma card_rcf_types_le (n : ℕ) :
    let Types := Finset.univ.filter (fun f : (Subtype fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) × Fin n → Fin (n + 1) =>
      ∑ x, (f x).val * (x.1.1.natDegree * (x.2.val + 1)) = n)
    Types.card ≤ 2 ^ (2 * n + 5) := by
  classical
  intro Types
  let wt : (Subtype fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) × Fin n → ℕ :=
    fun x => x.1.1.natDegree * (x.2.val + 1)
  let r : (Subtype fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) × Fin n → ℝ :=
    fun x => ((4 : ℝ)⁻¹) ^ (wt x)
  have hwt_pos : ∀ x, 1 ≤ wt x := fun x =>
    Nat.mul_pos (poly_f2_deg_pos_of_irred x.1.2.1) (Nat.succ_pos _)
  have hr_nonneg : ∀ x, 0 ≤ r x := fun x => by positivity
  have hr_le : ∀ x, r x ≤ (4 : ℝ)⁻¹ := fun x => by
    calc r x = ((4 : ℝ)⁻¹) ^ (wt x) := rfl
      _ ≤ ((4 : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hwt_pos x)
      _ = (4 : ℝ)⁻¹ := pow_one _
  have hreal : (Types.card : ℝ) * ((4 : ℝ)⁻¹) ^ n ≤ 2 ^ 5 := by
    have h1 : (Types.card : ℝ) * ((4 : ℝ)⁻¹) ^ n =
        ∑ f ∈ Types, ∏ x, (r x) ^ (f x).val := by
      have hterm : ∀ f ∈ Types, ((4 : ℝ)⁻¹) ^ n = ∏ x, (r x) ^ (f x).val := fun f hf => by
        have hsum : ∑ x, (f x).val * wt x = n := (Finset.mem_filter.mp hf).2
        calc ((4 : ℝ)⁻¹) ^ n = ((4 : ℝ)⁻¹) ^ ∑ x, (f x).val * wt x := by rw [hsum]
          _ = ∏ x, ((4 : ℝ)⁻¹) ^ ((f x).val * wt x) := by rw [Finset.prod_pow_eq_pow_sum]
          _ = ∏ x, (r x) ^ (f x).val := Finset.prod_congr rfl fun x _ => by
              simp only [r, ← pow_mul, mul_comm]
      rw [← Finset.sum_congr rfl hterm]; simp
    have h2 : ∑ f ∈ Types, ∏ x, (r x) ^ (f x).val ≤
        ∑ f : _ → Fin (n + 1), ∏ x, (r x) ^ (f x).val :=
      Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun x _ => by positivity
    have h3 : (∑ f : _ → Fin (n + 1), ∏ x, (r x) ^ (f x).val) =
        ∏ x, ∑ t : Fin (n + 1), (r x) ^ t.val :=
      (Fintype.prod_sum (fun x (t : Fin (n + 1)) => (r x) ^ t.val)).symm
    have h4 : ∀ x, ∑ t : Fin (n + 1), (r x) ^ t.val ≤ Real.exp (2 * r x) := fun x => by
      have hgeom : (1 - r x) * ∑ t ∈ Finset.range (n + 1), (r x) ^ t = 1 - (r x) ^ (n + 1) := by
        have := geom_sum_mul_neg (r x) (n + 1); linarith
      have hsum_le : ∑ t : Fin (n + 1), (r x) ^ t.val ≤ (1 - r x)⁻¹ := by
        rw [Fin.sum_univ_eq_sum_range (fun t => (r x) ^ t)]
        have hpos : 0 < 1 - r x := by have := hr_le x; linarith
        have hnn : 0 ≤ (r x) ^ (n + 1) := by positivity
        calc ∑ t ∈ Finset.range (n + 1), (r x) ^ t
            = ((1 - r x) * ∑ t ∈ Finset.range (n + 1), (r x) ^ t) * (1 - r x)⁻¹ := by field_simp
          _ = (1 - (r x) ^ (n + 1)) * (1 - r x)⁻¹ := by rw [hgeom]
          _ ≤ 1 * (1 - r x)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = (1 - r x)⁻¹ := one_mul _
      have hinv : (1 - r x)⁻¹ ≤ 1 + 2 * r x := by
        have hpos : 0 < 1 - r x := by have := hr_le x; linarith
        rw [inv_le_comm₀ hpos (by have := hr_nonneg x; linarith)]
        have hpos2 : 0 < 1 + 2 * r x := by have := hr_nonneg x; linarith
        rw [inv_le_iff_one_le_mul₀ hpos2]
        have := hr_le x; have := hr_nonneg x
        nlinarith
      exact hsum_le.trans (hinv.trans (by linarith [Real.add_one_le_exp (2 * r x)]))
    have hsum_r : ∑ x, r x ≤ 3 / 2 := by
      have hpair : ∑ x, r x =
          ∑ p : Subtype (fun p : F2X => Irreducible p ∧ p.natDegree ≤ n),
            ∑ j : Fin n, ((4 : ℝ)⁻¹) ^ (p.1.natDegree * (j.val + 1)) :=
        Fintype.sum_prod_type _
      rw [hpair]
      have hinner : ∀ p : Subtype (fun p : F2X => Irreducible p ∧ p.natDegree ≤ n),
          ∑ j : Fin n, ((4 : ℝ)⁻¹) ^ (p.1.natDegree * (j.val + 1)) ≤
          (4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ p.1.natDegree := by
        intro p
        let s : ℝ := ((4 : ℝ)⁻¹) ^ p.1.natDegree
        have hs_le : s ≤ (4 : ℝ)⁻¹ :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (poly_f2_deg_pos_of_irred p.2.1)).trans_eq (pow_one _)
        have hs_nn : 0 ≤ s := by positivity
        have heq : ∑ j : Fin n, ((4 : ℝ)⁻¹) ^ (p.1.natDegree * (j.val + 1)) =
            s * ∑ j ∈ Finset.range n, s ^ j := by
          rw [Fin.sum_univ_eq_sum_range (fun j => ((4 : ℝ)⁻¹) ^ (p.1.natDegree * (j + 1))),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            simp only [s, ← pow_mul, ← pow_succ']
            congr 1; ring
        rw [heq]
        have hgs : ∑ j ∈ Finset.range n, s ^ j ≤ (1 - s)⁻¹ := by
          have hpos : 0 < 1 - s := by linarith
          have hg : (1 - s) * ∑ j ∈ Finset.range n, s ^ j = 1 - s ^ n := by
            have := geom_sum_mul_neg s n; linarith
          have hsn : 0 ≤ s ^ n := by positivity
          calc ∑ j ∈ Finset.range n, s ^ j
              = ((1 - s) * ∑ j ∈ Finset.range n, s ^ j) * (1 - s)⁻¹ := by field_simp
            _ = (1 - s ^ n) * (1 - s)⁻¹ := by rw [hg]
            _ ≤ 1 * (1 - s)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
            _ = (1 - s)⁻¹ := one_mul _
        have hinv : (1 - s)⁻¹ ≤ 4 / 3 := by
          have hpos : 0 < 1 - s := by linarith
          rw [inv_le_comm₀ hpos (by norm_num)]; linarith
        exact (mul_le_mul_of_nonneg_left (hgs.trans hinv) hs_nn).trans_eq (mul_comm _ _)
      calc ∑ p, ∑ j : Fin n, ((4 : ℝ)⁻¹) ^ (p.1.natDegree * (j.val + 1))
          ≤ ∑ p : Subtype (fun p : F2X => Irreducible p ∧ p.natDegree ≤ n),
              (4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ p.1.natDegree := Finset.sum_le_sum fun p _ => hinner p
        _ = (4 / 3 : ℝ) * ∑ d ∈ Finset.Icc 1 n,
              ((Finset.univ.filter (fun p : Subtype (fun p : F2X => Irreducible p ∧ p.natDegree ≤ n) =>
                p.1.natDegree = d)).card : ℝ) * ((4 : ℝ)⁻¹) ^ d := by
            rw [← Finset.mul_sum]; congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1.natDegree) (t := Finset.Icc 1 n)
              (fun p _ => Finset.mem_Icc.mpr ⟨poly_f2_deg_pos_of_irred p.2.1, p.2.2⟩)]
            refine Finset.sum_congr rfl fun d _ => by
              rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]
              simp
        _ ≤ (4 / 3 : ℝ) * ∑ d ∈ Finset.Icc 1 n, (2 : ℝ) ^ d * ((4 : ℝ)⁻¹) ^ d := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by norm_num)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast poly_f2_irred_card_eq n d
        _ = (4 / 3 : ℝ) * ∑ d ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ d := by
            congr 1; refine Finset.sum_congr rfl fun d _ => by rw [← mul_pow]; norm_num
        _ ≤ (4 / 3 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have heq : ∑ d ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ d =
                (2 : ℝ)⁻¹ * ∑ d ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ d := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun d _ => d - 1)
                (fun d hd => by simp only [Finset.mem_Icc] at hd; simp only [Finset.mem_range]; omega)
                (fun d₁ h₁ d₂ h₂ h => by simp only [Finset.mem_Icc] at h₁ h₂; omega)
                (fun k hk => by simp only [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
                (fun d hd => by
                  simp only [Finset.mem_Icc] at hd
                  rw [← pow_succ', show d - 1 + 1 = d by omega])
            rw [heq]
            have hg := geom_sum_mul_neg ((2 : ℝ)⁻¹) n
            have : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
            linarith
        _ ≤ 3 / 2 := by norm_num
    calc (Types.card : ℝ) * ((4 : ℝ)⁻¹) ^ n
        = ∑ f ∈ Types, ∏ x, (r x) ^ (f x).val := h1
      _ ≤ ∑ f : _ → Fin (n + 1), ∏ x, (r x) ^ (f x).val := h2
      _ = ∏ x, ∑ t : Fin (n + 1), (r x) ^ t.val := h3
      _ ≤ ∏ x, Real.exp (2 * r x) := Finset.prod_le_prod (fun x _ => Finset.sum_nonneg fun _ _ => by positivity) (fun x _ => h4 x)
      _ = Real.exp (∑ x, 2 * r x) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * ∑ x, r x) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 3 := by
          have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          gcongr
      _ ≤ 2 ^ 5 := by norm_num
  have hcast : (Types.card : ℝ) ≤ (2 : ℝ) ^ (2 * n + 5) := by
    have h4eq : ((4 : ℝ)⁻¹) ^ n * (2 : ℝ) ^ (2 * n) = 1 := by
      rw [show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num, ← mul_pow]; norm_num
    calc (Types.card : ℝ)
        = (Types.card : ℝ) * ((4 : ℝ)⁻¹) ^ n * (2 : ℝ) ^ (2 * n) := by rw [mul_assoc, h4eq, mul_one]
      _ ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ (2 * n) := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (2 : ℝ) ^ (2 * n + 5) := by rw [← pow_add]; ring_nf
  exact_mod_cast hcast

/-! ### Part E: Commuting symmetric pairs bound & final `OMA.solution` -/

private noncomputable def mkEndOfComm {n : ℕ} (T A : Matrix (Fin n) (Fin n) F2)
    (hA : A * T = T * A) :
    Module.AEval' (Matrix.toLin' T) →ₗ[F2X] Module.AEval' (Matrix.toLin' T) :=
  let eOfT := Module.AEval'.of (Matrix.toLin' T)
  { toFun := fun x => eOfT (A.mulVec (eOfT.symm x))
    map_add' := fun _ _ => by simp [Matrix.mulVec_add]
    map_smul' := fun s x => by
      induction s using Polynomial.induction_on' with
      | add u v ihu ihv =>
        simp only [RingHom.id_apply, add_smul, map_add, Matrix.mulVec_add] at ihu ihv ⊢
        rw [ihu, ihv]
      | monomial k d =>
        simp only [RingHom.id_apply]
        rw [show Polynomial.monomial k d = Polynomial.C d * Polynomial.X ^ k from
          Polynomial.C_mul_X_pow_eq_monomial.symm, mul_smul, mul_smul]
        have hd : ∀ z : Module.AEval' (Matrix.toLin' T),
            eOfT (A.mulVec (eOfT.symm (Polynomial.C d • z))) =
            Polynomial.C d • eOfT (A.mulVec (eOfT.symm z)) := fun z => by
          rw [show (Polynomial.C d : F2X) = algebraMap F2 F2X d from rfl,
            algebraMap_smul, algebraMap_smul]
          simp [Matrix.mulVec_smul]
        rw [hd]; congr 1
        induction k generalizing x with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', mul_smul, mul_smul, ← ihk, Module.AEval'.of_symm_X_smul]
          have hX2 : ∀ w : Fin n → F2, (Polynomial.X : F2X) • eOfT w = eOfT (T.mulVec w) :=
            fun w => Module.AEval'.X_smul_of (φ := Matrix.toLin' T) w
          rw [hX2]
          change eOfT (A.mulVec (T.mulVec _)) = eOfT (T.mulVec (A.mulVec _))
          rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec] }

private lemma mkEndOfComm_apply {n : ℕ} (T A : Matrix (Fin n) (Fin n) F2) (hA : A * T = T * A)
    (x : Module.AEval' (Matrix.toLin' T)) :
    mkEndOfComm T A hA x =
      Module.AEval'.of (Matrix.toLin' T) (A.mulVec ((Module.AEval'.of (Matrix.toLin' T)).symm x)) :=
  rfl

private lemma hCGL_card_eq {n : ℕ} (T : Matrix (Fin n) (Fin n) F2)
    [Fintype (Module.AEval' (Matrix.toLin' T) →ₗ[F2X] Module.AEval' (Matrix.toLin' T))ˣ] :
    (Finset.univ.filter (fun g : Matrix.GeneralLinearGroup (Fin n) F2 => g.val * T = T * g.val)).card =
      Fintype.card (Module.AEval' (Matrix.toLin' T) →ₗ[F2X] Module.AEval' (Matrix.toLin' T))ˣ := by
  let GLn := Matrix.GeneralLinearGroup (Fin n) F2
  let M := Module.AEval' (Matrix.toLin' T)
  let eOfT := Module.AEval'.of (Matrix.toLin' T)
  refine Finset.card_bij (fun (g : GLn) hg =>
    have hcomm : g.val * T = T * g.val := (Finset.mem_filter.mp hg).2
    have hcomm_inv : (g⁻¹ : GLn).val * T = T * (g⁻¹ : GLn).val := by
      calc (g⁻¹ : GLn).val * T = (g⁻¹ : GLn).val * (T * g.val) * (g⁻¹ : GLn).val := by
            simp [Matrix.mul_assoc, show g.val * (g⁻¹ : GLn).val = 1 from congrArg Units.val (mul_inv_cancel g)]
        _ = (g⁻¹ : GLn).val * (g.val * T) * (g⁻¹ : GLn).val := by rw [← hcomm]
        _ = T * (g⁻¹ : GLn).val := by
            simp [← Matrix.mul_assoc, show (g⁻¹ : GLn).val * g.val = 1 from congrArg Units.val (inv_mul_cancel g)]
    (⟨mkEndOfComm T g.val hcomm, mkEndOfComm T (g⁻¹ : GLn).val hcomm_inv,
      by
        apply LinearMap.ext; intro x
        change mkEndOfComm T g.val hcomm (mkEndOfComm T (g⁻¹ : GLn).val hcomm_inv x) = x
        rw [mkEndOfComm_apply, mkEndOfComm_apply, eOfT.symm_apply_apply, Matrix.mulVec_mulVec,
          show g.val * (g⁻¹ : GLn).val = 1 from congrArg Units.val (mul_inv_cancel g),
          Matrix.one_mulVec, eOfT.apply_symm_apply],
      by
        apply LinearMap.ext; intro x
        change mkEndOfComm T (g⁻¹ : GLn).val hcomm_inv (mkEndOfComm T g.val hcomm x) = x
        rw [mkEndOfComm_apply, mkEndOfComm_apply, eOfT.symm_apply_apply, Matrix.mulVec_mulVec,
          show (g⁻¹ : GLn).val * g.val = 1 from congrArg Units.val (inv_mul_cancel g),
          Matrix.one_mulVec, eOfT.apply_symm_apply]⟩ : (M →ₗ[F2X] M)ˣ))
    (fun _ _ => Finset.mem_univ _)
    (fun g₁ _ g₂ _ heq => by
      have hval := congrArg Units.val heq
      apply Units.ext; ext i j
      have := congrArg (fun f : M →ₗ[F2X] M => eOfT.symm (f (eOfT (Pi.single j 1))) i) hval
      dsimp only at this
      change eOfT.symm (mkEndOfComm T g₁.val _ (eOfT (Pi.single j 1))) i =
        eOfT.symm (mkEndOfComm T g₂.val _ (eOfT (Pi.single j 1))) i at this
      rw [mkEndOfComm_apply, mkEndOfComm_apply] at this
      change eOfT.symm (eOfT (g₁.val.mulVec (eOfT.symm (eOfT (Pi.single j 1))))) i =
        eOfT.symm (eOfT (g₂.val.mulVec (eOfT.symm (eOfT (Pi.single j 1))))) i at this
      rw [eOfT.symm_apply_apply, eOfT.symm_apply_apply] at this
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this)
    (fun (u : (M →ₗ[F2X] M)ˣ) _ => by
      let A := LinearMap.toMatrix' (eOfT.symm.toLinearMap.comp ((u.val.restrictScalars F2).comp eOfT.toLinearMap))
      let B := LinearMap.toMatrix' (eOfT.symm.toLinearMap.comp ((u.inv.restrictScalars F2).comp eOfT.toLinearMap))
      have hAB : A * B = 1 := by
        rw [← LinearMap.toMatrix'_mul]
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        have h := congrArg (fun f : M →ₗ[F2X] M => eOfT.symm (f (eOfT v))) u.val_inv
        change eOfT.symm (u.val (u.inv (eOfT v))) = eOfT.symm (eOfT v) at h
        simp only [Matrix.toLin'_toMatrix', Matrix.toLin'_one, Module.End.mul_apply,
          LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.restrictScalars_apply, LinearEquiv.apply_symm_apply]
        exact h.trans (eOfT.symm_apply_apply v)
      have hBA : B * A = 1 := by
        rw [← LinearMap.toMatrix'_mul]
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        have h := congrArg (fun f : M →ₗ[F2X] M => eOfT.symm (f (eOfT v))) u.inv_val
        change eOfT.symm (u.inv (u.val (eOfT v))) = eOfT.symm (eOfT v) at h
        simp only [Matrix.toLin'_toMatrix', Matrix.toLin'_one, Module.End.mul_apply,
          LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.restrictScalars_apply, LinearEquiv.apply_symm_apply]
        exact h.trans (eOfT.symm_apply_apply v)
      let g : GLn := ⟨A, B, hAB, hBA⟩
      have hcomm : g.val * T = T * g.val := by
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        have h := congrArg eOfT.symm (u.val.map_smul (Polynomial.X : F2X) (eOfT v))
        rw [Module.AEval'.X_smul_of, Module.AEval'.of_symm_X_smul] at h
        simpa [g, A, Matrix.toLin'_mul, Matrix.toLin'_toMatrix'] using h
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomm⟩, ?_⟩
      apply Units.ext; apply LinearMap.ext; intro x
      have hA_mv : A.mulVec (eOfT.symm x) = eOfT.symm (u.val x) := by
        change (Matrix.toLin' A) (eOfT.symm x) = eOfT.symm (u.val x)
        simp [A, Matrix.toLin'_toMatrix']
      change mkEndOfComm T g.val hcomm x = u.val x
      rw [mkEndOfComm_apply, show g.val = A from rfl, hA_mv, eOfT.apply_symm_apply])

private lemma sym_CGL_lb {n : ℕ} (T : Matrix (Fin n) (Fin n) F2)
    (r : ℕ) (p : Fin r → F2X) (hp : ∀ i, Irreducible (p i)) (a : Fin r → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hdim : ∑ i : Fin r, (p i).natDegree * a i = n)
    (eqv : Module.AEval' (Matrix.toLin' T) ≃ₗ[F2X] ⨁ i : Fin r, CycMod (p i) (a i)) :
    2 ^ Module.finrank F2 (Module.AEval' (Matrix.toLin' T) →ₗ[F2X] Module.AEval' (Matrix.toLin' T)) ≤
      2 ^ n * (Finset.univ.filter (fun g : Matrix.GeneralLinearGroup (Fin n) F2 => g.val * T = T * g.val)).card := by
  let M := Module.AEval' (Matrix.toLin' T)
  let D := ⨁ i : Fin r, CycMod (p i) (a i)
  haveI : Module.Finite F2 M := Module.Finite.equiv (Module.AEval'.of (Matrix.toLin' T))
  haveI : Finite M := Module.finite_of_finite F2
  haveI : Finite (M →ₗ[F2X] M) := Finite.of_injective (fun f => (f : M → M)) DFunLike.coe_injective
  letI : Fintype (M →ₗ[F2X] M) := Fintype.ofFinite _
  letI : Fintype (M →ₗ[F2X] M)ˣ := Fintype.ofFinite _
  have hr_le : r ≤ n := by
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, (p i).natDegree * a i := Finset.sum_le_sum fun i _ =>
          Nat.mul_pos (poly_f2_deg_pos_of_irred (hp i)) (ha i)
      _ = n := hdim
  let eC : (M →ₗ[F2X] M) ≃+* (D →ₗ[F2X] D) :=
    { toFun := fun g => eqv.toLinearMap.comp (g.comp eqv.symm.toLinearMap)
      invFun := fun g => eqv.symm.toLinearMap.comp (g.comp eqv.toLinearMap)
      left_inv := fun _ => by ext x; simp
      right_inv := fun _ => by ext x; simp
      map_mul' := fun _ _ => by ext x; simp
      map_add' := fun _ _ => by ext x; simp }
  have hM_card : Nat.card (M →ₗ[F2X] M) = 2 ^ Module.finrank F2 (M →ₗ[F2X] M) := by
    rw [Nat.card_eq_fintype_card]
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := F2) (V := M →ₗ[F2X] M)
  have hCGL_card : (Finset.univ.filter (fun g : Matrix.GeneralLinearGroup (Fin n) F2 => g.val * T = T * g.val)).card =
      Nat.card (M →ₗ[F2X] M)ˣ := by
    rw [Nat.card_eq_fintype_card]; exact hCGL_card_eq T
  have hmp := multi_prime_gl_lower p hp a ha
  dsimp only at hmp
  rw [← hM_card, hCGL_card, Nat.card_congr eC.toEquiv, Nat.card_congr (Units.mapEquiv eC.toMulEquiv).toEquiv]
  exact hmp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hr_le))

private noncomputable def directSumPermEquiv {r1 r2 : ℕ}
    (p1 : Fin r1 → F2X) (a1 : Fin r1 → ℕ)
    (p2 : Fin r2 → F2X) (a2 : Fin r2 → ℕ)
    (σ : Fin r1 ≃ Fin r2) (hσ : ∀ i : Fin r1, p1 i = p2 (σ i) ∧ a1 i = a2 (σ i)) :
    (⨁ i : Fin r1, CycMod (p1 i) (a1 i)) ≃ₗ[F2X] (⨁ j : Fin r2, CycMod (p2 j) (a2 j)) :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule F2X _ _ fun i =>
      (DirectSum.lof F2X _ _ (σ i)).comp (castCycP (hσ i).1 (hσ i).2).toLinearMap)
    (DirectSum.toModule F2X _ _ fun j =>
      (DirectSum.lof F2X _ _ (σ.symm j)).comp
        (castCycP
          (by simpa using (hσ (σ.symm j)).1.symm)
          (by simpa using (hσ (σ.symm j)).2.symm)).toLinearMap)
    (by
      apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap]
      have hstep : ∀ {k₁ k₂ : Fin r2} (hk : k₁ = k₂) (hq : p2 k₁ = p2 k₂) (hm : a2 k₁ = a2 k₂)
          (y : CycMod (p2 k₁) (a2 k₁)),
          DirectSum.lof F2X (Fin r2) (fun t => CycMod (p2 t) (a2 t)) k₁ y =
          DirectSum.lof F2X (Fin r2) (fun t => CycMod (p2 t) (a2 t)) k₂ (castCycP hq hm y) := by
        intro k₁ k₂ hk hq hm y; subst hk; rfl
      rw [hstep (σ.apply_symm_apply j)
          (congrArg p2 (σ.apply_symm_apply j)) (congrArg a2 (σ.apply_symm_apply j)),
        castCycP_trans, castCycP_trans, castCycP_refl])
    (by
      apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap]
      have hstep : ∀ {k₁ k₂ : Fin r1} (hk : k₁ = k₂) (hq : p1 k₁ = p1 k₂) (hm : a1 k₁ = a1 k₂)
          (y : CycMod (p1 k₁) (a1 k₁)),
          DirectSum.lof F2X (Fin r1) (fun t => CycMod (p1 t) (a1 t)) k₁ y =
          DirectSum.lof F2X (Fin r1) (fun t => CycMod (p1 t) (a1 t)) k₂ (castCycP hq hm y) := by
        intro k₁ k₂ hk hq hm y; subst hk; rfl
      rw [hstep (σ.symm_apply_apply i)
          (congrArg p1 (σ.symm_apply_apply i)) (congrArg a1 (σ.symm_apply_apply i)),
        castCycP_trans, castCycP_trans, castCycP_refl])

private lemma sym_Gsym_le {n : ℕ} (T : Matrix (Fin n) (Fin n) F2)
    [Fintype (SymBalForm (Module.AEval' (Matrix.toLin' T)))] :
    (Finset.univ.filter (fun g : Matrix.GeneralLinearGroup (Fin n) F2 => ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F2).val * T * g.val).IsSymm)).card ≤
      2 ^ Module.finrank F2 (SymBalForm (Module.AEval' (Matrix.toLin' T))) * 2 ^ n.choose 2 := by
  let GLn := Matrix.GeneralLinearGroup (Fin n) F2
  let M := Module.AEval' (Matrix.toLin' T)
  let Gsym := Finset.univ.filter (fun g : GLn => ((g⁻¹ : GLn).val * T * g.val).IsSymm)
  let s := Module.finrank F2 (SymBalForm M)
  let dot : (Fin n → F2) → (Fin n → F2) → F2 := fun u v => ∑ a : Fin n, u a * v a
  let eOfT := Module.AEval'.of (Matrix.toLin' T)
  let mkB : GLn → (M →ₗ[F2] M →ₗ[F2] F2) := fun g =>
    { toFun := fun x =>
        { toFun := fun y => dot ((g⁻¹ : GLn).val.mulVec (eOfT.symm x)) ((g⁻¹ : GLn).val.mulVec (eOfT.symm y))
          map_add' := fun _ _ => by simp [dot, Matrix.mulVec_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            dsimp only [dot, RingHom.id_apply]
            rw [map_smul, Matrix.mulVec_smul, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring }
      map_add' := fun _ _ => by ext y; simp [dot, Matrix.mulVec_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        apply LinearMap.ext; intro y
        dsimp only [dot, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [map_smul, Matrix.mulVec_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring }
  let mkB' : GLn → SymBalForm M := fun g =>
    if hg : g ∈ Gsym then
      ⟨mkB g,
       fun x y => by
         dsimp only [mkB, LinearMap.coe_mk, AddHom.coe_mk, dot]
         exact Finset.sum_congr rfl fun a _ => mul_comm _ _,
       by
         have hXsym : ((g⁻¹ : GLn).val * T * g.val).IsSymm := (Finset.mem_filter.mp hg).2
         let X := (g⁻¹ : GLn).val * T * g.val
         have hX_adj : ∀ u v : Fin n → F2, dot (X.mulVec u) v = dot u (X.mulVec v) := fun u v => by
           simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
           have hs : X b a = X a b := by simpa [Matrix.transpose_apply] using congrFun (congrFun hXsym.eq a) b
           rw [hs]; ring
         have hmul : (g⁻¹ : GLn).val * T = X * (g⁻¹ : GLn).val := by
           simp only [X, Matrix.mul_assoc, show g.val * (g⁻¹ : GLn).val = 1 from congrArg Units.val (mul_inv_cancel g), Matrix.mul_one]
         intro r; induction r using Polynomial.induction_on' with
         | add p q ihp ihq => intro x y; simp [add_smul, ihp, ihq]
         | monomial k c =>
           intro x y
           rw [show Polynomial.monomial k c = Polynomial.C c * Polynomial.X ^ k from Polynomial.C_mul_X_pow_eq_monomial.symm,
             mul_smul, mul_smul]
           have hc : ∀ u v : M, mkB g (Polynomial.C c • u) v = mkB g u (Polynomial.C c • v) := fun u v => by
             rw [show (Polynomial.C c : F2X) = algebraMap F2 F2X c from rfl, algebraMap_smul, algebraMap_smul]
             simp [map_smul]
           have hstep : ∀ u v : M, mkB g ((Polynomial.X : F2X) • u) v = mkB g u ((Polynomial.X : F2X) • v) := fun u v => by
             dsimp only [mkB, LinearMap.coe_mk, AddHom.coe_mk]
             rw [Module.AEval'.of_symm_X_smul, Module.AEval'.of_symm_X_smul]
             change dot ((g⁻¹ : GLn).val.mulVec (T.mulVec (eOfT.symm u))) ((g⁻¹ : GLn).val.mulVec (eOfT.symm v)) =
               dot ((g⁻¹ : GLn).val.mulVec (eOfT.symm u)) ((g⁻¹ : GLn).val.mulVec (T.mulVec (eOfT.symm v)))
             conv_lhs => rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec]
             conv_rhs => rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec]
             exact hX_adj _ _
           have hxpow : ∀ (m : ℕ) (u v : M), mkB g ((Polynomial.X : F2X) ^ m • u) v = mkB g u ((Polynomial.X : F2X) ^ m • v) := by
             intro m; induction m with
             | zero => intro u v; simp
             | succ m ihm => intro u v; rw [pow_succ', mul_smul, hstep, ihm, ← mul_smul, ← pow_succ, ← pow_succ']
           rw [hc, hxpow, ← mul_smul, mul_comm, mul_smul]⟩
    else 0
  rw [Finset.card_eq_sum_card_fiberwise (f := mkB') (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc ∑ B : SymBalForm M, (Gsym.filter (fun g => mkB' g = B)).card
      ≤ ∑ _B : SymBalForm M, Fintype.card {U : Matrix (Fin n) (Fin n) F2 //
          U * U.transpose = 1 ∧ U.transpose * U = 1} := Finset.sum_le_sum fun B _ => ?_
    _ = Fintype.card (SymBalForm M) * Fintype.card {U : Matrix (Fin n) (Fin n) F2 //
          U * U.transpose = 1 ∧ U.transpose * U = 1} := by simp
    _ ≤ 2 ^ s * 2 ^ n.choose 2 := by
        have hsc : Fintype.card (SymBalForm M) = 2 ^ s := card_symBalForm_eq_pow (M := M)
        rw [hsc]; exact Nat.mul_le_mul_left _ (orth_card_le n)
  by_cases hBf : (Gsym.filter (fun g => mkB' g = B)).Nonempty
  · obtain ⟨h, hh⟩ := hBf
    have hhG : h ∈ Gsym := (Finset.mem_filter.mp hh).1
    have hU_orth : ∀ g ∈ Gsym.filter (fun g => mkB' g = B),
        ((g⁻¹ : GLn).val * h.val) * ((g⁻¹ : GLn).val * h.val).transpose = 1 ∧
        ((g⁻¹ : GLn).val * h.val).transpose * ((g⁻¹ : GLn).val * h.val) = 1 := by
      intro g hg
      have hgG : g ∈ Gsym := (Finset.mem_filter.mp hg).1
      have hBeq : mkB g = mkB h := by
        have h1 := (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hh).2.symm
        simp only [mkB', dif_pos hgG, dif_pos hhG] at h1
        exact congrArg Subtype.val h1
      let U := (g⁻¹ : GLn).val * h.val
      have hU_dot : ∀ u v : Fin n → F2, dot (U.mulVec u) (U.mulVec v) = dot u v := fun u v => by
        have := congrArg (fun F => F (eOfT (h.val.mulVec u)) (eOfT (h.val.mulVec v))) hBeq
        simp only [mkB, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply] at this
        have hh1 : (h⁻¹ : GLn).val.mulVec (h.val.mulVec u) = u := by
          rw [Matrix.mulVec_mulVec, show (h⁻¹ : GLn).val * h.val = 1 from congrArg Units.val (inv_mul_cancel h), Matrix.one_mulVec]
        have hh2 : (h⁻¹ : GLn).val.mulVec (h.val.mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, show (h⁻¹ : GLn).val * h.val = 1 from congrArg Units.val (inv_mul_cancel h), Matrix.one_mulVec]
        rw [hh1, hh2] at this
        simpa [U, Matrix.mulVec_mulVec] using this
      have hUtU : U.transpose * U = 1 := by
        ext i j
        have := hU_dot (Pi.single j 1) (Pi.single i 1)
        simpa [dot, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, Pi.single_apply, mul_comm, eq_comm] using this
      have hU_inv : U.transpose = ((h⁻¹ * g : GLn) : GLn).val := by
        have hUeq : U = (g⁻¹ * h : GLn).val := rfl
        have h1 : U.transpose * U = 1 := hUtU
        calc U.transpose = U.transpose * (U * (h⁻¹ * g : GLn).val) := by
              have hmul : U * (h⁻¹ * g : GLn).val = 1 := by
                rw [hUeq]; change ((g⁻¹ * h) * (h⁻¹ * g) : GLn).val = 1
                rw [show (g⁻¹ * h) * (h⁻¹ * g) = (1 : GLn) by
                  rw [mul_assoc, ← mul_assoc h h⁻¹ g, mul_inv_cancel, one_mul, inv_mul_cancel]]; rfl
              rw [hmul, Matrix.mul_one]
          _ = (U.transpose * U) * (h⁻¹ * g : GLn).val := by rw [← Matrix.mul_assoc]
          _ = (h⁻¹ * g : GLn).val := by rw [h1, Matrix.one_mul]
      exact ⟨by rw [hU_inv]; exact congrArg Units.val (mul_inv_cancel (g⁻¹ * h)), hUtU⟩
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun g => if hg : g ∈ Gsym.filter (fun g => mkB' g = B) then
        ⟨(g⁻¹ : GLn).val * h.val, hU_orth g hg⟩ else ⟨1, by rw [Matrix.transpose_one, Matrix.mul_one]; exact ⟨rfl, rfl⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun g₁ hg₁ g₂ hg₂ heq => by
        have h1' : g₁ ∈ Gsym.filter (fun g => mkB' g = B) := Finset.mem_coe.mp hg₁
        have h2' : g₂ ∈ Gsym.filter (fun g => mkB' g = B) := Finset.mem_coe.mp hg₂
        have hval : (g₁⁻¹ : GLn).val * h.val = (g₂⁻¹ : GLn).val * h.val := by
          have := congrArg Subtype.val heq
          dsimp only at this
          rwa [dif_pos h1', dif_pos h2'] at this
        have hinv : (g₁⁻¹ : GLn).val = (g₂⁻¹ : GLn).val := by
          have := congrArg (fun u => u * (h⁻¹ : GLn).val) hval
          rw [Matrix.mul_assoc, Matrix.mul_assoc,
            show h.val * (h⁻¹ : GLn).val = 1 from congrArg Units.val (mul_inv_cancel h),
            Matrix.mul_one, Matrix.mul_one] at this
          exact this
        exact inv_injective (Units.ext hinv))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBf, Finset.card_empty]; exact Nat.zero_le _

set_option maxHeartbeats 800000 in
private lemma symCommCount_le (n : ℕ) : symCommCount n ≤ 2 ^ (n.choose 2 + 4 * n + 5) := by
  classical
  -- Step 1: Assign every matrix X a rational canonical type f_X in Types n
  let IrredLe := Subtype fun p : F2X => Irreducible p ∧ p.natDegree ≤ n
  let Types := Finset.univ.filter (fun f : IrredLe × Fin n → Fin (n + 1) =>
    ∑ x, (f x).val * (x.1.1.natDegree * (x.2.val + 1)) = n)
  let SymMat := Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F2 => X.IsSymm)
  -- For any X : Matrix (Fin n) (Fin n) F2, prove it admits a decomposition of total degree n
  have hdecomp_ex : ∀ X : Matrix (Fin n) (Fin n) F2,
      ∃ (r : ℕ) (p : Fin r → F2X) (hp : ∀ i, Irreducible (p i)) (a : Fin r → ℕ)
        (ha : ∀ i, 1 ≤ a i),
        (∑ i : Fin r, (p i).natDegree * a i = n) ∧
        Nonempty (Module.AEval' (Matrix.toLin' X) ≃ₗ[F2X] ⨁ i : Fin r, CycMod (p i) (a i)) := by
    intro X
    let M := Module.AEval' (Matrix.toLin' X)
    haveI : Module.Finite F2 M := Module.Finite.equiv (Module.AEval'.of (Matrix.toLin' X))
    haveI : Module.Finite F2X M := Module.Finite.of_restrictScalars_finite F2 F2X M
    have htor : Module.IsTorsion F2X M := by
      intro v
      have hnd : ¬ LinearIndependent F2 (fun i : Fin (Module.finrank F2 M + 1) =>
          ((Polynomial.X : F2X) ^ i.val) • v) := fun hli => by
        have := hli.fintype_card_le_finrank; simp at this
      rw [Fintype.not_linearIndependent_iff] at hnd
      obtain ⟨g, hgs, i₀, hi₀⟩ := hnd
      let q : F2X := ∑ i : Fin (Module.finrank F2 M + 1), Polynomial.C (g i) * Polynomial.X ^ i.val
      have hq0 : q ≠ 0 := fun hz => hi₀ (by
        have hc := congrArg (fun u : F2X => u.coeff i₀.val) hz
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single i₀] at hc
        · simpa using hc
        · intro j _ hj; simp [Ne.symm (Fin.val_ne_of_ne hj)]
        · intro hm; exact absurd (Finset.mem_univ i₀) hm)
      refine ⟨⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩, ?_⟩
      change q • v = 0
      simp only [q, Finset.sum_smul]
      calc ∑ i, (Polynomial.C (g i) * Polynomial.X ^ i.val) • v
          = ∑ i, g i • ((Polynomial.X : F2X) ^ i.val • v) :=
            Finset.sum_congr rfl fun i _ => by rw [mul_smul]; exact algebraMap_smul F2X (g i) _
        _ = 0 := hgs
    obtain ⟨ι, hfin, p₀, hp₀, e₀, ⟨eqv₀⟩⟩ := Module.equiv_directSum_of_isTorsion htor
    haveI : Fintype ι := hfin
    let Pos := {i : ι // 1 ≤ e₀ i}
    let eqPos : Pos ≃ Fin (Fintype.card Pos) := Fintype.equivFin Pos
    let p : Fin (Fintype.card Pos) → F2X := fun k => p₀ (eqPos.symm k).1
    let a : Fin (Fintype.card Pos) → ℕ := fun k => e₀ (eqPos.symm k).1
    have hp : ∀ k, Irreducible (p k) := fun k => hp₀ _
    have ha : ∀ k, 1 ≤ a k := fun k => (eqPos.symm k).2
    -- Drop zero-exponent summands (Subsingleton!)
    have hdrop : Nonempty ((⨁ i : ι, CycMod (p₀ i) (e₀ i)) ≃ₗ[F2X] ⨁ k : Fin (Fintype.card Pos), CycMod (p k) (a k)) := by
      let fwd : (⨁ i : ι, CycMod (p₀ i) (e₀ i)) →ₗ[F2X] ⨁ k : Fin (Fintype.card Pos), CycMod (p k) (a k) :=
        DirectSum.toModule F2X ι _ fun i =>
          if hi : 1 ≤ e₀ i then
            (DirectSum.lof F2X (Fin (Fintype.card Pos)) (fun k => CycMod (p k) (a k)) (eqPos ⟨i, hi⟩)).comp
              (castCycP (by simp [p]) (by simp [a])).toLinearMap
          else 0
      let bwd : (⨁ k : Fin (Fintype.card Pos), CycMod (p k) (a k)) →ₗ[F2X] ⨁ i : ι, CycMod (p₀ i) (e₀ i) :=
        DirectSum.toModule F2X _ _ fun k => DirectSum.lof F2X ι (fun i => CycMod (p₀ i) (e₀ i)) (eqPos.symm k).1
      refine ⟨LinearEquiv.ofLinear fwd bwd ?_ ?_⟩
      · apply DirectSum.linearMap_ext; intro k; apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, DirectSum.toModule_lof,
          dif_pos (eqPos.symm k).2, LinearEquiv.coe_toLinearMap]
        have hk : eqPos ⟨(eqPos.symm k).1, (eqPos.symm k).2⟩ = k := eqPos.apply_symm_apply k
        rw [lof_castCycP p a hk (congrArg p hk) (congrArg a hk), castCycP_trans, castCycP_refl]
      · apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
        by_cases hi : 1 ≤ e₀ i
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, DirectSum.toModule_lof,
            dif_pos hi, LinearEquiv.coe_toLinearMap]
          have hi' : (eqPos.symm (eqPos ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eqPos.symm_apply_apply ⟨i, hi⟩)
          rw [lof_castCycP p₀ e₀ hi' (congrArg p₀ hi') (congrArg e₀ hi'), castCycP_trans, castCycP_refl]
        · have he0 : e₀ i = 0 := by omega
          have hsub : Subsingleton (CycMod (p₀ i) (e₀ i)) := by
            change Subsingleton (F2X ⧸ Ideal.span ({p₀ i ^ e₀ i} : Set F2X))
            rw [he0, pow_zero, Ideal.span_singleton_one]; infer_instance
          have hx0 : x = 0 := Subsingleton.elim x 0
          subst hx0; simp
    obtain ⟨eqv1⟩ := hdrop
    let eqv : M ≃ₗ[F2X] ⨁ k : Fin (Fintype.card Pos), CycMod (p k) (a k) := eqv₀.trans eqv1
    have hdim : ∑ k : Fin (Fintype.card Pos), (p k).natDegree * a k = n := by
      haveI : ∀ k : Fin (Fintype.card Pos), Module.Finite F2 (CycMod (p k) (a k)) := fun k =>
        Module.finite_of_finrank_pos (by
          rw [finrank_quot_poly_pow]; exact Nat.mul_pos (poly_f2_deg_pos_of_irred (hp k)) (ha k))
      have h1 : Module.finrank F2 M = n := by
        rw [(Module.AEval'.of (Matrix.toLin' X)).symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have h2 : Module.finrank F2 (⨁ k : Fin (Fintype.card Pos), CycMod (p k) (a k)) =
          ∑ k : Fin (Fintype.card Pos), (p k).natDegree * a k := by
        rw [(DirectSum.linearEquivFunOnFintype F2 _ _).finrank_eq, Module.finrank_pi_fintype]
        exact Finset.sum_congr rfl fun k _ => finrank_quot_poly_pow (p k) (a k)
      rw [← h2, ← (eqv.restrictScalars F2).finrank_eq, h1]
    exact ⟨Fintype.card Pos, p, hp, a, ha, hdim, ⟨eqv⟩⟩
  -- Map X ↦ typeOf X ∈ Types
  let typeOf : Matrix (Fin n) (Fin n) F2 → (IrredLe × Fin n → Fin (n + 1)) := fun X x =>
    let r := (hdecomp_ex X).choose
    let p := (hdecomp_ex X).choose_spec.choose
    let a := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose
    let hdim := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    let cnt := (Finset.univ.filter (fun i : Fin r => p i = x.1.1 ∧ a i = x.2.val + 1)).card
    ⟨cnt, by
      have hr_le : r ≤ n := by
        calc r = ∑ _i : Fin r, 1 := by simp
          _ ≤ ∑ i : Fin r, (p i).natDegree * a i := Finset.sum_le_sum fun i _ =>
              Nat.mul_pos (poly_f2_deg_pos_of_irred ((hdecomp_ex X).choose_spec.choose_spec.choose i))
                ((hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose_spec.choose i)
          _ = n := hdim
      have : cnt ≤ r := (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
      omega⟩
  have htype_mem : ∀ X, typeOf X ∈ Types := by
    intro X
    simp only [Types, Finset.mem_filter, Finset.mem_univ, true_and]
    let r := (hdecomp_ex X).choose
    let p := (hdecomp_ex X).choose_spec.choose
    let hp := (hdecomp_ex X).choose_spec.choose_spec.choose
    let a := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose
    let ha := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hdim := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hdeg_le : ∀ i : Fin r, (p i).natDegree ≤ n := fun i =>
      calc (p i).natDegree ≤ (p i).natDegree * a i := Nat.le_mul_of_pos_right _ (ha i)
        _ ≤ ∑ j : Fin r, (p j).natDegree * a j := Finset.single_le_sum (f := fun j => (p j).natDegree * a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = n := hdim
    have ha_le : ∀ i : Fin r, a i ≤ n := fun i =>
      calc a i ≤ (p i).natDegree * a i := Nat.le_mul_of_pos_left _ (poly_f2_deg_pos_of_irred (hp i))
        _ ≤ ∑ j : Fin r, (p j).natDegree * a j := Finset.single_le_sum (f := fun j => (p j).natDegree * a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = n := hdim
    let idxOf : Fin r → IrredLe × Fin n := fun i =>
      (⟨p i, hp i, hdeg_le i⟩, ⟨a i - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (ha i) Nat.one_pos) (ha_le i)⟩)
    calc ∑ x : IrredLe × Fin n, (typeOf X x).val * (x.1.1.natDegree * (x.2.val + 1))
        = ∑ x : IrredLe × Fin n, ∑ i ∈ Finset.univ.filter (fun i => idxOf i = x),
            (p i).natDegree * a i := Finset.sum_congr rfl fun x _ => by
            have hfe : Finset.univ.filter (fun i : Fin r => p i = x.1.1 ∧ a i = x.2.val + 1) =
                Finset.univ.filter (fun i : Fin r => idxOf i = x) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxOf, Prod.ext_iff,
                Subtype.ext_iff, Fin.ext_iff]
              have h1 := ha i
              constructor
              · rintro ⟨hp', ha'⟩; exact ⟨Subtype.ext hp', by rw [ha', Nat.add_sub_cancel]⟩
              · rintro ⟨hp', ha'⟩; exact ⟨congrArg Subtype.val hp', by rw [← ha', Nat.sub_add_cancel h1]⟩
            rw [Finset.sum_congr rfl fun i hi => by
              have h := (Finset.mem_filter.mp hi).2
              have hp' : p i = x.1.1 := congrArg (fun u => u.1.1) h
              have ha' : a i - 1 = x.2.val := congrArg (fun u => u.2.val) h
              rw [show (p i).natDegree = x.1.1.natDegree from congrArg Polynomial.natDegree hp',
                  show a i = x.2.val + 1 by rw [← ha', Nat.sub_add_cancel (ha i)]]]
            simp only [Finset.sum_const, smul_eq_mul]; dsimp only [typeOf]; congr 1; exact congrArg Finset.card hfe
      _ = ∑ i : Fin r, (p i).natDegree * a i :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = n := hdim
  -- Equal typeOf implies isomorphic AEval' modules!
  have hsim_of_eq : ∀ X T : Matrix (Fin n) (Fin n) F2, typeOf X = typeOf T →
      Nonempty (Module.AEval' (Matrix.toLin' X) ≃ₗ[F2X] Module.AEval' (Matrix.toLin' T)) := by
    intro X T heq
    let r1 := (hdecomp_ex X).choose; let p1 := (hdecomp_ex X).choose_spec.choose
    let a1 := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose
    let eqv1 := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.some
    let r2 := (hdecomp_ex T).choose; let p2 := (hdecomp_ex T).choose_spec.choose
    let a2 := (hdecomp_ex T).choose_spec.choose_spec.choose_spec.choose
    let eqv2 := (hdecomp_ex T).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.some
    have hp1 := (hdecomp_ex X).choose_spec.choose_spec.choose
    have ha1 := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hdim1 := (hdecomp_ex X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hp2 := (hdecomp_ex T).choose_spec.choose_spec.choose
    have ha2 := (hdecomp_ex T).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hdim2 := (hdecomp_ex T).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hfib_bij : ∀ (u : F2X) (k : ℕ),
        (Finset.univ.filter (fun i : Fin r1 => p1 i = u ∧ a1 i = k)).card =
        (Finset.univ.filter (fun j : Fin r2 => p2 j = u ∧ a2 j = k)).card := by
      intro u k
      by_cases hcond : Irreducible u ∧ u.natDegree ≤ n ∧ 1 ≤ k ∧ k ≤ n
      · have hc := congrArg Fin.val (congrFun heq (⟨u, hcond.1, hcond.2.1⟩, ⟨k - 1, by omega⟩))
        simpa [typeOf, show k - 1 + 1 = k by omega] using hc
      · have he1 : Finset.univ.filter (fun i : Fin r1 => p1 i = u ∧ a1 i = k) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, rfl⟩; apply hcond
          exact ⟨hp1 i,
            (Nat.le_mul_of_pos_right _ (ha1 i)).trans ((Finset.single_le_sum (f := fun j => (p1 j).natDegree * a1 j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hdim1),
            ha1 i,
            (Nat.le_mul_of_pos_left _ (poly_f2_deg_pos_of_irred (hp1 i))).trans ((Finset.single_le_sum (f := fun j => (p1 j).natDegree * a1 j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hdim1)⟩
        have he2 : Finset.univ.filter (fun j : Fin r2 => p2 j = u ∧ a2 j = k) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, rfl⟩; apply hcond
          exact ⟨hp2 j,
            (Nat.le_mul_of_pos_right _ (ha2 j)).trans ((Finset.single_le_sum (f := fun k => (p2 k).natDegree * a2 k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hdim2),
            ha2 j,
            (Nat.le_mul_of_pos_left _ (poly_f2_deg_pos_of_irred (hp2 j))).trans ((Finset.single_le_sum (f := fun k => (p2 k).natDegree * a2 k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hdim2)⟩
        simp [he1, he2]
    have hbij : ∃ σ : Fin r1 ≃ Fin r2, ∀ i : Fin r1, p1 i = p2 (σ i) ∧ a1 i = a2 (σ i) := by
      have hfib_eq : ∀ q : F2X × ℕ,
          Nonempty ({i : Fin r1 // (p1 i, a1 i) = q} ≃ {j : Fin r2 // (p2 j, a2 j) = q}) := fun q => by
        refine ⟨Fintype.equivOfCardEq ?_⟩
        rw [Fintype.card_subtype, Fintype.card_subtype]
        simpa [Prod.ext_iff] using hfib_bij q.1 q.2
      let φ (q : F2X × ℕ) := (hfib_eq q).some
      let e1 : Fin r1 ≃ Σ q : F2X × ℕ, {i : Fin r1 // (p1 i, a1 i) = q} :=
        { toFun := fun i => ⟨(p1 i, a1 i), ⟨i, rfl⟩⟩
          invFun := fun ⟨_, i⟩ => i.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, ⟨i, hi⟩⟩ => by subst hi; rfl }
      let e2 : (Σ q : F2X × ℕ, {j : Fin r2 // (p2 j, a2 j) = q}) ≃ Fin r2 :=
        { toFun := fun ⟨_, j⟩ => j.1
          invFun := fun j => ⟨(p2 j, a2 j), ⟨j, rfl⟩⟩
          left_inv := fun ⟨_, ⟨j, hj⟩⟩ => by subst hj; rfl
          right_inv := fun _ => rfl }
      let σ := e1.trans ((Equiv.sigmaCongrRight φ).trans e2)
      refine ⟨σ, fun i => ?_⟩
      have h := (φ (p1 i, a1 i) ⟨i, rfl⟩).2
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    obtain ⟨σ, hσ⟩ := hbij
    let eMid := directSumPermEquiv p1 a1 p2 a2 σ hσ
    exact ⟨eqv1.trans (eMid.trans eqv2.symm)⟩
  -- For any symmetric matrix X, SymComm(X) ≃ SymBalForm (AEval' X.toLin')
  haveI : ∀ X : Matrix (Fin n) (Fin n) F2, Fintype (SymBalForm (Module.AEval' (Matrix.toLin' X))) := fun X => by
    let MX := Module.AEval' (Matrix.toLin' X)
    haveI : Module.Finite F2 MX := Module.Finite.equiv (Module.AEval'.of (Matrix.toLin' X))
    haveI : Finite MX := Module.finite_of_finite F2
    haveI : Finite (MX →ₗ[F2] MX →ₗ[F2] F2) :=
      Finite.of_injective (fun f x y => f x y) (fun _ _ h => by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; exact congrFun (congrFun h x) y)
    exact Fintype.ofFinite _
  have hsym_comm_card : ∀ X : Matrix (Fin n) (Fin n) F2, X.IsSymm →
      (Finset.univ.filter (fun Y : Matrix (Fin n) (Fin n) F2 => Y.IsSymm ∧ X * Y = Y * X)).card =
      Fintype.card (SymBalForm (Module.AEval' (Matrix.toLin' X))) := by
    intro X hX
    let M := Module.AEval' (Matrix.toLin' X)
    let eOf := Module.AEval'.of (Matrix.toLin' X)
    let dot : (Fin n → F2) → (Fin n → F2) → F2 := fun u v => ∑ a : Fin n, u a * v a
    have hX_adj : ∀ u v : Fin n → F2, dot (X.mulVec u) v = dot u (X.mulVec v) := by
      intro u v
      simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hs : X b a = X a b := by simpa [Matrix.transpose_apply] using congrFun (congrFun hX.eq a) b
      rw [hs]; ring
    have hX_act : ∀ u : Fin n → F2, eOf.symm ((Polynomial.X : F2X) • eOf u) = X.mulVec u := fun u => by
      rw [Module.AEval'.X_smul_of, eOf.symm_apply_apply]; rfl
    have hbal_iff : ∀ B : M →ₗ[F2] M →ₗ[F2] F2,
        (∀ r : F2X, ∀ x y : M, B (r • x) y = B x (r • y)) ↔
        (∀ x y : M, B ((Polynomial.X : F2X) • x) y = B x ((Polynomial.X : F2X) • y)) := by
      intro B; constructor
      · intro h x y; exact h Polynomial.X x y
      · intro hX' r; induction r using Polynomial.induction_on' with
        | add p q ihp ihq => intro x y; simp [add_smul, ihp, ihq]
        | monomial k c =>
          intro x y
          rw [show Polynomial.monomial k c = Polynomial.C c * Polynomial.X ^ k from Polynomial.C_mul_X_pow_eq_monomial.symm]
          rw [mul_smul, mul_smul]
          have hc : ∀ u v, B (Polynomial.C c • u) v = B u (Polynomial.C c • v) := fun u v => by
            rw [Module.AEval.C_smul, Module.AEval.C_smul]; simp
          have hXpow : ∀ (m : ℕ) (u v : M), B ((Polynomial.X : F2X) ^ m • u) v = B u ((Polynomial.X : F2X) ^ m • v) := by
            intro m; induction m with
            | zero => intro u v; simp
            | succ m ihm =>
              intro u v
              calc B ((Polynomial.X : F2X) ^ (m + 1) • u) v
                  = B ((Polynomial.X : F2X) • ((Polynomial.X : F2X) ^ m • u)) v := by rw [pow_succ', mul_smul]
                _ = B ((Polynomial.X : F2X) ^ m • u) ((Polynomial.X : F2X) • v) := hX' _ _
                _ = B u ((Polynomial.X : F2X) ^ m • ((Polynomial.X : F2X) • v)) := ihm u _
                _ = B u ((Polynomial.X : F2X) ^ (m + 1) • v) := by rw [← mul_smul, ← pow_succ]
          rw [hc, hXpow k x (Polynomial.C c • y), ← mul_smul, ← mul_smul, mul_comm]
    let toB : Matrix (Fin n) (Fin n) F2 → (M →ₗ[F2] M →ₗ[F2] F2) := fun Y =>
      { toFun := fun x =>
          { toFun := fun y => dot (Y.mulVec (eOf.symm x)) (eOf.symm y)
            map_add' := fun _ _ => by simp [dot, mul_add, Finset.sum_add_distrib]
            map_smul' := fun _ _ => by simp only [dot, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
        map_add' := fun _ _ => by ext y; simp [dot, Matrix.mulVec_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          apply LinearMap.ext; intro y
          dsimp only [dot, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          rw [map_smul, Matrix.mulVec_smul, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring }
    have htoB_bij : Function.Bijective toB := by
      constructor
      · intro Y₁ Y₂ heq; ext i j
        have := congrArg (fun B => B (eOf (Pi.single j 1)) (eOf (Pi.single i 1))) heq
        simpa [toB, dot, Matrix.mulVec, dotProduct, Pi.single_apply] using this
      · intro B
        refine ⟨Matrix.of fun i j => B (eOf (Pi.single j 1)) (eOf (Pi.single i 1)), ?_⟩
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        have hx : eOf.symm x = ∑ j : Fin n, eOf.symm x j • Pi.single j 1 := by
          funext k; simp [Finset.sum_apply, Pi.single_apply]
        have hy : eOf.symm y = ∑ i : Fin n, eOf.symm y i • Pi.single i 1 := by
          funext k; simp [Finset.sum_apply, Pi.single_apply]
        have hx' : x = ∑ j : Fin n, eOf.symm x j • eOf (Pi.single j 1) := by
          conv_lhs => rw [← eOf.apply_symm_apply x, hx, map_sum]
          simp [map_smul]
        have hy' : y = ∑ i : Fin n, eOf.symm y i • eOf (Pi.single i 1) := by
          conv_lhs => rw [← eOf.apply_symm_apply y, hy, map_sum]
          simp [map_smul]
        conv_rhs => rw [hx', hy']
        simp only [toB, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul, dot, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine Finset.card_bij (fun Y hY => ⟨toB Y, ?_, ?_⟩) ?_ ?_ ?_
    · intro x y
      have hYs : Y.IsSymm := (Finset.mem_filter.mp hY).2.1
      change dot (Y.mulVec (eOf.symm x)) (eOf.symm y) = dot (Y.mulVec (eOf.symm y)) (eOf.symm x)
      simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hs : Y b a = Y a b := by simpa [Matrix.transpose_apply] using congrFun (congrFun hYs.eq a) b
      rw [hs]; ring
    · exact (hbal_iff (toB Y)).mpr fun x y => by
        have hcomm : X * Y = Y * X := (Finset.mem_filter.mp hY).2.2
        change dot (Y.mulVec (eOf.symm ((Polynomial.X : F2X) • x))) (eOf.symm y) =
          dot (Y.mulVec (eOf.symm x)) (eOf.symm ((Polynomial.X : F2X) • y))
        rw [show eOf.symm ((Polynomial.X : F2X) • x) = X.mulVec (eOf.symm x) by
              have := hX_act (eOf.symm x); rwa [eOf.apply_symm_apply] at this,
            show eOf.symm ((Polynomial.X : F2X) • y) = X.mulVec (eOf.symm y) by
              have := hX_act (eOf.symm y); rwa [eOf.apply_symm_apply] at this,
            ← hX_adj, Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec]
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact htoB_bij.1 (congrArg Subtype.val h)
    · intro b _
      rcases b with ⟨B, hBsym, hBbal⟩
      have hex := htoB_bij.2 B
      let Y : Matrix (Fin n) (Fin n) F2 := hex.choose
      have hY_eq : toB Y = B := hex.choose_spec
      have happ : ∀ u v : M, toB Y u v = B u v := fun u v =>
        LinearMap.congr_fun (LinearMap.congr_fun hY_eq u) v
      have hYs : Y.IsSymm := by
        ext i j
        have hs : toB Y (eOf (Pi.single i 1)) (eOf (Pi.single j 1)) =
            toB Y (eOf (Pi.single j 1)) (eOf (Pi.single i 1)) := by
          rw [happ, happ]; exact hBsym _ _
        simpa [toB, dot, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply] using hs
      have hYc : X * Y = Y * X := by
        ext i j
        have hb : toB Y ((Polynomial.X : F2X) • eOf (Pi.single j 1)) (eOf (Pi.single i 1)) =
            toB Y (eOf (Pi.single j 1)) ((Polynomial.X : F2X) • eOf (Pi.single i 1)) := by
          rw [happ, happ]; exact hBbal Polynomial.X _ _
        change dot (Y.mulVec (eOf.symm ((Polynomial.X : F2X) • eOf (Pi.single j 1)))) (Pi.single i 1) =
          dot (Y.mulVec (Pi.single j 1)) (eOf.symm ((Polynomial.X : F2X) • eOf (Pi.single i 1))) at hb
        rw [hX_act, hX_act, ← hX_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hb
        simpa [dot, Matrix.mulVec, dotProduct, Pi.single_apply] using hb.symm
      exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYs, hYc⟩, Subtype.ext hY_eq⟩
  -- Bound each fiber S(f) * 2^(s(f)) ≤ 2^(n.choose 2 + 2 * n)
  have hfiber_bound : ∀ f ∈ Types,
      ∑ X ∈ SymMat.filter (fun X => typeOf X = f),
        (Finset.univ.filter (fun Y : Matrix (Fin n) (Fin n) F2 => Y.IsSymm ∧ X * Y = Y * X)).card
      ≤ 2 ^ (n.choose 2 + 2 * n) := by
    intro f _
    by_cases hne : (SymMat.filter (fun X => typeOf X = f)).Nonempty
    · obtain ⟨T, hT⟩ := hne
      have hTsym : T.IsSymm := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hTf : typeOf T = f := (Finset.mem_filter.mp hT).2
      let M := Module.AEval' (Matrix.toLin' T)
      haveI : Module.Finite F2 M := Module.Finite.equiv (Module.AEval'.of (Matrix.toLin' T))
      haveI : Module.Finite F2 (M →ₗ[F2X] M) := by
        haveI : Finite M := Module.finite_of_finite F2
        haveI : Finite (M →ₗ[F2X] M) := Finite.of_injective (fun f => (f : M → M)) DFunLike.coe_injective
        exact Module.Finite.of_finite
      haveI : Module.Finite F2 (M →ₗ[F2] M →ₗ[F2] F2) := inferInstance
      haveI : Finite (M →ₗ[F2] M →ₗ[F2] F2) := Module.finite_of_finite F2
      haveI : Finite (SymBalForm M) := Subtype.finite
      haveI : Module.Finite F2 (SymBalForm M) := Module.Finite.of_finite
      let s := Module.finrank F2 (SymBalForm M)
      let c := Module.finrank F2 (M →ₗ[F2X] M)
      have h2s : 2 * s = n + c := by
        obtain ⟨r, p, hp, a, _, _, ⟨eqv⟩⟩ := hdecomp_ex T
        let D := ⨁ i : Fin r, CycMod (p i) (a i)
        have hD_s : Module.finrank F2 (SymBalForm M) = Module.finrank F2 (SymBalForm D) :=
          (symBalFormEquiv (M₁ := M) (M₂ := D) eqv).finrank_eq
        have hD_c : Module.finrank F2 (M →ₗ[F2X] M) = Module.finrank F2 (D →ₗ[F2X] D) :=
          (endEquiv (M₁ := M) (M₂ := D) eqv).finrank_eq
        have hD_n : Module.finrank F2 D = n := by
          rw [← (eqv.restrictScalars F2).finrank_eq, (Module.AEval'.of (Matrix.toLin' T)).symm.finrank_eq,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        change 2 * Module.finrank F2 (SymBalForm M) = n + Module.finrank F2 (M →ₗ[F2X] M)
        rw [hD_s, hD_c, ← hD_n]
        exact directSum_bal_dim_eq p hp a
      have hcard_each : ∀ X ∈ SymMat.filter (fun X => typeOf X = f),
          (Finset.univ.filter (fun Y : Matrix (Fin n) (Fin n) F2 => Y.IsSymm ∧ X * Y = Y * X)).card = 2 ^ s := by
        intro X hX
        have hXs : X.IsSymm := (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2
        have hXf : typeOf X = typeOf T := (Finset.mem_filter.mp hX).2.trans hTf.symm
        obtain ⟨eXT⟩ := hsim_of_eq X T hXf
        rw [hsym_comm_card X hXs]
        rw [Fintype.card_congr (symBalFormEquiv (M₁ := Module.AEval' (Matrix.toLin' X)) (M₂ := M) eXT).toEquiv]
        exact card_symBalForm_eq_pow (M := M)
      rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
      -- Bound S(f) * |C_GL(T)| ≤ |G_sym(T)| ≤ 2^s * |O(β)| ≤ 2^s * 2^N
      let GLn := Matrix.GeneralLinearGroup (Fin n) F2
      let Gsym := Finset.univ.filter (fun g : GLn => ((g⁻¹ : GLn).val * T * g.val).IsSymm)
      let CGL := Finset.univ.filter (fun g : GLn => g.val * T = T * g.val)
      have hGsym_ge : (SymMat.filter (fun X => typeOf X = f)).card * CGL.card ≤ Gsym.card := by
        have hfib_ge : ∀ X ∈ SymMat.filter (fun X => typeOf X = f),
            CGL.card ≤ (Gsym.filter (fun g => (g⁻¹ : GLn).val * T * g.val = X)).card := by
          intro X hX
          have hXs : X.IsSymm := (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2
          obtain ⟨eXT⟩ := hsim_of_eq X T ((Finset.mem_filter.mp hX).2.trans hTf.symm)
          -- Convert eXT : AEval' X ≃ₗ[F2X] AEval' T into g₀ : GLn with g₀⁻¹ * T * g₀ = X
          let eOfX := Module.AEval'.of (Matrix.toLin' X)
          let eOfT := Module.AEval'.of (Matrix.toLin' T)
          let linEq : (Fin n → F2) ≃ₗ[F2] (Fin n → F2) :=
            eOfX.trans ((eXT.restrictScalars F2).trans eOfT.symm)
          let g0 : GLn :=
            ⟨LinearMap.toMatrix' linEq.toLinearMap, LinearMap.toMatrix' linEq.symm.toLinearMap,
              by rw [← LinearMap.toMatrix'_comp]; ext i j; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply],
              by rw [← LinearMap.toMatrix'_comp]; ext i j; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]⟩
          have hg0_conj : (g0⁻¹ : GLn).val * T * g0.val = X := by
            have hcomm : T * g0.val = g0.val * X := by
              apply Matrix.toLin'.injective
              apply LinearMap.ext; intro v
              simp only [Matrix.toLin'_mul, LinearMap.comp_apply, g0, Matrix.toLin'_toMatrix']
              change (Matrix.toLin' T) (eOfT.symm (eXT (eOfX v))) = eOfT.symm (eXT (eOfX ((Matrix.toLin' X) v)))
              rw [← Module.AEval'.of_symm_X_smul, ← Module.AEval'.X_smul_of]
              exact congrArg eOfT.symm (eXT.map_smul (Polynomial.X : F2X) (eOfX v)).symm
            calc (g0⁻¹ : GLn).val * T * g0.val = (g0⁻¹ : GLn).val * (T * g0.val) := by rw [Matrix.mul_assoc]
              _ = (g0⁻¹ : GLn).val * (g0.val * X) := by rw [hcomm]
              _ = ((g0⁻¹ * g0 : GLn).val) * X := by rw [← Matrix.mul_assoc]; rfl
              _ = X := by rw [inv_mul_cancel]; exact Matrix.one_mul X
          refine Finset.card_le_card_of_injOn (fun c => c * g0) (fun c hc => ?_) (fun c₁ _ c₂ _ h => mul_right_cancel h)
          have hcm : c.val * T = T * c.val := (Finset.mem_filter.mp hc).2
          have hconj : ((c * g0)⁻¹ : GLn).val * T * (c * g0).val = X := by
            rw [show (c * g0)⁻¹ = g0⁻¹ * c⁻¹ from mul_inv_rev c g0, Units.val_mul, Units.val_mul]
            calc (g0⁻¹ : GLn).val * (c⁻¹ : GLn).val * T * (c.val * g0.val)
                = (g0⁻¹ : GLn).val * ((c⁻¹ : GLn).val * (T * c.val)) * g0.val := by simp only [Matrix.mul_assoc]
              _ = (g0⁻¹ : GLn).val * ((c⁻¹ : GLn).val * (c.val * T)) * g0.val := by rw [← hcm]
              _ = (g0⁻¹ : GLn).val * T * g0.val := by
                  rw [← Matrix.mul_assoc (c⁻¹ : GLn).val c.val T, show (c⁻¹ : GLn).val * c.val = 1 by
                    exact congrArg Units.val (inv_mul_cancel c), Matrix.one_mul]
              _ = X := hg0_conj
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj.symm ▸ hXs⟩, hconj⟩
        calc (SymMat.filter (fun X => typeOf X = f)).card * CGL.card
            = ∑ _X ∈ SymMat.filter (fun X => typeOf X = f), CGL.card := by simp
          _ ≤ ∑ X ∈ SymMat.filter (fun X => typeOf X = f),
                (Gsym.filter (fun g => (g⁻¹ : GLn).val * T * g.val = X)).card :=
              Finset.sum_le_sum hfib_ge
          _ ≤ Gsym.card := by
              rw [← Finset.card_biUnion]
              · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
              · intro X₁ _ X₂ _ hne; refine Finset.disjoint_left.mpr fun g h1 h2 => hne ?_
                exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      have hGsym_le : Gsym.card ≤ 2 ^ s * 2 ^ n.choose 2 := sym_Gsym_le T
      -- Lower bound |C_GL(T)| * 2^n ≥ 2^c
      have hCGL_lb : 2 ^ c ≤ 2 ^ n * CGL.card := by
        obtain ⟨r, p, hp, a, ha, hdim, ⟨eqv⟩⟩ := hdecomp_ex T
        exact sym_CGL_lb T r p hp a ha hdim eqv
      have hCGL_pos : 0 < CGL.card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      have hmul : (SymMat.filter (fun X => typeOf X = f)).card * 2 ^ s * CGL.card ≤
          2 ^ (n.choose 2 + 2 * n) * CGL.card := by
        have h1 : (SymMat.filter (fun X => typeOf X = f)).card * CGL.card ≤ 2 ^ s * 2 ^ n.choose 2 :=
          hGsym_ge.trans hGsym_le
        calc (SymMat.filter (fun X => typeOf X = f)).card * 2 ^ s * CGL.card
            = ((SymMat.filter (fun X => typeOf X = f)).card * CGL.card) * 2 ^ s := by ring
          _ ≤ (2 ^ s * 2 ^ n.choose 2) * 2 ^ s := Nat.mul_le_mul_right _ h1
          _ = 2 ^ n.choose 2 * 2 ^ (2 * s) := by rw [two_mul, pow_add]; ring
          _ = 2 ^ n.choose 2 * (2 ^ n * 2 ^ c) := by rw [h2s, pow_add]
          _ ≤ 2 ^ n.choose 2 * (2 ^ n * (2 ^ n * CGL.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCGL_lb)
          _ = 2 ^ (n.choose 2 + 2 * n) * CGL.card := by rw [pow_add, two_mul, pow_add]; ring
      exact Nat.le_of_mul_le_mul_right hmul hCGL_pos
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact Nat.zero_le _
  calc symCommCount n
      = ∑ X ∈ SymMat, (Finset.univ.filter (fun Y : Matrix (Fin n) (Fin n) F2 => Y.IsSymm ∧ X * Y = Y * X)).card := by
        unfold symCommCount
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := SymMat)
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)]
        refine Finset.sum_congr rfl fun X hX => ?_
        have hXs := (Finset.mem_filter.mp hX).2
        refine Finset.card_bij (fun p _ => p.2)
          (fun p hp => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have h2 := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.1, h2 ▸ h1.2.2⟩)
          (fun p₁ h₁ p₂ h₂ heq => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)
          (fun Y hY => ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXs, (Finset.mem_filter.mp hY).2.1, (Finset.mem_filter.mp hY).2.2⟩, rfl⟩, rfl⟩)
    _ = ∑ f ∈ Types, ∑ X ∈ SymMat.filter (fun X => typeOf X = f),
          (Finset.univ.filter (fun Y : Matrix (Fin n) (Fin n) F2 => Y.IsSymm ∧ X * Y = Y * X)).card :=
        (Finset.sum_fiberwise_of_maps_to (fun X _ => htype_mem X) _).symm
    _ ≤ ∑ _f ∈ Types, 2 ^ (n.choose 2 + 2 * n) := Finset.sum_le_sum hfiber_bound
    _ = Types.card * 2 ^ (n.choose 2 + 2 * n) := by simp
    _ ≤ 2 ^ (2 * n + 5) * 2 ^ (n.choose 2 + 2 * n) := Nat.mul_le_mul_right _ (card_rcf_types_le n)
    _ = 2 ^ (n.choose 2 + 4 * n + 5) := by rw [← pow_add]; congr 1; omega

end OMA.P_mo_185742_c2

theorem OMA.solution : type_of% @OMA.S_mo_185742_c2.main := by
  have hnorm_le : ∀ n : ℕ,
      OMA.S_mo_185742_c2.normalSignCount n ≤ 2 ^ (n.choose 2 + 5 * n + 5) ∧
      OMA.S_mo_185742_c2.normalCount n ≤ 2 ^ (n.choose 2 + 5 * n + 5) := fun n => by
    have h1 : OMA.S_mo_185742_c2.normalSignCount n ≤ 2 ^ (n.choose 2 + 5 * n + 5) :=
      calc OMA.S_mo_185742_c2.normalSignCount n
          ≤ 2 ^ n * OMA.S_mo_185742_c2.symCommCount n := OMA.P_mo_185742_c2.rank_duality_bound n
        _ ≤ 2 ^ n * 2 ^ (n.choose 2 + 4 * n + 5) := Nat.mul_le_mul_left _ (OMA.P_mo_185742_c2.symCommCount_le n)
        _ = 2 ^ (n.choose 2 + 5 * n + 5) := by rw [← pow_add]; congr 1; omega
    exact ⟨h1, (OMA.P_mo_185742_c2.affine_transfer n).trans h1⟩
  refine ⟨⟨OMA.P_mo_185742_c2.normalCount_2_eq, OMA.P_mo_185742_c2.normalCount_3_eq⟩,
    OMA.P_mo_185742_c2.symm_lower_bound,
    OMA.P_mo_185742_c2.affine_transfer,
    OMA.P_mo_185742_c2.witness_U,
    OMA.P_mo_185742_c2.rank_duality_bound,
    OMA.P_mo_185742_c2.symCommCount_le,
    hnorm_le,
    fun n => ⟨(Nat.pow_le_pow_right (by omega) (le_refl _)).trans (OMA.P_mo_185742_c2.symm_lower_bound (2 * n)).1,
      by simpa [show 5 * (2 * n) = 10 * n by omega] using (hnorm_le (2 * n)).2⟩,
    ⟨15, fun n hn => by
      constructor
      · have hlo : 2 ^ ((2 * n).choose 2) ≤ OMA.S_mo_185742_c2.normalCount (2 * n) :=
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans
            (OMA.P_mo_185742_c2.symm_lower_bound (2 * n)).1
        have hlo_r : (2 : ℝ) ^ ((2 * n).choose 2) ≤ (OMA.S_mo_185742_c2.normalCount (2 * n) : ℝ) := by
          exact_mod_cast hlo
        simpa [Real.rpow_natCast] using hlo_r
      · have hhi : OMA.S_mo_185742_c2.normalCount (2 * n) ≤ 2 ^ ((2 * n).choose 2 + 15 * n) :=
          (hnorm_le (2 * n)).2.trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hhi_r : (OMA.S_mo_185742_c2.normalCount (2 * n) : ℝ) ≤ (2 : ℝ) ^ ((2 * n).choose 2 + 15 * n) := by
          exact_mod_cast hhi
        simpa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_mul] using hhi_r⟩⟩
