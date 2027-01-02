import OMAStatements.S_oeis_a392338

-- Credit: @hafidh561 (#174898) and @Volkopat for earlier proofs.
namespace OMA.P_oeis_a392338

open Matrix BigOperators Finset
open OMA.S_oeis_a392338

private lemma q0 {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma q1 {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n).val = 2 := by
  change 2 % n = 2
  exact Nat.mod_eq_of_lt (by omega)

private lemma q2 {n : ℕ} [NeZero n] (i j : Fin n) :
    (⟨(j.val + n - i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin n) = j - i := by
  ext
  rw [Fin.val_sub]
  dsimp only
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  by_cases h0 : i.val = 0
  · simp [h0]
  · have h1 : (n - i.val) % n = n - i.val := Nat.mod_eq_of_lt (by omega)
    have h2 : n - i.val + j.val = j.val + n - i.val := by omega
    rw [h2]

private lemma q3 {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    circulantMatrix n σ i j = ((σ (j - i)).val : ℤ) := by
  unfold circulantMatrix
  rw [q2]

private lemma q4 (m : ℕ) :
    ∑ x : Fin (2 * m + 1), (x.val : ℤ) = (m : ℤ) * (2 * m + 1 : ℤ) := by
  have hnat : ∑ x : Fin (2 * m + 1), x.val = m * (2 * m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k)]
    have h2 := Finset.sum_range_id_mul_two (2 * m + 1)
    have h3 : (2 * m + 1) * (2 * m + 1 - 1) = (m * (2 * m + 1)) * 2 := by
      rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring
    linarith
  exact_mod_cast hnat

private lemma q5 (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 1)))
    (i : Fin (2 * m + 1)) :
    ∑ j : Fin (2 * m + 1), circulantMatrix (2 * m + 1) σ i j =
      (m : ℤ) * (2 * m + 1 : ℤ) := by
  simp_rw [q3]
  let e : Fin (2 * m + 1) ≃ Fin (2 * m + 1) := (Equiv.subRight i).trans σ
  have h : ∑ j : Fin (2 * m + 1), ((σ (j - i)).val : ℤ) =
      ∑ x : Fin (2 * m + 1), (x.val : ℤ) :=
    Equiv.sum_comp e (fun x : Fin (2 * m + 1) => (x.val : ℤ))
  rw [h, q4]

private lemma q6 (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 1)))
    (j : Fin (2 * m + 1)) :
    ∑ i : Fin (2 * m + 1), circulantMatrix (2 * m + 1) σ i j =
      (m : ℤ) * (2 * m + 1 : ℤ) := by
  simp_rw [q3]
  let e : Fin (2 * m + 1) ≃ Fin (2 * m + 1) := (Equiv.subLeft j).trans σ
  have h : ∑ i : Fin (2 * m + 1), ((σ (j - i)).val : ℤ) =
      ∑ x : Fin (2 * m + 1), (x.val : ℤ) :=
    Equiv.sum_comp e (fun x : Fin (2 * m + 1) => (x.val : ℤ))
  rw [h, q4]

private lemma q7 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i₀ : Fin n) :
    (M.updateRow i₀ (fun j => ∑ i : Fin n, M i j)).det = M.det := by
  have hrow : (fun j => ∑ i : Fin n, M i j) = ∑ i : Fin n, (1 : ℤ) • M i := by
    ext j; rw [Finset.sum_apply]; simp
  rw [hrow, Matrix.det_updateRow_sum, one_smul]

private lemma q8 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j₀ : Fin n) :
    (M.updateCol j₀ (fun i => ∑ j : Fin n, M i j)).det = M.det := by
  have h1 : (M.updateCol j₀ (fun i => ∑ j : Fin n, M i j))ᵀ =
      Mᵀ.updateRow j₀ (fun i => ∑ j : Fin n, Mᵀ j i) := by
    ext a b
    by_cases h : a = j₀
    · subst h; simp
    · simp [h]
  rw [← Matrix.det_transpose, h1, q7, Matrix.det_transpose]

private lemma q9 (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 1))) :
    ((m : ℤ) * ((2 * m + 1 : ℤ) ^ 2)) ∣ (circulantMatrix (2 * m + 1) σ).det := by
  let C := circulantMatrix (2 * m + 1) σ
  let B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ := C.updateRow 0 (fun _ => 1)
  have h1 : C.det = ((m : ℤ) * (2 * m + 1 : ℤ)) * B.det := by
    have hsum : C.updateRow 0 (fun j => ∑ i : Fin (2 * m + 1), C i j) =
        B.updateRow 0 (((m : ℤ) * (2 * m + 1 : ℤ)) • (fun _ : Fin (2 * m + 1) => (1 : ℤ))) := by
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, mul_one]
        exact q6 m σ j
      · simp [B, hi]
    calc C.det = (C.updateRow 0 (fun j => ∑ i : Fin (2 * m + 1), C i j)).det :=
          (q7 C 0).symm
      _ = (B.updateRow 0 (((m : ℤ) * (2 * m + 1 : ℤ)) • (fun _ : Fin (2 * m + 1) => (1 : ℤ)))).det := by
          rw [hsum]
      _ = ((m : ℤ) * (2 * m + 1 : ℤ)) * (B.updateRow 0 (fun _ => 1)).det :=
          Matrix.det_updateRow_smul _ _ _ _
      _ = ((m : ℤ) * (2 * m + 1 : ℤ)) * B.det := by
        have hB : B.updateRow 0 (fun _ => 1) = B := by ext i j; by_cases hi : i = 0 <;> simp [B, hi]
        rw [hB]
  let B' : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ :=
    B.updateCol 0 (fun i => if i = 0 then 1 else (m : ℤ))
  have h2 : B.det = (2 * m + 1 : ℤ) * B'.det := by
    have hcol : B.updateCol 0 (fun i => ∑ j : Fin (2 * m + 1), B i j) =
        B'.updateCol 0 ((2 * m + 1 : ℤ) • (fun i : Fin (2 * m + 1) => if i = 0 then (1 : ℤ) else (m : ℤ))) := by
      ext i j
      by_cases hj : j = 0
      · subst hj
        simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = 0
        · subst hi
          simp [B]
        · simp only [hi, ↓reduceIte]
          have hBi : ∀ x : Fin (2 * m + 1), B i x = circulantMatrix (2 * m + 1) σ i x := by
            intro x; simp [B, C, hi]
          simp_rw [hBi]
          rw [q5 m σ i]
          ring
      · simp [B', hj]
    calc B.det = (B.updateCol 0 (fun i => ∑ j : Fin (2 * m + 1), B i j)).det :=
          (q8 B 0).symm
      _ = (B'.updateCol 0 ((2 * m + 1 : ℤ) •
            (fun i : Fin (2 * m + 1) => if i = 0 then (1 : ℤ) else (m : ℤ)))).det := by rw [hcol]
      _ = (2 * m + 1 : ℤ) * (B'.updateCol 0 (fun i => if i = 0 then (1 : ℤ) else (m : ℤ))).det :=
          Matrix.det_updateCol_smul _ _ _ _
      _ = (2 * m + 1 : ℤ) * B'.det := by
        have hB' : B'.updateCol 0 (fun i => if i = 0 then (1 : ℤ) else (m : ℤ)) = B' := by
          ext i j; by_cases hj : j = 0 <;> simp [B', hj]
        rw [hB']
  refine ⟨B'.det, ?_⟩
  rw [h1, h2]
  ring

private lemma q10 (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 1)))
    (hdet : (circulantMatrix (2 * m + 1) σ).det ≠ 0) :
    a084367 m ≤ (circulantMatrix (2 * m + 1) σ).det.natAbs := by
  obtain ⟨q, hq⟩ := q9 m σ
  have hq0 : q ≠ 0 := by
    intro h0; apply hdet; rw [hq, h0, mul_zero]
  have habs : (circulantMatrix (2 * m + 1) σ).det.natAbs = a084367 m * q.natAbs := by
    rw [hq, Int.natAbs_mul]
    unfold a084367
    have hpos : (((m : ℤ) * ((2 * m + 1 : ℤ) ^ 2))).natAbs = m * (2 * m + 1) ^ 2 := by
      have : (m : ℤ) * ((2 * m + 1 : ℤ) ^ 2) = ((m * (2 * m + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [hpos]
  rw [habs]
  have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
  exact Nat.le_mul_of_pos_right _ hq1

-- Part 2: Explicit permutation σ₀ achieving det = m * (2 * m + 1)^2

private def q11 (m : ℕ) (k : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h0 : k.val = 0 then ⟨0, by omega⟩
  else if hodd : k.val % 2 = 1 then ⟨2 * m + 1 - k.val, by omega⟩
  else ⟨k.val - 1, by omega⟩

private def q12 (m : ℕ) (y : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h0 : y.val = 0 then ⟨0, by omega⟩
  else if heven : y.val % 2 = 0 then ⟨2 * m + 1 - y.val, by omega⟩
  else ⟨y.val + 1, by omega⟩

private def q13 (m : ℕ) : Equiv.Perm (Fin (2 * m + 1)) where
  toFun := q11 m
  invFun := q12 m
  left_inv k := by
    ext
    unfold q11 q12
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases hodd : k.val % 2 = 1
      · simp only [h0, hodd, ↓reduceDIte]
        have h1 : 2 * m + 1 - k.val ≠ 0 := by omega
        have h2 : (2 * m + 1 - k.val) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceDIte]
        omega
      · simp only [h0, hodd, ↓reduceDIte]
        have h1 : k.val - 1 ≠ 0 := by omega
        have h2 : ¬ ((k.val - 1) % 2 = 0) := by omega
        simp only [h1, h2, ↓reduceDIte]
        omega
  right_inv y := by
    ext
    unfold q11 q12
    by_cases h0 : y.val = 0
    · simp [h0]
    · by_cases heven : y.val % 2 = 0
      · simp only [h0, heven, ↓reduceDIte]
        have h1 : 2 * m + 1 - y.val ≠ 0 := by omega
        have h2 : (2 * m + 1 - y.val) % 2 = 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        omega
      · simp only [h0, heven, ↓reduceDIte]
        have h1 : y.val + 1 ≠ 0 := by omega
        have h2 : ¬ ((y.val + 1) % 2 = 1) := by omega
        simp only [h1, h2, ↓reduceDIte]
        omega

private def q14 (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if j = i + 1 then 1 else 0

private lemma q15 (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (q14 n * M) i j = M (i + 1) j := by
  simp only [Matrix.mul_apply, q14]
  rw [Finset.sum_eq_single (i + 1)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma q16 (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    ((1 + q14 n) * M) i j = M i j + M (i + 1) j := by
  rw [add_mul, one_mul, Matrix.add_apply, q15]

private lemma q17 (m : ℕ) (hm : 1 ≤ m) (d : Fin (2 * m + 1)) :
    ((q13 m d).val : ℤ) + 2 * ((q13 m (d - 1)).val : ℤ) + ((q13 m (d - 2)).val : ℤ) =
      4 * (m : ℤ) + (if d = (2 : Fin (2 * m + 1)) then 1 else 0) -
        (if d = (1 : Fin (2 * m + 1)) then 1 else 0) := by
  have h1val : (1 : Fin (2 * m + 1)).val = 1 := q0 (by omega)
  have h2val : (2 : Fin (2 * m + 1)).val = 2 := q1 (by omega)
  have hdlt : d.val < 2 * m + 1 := d.isLt
  have hd_sub1 : (d - 1).val = if d.val = 0 then 2 * m else d.val - 1 := by
    have hv := congrArg Fin.val (q2 (1 : Fin (2 * m + 1)) d)
    dsimp only at hv
    rw [h1val] at hv
    rw [← hv]
    split_ifs with h0
    · rw [h0, show 0 + (2 * m + 1) - 1 = 2 * m by omega]; exact Nat.mod_eq_of_lt (by omega)
    · have : d.val + (2 * m + 1) - 1 = (d.val - 1) + (2 * m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_sub2 : (d - 2).val = if d.val = 0 then 2 * m - 1 else if d.val = 1 then 2 * m else d.val - 2 := by
    have hv := congrArg Fin.val (q2 (2 : Fin (2 * m + 1)) d)
    dsimp only at hv
    rw [h2val] at hv
    rw [← hv]
    split_ifs with h0 h1
    · rw [h0, show 0 + (2 * m + 1) - 2 = 2 * m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · rw [h1, show 1 + (2 * m + 1) - 2 = 2 * m by omega]; exact Nat.mod_eq_of_lt (by omega)
    · have : d.val + (2 * m + 1) - 2 = (d.val - 2) + (2 * m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hval : ∀ x : Fin (2 * m + 1),
      (q13 m x).val =
        if x.val = 0 then 0 else if x.val % 2 = 1 then 2 * m + 1 - x.val else x.val - 1 := by
    intro x
    change (q11 m x).val = _
    unfold q11
    split_ifs <;> rfl
  have hd1_iff : d = (1 : Fin (2 * m + 1)) ↔ d.val = 1 := by
    constructor
    · intro h; rw [h, h1val]
    · intro h; ext; rw [h, h1val]
  have hd2_iff : d = (2 : Fin (2 * m + 1)) ↔ d.val = 2 := by
    constructor
    · intro h; rw [h, h2val]
    · intro h; ext; rw [h, h2val]
  rw [hval d, hval (d - 1), hval (d - 2), hd_sub1, hd_sub2]
  simp only [hd1_iff, hd2_iff]
  by_cases h0 : d.val = 0
  · simp only [h0, ↓reduceIte]
    have h2m0 : 2 * m ≠ 0 := by omega
    have h2mp : ¬ ((2 * m) % 2 = 1) := by omega
    have h2m10 : 2 * m - 1 ≠ 0 := by omega
    have h2m1p : (2 * m - 1) % 2 = 1 := by omega
    simp only [h2m0, h2mp, h2m10, h2m1p,
      show ¬ ((0 : ℕ) = 2) by omega, show ¬ ((0 : ℕ) = 1) by omega, ↓reduceIte]
    omega
  · by_cases h1 : d.val = 1
    · simp only [h1, ↓reduceIte]
      have h10 : (1 : ℕ) ≠ 0 := by omega
      have h2m0 : 2 * m ≠ 0 := by omega
      have h2mp : ¬ ((2 * m) % 2 = 1) := by omega
      simp only [h10, h2m0, h2mp, show (1 : ℕ) - 1 = 0 by omega,
        show ¬ ((1 : ℕ) = 2) by omega, ↓reduceIte]
      omega
    · by_cases h2 : d.val = 2
      · simp only [h2, ↓reduceIte]
        have h20 : (2 : ℕ) ≠ 0 := by omega
        have h2p : ¬ ((2 : ℕ) % 2 = 1) := by omega
        have h10 : (2 - 1 : ℕ) ≠ 0 := by omega
        have h1p : (2 - 1 : ℕ) % 2 = 1 := by omega
        simp only [h20, h2p, h10, h1p, show (2 : ℕ) - 2 = 0 by omega,
          show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte]
        omega
      · simp only [h0, h1, h2, ↓reduceIte]
        have hdm1 : d.val - 1 ≠ 0 := by omega
        have hdm2 : d.val - 2 ≠ 0 := by omega
        by_cases hodd : d.val % 2 = 1
        · have hdm1p : ¬ ((d.val - 1) % 2 = 1) := by omega
          have hdm2p : (d.val - 2) % 2 = 1 := by omega
          simp only [hdm1, hdm2, hodd, hdm1p, hdm2p, ↓reduceIte]
          omega
        · have hdm1p : (d.val - 1) % 2 = 1 := by omega
          have hdm2p : ¬ ((d.val - 2) % 2 = 1) := by omega
          simp only [hdm1, hdm2, hodd, hdm1p, hdm2p, ↓reduceIte]
          omega

private def Jmat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun _ _ => 1

private lemma q18 (m : ℕ) (hm : 1 ≤ m) :
    (1 + q14 (2 * m + 1)) * (1 + q14 (2 * m + 1)) *
      circulantMatrix (2 * m + 1) (q13 m) =
    q14 (2 * m + 1) * ((4 * (m : ℤ)) • Jmat (2 * m + 1) + q14 (2 * m + 1) - 1) := by
  ext i j
  rw [Matrix.mul_assoc, q16, q16, q16]
  rw [q15]
  simp only [q3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Jmat, smul_eq_mul, mul_one, q14, Matrix.one_apply]
  have h2eq : (2 : Fin (2 * m + 1)) = 1 + 1 := by
    ext
    rw [q1 (by omega)]
    change 2 = ((1 : Fin (2 * m + 1)).val + (1 : Fin (2 * m + 1)).val) % (2 * m + 1)
    rw [q0 (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsub1 : j - (i + 1) = (j - i) - 1 := by abel
  have hsub2 : j - (i + 1 + 1) = (j - i) - 2 := by rw [h2eq]; abel
  rw [hsub1, hsub2]
  have hlin : ((q13 m (j - i)).val : ℤ) + ((q13 m (j - i - 1)).val : ℤ) +
      (((q13 m (j - i - 1)).val : ℤ) + ((q13 m (j - i - 2)).val : ℤ)) =
      ((q13 m (j - i)).val : ℤ) + 2 * ((q13 m (j - i - 1)).val : ℤ) +
      ((q13 m (j - i - 2)).val : ℤ) := by ring
  rw [hlin, q17 m hm (j - i)]
  have heq1 : (j - i = 1) ↔ (i + 1 = j) := by
    constructor
    · intro h; calc i + 1 = i + (j - i) := by rw [h]
        _ = j := by abel
    · intro h; rw [← h]; abel
  have heq2 : (j - i = 2) ↔ (j = i + 1 + 1) := by
    constructor
    · intro h; rw [h2eq] at h
      calc j = (j - i) + i := by abel
        _ = (1 + 1) + i := by rw [h]
        _ = i + 1 + 1 := by abel
    · intro h; rw [h, h2eq]; abel
  simp only [heq1, heq2]

private lemma q21 {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1).val = if i.val + 1 = n then 0 else i.val + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases h1 : n = 1
  · subst h1; simp
  · have h1v : (1 : Fin n).val = 1 := q0 (by omega)
    change (i.val + (1 : Fin n).val) % n = _
    rw [h1v]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)

private lemma q29 (m : ℕ) (_hm : 1 ≤ m) :
    Equiv.Perm.sign (Equiv.addRight (1 : Fin (2 * m + 1))) = 1 := by
  have e : Equiv.addRight (1 : Fin (2*m+1)) = finRotate (2*m+1) := by
    ext i
    rw [finRotate_apply]
    rfl
  rw [e, sign_finRotate, Nat.add_sub_cancel, pow_mul]
  simp

private lemma q30 {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i ≠ i + 1 := by
  intro h
  have h0 : (0 : Fin n) = 1 := by
    have := congrArg (fun x => x - i) h; simpa using this
  have hv := congrArg Fin.val h0
  rw [Fin.val_zero, q0 hn] at hv
  omega

private lemma q31 (m : ℕ) (hm : 1 ≤ m) :
    (1 + q14 (2 * m + 1)).det = 2 := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hterm : ∀ τ : Equiv.Perm (Fin (2 * m + 1)),
      (∏ i : Fin (2 * m + 1), (1 + q14 (2 * m + 1))ᵀ (τ i) i) ≠ 0 →
      τ = 1 ∨ τ = Equiv.addRight (1 : Fin (2 * m + 1)) := by
    intro τ hne
    have hall : ∀ i : Fin (2 * m + 1), τ i = i ∨ τ i = i + 1 := by
      intro i
      have hi : (1 + q14 (2 * m + 1))ᵀ (τ i) i ≠ 0 := by
        intro h0; apply hne
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, q14] at hi
      by_cases h1 : i = τ i
      · exact Or.inl h1.symm
      · by_cases h2 : τ i = i + 1
        · exact Or.inr h2
        · exfalso; apply hi; simp [h1, h2]
    by_cases hfix : ∃ i : Fin (2 * m + 1), τ i = i
    · left
      obtain ⟨i₀, hi₀⟩ := hfix
      have hstep : ∀ i : Fin (2 * m + 1), τ i = i → τ (i - 1) = i - 1 := by
        intro i hi
        rcases hall (i - 1) with h | h
        · exact h
        · exfalso
          rw [sub_add_cancel] at h
          have hinj : i - 1 = i := τ.injective (h.trans hi.symm)
          have h10 : (i - 1) + 1 = i + 1 := congrArg (· + 1) hinj
          rw [sub_add_cancel] at h10
          exact q30 hn i h10
      have hiter : ∀ k : ℕ, τ (i₀ - k • (1 : Fin (2 * m + 1))) =
          i₀ - k • (1 : Fin (2 * m + 1)) := by
        intro k
        induction k with
        | zero => simpa using hi₀
        | succ k ih =>
          have heq : i₀ - (k + 1) • (1 : Fin (2 * m + 1)) =
              (i₀ - k • (1 : Fin (2 * m + 1))) - 1 := by
            rw [add_nsmul, one_nsmul]; abel
          rw [heq]; exact hstep _ ih
      have hnsmul : ∀ k : ℕ, (k • (1 : Fin (2 * m + 1))).val = k % (2 * m + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [add_nsmul, one_nsmul, q21, ih]
          have hmod : (k + 1) % (2 * m + 1) = (k % (2 * m + 1) + 1) % (2 * m + 1) := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * m + 1 by omega)]
          rw [hmod]
          have hklt : k % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt _ (by omega)
          split_ifs with h
          · rw [h, Nat.mod_self]
          · exact (Nat.mod_eq_of_lt (by omega)).symm
      ext i
      have hk := hiter (i₀ - i).val
      have hcast : (i₀ - i).val • (1 : Fin (2 * m + 1)) = i₀ - i := by
        ext
        rw [hnsmul, Nat.mod_eq_of_lt (i₀ - i).isLt]
      rw [hcast, sub_sub_cancel] at hk
      exact congrArg Fin.val hk
    · right
      push Not at hfix
      ext i
      rcases hall i with h | h
      · exact absurd h (hfix i)
      · exact congrArg Fin.val h
  have h1ne : (1 : Equiv.Perm (Fin (2 * m + 1))) ≠ Equiv.addRight (1 : Fin (2 * m + 1)) := by
    intro h
    have h0 := congrArg (fun f => f 0) h
    exact q30 hn 0 h0
  rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin (2 * m + 1))) (Equiv.addRight (1 : Fin (2 * m + 1)))]
  · have hp1 : ∏ i : Fin (2 * m + 1),
        (1 + q14 (2 * m + 1))ᵀ ((1 : Equiv.Perm (Fin (2 * m + 1))) i) i = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp [q14, q30 hn i]
    have hp2 : ∏ i : Fin (2 * m + 1),
        (1 + q14 (2 * m + 1))ᵀ (Equiv.addRight (1 : Fin (2 * m + 1)) i) i = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp [q14, q30 hn i]
    rw [map_one, q29 m hm, hp1, hp2]
    norm_num
  · exact h1ne
  · intro τ _ hne
    have hz : ∏ i : Fin (2 * m + 1), (1 + q14 (2 * m + 1))ᵀ (τ i) i = 0 := by
      by_contra h
      rcases hterm τ h with rfl | rfl
      · exact hne.1 rfl
      · exact hne.2 rfl
    rw [hz, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma q32 (m : ℕ) (hm : 1 ≤ m) :
    (q14 (2 * m + 1)).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rw [Finset.sum_eq_single (Equiv.addRight (1 : Fin (2 * m + 1)))]
  · rw [q29 m hm]
    simp [q14]
  · intro τ _ hne
    have hex : ∃ i : Fin (2 * m + 1), τ i ≠ i + 1 := by
      by_contra hall; push Not at hall
      apply hne; ext i; exact congrArg Fin.val (hall i)
    obtain ⟨i, hi⟩ := hex
    have hz : ∏ j : Fin (2 * m + 1), (q14 (2 * m + 1))ᵀ (τ j) j = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [q14, hi]
    rw [hz, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

-- Helper: subtract `c • row 0` from every row in `s` (with `0 ∉ s`) without changing det
private lemma q33 {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℤ)
    (c : ℤ) (s : Finset (Fin n)) (h0 : (0 : Fin n) ∉ s) :
    (Matrix.of (fun i j => if i ∈ s then M i j - c * M 0 j else M i j)).det = M.det := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : Matrix.of (fun i j => if i ∈ (∅ : Finset (Fin n)) then M i j - c * M 0 j else M i j) = M := by
      ext i j; simp
    rw [heq]
  | @insert a s ha ih =>
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
    have h0s : (0 : Fin n) ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
    let M' : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of (fun i j => if i ∈ s then M i j - c * M 0 j else M i j)
    have heq : Matrix.of (fun i j => if i ∈ insert a s then M i j - c * M 0 j else M i j) =
        M'.updateRow a (M' a + (-c) • M' 0) := by
      ext i j
      by_cases hia : i = a
      · subst hia
        simp only [Matrix.of_apply, Finset.mem_insert_self, ↓reduceIte, Matrix.updateRow_self,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, M', ha, h0s]
        ring
      · simp only [Matrix.of_apply, Finset.mem_insert, hia, false_or,
          Matrix.updateRow_ne hia, M']
    rw [heq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hzero : (M'.updateRow a (M' 0)).det = 0 :=
      Matrix.det_zero_of_row_eq ha0 (by simp [ha0.symm])
    rw [hzero, mul_zero, add_zero, Matrix.updateRow_eq_self]
    exact ih h0s

-- Compute det(D) where row 0 is 1 and rows i ≠ 0 are (q14 n - 1) i
private lemma q34 (m : ℕ) (hm : 1 ≤ m) :
    (Matrix.of (fun i j : Fin (2 * m + 1) =>
      if i = 0 then (1 : ℤ) else (q14 (2 * m + 1) - 1) i j)).det = (2 * m + 1 : ℤ) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  let D : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ :=
    Matrix.of (fun i j => if i = 0 then 1 else (q14 (2 * m + 1) - 1) i j)
  -- Summing all columns in column zero removes the wraparound entry.
  let U := D.updateCol 0 (fun i => ∑ j, D i j)
  change D.det = _
  rw [← q8 D 0]
  have upper : U.IsUpperTriangular := by
    intro i j h
    change j < i at h
    have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) h)
    by_cases hj : j = 0
    · subst j
      simp [U, D, hi, q14, Matrix.one_apply, Finset.sum_sub_distrib]
    · have hne : j ≠ i+1 := by
        intro he
        have hv := congrArg Fin.val he
        rw [q21] at hv
        split at hv
        · exact hj (Fin.ext hv)
        · omega
      simp [U, D, hi, hj, q14, Matrix.one_apply, hne, h.ne']
  change U.det = _
  rw [Matrix.det_of_isUpperTriangular upper, Fin.prod_univ_succ]
  have diag (i : Fin (2*m)) : U i.succ i.succ = -1 := by
    simp [U, D, q14, q30 hn]
  simp only [diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_mul]
  simp [U, D]


private lemma q35 (m : ℕ) (hm : 1 ≤ m) :
    ((4 * (m : ℤ)) • Jmat (2 * m + 1) + q14 (2 * m + 1) - 1).det =
      4 * (m : ℤ) * ((2 * m + 1 : ℤ) ^ 2) := by
  let A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ :=
    (4 * (m : ℤ)) • Jmat (2 * m + 1) + q14 (2 * m + 1) - 1
  let B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ := A.updateRow 0 (fun _ => 1)
  have hcol : ∀ j : Fin (2 * m + 1), ∑ i : Fin (2 * m + 1), A i j = 4 * (m : ℤ) * (2 * m + 1 : ℤ) := by
    intro j
    have hshift : ∑ i : Fin (2 * m + 1),
        (q14 (2 * m + 1) i j - (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ) i j) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hs1 : ∑ i : Fin (2 * m + 1), q14 (2 * m + 1) i j = 1 := by
        rw [Finset.sum_eq_single (j - 1)]
        · simp [q14]
        · intro i _ hi
          have hne : j ≠ i + 1 := fun h => hi (eq_sub_of_add_eq h.symm)
          simp [q14, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ∑ i : Fin (2 * m + 1),
          (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ) i j = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2, sub_self]
    have hA : ∑ i : Fin (2 * m + 1), A i j =
        ∑ _i : Fin (2 * m + 1), (4 * (m : ℤ)) +
        ∑ i : Fin (2 * m + 1),
          (q14 (2 * m + 1) i j - (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ) i j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [A, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Jmat, smul_eq_mul, mul_one]
      ring
    rw [hA, hshift, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp; ring
  have hAB : A.det = (4 * (m : ℤ) * (2 * m + 1 : ℤ)) * B.det := by
    have hu : A.updateRow 0 (fun j => ∑ i : Fin (2 * m + 1), A i j) =
        B.updateRow 0 ((4 * (m : ℤ) * (2 * m + 1 : ℤ)) • (fun _ : Fin (2 * m + 1) => (1 : ℤ))) := by
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, mul_one]
        exact hcol j
      · simp [B, hi]
    calc A.det = (A.updateRow 0 (fun j => ∑ i : Fin (2 * m + 1), A i j)).det :=
          (q7 A 0).symm
      _ = (B.updateRow 0 ((4 * (m : ℤ) * (2 * m + 1 : ℤ)) •
            (fun _ : Fin (2 * m + 1) => (1 : ℤ)))).det := by rw [hu]
      _ = (4 * (m : ℤ) * (2 * m + 1 : ℤ)) * (B.updateRow 0 (fun _ => 1)).det :=
          Matrix.det_updateRow_smul _ _ _ _
      _ = (4 * (m : ℤ) * (2 * m + 1 : ℤ)) * B.det := by
        have hB : B.updateRow 0 (fun _ => 1) = B := by ext i j; by_cases hi : i = 0 <;> simp [B, hi]
        rw [hB]
  have hBD : B.det =
      (Matrix.of (fun i j : Fin (2 * m + 1) =>
        if i = 0 then (1 : ℤ) else (q14 (2 * m + 1) - 1) i j)).det := by
    have hs := q33 B (4 * (m : ℤ))
      (Finset.univ.erase 0) (Finset.notMem_erase 0 _)
    rw [← hs]
    congr 1
    ext i j
    by_cases hi : i = 0
    · subst hi; simp [B]
    · simp only [Matrix.of_apply, Finset.mem_erase, hi, ne_eq, not_false_eq_true, Finset.mem_univ,
        and_self, ↓reduceIte, B, Matrix.updateRow_self, Matrix.updateRow_ne hi, A, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Jmat, smul_eq_mul, mul_one]
      ring
  rw [hAB, hBD, q34 m hm]
  ring

private lemma q36 (m : ℕ) (hm : 1 ≤ m) :
    (circulantMatrix (2 * m + 1) (q13 m)).det = (m : ℤ) * ((2 * m + 1 : ℤ) ^ 2) := by
  have hmul := congrArg Matrix.det (q18 m hm)
  simp only [Matrix.det_mul] at hmul
  rw [q31 m hm, q32 m hm, q35 m hm] at hmul
  linarith

private theorem main_proof : type_of% @OMA.S_oeis_a392338.main := by
  intro m hm
  unfold a392338
  let S : Set ℕ := { d : ℕ | ∃ σ : Equiv.Perm (Fin (2 * m + 1)),
    (circulantMatrix (2 * m + 1) σ).det ≠ 0 ∧ (circulantMatrix (2 * m + 1) σ).det.natAbs = d }
  have hmem : a084367 m ∈ S := by
    refine ⟨q13 m, ?_, ?_⟩
    · rw [q36 m hm]
      have hm0 : (m : ℤ) ≠ 0 := by omega
      have hn0 : (2 * (m : ℤ) + 1) ≠ 0 := by omega
      exact mul_ne_zero hm0 (pow_ne_zero 2 hn0)
    · rw [q36 m hm]
      unfold a084367
      have : (m : ℤ) * ((2 * m + 1 : ℤ) ^ 2) = ((m * (2 * m + 1) ^ 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.natAbs_natCast]
  have hle : ∀ d ∈ S, a084367 m ≤ d := by
    intro d ⟨σ, hne, hd⟩
    rw [← hd]
    exact q10 m σ hne
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨a084367 m, hmem⟩ hle)

end OMA.P_oeis_a392338

theorem OMA.solution : type_of% @OMA.S_oeis_a392338.main :=
  OMA.P_oeis_a392338.main_proof


