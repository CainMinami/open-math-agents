import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Hadamard conjecture: orders 233 and 269

Goethals--Seidel matrices of orders 116 and 268 close the remaining
Miyamoto inputs for k = 233 and k = 269.
-/

open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2

section
open Classical
open Matrix
open scoped BigOperators Matrix

private abbrev GsHasOrder (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ, (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (Fintype.card (Fin n) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

-- Adapted from the private SpenceH1.gs_abelian proof in the parent
-- reduction (@MatthewTomas), using hadOrder_of_isHad for reindexing.
private lemma gs_abelian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hcardG : Fintype.card G = n) (seq : Fin 4 → G → ℝ)
    (hpm : ∀ j : Fin 4, ∀ g : G, seq j g = 1 ∨ seq j g = -1)
    (hauto : ∀ d : G, (∑ j : Fin 4, ∑ g : G, seq j g * seq j (g + d)) =
      if d = 0 then (4 * (n : ℝ)) else 0) :
    GsHasOrder (4 * n) := by
  let circ : (G → ℝ) → Matrix G G ℝ := fun x => Matrix.of fun i j => x (j - i)
  let R : Matrix G G ℝ := Matrix.of fun i j => if i + j = 0 then 1 else 0
  have hneg_pm : ∀ {x : ℝ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
    intro x hx; rcases hx with rfl | rfl <;> [right; left] <;> norm_num
  have hcirc_T : ∀ x : G → ℝ, (circ x)ᵀ = circ (fun t => x (-t)) := by
    intro x; ext i j; simp [circ, neg_sub]
  have hcirc_neg_T : ∀ x : G → ℝ, (circ (fun t => x (-t)))ᵀ = circ x := by
    intro x; rw [← hcirc_T x, Matrix.transpose_transpose]
  have hcirc_comm : ∀ x y : G → ℝ, circ x * circ y = circ y * circ x := by
    intro x y; ext i j
    simp only [Matrix.mul_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => i + j - k
        invFun := fun k => i + j - k
        left_inv := fun k => by dsimp; abel
        right_inv := fun k => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k - i = j - k := by change (i + j - k) - i = j - k; abel
    have h2 : j - e k = k - i := by change j - (i + j - k) = k - i; abel
    rw [h1, h2, mul_comm]
  have hcirc_T_mul : ∀ x : G → ℝ, circ (fun t => x (-t)) * circ x = circ x * (circ x)ᵀ := by
    intro x; rw [hcirc_comm (fun t => x (-t)) x, ← hcirc_T x]
  have hRT : Rᵀ = R := by
    ext i j; simp [R, add_comm]
  have hmul_R : ∀ (M : Matrix G G ℝ) (i j : G), (M * R) i j = M i (-j) := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
    · simp [R]
    · intro k _ hk
      have hne : k + j ≠ 0 := fun h => hk (by
        calc k = (k + j) - j := by abel
          _ = 0 - j := by rw [h]
          _ = -j := zero_sub j)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-j)) h
  have hR_mul : ∀ (M : Matrix G G ℝ) (i j : G), (R * M) i j = M (-i) j := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
    · simp [R]
    · intro k _ hk
      have hne : i + k ≠ 0 := fun h => hk (by
        calc k = (i + k) - i := by abel
          _ = 0 - i := by rw [h]
          _ = -i := zero_sub i)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-i)) h
  have hRR : R * R = 1 := by
    ext i j
    rw [hR_mul, Matrix.one_apply]
    simp only [R, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : -i + j ≠ 0 := fun h => hij (by
        calc i = i + (-i + j) := by rw [h, add_zero]
          _ = j := by abel)
      rw [if_neg hne, if_neg hij]
  have hR_circ_R : ∀ x : G → ℝ, R * circ x * R = (circ x)ᵀ := by
    intro x; ext i j
    rw [hmul_R, hR_mul]
    simp only [Matrix.transpose_apply, circ, Matrix.of_apply]
    congr 1; abel
  have hcirc_R_T : ∀ x : G → ℝ, (circ x * R)ᵀ = circ x * R := by
    intro x
    rw [Matrix.transpose_mul, hRT, ← hR_circ_R x, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hRR, Matrix.one_mul]
  have hcirc_R_mul : ∀ x y : G → ℝ, (circ x * R) * (circ y * R) = circ x * (circ y)ᵀ := by
    intro x y
    calc (circ x * R) * (circ y * R)
        = circ x * (R * circ y * R) := by simp only [Matrix.mul_assoc]
      _ = circ x * (circ y)ᵀ := by rw [hR_circ_R]
  have hcirc_R_mul_T : ∀ x y : G → ℝ, (circ x * R) * (circ y)ᵀ = circ y * (circ x * R) := by
    intro x y
    calc (circ x * R) * (circ y)ᵀ
        = (circ x * R) * (R * circ y * R) := by rw [hR_circ_R]
      _ = circ x * (R * R) * circ y * R := by simp only [Matrix.mul_assoc]
      _ = (circ x * circ y) * R := by rw [hRR, Matrix.mul_one]
      _ = (circ y * circ x) * R := by rw [hcirc_comm]
      _ = circ y * (circ x * R) := by rw [Matrix.mul_assoc]
  have hcirc_mul_T_apply : ∀ (x : G → ℝ) (i j : G),
      (circ x * (circ x)ᵀ) i j = ∑ t : G, x t * x (t + (i - j)) := by
    intro x i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => k - i
        invFun := fun t => t + i
        left_inv := fun k => by dsimp; abel
        right_inv := fun t => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k + (i - j) = k - j := by change (k - i) + (i - j) = k - j; abel
    rw [h1]; rfl
  let a := seq 0
  let b := seq 1
  let c := seq 2
  let d := seq 3
  let block : Fin 4 → Fin 4 → Matrix G G ℝ := fun r s =>
    match r, s with
    | 0, 0 => circ a
    | 0, 1 => circ b * R
    | 0, 2 => circ c * R
    | 0, 3 => circ d * R
    | 1, 0 => -(circ b * R)
    | 1, 1 => circ a
    | 1, 2 => -(circ (fun t => d (-t)) * R)
    | 1, 3 => circ (fun t => c (-t)) * R
    | 2, 0 => -(circ c * R)
    | 2, 1 => circ (fun t => d (-t)) * R
    | 2, 2 => circ a
    | 2, 3 => -(circ (fun t => b (-t)) * R)
    | 3, 0 => -(circ d * R)
    | 3, 1 => -(circ (fun t => c (-t)) * R)
    | 3, 2 => circ (fun t => b (-t)) * R
    | 3, 3 => circ a
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℝ := Matrix.of fun p q => block p.1 q.1 p.2 q.2
  have hcard : Fintype.card (Fin 4 × G) = 4 * n := by
    simp [Fintype.card_prod, hcardG]
  refine hadOrder_of_isHad (M := H) ⟨?_, ?_⟩ hcard
  · rintro ⟨r, i⟩ ⟨s, j⟩
    simp only [H, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;>
      simp only [block, Matrix.neg_apply, hmul_R, circ, Matrix.of_apply]
    · exact hpm 0 _
    · exact hpm 1 _
    · exact hpm 2 _
    · exact hpm 3 _
    · exact hneg_pm (hpm 1 _)
    · exact hpm 0 _
    · exact hneg_pm (hpm 3 _)
    · exact hpm 2 _
    · exact hneg_pm (hpm 2 _)
    · exact hpm 3 _
    · exact hpm 0 _
    · exact hneg_pm (hpm 1 _)
    · exact hneg_pm (hpm 3 _)
    · exact hneg_pm (hpm 2 _)
    · exact hpm 1 _
    · exact hpm 0 _
  · have hsum_block : ∀ r s : Fin 4,
        block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
        block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ =
          if r = s then
            circ a * (circ a)ᵀ + circ b * (circ b)ᵀ +
            circ c * (circ c)ᵀ + circ d * (circ d)ᵀ
          else 0 := by
      intro r s
      fin_cases r <;> fin_cases s <;>
        simp only [block, Matrix.transpose_neg, neg_mul, mul_neg, neg_neg,
          hcirc_R_T, hcirc_R_mul, hcirc_R_mul_T, hcirc_neg_T, hcirc_T_mul]
      · rfl
      · rw [if_neg (by decide), hcirc_comm c d]; abel
      · rw [if_neg (by decide), hcirc_comm b d]; abel
      · rw [if_neg (by decide), hcirc_comm b c]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm b (fun t => c (-t))]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm b (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm c (fun t => b (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm c (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T c,
          hcirc_comm (fun t => c (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm d (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm d (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
    rw [hcard]
    ext ⟨r, i⟩ ⟨s, j⟩
    have hmul_eq : (H * Hᵀ) (r, i) (s, j) =
        (block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
         block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply]
    rw [hmul_eq, hsum_block r s]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      simp only [Matrix.add_apply, hcirc_mul_T_apply]
      have htot := hauto (i - j)
      rw [Fin.sum_univ_four] at htot
      change (∑ t : G, seq 0 t * seq 0 (t + (i - j))) +
        (∑ t : G, seq 1 t * seq 1 (t + (i - j))) +
        (∑ t : G, seq 2 t * seq 2 (t + (i - j))) +
        (∑ t : G, seq 3 t * seq 3 (t + (i - j))) = _
      rw [htot]
      by_cases hij : i = j
      · subst hij; simp
      · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
        have hpair : (r, i) ≠ (r, j) := fun h => hij (Prod.mk.inj h).2
        rw [if_neg hsub, if_neg hpair, mul_zero]
    · have hpair : (r, i) ≠ (s, j) := fun h => hrs (Prod.mk.inj h).1
      rw [if_neg hrs, if_neg hpair, Matrix.zero_apply, mul_zero]

-- Bit i records a minus sign at position i of the first row.
private def gsPlus (a i : ℕ) : Bool := a / 2 ^ i % 2 == 0

private noncomputable def gsSign (b : Bool) : ℝ := if b then 1 else -1

private def gsMatch (x y : Bool) : ℕ := if x = y then 1 else 0

private lemma gsSign_mul (x y : Bool) :
    gsSign x * gsSign y = 2 * (gsMatch x y : ℝ) - 1 := by
  cases x <;> cases y <;> norm_num [gsSign, gsMatch]

-- A prefix sum of agreements with the cyclic shift by s.
private noncomputable def gsCount (a n s : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun i r =>
    r + gsMatch (gsPlus a i) (gsPlus a ((i + s) % n))

private lemma gsCount_succ (a n s m : ℕ) :
    gsCount a n s (m + 1) = gsCount a n s m +
      gsMatch (gsPlus a m) (gsPlus a ((m + s) % n)) := rfl

private lemma gsCount_sum (a n s m : ℕ) :
    2 * (gsCount a n s m : ℝ) - m =
      ∑ i : Fin m, gsSign (gsPlus a i.val) * gsSign (gsPlus a ((i.val + s) % n)) := by
  induction m with
  | zero =>
    have hz : gsCount a n s 0 = 0 := rfl
    simp [hz]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, gsCount_succ, Nat.cast_add, Nat.cast_succ]
    calc
      _ = (2 * (gsCount a n s m : ℝ) - m) +
          gsSign (gsPlus a m) * gsSign (gsPlus a ((m + s) % n)) := by
            rw [gsSign_mul]
            ring
      _ = _ := congrArg (fun u => u +
        gsSign (gsPlus a m) * gsSign (gsPlus a ((m + s) % n))) ih

private noncomputable def gsRow {n : ℕ} [NeZero n] (a : ℕ) (x : ZMod n) : ℝ :=
  gsSign (gsPlus a x.val)

private lemma gsCorr {n : ℕ} [NeZero n] (a : ℕ) (s : ZMod n) :
    (∑ x : ZMod n, gsRow a x * gsRow a (x + s)) =
      2 * (gsCount a n s.val n : ℝ) - n := by
  let e : Fin n ≃ ZMod n :=
    { toFun := fun i => (i.val : ZMod n)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  rw [gsCount_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hi : (e i).val = i.val := ZMod.val_natCast_of_lt i.isLt
  simp only [gsRow, ZMod.val_add, hi]

private lemma gsOrder (n : ℕ) [NeZero n] (a b c d : ℕ)
    (cert : ∀ s : Fin n, gsCount a n s.val n + gsCount b n s.val n +
      gsCount c n s.val n + gsCount d n s.val n =
        if s.val = 0 then 4 * n else 2 * n) : GsHasOrder (4 * n) := by
  let w : Fin 4 → ℕ := ![a, b, c, d]
  refine gs_abelian (G := ZMod n) (ZMod.card n) (fun j x => gsRow (w j) x) ?_ ?_
  · intro j x
    unfold gsRow
    cases gsPlus (w j) x.val <;> simp [gsSign]
  · intro t
    rw [Fin.sum_univ_four]
    simp only [gsCorr]
    have h : gsCount (w 0) n t.val n + gsCount (w 1) n t.val n +
        gsCount (w 2) n t.val n + gsCount (w 3) n t.val n =
          if t.val = 0 then 4 * n else 2 * n := cert ⟨t.val, t.val_lt⟩
    calc
      _ = 2 * ((gsCount (w 0) n t.val n + gsCount (w 1) n t.val n +
            gsCount (w 2) n t.val n + gsCount (w 3) n t.val n : ℕ) : ℝ) -
            4 * (n : ℝ) := by push_cast; ring
      _ = _ := by
        rw [h]
        by_cases ht : t = 0
        · rw [if_pos ht, ht, ZMod.val_zero, if_pos rfl]
          push_cast
          ring
        · have hv : t.val ≠ 0 := fun he => ht (by rw [← ZMod.natCast_zmod_val t, he]; simp)
          rw [if_neg ht, if_neg hv]
          push_cast
          ring

private lemma order116 : GsHasOrder 116 := by
  exact gsOrder 29 474005646 27078240 142157701 363121002 (by decide +kernel)

private lemma order268 : GsHasOrder 268 := by
  exact gsOrder 67 61808106872519771730 56784358421243644927
    7049070364656791579 57268531084749981529 (by decide +kernel)

private def gsSieveOk (i : Fin 75) : Bool :=
  let k := 4 * i.val + 1
  if Nat.Prime k then
    if k = 29 then true
    else if Nat.Prime (4 * k - 1) then true
    else if Nat.Prime (2 * k - 1) then true
    else
      k == 13 || k == 61 || k == 73 || k == 89 || k == 101 || k == 109 ||
      k == 113 || k == 149 || k == 181 || k == 193 || k == 233 || k == 241 ||
      k == 257 || k == 269 || k == 277
  else true

private lemma gsSieveOk_true : ∀ i : Fin 75, gsSieveOk i = true := by
  decide +kernel

private lemma gsSieve : ∀ i : Fin 75,
    Nat.Prime (4 * i.val + 1) → (4 * i.val + 1) ≠ 29 →
      ¬ Nat.Prime (4 * (4 * i.val + 1) - 1) →
      ¬ Nat.Prime (2 * (4 * i.val + 1) - 1) →
      (4 * i.val + 1) = 13 ∨ (4 * i.val + 1) = 61 ∨ (4 * i.val + 1) = 73 ∨
      (4 * i.val + 1) = 89 ∨ (4 * i.val + 1) = 101 ∨ (4 * i.val + 1) = 109 ∨
      (4 * i.val + 1) = 113 ∨ (4 * i.val + 1) = 149 ∨ (4 * i.val + 1) = 181 ∨
      (4 * i.val + 1) = 193 ∨ (4 * i.val + 1) = 233 ∨ (4 * i.val + 1) = 241 ∨
      (4 * i.val + 1) = 257 ∨ (4 * i.val + 1) = 269 ∨ (4 * i.val + 1) = 277 := by
  intro i hp h29 h4 h2
  have hok := gsSieveOk_true i
  simp only [gsSieveOk, hp, h29, h4, h2, if_true, if_false,
    Bool.or_eq_true, beq_iff_eq] at hok
  tauto

private lemma gsPP {p : ℕ} (hp : Nat.Prime p) : IsPrimePow p :=
  (isPrimePow_nat_iff p).2 ⟨p, 1, hp, by decide, by simp⟩

private lemma gsRemaining (k : ℕ) (hle : k ≤ 300) (hp : Nat.Prime k)
    (hmod : k % 4 = 1) (h29 : k ≠ 29)
    (h4 : ¬ IsPrimePow (4*k-1)) (h2 : ¬ IsPrimePow (2*k-1))
    (hm : ¬ ∃ a r : ℕ, IsPrimePow r ∧ (r % 4 = 3 ∨ (r % 4 = 1 ∧ 1 ≤ a)) ∧
      k - 1 = 2 ^ a * (r + 1)) : k = 233 ∨ k = 269 := by
  let i : Fin 75 := ⟨k / 4, by omega⟩
  have he : 4 * i.val + 1 = k := by dsimp [i]; omega
  have hs := gsSieve i
  rw [he] at hs
  specialize hs hp h29 (fun h => h4 (gsPP h)) (fun h => h2 (gsPP h))
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h2 ((isPrimePow_nat_iff _).2 ⟨5, 2, by decide +kernel, by decide +kernel, by decide +kernel⟩)).elim
  · exact (h4 ((isPrimePow_nat_iff _).2 ⟨3, 5, by decide +kernel, by decide +kernel, by decide +kernel⟩)).elim
  · exact (hm ⟨0, 71, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim
  · exact (hm ⟨1, 43, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim
  · exact (hm ⟨1, 49, (isPrimePow_nat_iff 49).2 ⟨7, 2, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩).elim
  · exact (hm ⟨0, 107, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim
  · exact (hm ⟨2, 27, (isPrimePow_nat_iff 27).2 ⟨3, 3, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩).elim
  · exact (hm ⟨1, 73, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim
  · exact (h2 ((isPrimePow_nat_iff _).2 ⟨19, 2, by decide +kernel, by decide +kernel, by decide +kernel⟩)).elim
  · exact (hm ⟨0, 191, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim
  · exact Or.inl rfl
  · exact (hm ⟨0, 239, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim
  · exact (hm ⟨1, 127, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim
  · exact Or.inr rfl
  · exact (hm ⟨1, 137, gsPP (by decide +kernel), by decide +kernel, by decide +kernel⟩).elim

end

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro k hle ho _ h29 h4 h2 _ hpp hmod hm _ _ _ _ hp
  have hK : GsHasOrder (k - 1) := by
    rcases gsRemaining k hle hp hmod h29 h4 h2 hm with rfl | rfl
    · exact hadOrder_mul (m := 2) (n := 116) hadOrder_two order116
    · exact order268
  obtain ⟨M, hM⟩ := hadPrime_of_hadOrder (hadOrder_miyamoto_primePow k hpp (by omega) hK)
  exact exists_hadamard_symmetric_design k ho.pos M hM
