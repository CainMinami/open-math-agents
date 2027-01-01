import OMAReductions.R_arxiv_2605_20131_R2
import Mathlib

namespace OMA.H2Proof

open OMA.S_arxiv_2605_20131

/-! ### Section 1: Computable polynomials over `ℤ` -/

private noncomputable def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * toPoly l

private def pAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

private def pNeg : List ℤ → List ℤ := List.map (- ·)

private def pScale (c : ℤ) (a : List ℤ) : List ℤ :=
  if c == 0 then [] else a.map (c * ·)

private def pMulX : List ℤ → List ℤ
  | [] => []
  | a => 0 :: a

private def pMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | x :: xs, b => pAdd (pScale x b) (pMulX (pMul xs b))

private def pTrim : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    let t := pTrim xs
    if t.isEmpty && x == 0 then [] else x :: t

private def pEq (a b : List ℤ) : Bool := pTrim a == pTrim b

private def pReverse (d : ℕ) (a : List ℤ) : List ℤ :=
  (List.range (d + 1)).map (fun j => a.getD (d - j) 0)

private def pPosUnimodal (a : List ℤ) : Bool :=
  (List.finRange a.length).all (fun i => decide (0 ≤ a[i.val])) &&
  (List.finRange a.length).all fun i =>
    (List.finRange a.length).all fun j =>
      (List.finRange a.length).all fun k =>
        !(decide (i.val < j.val) && decide (j.val < k.val) &&
          decide (a[i.val] ≠ 0) && decide (a[j.val] ≠ 0) && decide (a[k.val] ≠ 0)) ||
        decide (min a[i.val] a[k.val] ≤ a[j.val])

private lemma toPoly_pAdd (a b : List ℤ) : toPoly (pAdd a b) = toPoly a + toPoly b := by
  induction a generalizing b with
  | nil => simp [pAdd, toPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [pAdd, toPoly]
    | cons y ys =>
      simp only [pAdd, toPoly, ih, map_add]
      ring

private lemma toPoly_pNeg (a : List ℤ) : toPoly (pNeg a) = - toPoly a := by
  induction a with
  | nil => simp [pNeg, toPoly]
  | cons x xs ih =>
    simp only [pNeg, List.map_cons, toPoly, map_neg]
    rw [show List.map (- ·) xs = pNeg xs by rfl, ih]
    ring

private lemma toPoly_pScale (c : ℤ) (a : List ℤ) :
    toPoly (pScale c a) = Polynomial.C c * toPoly a := by
  unfold pScale
  by_cases hc : c = 0
  · subst hc; simp [toPoly]
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    rw [if_neg (by simp [hbeq])]
    induction a with
    | nil => simp [toPoly]
    | cons x xs ih =>
      simp only [List.map_cons, toPoly, ih, map_mul]
      ring

private lemma toPoly_pMulX (a : List ℤ) : toPoly (pMulX a) = Polynomial.X * toPoly a := by
  cases a with
  | nil => simp [pMulX, toPoly]
  | cons x xs => simp [pMulX, toPoly]

private lemma toPoly_pMul (a b : List ℤ) : toPoly (pMul a b) = toPoly a * toPoly b := by
  induction a generalizing b with
  | nil => simp [pMul, toPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [pMul, toPoly]
    | cons y ys =>
      simp only [pMul, toPoly_pAdd, toPoly_pScale, toPoly_pMulX, ih]
      simp only [toPoly]
      ring

private lemma toPoly_pTrim (a : List ℤ) : toPoly (pTrim a) = toPoly a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [pTrim]
    split_ifs with h
    · have ht : pTrim xs = [] := by
        cases htr : pTrim xs with
        | nil => rfl
        | cons _ _ => simp [htr] at h
      have hx : x = 0 := by
        have := (Bool.and_eq_true _ _).mp h
        exact beq_iff_eq.mp this.2
      subst hx
      rw [show toPoly (0 :: xs) = Polynomial.C 0 + Polynomial.X * toPoly xs by rfl, ← ih, ht]
      simp [toPoly]
    · simp [toPoly, ih]

private lemma toPoly_eq_of_pEq {a b : List ℤ} (h : pEq a b = true) : toPoly a = toPoly b := by
  rw [← toPoly_pTrim a, ← toPoly_pTrim b]
  exact congrArg toPoly (beq_iff_eq.mp h)

private lemma coeff_toPoly (a : List ℤ) (i : ℕ) : (toPoly a).coeff i = a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [toPoly]
  | cons x xs ih =>
    cases i with
    | zero => simp [toPoly]
    | succ n =>
      rw [toPoly, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (Nat.succ_ne_zero n), zero_add,
        Polynomial.coeff_X_mul, ih]
      rfl

private lemma toPoly_pReverse (d : ℕ) (a : List ℤ) :
    toPoly (pReverse d a) = reverseAt d (toPoly a) := by
  ext j
  rw [coeff_toPoly, reverseAt, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow, coeff_toPoly]
  by_cases hj : j < d + 1
  · have hlen : j < (pReverse d a).length := by simp [pReverse, hj]
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [pReverse, List.getElem_map, List.getElem_range]
    rw [Finset.sum_eq_single (d - j)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]; omega
  · have hlen : (pReverse d a).length ≤ j := by simp [pReverse]; omega
    rw [List.getD_eq_default _ _ hlen]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]

private lemma natDegree_toPoly_le (a : List ℤ) :
    (toPoly a).natDegree ≤ (pTrim a).length - 1 := by
  rw [← toPoly_pTrim a, Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_toPoly]
  exact List.getD_eq_default _ _ (by omega)

private lemma posUnimodal_of_pPosUnimodal (a : List ℤ) (h : pPosUnimodal a = true) :
    PositiveUnimodalSupport (toPoly a) := by
  unfold pPosUnimodal at h
  have hsplit := (Bool.and_eq_true _ _).mp h
  have hnonneg : ∀ i : Fin a.length, 0 ≤ a[i.val] := by
    intro i
    have := List.all_eq_true.mp hsplit.1 i (List.mem_finRange i)
    exact decide_eq_true_eq.mp this
  have huni : ∀ i j k : Fin a.length,
      i.val < j.val → j.val < k.val → a[i.val] ≠ 0 → a[j.val] ≠ 0 → a[k.val] ≠ 0 →
        min a[i.val] a[k.val] ≤ a[j.val] := by
    intro i j k hij hjk hi hj hk
    have h1 := List.all_eq_true.mp hsplit.2 i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
    have hcond : (decide (i.val < j.val) && decide (j.val < k.val) &&
        decide (a[i.val] ≠ 0) && decide (a[j.val] ≠ 0) && decide (a[k.val] ≠ 0)) = true := by
      simp [hij, hjk, hi, hj, hk]
    rw [hcond] at h3
    simpa using h3
  constructor
  · intro i
    rw [coeff_toPoly]
    by_cases hi : i < a.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hnonneg ⟨i, hi⟩
    · rw [List.getD_eq_default _ _ (by omega)]
  · intro i j k hij hjk hi hj hk
    simp only [coeff_toPoly] at hi hj hk ⊢
    have hklt : k < a.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (by omega)] at hk
      exact hk rfl
    have hjlt : j < a.length := lt_trans hjk hklt
    have hilt : i < a.length := lt_trans hij hjlt
    rw [List.getD_eq_getElem _ _ hilt] at hi ⊢
    rw [List.getD_eq_getElem _ _ hjlt] at hj ⊢
    rw [List.getD_eq_getElem _ _ hklt] at hk ⊢
    exact huni ⟨i, hilt⟩ ⟨j, hjlt⟩ ⟨k, hklt⟩ hij hjk hi hj hk

/-! ### Section 2: Exact `S_4` indexing and tables -/

private abbrev Word4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def wGet (w : Word4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => w.1
  | ⟨1, _⟩ => w.2.1
  | ⟨2, _⟩ => w.2.2.1
  | ⟨3, _⟩ => w.2.2.2

private def wSwap (w : Word4) (a b : Fin 4) : Word4 :=
  let f := fun x : Fin 4 => wGet w (if x == a then b else if x == b then a else x)
  (f 0, f 1, f 2, f 3)

private lemma wSwap_spec (w : Word4) (a b x : Fin 4) :
    wGet (wSwap w a b) x = wGet w (Equiv.swap a b x) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> rfl

private def eWord4 : Word4 ≃ ColorWord 4 where
  toFun := wGet
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv w := by rcases w with ⟨a, b, c, d⟩; rfl
  right_inv f := by funext x; fin_cases x <;> rfl

private def permTuple (i : Fin 24) : Word4 := match i.val with
  | 0 => (0, 1, 2, 3)
  | 1 => (0, 1, 3, 2)
  | 2 => (0, 2, 1, 3)
  | 3 => (0, 2, 3, 1)
  | 4 => (0, 3, 1, 2)
  | 5 => (0, 3, 2, 1)
  | 6 => (1, 0, 2, 3)
  | 7 => (1, 0, 3, 2)
  | 8 => (1, 2, 0, 3)
  | 9 => (1, 2, 3, 0)
  | 10 => (1, 3, 0, 2)
  | 11 => (1, 3, 2, 0)
  | 12 => (2, 0, 1, 3)
  | 13 => (2, 0, 3, 1)
  | 14 => (2, 1, 0, 3)
  | 15 => (2, 1, 3, 0)
  | 16 => (2, 3, 0, 1)
  | 17 => (2, 3, 1, 0)
  | 18 => (3, 0, 1, 2)
  | 19 => (3, 0, 2, 1)
  | 20 => (3, 1, 0, 2)
  | 21 => (3, 1, 2, 0)
  | 22 => (3, 2, 0, 1)
  | 23 => (3, 2, 1, 0)
  | _ => (0, 1, 2, 3)

private def permInvIdx (i : Fin 24) : Fin 24 := match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨7, by decide⟩
  | 8 => ⟨12, by decide⟩
  | 9 => ⟨18, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨19, by decide⟩
  | 12 => ⟨8, by decide⟩
  | 13 => ⟨10, by decide⟩
  | 14 => ⟨14, by decide⟩
  | 15 => ⟨20, by decide⟩
  | 16 => ⟨16, by decide⟩
  | 17 => ⟨22, by decide⟩
  | 18 => ⟨9, by decide⟩
  | 19 => ⟨11, by decide⟩
  | 20 => ⟨15, by decide⟩
  | 21 => ⟨21, by decide⟩
  | 22 => ⟨17, by decide⟩
  | 23 => ⟨23, by decide⟩
  | _ => 0

private def reducedC (i : Fin 24) : AdjacentWord 4 := match i.val with
  | 0 => []
  | 1 => [(2, 3)]
  | 2 => [(1, 2)]
  | 3 => [(1, 2), (2, 3)]
  | 4 => [(2, 3), (1, 2)]
  | 5 => [(1, 2), (2, 3), (1, 2)]
  | 6 => [(0, 1)]
  | 7 => [(2, 3), (0, 1)]
  | 8 => [(0, 1), (1, 2)]
  | 9 => [(0, 1), (1, 2), (2, 3)]
  | 10 => [(2, 3), (0, 1), (1, 2)]
  | 11 => [(0, 1), (1, 2), (2, 3), (1, 2)]
  | 12 => [(1, 2), (0, 1)]
  | 13 => [(1, 2), (2, 3), (0, 1)]
  | 14 => [(0, 1), (1, 2), (0, 1)]
  | 15 => [(0, 1), (1, 2), (2, 3), (0, 1)]
  | 16 => [(1, 2), (2, 3), (0, 1), (1, 2)]
  | 17 => [(0, 1), (1, 2), (2, 3), (0, 1), (1, 2)]
  | 18 => [(2, 3), (1, 2), (0, 1)]
  | 19 => [(1, 2), (2, 3), (1, 2), (0, 1)]
  | 20 => [(2, 3), (0, 1), (1, 2), (0, 1)]
  | 21 => [(0, 1), (1, 2), (2, 3), (1, 2), (0, 1)]
  | 22 => [(1, 2), (2, 3), (0, 1), (1, 2), (0, 1)]
  | 23 => [(0, 1), (1, 2), (2, 3), (0, 1), (1, 2), (0, 1)]
  | _ => []

private def rRow (v : Fin 24) : List (ℕ × List ℤ) := match v.val with
  | 0 => [(0, [1])]
  | 1 => [(0, [-1, 1]), (1, [1])]
  | 2 => [(0, [-1, 1]), (2, [1])]
  | 3 => [(0, [1, -2, 1]), (1, [-1, 1]), (2, [-1, 1]), (3, [1])]
  | 4 => [(0, [1, -2, 1]), (1, [-1, 1]), (2, [-1, 1]), (4, [1])]
  | 5 => [(0, [-1, 2, -2, 1]), (1, [1, -2, 1]), (2, [1, -2, 1]), (3, [-1, 1]), (4, [-1, 1]), (5, [1])]
  | 6 => [(0, [-1, 1]), (6, [1])]
  | 7 => [(0, [1, -2, 1]), (1, [-1, 1]), (6, [-1, 1]), (7, [1])]
  | 8 => [(0, [1, -2, 1]), (2, [-1, 1]), (6, [-1, 1]), (8, [1])]
  | 9 => [(0, [-1, 3, -3, 1]), (1, [1, -2, 1]), (2, [1, -2, 1]), (3, [-1, 1]), (6, [1, -2, 1]), (7, [-1, 1]), (8, [-1, 1]), (9, [1])]
  | 10 => [(0, [-1, 3, -3, 1]), (1, [1, -2, 1]), (2, [1, -2, 1]), (4, [-1, 1]), (6, [1, -2, 1]), (7, [-1, 1]), (8, [-1, 1]), (10, [1])]
  | 11 => [(0, [1, -3, 4, -3, 1]), (1, [-1, 3, -3, 1]), (2, [-1, 3, -3, 1]), (3, [1, -2, 1]), (4, [1, -2, 1]), (5, [-1, 1]), (6, [-1, 2, -2, 1]), (7, [1, -2, 1]), (8, [1, -2, 1]), (9, [-1, 1]), (10, [-1, 1]), (11, [1])]
  | 12 => [(0, [1, -2, 1]), (2, [-1, 1]), (6, [-1, 1]), (12, [1])]
  | 13 => [(0, [-1, 3, -3, 1]), (1, [1, -2, 1]), (2, [1, -2, 1]), (3, [-1, 1]), (6, [1, -2, 1]), (7, [-1, 1]), (12, [-1, 1]), (13, [1])]
  | 14 => [(0, [-1, 2, -2, 1]), (2, [1, -2, 1]), (6, [1, -2, 1]), (8, [-1, 1]), (12, [-1, 1]), (14, [1])]
  | 15 => [(0, [1, -3, 4, -3, 1]), (1, [-1, 2, -2, 1]), (2, [-1, 3, -3, 1]), (3, [1, -2, 1]), (6, [-1, 3, -3, 1]), (7, [1, -2, 1]), (8, [1, -2, 1]), (9, [-1, 1]), (12, [1, -2, 1]), (13, [-1, 1]), (14, [-1, 1]), (15, [1])]
  | 16 => [(0, [1, -3, 4, -3, 1]), (1, [-1, 3, -3, 1]), (2, [-1, 3, -3, 1]), (3, [1, -2, 1]), (4, [1, -2, 1]), (5, [-1, 1]), (6, [-1, 3, -3, 1]), (7, [1, -2, 1]), (8, [1, -2, 1]), (10, [-1, 1]), (12, [1, -2, 1]), (13, [-1, 1]), (14, [-1, 1]), (16, [1])]
  | 17 => [(0, [-1, 3, -4, 4, -3, 1]), (1, [1, -3, 4, -3, 1]), (2, [1, -3, 4, -3, 1]), (3, [-1, 3, -3, 1]), (4, [-1, 2, -2, 1]), (5, [1, -2, 1]), (6, [1, -3, 4, -3, 1]), (7, [-1, 3, -3, 1]), (8, [-1, 3, -3, 1]), (9, [1, -2, 1]), (10, [1, -2, 1]), (11, [-1, 1]), (12, [-1, 2, -2, 1]), (13, [1, -2, 1]), (14, [1, -2, 1]), (15, [-1, 1]), (16, [-1, 1]), (17, [1])]
  | 18 => [(0, [-1, 3, -3, 1]), (1, [1, -2, 1]), (2, [1, -2, 1]), (4, [-1, 1]), (6, [1, -2, 1]), (7, [-1, 1]), (12, [-1, 1]), (18, [1])]
  | 19 => [(0, [1, -3, 4, -3, 1]), (1, [-1, 3, -3, 1]), (2, [-1, 3, -3, 1]), (3, [1, -2, 1]), (4, [1, -2, 1]), (5, [-1, 1]), (6, [-1, 2, -2, 1]), (7, [1, -2, 1]), (12, [1, -2, 1]), (13, [-1, 1]), (18, [-1, 1]), (19, [1])]
  | 20 => [(0, [1, -3, 4, -3, 1]), (1, [-1, 2, -2, 1]), (2, [-1, 3, -3, 1]), (4, [1, -2, 1]), (6, [-1, 3, -3, 1]), (7, [1, -2, 1]), (8, [1, -2, 1]), (10, [-1, 1]), (12, [1, -2, 1]), (14, [-1, 1]), (18, [-1, 1]), (20, [1])]
  | 21 => [(0, [-1, 3, -5, 5, -3, 1]), (1, [1, -3, 4, -3, 1]), (2, [1, -4, 6, -4, 1]), (3, [-1, 3, -3, 1]), (4, [-1, 3, -3, 1]), (5, [1, -2, 1]), (6, [1, -3, 4, -3, 1]), (7, [-1, 3, -3, 1]), (8, [-1, 3, -3, 1]), (9, [1, -2, 1]), (10, [1, -2, 1]), (11, [-1, 1]), (12, [-1, 3, -3, 1]), (13, [1, -2, 1]), (14, [1, -2, 1]), (15, [-1, 1]), (18, [1, -2, 1]), (19, [-1, 1]), (20, [-1, 1]), (21, [1])]
  | 22 => [(0, [-1, 3, -4, 4, -3, 1]), (1, [1, -3, 4, -3, 1]), (2, [1, -3, 4, -3, 1]), (3, [-1, 2, -2, 1]), (4, [-1, 3, -3, 1]), (5, [1, -2, 1]), (6, [1, -3, 4, -3, 1]), (7, [-1, 3, -3, 1]), (8, [-1, 2, -2, 1]), (10, [1, -2, 1]), (12, [-1, 3, -3, 1]), (13, [1, -2, 1]), (14, [1, -2, 1]), (16, [-1, 1]), (18, [1, -2, 1]), (19, [-1, 1]), (20, [-1, 1]), (22, [1])]
  | 23 => [(0, [1, -3, 4, -4, 4, -3, 1]), (1, [-1, 3, -4, 4, -3, 1]), (2, [-1, 3, -5, 5, -3, 1]), (3, [1, -3, 4, -3, 1]), (4, [1, -3, 4, -3, 1]), (5, [-1, 3, -3, 1]), (6, [-1, 3, -4, 4, -3, 1]), (7, [1, -3, 4, -3, 1]), (8, [1, -3, 4, -3, 1]), (9, [-1, 2, -2, 1]), (10, [-1, 3, -3, 1]), (11, [1, -2, 1]), (12, [1, -3, 4, -3, 1]), (13, [-1, 3, -3, 1]), (14, [-1, 3, -3, 1]), (15, [1, -2, 1]), (16, [1, -2, 1]), (17, [-1, 1]), (18, [-1, 2, -2, 1]), (19, [1, -2, 1]), (20, [1, -2, 1]), (21, [-1, 1]), (22, [-1, 1]), (23, [1])]
  | _ => []

private def weightWords (p : Fin 5) : List Word4 := match p.val with
  | 0 => [(0, 0, 0, 0)]
  | 1 => [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)]
  | 2 => [(0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)]
  | 3 => [(0, 0, 1, 2), (0, 0, 2, 1), (0, 1, 0, 2), (0, 1, 2, 0), (0, 2, 0, 1), (0, 2, 1, 0), (1, 0, 0, 2), (1, 0, 2, 0), (1, 2, 0, 0), (2, 0, 0, 1), (2, 0, 1, 0), (2, 1, 0, 0)]
  | 4 => [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0), (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]
  | _ => []

private def traceTable (p : Fin 5) (u : Fin 24) : List ℤ := match p.val, u.val with
  | 0, 0 => [1]
  | 0, 1 => [0, 1]
  | 0, 2 => [0, 1]
  | 0, 3 => [0, 0, 1]
  | 0, 4 => [0, 0, 1]
  | 0, 5 => [0, 0, 0, 1]
  | 0, 6 => [0, 1]
  | 0, 7 => [0, 0, 1]
  | 0, 8 => [0, 0, 1]
  | 0, 9 => [0, 0, 0, 1]
  | 0, 10 => [0, 0, 0, 1]
  | 0, 11 => [0, 0, 0, 0, 1]
  | 0, 12 => [0, 0, 1]
  | 0, 13 => [0, 0, 0, 1]
  | 0, 14 => [0, 0, 0, 1]
  | 0, 15 => [0, 0, 0, 0, 1]
  | 0, 16 => [0, 0, 0, 0, 1]
  | 0, 17 => [0, 0, 0, 0, 0, 1]
  | 0, 18 => [0, 0, 0, 1]
  | 0, 19 => [0, 0, 0, 0, 1]
  | 0, 20 => [0, 0, 0, 0, 1]
  | 0, 21 => [0, 0, 0, 0, 0, 1]
  | 0, 22 => [0, 0, 0, 0, 0, 1]
  | 0, 23 => [0, 0, 0, 0, 0, 0, 1]
  | 1, 0 => [4]
  | 1, 1 => [-1, 3]
  | 1, 2 => [-1, 3]
  | 1, 3 => [0, -1, 2]
  | 1, 4 => [0, -1, 2]
  | 1, 5 => [0, 0, 0, 2]
  | 1, 6 => [-1, 3]
  | 1, 7 => [0, -2, 2]
  | 1, 8 => [0, -1, 2]
  | 1, 9 => [0, 0, -1, 1]
  | 1, 10 => [0, 0, -1, 1]
  | 1, 11 => [0, 0, 0, 0, 1]
  | 1, 12 => [0, -1, 2]
  | 1, 13 => [0, 0, -1, 1]
  | 1, 14 => [0, 0, 0, 2]
  | 1, 15 => [0, 0, 0, 0, 1]
  | 1, 16 => [0, 0, -1, 0, 1]
  | 1, 17 => [0, 0, 0, -1, 0, 1]
  | 1, 18 => [0, 0, -1, 1]
  | 1, 19 => [0, 0, 0, 0, 1]
  | 1, 20 => [0, 0, 0, 0, 1]
  | 1, 21 => [0, 0, 0, 0, 1, 1]
  | 1, 22 => [0, 0, 0, -1, 0, 1]
  | 1, 23 => [0, 0, 0, 0, -1, 0, 1]
  | 2, 0 => [6]
  | 2, 1 => [-2, 4]
  | 2, 2 => [-2, 4]
  | 2, 3 => [0, -2, 2]
  | 2, 4 => [0, -2, 2]
  | 2, 5 => [0, 0, 0, 2]
  | 2, 6 => [-2, 4]
  | 2, 7 => [1, -2, 3]
  | 2, 8 => [0, -2, 2]
  | 2, 9 => [0, 0, -1, 1]
  | 2, 10 => [0, 0, -1, 1]
  | 2, 11 => [0, 0, -1, 0, 1]
  | 2, 12 => [0, -2, 2]
  | 2, 13 => [0, 0, -1, 1]
  | 2, 14 => [0, 0, 0, 2]
  | 2, 15 => [0, 0, -1, 0, 1]
  | 2, 16 => [0, 1, -1, 1, 1]
  | 2, 17 => [0, 0, 1, -2, 0, 1]
  | 2, 18 => [0, 0, -1, 1]
  | 2, 19 => [0, 0, -1, 0, 1]
  | 2, 20 => [0, 0, -1, 0, 1]
  | 2, 21 => [0, 0, 1, -1, 1, 1]
  | 2, 22 => [0, 0, 1, -2, 0, 1]
  | 2, 23 => [0, 0, 0, 2, -1, 0, 1]
  | 3, 0 => [12]
  | 3, 1 => [-5, 7]
  | 3, 2 => [-5, 7]
  | 3, 3 => [1, -4, 3]
  | 3, 4 => [1, -4, 3]
  | 3, 5 => [-1, 0, 0, 3]
  | 3, 6 => [-5, 7]
  | 3, 7 => [2, -6, 4]
  | 3, 8 => [1, -4, 3]
  | 3, 9 => [0, 1, -2, 1]
  | 3, 10 => [0, 1, -2, 1]
  | 3, 11 => [0, 0, -1, 0, 1]
  | 3, 12 => [1, -4, 3]
  | 3, 13 => [0, 1, -2, 1]
  | 3, 14 => [-1, 0, 0, 3]
  | 3, 15 => [0, 0, -1, 0, 1]
  | 3, 16 => [0, 1, -3, 1, 1]
  | 3, 17 => [0, 0, 2, -3, 0, 1]
  | 3, 18 => [0, 1, -2, 1]
  | 3, 19 => [0, 0, -1, 0, 1]
  | 3, 20 => [0, 0, -1, 0, 1]
  | 3, 21 => [0, -1, 1, -1, 2, 1]
  | 3, 22 => [0, 0, 2, -3, 0, 1]
  | 3, 23 => [0, 0, -1, 2, -2, 0, 1]
  | 4, 0 => [24]
  | 4, 1 => [-12, 12]
  | 4, 2 => [-12, 12]
  | 4, 3 => [4, -8, 4]
  | 4, 4 => [4, -8, 4]
  | 4, 5 => [-4, 0, 0, 4]
  | 4, 6 => [-12, 12]
  | 4, 7 => [6, -12, 6]
  | 4, 8 => [4, -8, 4]
  | 4, 9 => [-1, 3, -3, 1]
  | 4, 10 => [-1, 3, -3, 1]
  | 4, 11 => [1, 0, -2, 0, 1]
  | 4, 12 => [4, -8, 4]
  | 4, 13 => [-1, 3, -3, 1]
  | 4, 14 => [-4, 0, 0, 4]
  | 4, 15 => [1, 0, -2, 0, 1]
  | 4, 16 => [1, 2, -6, 2, 1]
  | 4, 17 => [-1, 0, 5, -5, 0, 1]
  | 4, 18 => [-1, 3, -3, 1]
  | 4, 19 => [1, 0, -2, 0, 1]
  | 4, 20 => [1, 0, -2, 0, 1]
  | 4, 21 => [-1, -3, 2, -2, 3, 1]
  | 4, 22 => [-1, 0, 5, -5, 0, 1]
  | 4, 23 => [1, 0, -3, 4, -3, 0, 1]
  | _, _ => []

private def permVal (i : Fin 24) (x : Fin 4) : Fin 4 := wGet (permTuple i) x

private lemma perm_left_inv : ∀ (i : Fin 24) (x : Fin 4),
    permVal (permInvIdx i) (permVal i x) = x := by decide

private lemma perm_right_inv : ∀ (i : Fin 24) (x : Fin 4),
    permVal i (permVal (permInvIdx i) x) = x := by decide

private def ofIdx (i : Fin 24) : Perm 4 where
  toFun := permVal i
  invFun := permVal (permInvIdx i)
  left_inv := perm_left_inv i
  right_inv := perm_right_inv i

private def toIdx (w : Perm 4) : Fin 24 :=
  let a := (w 0).val
  let b := (w 1).val - (if w 0 < w 1 then 1 else 0)
  let c := (w 2).val - (if w 0 < w 2 then 1 else 0) - (if w 1 < w 2 then 1 else 0)
  ⟨6 * a + 2 * b + c, by
    dsimp only [a, b, c]
    have h0 := (w 0).isLt
    have h1 := (w 1).isLt
    have h2 := (w 2).isLt
    have h01 : w 0 ≠ w 1 := fun h => absurd (w.injective h) (by decide)
    have h02 : w 0 ≠ w 2 := fun h => absurd (w.injective h) (by decide)
    have h12 : w 1 ≠ w 2 := fun h => absurd (w.injective h) (by decide)
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at h01 h02 h12 ⊢
    split_ifs <;> omega⟩

private lemma toIdx_ofIdx : ∀ i : Fin 24, toIdx (ofIdx i) = i := by decide

private lemma ofIdx_bijective : Function.Bijective ofIdx := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.LeftInverse.injective toIdx_ofIdx, ?_⟩
  simp [Fintype.card_perm]
  decide

private noncomputable def ePerm : Fin 24 ≃ Perm 4 :=
  Equiv.ofBijective ofIdx ofIdx_bijective

private lemma ofIdx_toIdx (w : Perm 4) : ofIdx (toIdx w) = w := by
  rcases ofIdx_bijective.2 w with ⟨i, rfl⟩
  rw [toIdx_ofIdx]

private lemma ePerm_apply (i : Fin 24) : ePerm i = ofIdx i := rfl

private def toIdxWord (w : Word4) : Fin 24 :=
  let a := w.1.val
  let b := w.2.1.val - (if w.1 < w.2.1 then 1 else 0)
  let c := w.2.2.1.val - (if w.1 < w.2.2.1 then 1 else 0) - (if w.2.1 < w.2.2.1 then 1 else 0)
  let n := 6 * a + 2 * b + c
  if h : n < 24 then ⟨n, h⟩ else 0

private def swapAdj (k : Fin 3) : Fin 4 × Fin 4 := match k.val with
  | 0 => (0, 1)
  | 1 => (1, 2)
  | _ => (2, 3)

private def mulSwapC (i : Fin 24) (k : Fin 3) : Fin 24 :=
  toIdxWord (wSwap (permTuple i) (swapAdj k).1 (swapAdj k).2)

private lemma ofIdx_mul_swap (i : Fin 24) (k : Fin 3) :
    ofIdx i * Equiv.swap (swapAdj k).1 (swapAdj k).2 = ofIdx (mulSwapC i k) := by
  apply Equiv.ext
  intro x
  change permVal i (Equiv.swap (swapAdj k).1 (swapAdj k).2 x) = permVal (mulSwapC i k) x
  revert i k x
  decide

private lemma inversionCount_formula (w : Perm 4) :
    inversionCount w =
      (if w 1 < w 0 then 1 else 0) + (if w 2 < w 0 then 1 else 0) +
      (if w 3 < w 0 then 1 else 0) + (if w 2 < w 1 then 1 else 0) +
      (if w 3 < w 1 then 1 else 0) + (if w 3 < w 2 then 1 else 0) := by
  unfold inversionCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  have h00 : ¬ ((0 : Fin 4) < 0) := by decide
  have h10 : ¬ ((1 : Fin 4) < 0) := by decide
  have h11 : ¬ ((1 : Fin 4) < 1) := by decide
  have h20 : ¬ ((2 : Fin 4) < 0) := by decide
  have h21 : ¬ ((2 : Fin 4) < 1) := by decide
  have h22 : ¬ ((2 : Fin 4) < 2) := by decide
  have h30 : ¬ ((3 : Fin 4) < 0) := by decide
  have h31 : ¬ ((3 : Fin 4) < 1) := by decide
  have h32 : ¬ ((3 : Fin 4) < 2) := by decide
  have h33 : ¬ ((3 : Fin 4) < 3) := by decide
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  simp only [h00, h10, h11, h20, h21, h22, h30, h31, h32, h33,
    h01, h02, h03, h12, h13, h23, false_and, true_and, ↓reduceIte, add_zero, zero_add]
  omega

private def invCountC (i : Fin 24) : ℕ :=
  (if permVal i 1 < permVal i 0 then 1 else 0) + (if permVal i 2 < permVal i 0 then 1 else 0) +
  (if permVal i 3 < permVal i 0 then 1 else 0) + (if permVal i 2 < permVal i 1 then 1 else 0) +
  (if permVal i 3 < permVal i 1 then 1 else 0) + (if permVal i 3 < permVal i 2 then 1 else 0)

private lemma inversionCount_ofIdx (i : Fin 24) :
    inversionCount (ofIdx i) = invCountC i :=
  inversionCount_formula (ofIdx i)

private lemma upperPrefixCount_formula (w : Perm 4) (a b : Fin 4) :
    upperPrefixCount w a b =
      (if (0 : Fin 4) ≤ a ∧ b ≤ w 0 then 1 else 0) +
      (if (1 : Fin 4) ≤ a ∧ b ≤ w 1 then 1 else 0) +
      (if (2 : Fin 4) ≤ a ∧ b ≤ w 2 then 1 else 0) +
      (if (3 : Fin 4) ≤ a ∧ b ≤ w 3 then 1 else 0) := by
  unfold upperPrefixCount
  rw [Finset.card_filter, Fin.sum_univ_four]

private def upperPrefixC (i : Fin 24) (a b : Fin 4) : ℕ :=
  (if (0 : Fin 4) ≤ a ∧ b ≤ permVal i 0 then 1 else 0) +
  (if (1 : Fin 4) ≤ a ∧ b ≤ permVal i 1 then 1 else 0) +
  (if (2 : Fin 4) ≤ a ∧ b ≤ permVal i 2 then 1 else 0) +
  (if (3 : Fin 4) ≤ a ∧ b ≤ permVal i 3 then 1 else 0)

private def bruhatC (u v : Fin 24) : Bool :=
  (List.finRange 4).all fun a =>
    (List.finRange 4).all fun b =>
      decide (upperPrefixC u a b ≤ upperPrefixC v a b)

private lemma bruhatLE_ofIdx_iff (u v : Fin 24) :
    BruhatLE (ofIdx u) (ofIdx v) ↔ bruhatC u v = true := by
  unfold BruhatLE bruhatC
  simp only [upperPrefixCount_formula, ofIdx, Equiv.coe_fn_mk, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq]
  rfl

private def applySwaps (steps : AdjacentWord 4) (x : Fin 4) : Fin 4 :=
  steps.foldr (fun s y => if y == s.1 then s.2 else if y == s.2 then s.1 else y) x

private lemma prod_swap_apply (steps : AdjacentWord 4) (x : Fin 4) :
    ((steps.map fun step => Equiv.swap step.1 step.2).prod) x = applySwaps steps x := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply, ih,
      applySwaps, List.foldr_cons]
    rcases s with ⟨a, b⟩
    have hsw : ∀ y : Fin 4, Equiv.swap a b y = if y == a then b else if y == b then a else y := by
      intro y; fin_cases a <;> fin_cases b <;> fin_cases y <;> rfl
    exact hsw _

private lemma reducedC_adj : ∀ i : Fin 24,
    (reducedC i).all (fun s => decide (s.2.val = s.1.val + 1)) = true := by decide

private lemma reducedC_apply : ∀ (i : Fin 24) (x : Fin 4),
    applySwaps (reducedC i) x = permVal i x := by decide

private lemma reducedC_len : ∀ i : Fin 24, (reducedC i).length = invCountC i := by decide

private lemma reducedExpression_ofIdx (i : Fin 24) :
    ReducedExpression (ofIdx i) (reducedC i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro step hstep
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (reducedC_adj i) step hstep)
  · apply Equiv.ext
    intro x
    rw [prod_swap_apply]
    exact reducedC_apply i x
  · rw [inversionCount_ofIdx]
    exact reducedC_len i

/-! ### Section 3: `R` and `K` tables and verification -/

private def lookupPoly (u : ℕ) : List (ℕ × List ℤ) → List ℤ
  | [] => []
  | (k, p) :: rest => if k == u then p else lookupPoly u rest

private def rTable (u v : Fin 24) : List ℤ := lookupPoly u.val (rRow v)

private def isSingularK (u v : Fin 24) : Bool :=
  (u.val == 0 && v.val == 16) || (u.val == 0 && v.val == 21) ||
  (u.val == 1 && v.val == 21) || (u.val == 2 && v.val == 16) ||
  (u.val == 6 && v.val == 21) || (u.val == 7 && v.val == 21)

private def kTable (u v : Fin 24) : List ℤ :=
  if !bruhatC u v then []
  else if isSingularK u v then [1, 1]
  else [1]

private noncomputable def R4 : PolynomialFamily 4 :=
  fun u v => toPoly (rTable (toIdx u) (toIdx v))

private noncomputable def K4 : PolynomialFamily 4 :=
  fun u v => toPoly (kTable (toIdx u) (toIdx v))

private lemma rTable_diag : ∀ u : Fin 24, pEq (rTable u u) [1] = true := by decide

private lemma rTable_zero : ∀ (u v : Fin 24),
    (!bruhatC u v) = true → pEq (rTable u v) [] = true := by decide

private def rStepCheck : Bool :=
  (List.finRange 24).all fun u =>
    (List.finRange 24).all fun v =>
      (List.finRange 3).all fun k =>
        let vs := mulSwapC v k
        let us := mulSwapC u k
        if invCountC vs < invCountC v then
          if invCountC us < invCountC u then
            pEq (rTable u v) (rTable us vs)
          else
            pEq (rTable u v) (pAdd (pMulX (rTable us vs))
              (pMul [-1, 1] (rTable u vs)))
        else true

private lemma rStepCheck_true : rStepCheck = true := by decide

private lemma rPolynomials_R4 : RPolynomials R4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simpa [R4, toPoly] using toPoly_eq_of_pEq (rTable_diag (toIdx u))
  · intro u v hnb
    have hnb' : (!bruhatC (toIdx u) (toIdx v)) = true := by
      have h1 : bruhatC (toIdx u) (toIdx v) = false := by
        cases h : bruhatC (toIdx u) (toIdx v) with
        | false => rfl
        | true =>
          exfalso; apply hnb
          rw [← ofIdx_toIdx u, ← ofIdx_toIdx v, bruhatLE_ofIdx_iff]
          exact h
      simp [h1]
    simpa [R4, toPoly] using toPoly_eq_of_pEq (rTable_zero (toIdx u) (toIdx v) hnb')
  · intro u v i j hij
    dsimp only
    intro hdesc
    have hpair : ∃ k : Fin 3, i = (swapAdj k).1 ∧ j = (swapAdj k).2 := by
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
    rcases hpair with ⟨k, rfl, rfl⟩
    set ui := toIdx u
    set vi := toIdx v
    have hu : ofIdx ui = u := ofIdx_toIdx u
    have hv : ofIdx vi = v := ofIdx_toIdx v
    have hvs : v * Equiv.swap (swapAdj k).1 (swapAdj k).2 = ofIdx (mulSwapC vi k) := by
      rw [← hv]; exact ofIdx_mul_swap vi k
    have hus : u * Equiv.swap (swapAdj k).1 (swapAdj k).2 = ofIdx (mulSwapC ui k) := by
      rw [← hu]; exact ofIdx_mul_swap ui k
    have hdesc' : invCountC (mulSwapC vi k) < invCountC vi := by
      rw [← inversionCount_ofIdx, ← hvs, ← inversionCount_ofIdx, hv]
      exact hdesc
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp rStepCheck_true ui (List.mem_finRange ui))
      vi (List.mem_finRange vi)) k (List.mem_finRange k)
    dsimp only at hchk
    rw [if_pos hdesc'] at hchk
    have hcond : (inversionCount (ofIdx (mulSwapC ui k)) < inversionCount u) ↔
        (invCountC (mulSwapC ui k) < invCountC ui) := by
      rw [inversionCount_ofIdx, ← hu, inversionCount_ofIdx]
    simp only [R4, hus, hvs, toIdx_ofIdx]
    by_cases huc : invCountC (mulSwapC ui k) < invCountC ui
    · rw [if_pos (hcond.mpr huc)]
      rw [if_pos huc] at hchk
      exact toPoly_eq_of_pEq hchk
    · rw [if_neg (mt hcond.mp huc)]
      rw [if_neg huc] at hchk
      have heq := toPoly_eq_of_pEq hchk
      rw [toPoly_pAdd, toPoly_pMulX, toPoly_pMul] at heq
      have hxm1 : toPoly [-1, 1] = Polynomial.X - 1 := by simp [toPoly]; ring
      rw [hxm1] at heq
      exact heq

private def klSumC (u v : Fin 24) : List ℤ :=
  (List.finRange 24).foldl (fun acc z => pAdd acc (pMul (rTable u z) (kTable z v))) []

private lemma toPoly_klSumC (u v : Fin 24) :
    toPoly (klSumC u v) = ∑ z : Fin 24, toPoly (rTable u z) * toPoly (kTable z v) := by
  have hgen : ∀ (l : List (Fin 24)) (acc : List ℤ),
      toPoly (l.foldl (fun acc z => pAdd acc (pMul (rTable u z) (kTable z v))) acc) =
        toPoly acc + (l.map fun z => toPoly (rTable u z) * toPoly (kTable z v)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons z zs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toPoly_pAdd, toPoly_pMul]
      ring
  have h := hgen (List.finRange 24) []
  rw [show toPoly [] = 0 by rfl, zero_add] at h
  rw [klSumC, h, ← Fin.sum_univ_def]

private def klCheck : Bool :=
  (List.finRange 24).all fun u =>
    (List.finRange 24).all fun v =>
      if bruhatC u v && (u != v) then
        let d := invCountC v - invCountC u
        decide (2 * ((pTrim (kTable u v)).length - 1) < d) &&
          pEq (pReverse d (kTable u v)) (klSumC u v)
      else true

private lemma klCheck_true : klCheck = true := by decide

private lemma kTable_diag : ∀ u : Fin 24, pEq (kTable u u) [1] = true := by decide

private lemma kTable_zero : ∀ (u v : Fin 24),
    (!bruhatC u v) = true → pEq (kTable u v) [] = true := by decide

private lemma klPolynomials_R4_K4 : KLPolynomials R4 K4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simpa [K4, toPoly] using toPoly_eq_of_pEq (kTable_diag (toIdx u))
  · intro u v hnb
    have hnb' : (!bruhatC (toIdx u) (toIdx v)) = true := by
      have h1 : bruhatC (toIdx u) (toIdx v) = false := by
        cases h : bruhatC (toIdx u) (toIdx v) with
        | false => rfl
        | true =>
          exfalso; apply hnb
          rw [← ofIdx_toIdx u, ← ofIdx_toIdx v, bruhatLE_ofIdx_iff]
          exact h
      simp [h1]
    simpa [K4, toPoly] using toPoly_eq_of_pEq (kTable_zero (toIdx u) (toIdx v) hnb')
  · intro u v hle hne
    set ui := toIdx u
    set vi := toIdx v
    have hu : ofIdx ui = u := ofIdx_toIdx u
    have hv : ofIdx vi = v := ofIdx_toIdx v
    have hle' : bruhatC ui vi = true := by
      rw [← bruhatLE_ofIdx_iff, hu, hv]; exact hle
    have hne' : (ui != vi) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hne; rw [← hu, ← hv, h]
    have hchk := List.all_eq_true.mp
      (List.all_eq_true.mp klCheck_true ui (List.mem_finRange ui))
      vi (List.mem_finRange vi)
    simp only [hle', hne', Bool.and_self, ↓reduceIte] at hchk
    have hpair := (Bool.and_eq_true _ _).mp hchk
    have hd : inversionCount v - inversionCount u = invCountC vi - invCountC ui := by
      rw [← hu, ← hv, inversionCount_ofIdx, inversionCount_ofIdx]
    constructor
    · rw [hd]
      have hdeg := natDegree_toPoly_le (kTable ui vi)
      have hlt : 2 * ((pTrim (kTable ui vi)).length - 1) < invCountC vi - invCountC ui :=
        decide_eq_true_eq.mp hpair.1
      change 2 * (toPoly (kTable ui vi)).natDegree < _
      omega
    · rw [hd]
      change reverseAt (invCountC vi - invCountC ui) (toPoly (kTable ui vi)) =
        ∑ z : Perm 4, R4 u z * K4 z v
      rw [← toPoly_pReverse, toPoly_eq_of_pEq hpair.2, toPoly_klSumC]
      rw [← Equiv.sum_comp ePerm]
      refine Finset.sum_congr rfl ?_
      intro z _
      simp only [R4, K4, ePerm_apply, toIdx_ofIdx]
      rfl

/-! ### Section 4: Sparse Hecke action and induced trivial traces -/

private def heckeStepVec (step : Fin 4 × Fin 4) (src : Word4) (coeff : List ℤ) :
    List (Word4 × List ℤ) :=
  let a := wGet src step.1
  let b := wGet src step.2
  let sw := wSwap src step.1 step.2
  if a == b then [(src, pMulX coeff)]
  else if a < b then [(sw, coeff)]
  else [(sw, pMulX coeff), (src, pAdd (pMulX coeff) (pNeg coeff))]

private def applySteps : AdjacentWord 4 → List (Word4 × List ℤ) → List (Word4 × List ℤ)
  | [], v => v
  | s :: rest, v => (applySteps rest v).flatMap (fun wp => heckeStepVec s wp.1 wp.2)

private def coeffOf (v : List (Word4 × List ℤ)) (tgt : Word4) : List ℤ :=
  v.foldl (fun acc wp => if wp.1 == tgt then pAdd acc wp.2 else acc) []

private noncomputable def evalVec (v : List (Word4 × List ℤ)) (tgt : Word4) : Polynomial ℤ :=
  (v.map fun wp => if wp.1 = tgt then toPoly wp.2 else 0).sum

private lemma evalVec_append (v₁ v₂ : List (Word4 × List ℤ)) (tgt : Word4) :
    evalVec (v₁ ++ v₂) tgt = evalVec v₁ tgt + evalVec v₂ tgt := by
  simp [evalVec, List.map_append, List.sum_append]

private lemma toPoly_coeffOf (v : List (Word4 × List ℤ)) (tgt : Word4) :
    toPoly (coeffOf v tgt) = evalVec v tgt := by
  have hgen : ∀ (l : List (Word4 × List ℤ)) (acc : List ℤ),
      toPoly (l.foldl (fun acc wp => if wp.1 == tgt then pAdd acc wp.2 else acc) acc) =
        toPoly acc + evalVec l tgt := by
    intro l
    induction l with
    | nil => intro acc; simp [evalVec]
    | cons wp rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, evalVec, List.map_cons, List.sum_cons]
      by_cases h : wp.1 = tgt
      · have hb : (wp.1 == tgt) = true := beq_iff_eq.mpr h
        rw [if_pos hb, if_pos h, toPoly_pAdd]
        ring
      · have hb : (wp.1 == tgt) = false := beq_false_of_ne h
        rw [if_neg (by simp [hb]), if_neg h, zero_add]
  have := hgen v []
  simpa [coeffOf, toPoly] using this

private lemma heckeStep_mul_toPoly (step : Fin 4 × Fin 4) (tgt src : Word4) (p : List ℤ) :
    heckeStep step (eWord4 tgt) (eWord4 src) * toPoly p =
      evalVec (heckeStepVec step src p) tgt := by
  have hsw : eWord4 src ∘ Equiv.swap step.1 step.2 = eWord4 (wSwap src step.1 step.2) := by
    funext x
    exact (wSwap_spec src step.1 step.2 x).symm
  unfold heckeStep heckeStepVec
  dsimp only
  rw [hsw]
  change (if wGet src step.1 = wGet src step.2 then
      if eWord4 tgt = eWord4 src then Polynomial.X else 0
    else if wGet src step.1 < wGet src step.2 then
      if eWord4 tgt = eWord4 (wSwap src step.1 step.2) then 1 else 0
    else
      (if eWord4 tgt = eWord4 (wSwap src step.1 step.2) then Polynomial.X else 0) +
        (if eWord4 tgt = eWord4 src then Polynomial.X - 1 else 0)) * toPoly p = _
  simp only [eWord4.injective.eq_iff]
  by_cases heq : wGet src step.1 = wGet src step.2
  · have hb : (wGet src step.1 == wGet src step.2) = true := beq_iff_eq.mpr heq
    rw [if_pos heq, if_pos hb]
    simp only [evalVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      toPoly_pMulX]
    by_cases ht : tgt = src
    · subst ht; simp
    · rw [if_neg ht, if_neg (Ne.symm ht), zero_mul]
  · have hb : (wGet src step.1 == wGet src step.2) = false := beq_false_of_ne heq
    simp only [heq, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : wGet src step.1 < wGet src step.2
    · simp only [hlt, ↓reduceIte, evalVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      by_cases ht : tgt = wSwap src step.1 step.2
      · subst ht; simp
      · rw [if_neg ht, if_neg (Ne.symm ht), zero_mul]
    · simp only [hlt, ↓reduceIte, evalVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, toPoly_pAdd, toPoly_pMulX, toPoly_pNeg]
      have h1 : (if tgt = wSwap src step.1 step.2 then Polynomial.X else 0) * toPoly p =
          if wSwap src step.1 step.2 = tgt then Polynomial.X * toPoly p else 0 := by
        by_cases h : tgt = wSwap src step.1 step.2
        · subst h; simp
        · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
      have h2 : (if tgt = src then Polynomial.X - 1 else 0) * toPoly p =
          if src = tgt then Polynomial.X * toPoly p + -toPoly p else 0 := by
        by_cases h : tgt = src
        · subst h; simp; ring
        · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
      rw [add_mul, h1, h2]

private lemma sum_heckeStep_evalVec (s : Fin 4 × Fin 4) (tgt : Word4)
    (v : List (Word4 × List ℤ)) :
    (∑ m : Word4, heckeStep s (eWord4 tgt) (eWord4 m) * evalVec v m) =
      evalVec (v.flatMap fun wp => heckeStepVec s wp.1 wp.2) tgt := by
  induction v with
  | nil => simp [evalVec]
  | cons wp rest ih =>
    simp only [List.flatMap_cons, evalVec_append, ← ih]
    have hcons : ∀ m : Word4,
        evalVec (wp :: rest) m = (if wp.1 = m then toPoly wp.2 else 0) + evalVec rest m := by
      intro m; simp [evalVec]
    simp_rw [hcons, mul_add, Finset.sum_add_distrib]
    have hsingle : (∑ m : Word4, heckeStep s (eWord4 tgt) (eWord4 m) *
        if wp.1 = m then toPoly wp.2 else 0) = evalVec (heckeStepVec s wp.1 wp.2) tgt := by
      have h0 : ∀ m ∈ (Finset.univ : Finset Word4), m ≠ wp.1 →
          heckeStep s (eWord4 tgt) (eWord4 m) * (if wp.1 = m then toPoly wp.2 else 0) = 0 := by
        intro m _ hne; rw [if_neg (Ne.symm hne), mul_zero]
      rw [Finset.sum_eq_single_of_mem wp.1 (Finset.mem_univ wp.1) h0, if_pos rfl,
        heckeStep_mul_toPoly]
    rw [hsingle]

private lemma heckeAction_eq_evalVec (steps : AdjacentWord 4) (tgt src : Word4) :
    ((steps.map heckeStep).prod) (eWord4 tgt) (eWord4 src) =
      evalVec (applySteps steps [(src, [1])]) tgt := by
  induction steps generalizing tgt with
  | nil =>
    simp only [List.map_nil, List.prod_nil, applySteps, evalVec, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, toPoly, Matrix.one_apply, eWord4.injective.eq_iff]
    by_cases h : tgt = src
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  | cons s rest ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, applySteps]
    rw [← Equiv.sum_comp eWord4]
    simp_rw [ih]
    exact sum_heckeStep_evalVec s tgt (applySteps rest [(src, [1])])

private def p4 : Nat.Partition 4 := ⟨↑([4] : List ℕ), by decide, by decide⟩
private def p31 : Nat.Partition 4 := ⟨↑([3, 1] : List ℕ), by decide, by decide⟩
private def p22 : Nat.Partition 4 := ⟨↑([2, 2] : List ℕ), by decide, by decide⟩
private def p211 : Nat.Partition 4 := ⟨↑([2, 1, 1] : List ℕ), by decide, by decide⟩
private def p1111 : Nat.Partition 4 := ⟨↑([1, 1, 1, 1] : List ℕ), by decide, by decide⟩

private def ofPart (p : Fin 5) : Nat.Partition 4 := match p.val with
  | 0 => p4
  | 1 => p31
  | 2 => p22
  | 3 => p211
  | _ => p1111

private def partList (p : Fin 5) : List ℕ := match p.val with
  | 0 => [4]
  | 1 => [3, 1]
  | 2 => [2, 2]
  | 3 => [2, 1, 1]
  | _ => [1, 1, 1, 1]

private lemma sort_ge_of_pairwise (l : List ℕ) (hpw : l.Pairwise (· ≥ ·)) :
    (↑l : Multiset ℕ).sort (· ≥ ·) = l := by
  have hperm : ((↑l : Multiset ℕ).sort (· ≥ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) hpw

private lemma ofPart_sort (p : Fin 5) :
    (ofPart p).parts.sort (· ≥ ·) = partList p := by
  fin_cases p <;> exact sort_ge_of_pairwise _ (by decide)

private lemma partition4_cases (μ : Nat.Partition 4) :
    μ = p4 ∨ μ = p31 ∨ μ = p22 ∨ μ = p211 ∨ μ = p1111 := by
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 4 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  have hpos : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun x hx =>
    μ.parts_pos ((Multiset.mem_sort _).mp hx)
  have hpw : (μ.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hcoe : (↑(μ.parts.sort (· ≥ ·)) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  have mk_eq : ∀ (l : List ℕ) (q : Nat.Partition 4),
      μ.parts.sort (· ≥ ·) = l → q.parts = ↑l → μ = q := by
    intro l q hl hq; ext; rw [← hcoe, hl, hq]
  generalize hl : μ.parts.sort (· ≥ ·) = l at hsum hpos hpw mk_eq
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · simp at hsum
  · have ha : a = 4 := by simpa using hsum
    subst ha; exact Or.inl (mk_eq [4] p4 rfl rfl)
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hcases : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (mk_eq [3, 1] p31 rfl rfl))
    · exact Or.inr (Or.inr (Or.inl (mk_eq [2, 2] p22 rfl rfl)))
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hbc : b ≥ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
    have h1 : a = 2 ∧ b = 1 ∧ c = 1 := by omega
    rcases h1 with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl (mk_eq [2, 1, 1] p211 rfl rfl))))
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hd : 0 < d := hpos d (by simp)
    have h1 : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (mk_eq [1, 1, 1, 1] p1111 rfl rfl))))
  · simp only [List.sum_cons] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hd : 0 < d := hpos d (by simp)
    have he : 0 < e := hpos e (by simp)
    omega

private def hasWeightC (p : Fin 5) (w : Word4) : Bool :=
  (List.finRange 4).all fun i =>
    let cnt :=
      (if w.1 == i then 1 else 0) + (if w.2.1 == i then 1 else 0) +
      (if w.2.2.1 == i then 1 else 0) + (if w.2.2.2 == i then 1 else 0)
    cnt == (partList p).getD i.val 0

private lemma hasWeight_iff (p : Fin 5) (w : Word4) :
    HasWeight (ofPart p) (eWord4 w) ↔ hasWeightC p w = true := by
  unfold HasWeight hasWeightC
  rw [ofPart_sort]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  refine forall_congr' fun i => ?_
  have hcard : (Finset.univ.filter fun j : Fin 4 => eWord4 w j = i).card =
      (if w.1 = i then 1 else 0) + (if w.2.1 = i then 1 else 0) +
      (if w.2.2.1 = i then 1 else 0) + (if w.2.2.2 = i then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
    rfl
  rw [hcard, List.getD_eq_getElem?_getD]

private def weightWordsCheck : Bool :=
  (List.finRange 5).all fun p =>
    (List.finRange 4).all fun a =>
      (List.finRange 4).all fun b =>
        (List.finRange 4).all fun c =>
          (List.finRange 4).all fun d =>
            (hasWeightC p (a, b, c, d) == (weightWords p).contains (a, b, c, d))

private lemma weightWordsCheck_true : weightWordsCheck = true := by decide

private lemma mem_weightWords_iff (p : Fin 5) (w : Word4) :
    hasWeightC p w = true ↔ w ∈ weightWords p := by
  rcases w with ⟨a, b, c, d⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp weightWordsCheck_true p (List.mem_finRange p))
      a (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c))
    d (List.mem_finRange d)
  have heq : hasWeightC p (a, b, c, d) = (weightWords p).contains (a, b, c, d) := beq_iff_eq.mp h
  rw [heq, List.contains_eq_mem, decide_eq_true_eq]

private lemma nodup_weightWords : ∀ p : Fin 5, (weightWords p).Nodup := by decide

private def traceC (p : Fin 5) (steps : AdjacentWord 4) : List ℤ :=
  (weightWords p).foldl
    (fun acc w => pAdd acc (coeffOf (applySteps steps [(w, [1])]) w)) []

private lemma toPoly_traceC (p : Fin 5) (steps : AdjacentWord 4) :
    toPoly (traceC p steps) =
      ((weightWords p).map fun w => toPoly (coeffOf (applySteps steps [(w, [1])]) w)).sum := by
  have hgen : ∀ (l : List Word4) (acc : List ℤ),
      toPoly (l.foldl (fun acc w => pAdd acc (coeffOf (applySteps steps [(w, [1])]) w)) acc) =
        toPoly acc + (l.map fun w => toPoly (coeffOf (applySteps steps [(w, [1])]) w)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons w ws ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toPoly_pAdd]
      ring
  have := hgen (weightWords p) []
  simpa [traceC, toPoly] using this

private lemma inducedTrivialTrace_eq (p : Fin 5) (steps : AdjacentWord 4) :
    inducedTrivialTrace (ofPart p) steps = toPoly (traceC p steps) := by
  unfold inducedTrivialTrace
  dsimp only
  rw [← Equiv.sum_comp eWord4]
  rw [← Finset.sum_filter]
  have hsub : ∀ (d : DecidablePred fun w : Word4 => HasWeight (ofPart p) (eWord4 w)),
      @Finset.filter Word4 (fun w => HasWeight (ofPart p) (eWord4 w)) d Finset.univ =
        (weightWords p).toFinset := by
    intro d
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    rw [hasWeight_iff, mem_weightWords_iff]
  rw [hsub, List.sum_toFinset _ (nodup_weightWords p), toPoly_traceC]
  congr 1
  apply List.map_congr_left
  intro w _
  rw [toPoly_coeffOf]
  convert heckeAction_eq_evalVec steps w w using 1

private def traceCheckPart (p : Fin 5) : Bool :=
  (List.finRange 24).all fun u => pEq (traceC p (reducedC u)) (traceTable p u)

private lemma traceCheck0 : traceCheckPart 0 = true := by decide
private lemma traceCheck1 : traceCheckPart 1 = true := by decide
private lemma traceCheck2 : traceCheckPart 2 = true := by decide
private lemma traceCheck3 : traceCheckPart 3 = true := by decide
private lemma traceCheck4 : traceCheckPart 4 = true := by decide

private lemma traceC_eq_traceTable (p : Fin 5) (u : Fin 24) :
    pEq (traceC p (reducedC u)) (traceTable p u) = true := by
  have hp : traceCheckPart p = true := by
    fin_cases p
    · exact traceCheck0
    · exact traceCheck1
    · exact traceCheck2
    · exact traceCheck3
    · exact traceCheck4
  exact List.all_eq_true.mp hp u (List.mem_finRange u)

private lemma inducedTrivialTrace_reduced_eq (p : Fin 5) (u : Fin 24) :
    inducedTrivialTrace (ofPart p) (reducedC u) = toPoly (traceTable p u) := by
  rw [inducedTrivialTrace_eq]
  exact toPoly_eq_of_pEq (traceC_eq_traceTable p u)

/-! ### Section 5: Monomial weights and `PositiveUnimodalSupport` for all 120 evaluations -/

private def weightCoeff (s p : Fin 5) : ℤ := match s.val, p.val with
  | 0, 0 => 4 | 0, 1 => -4 | 0, 2 => -2 | 0, 3 => 4 | 0, 4 => -1
  | 1, 0 => -4 | 1, 1 => 7 | 1, 2 => 2 | 1, 3 => -7 | 1, 4 => 2
  | 2, 0 => -2 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => -4 | 2, 4 => 1
  | 3, 0 => 4 | 3, 1 => -7 | 3, 2 => -4 | 3, 3 => 10 | 3, 4 => -3
  | 4, 0 => -1 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => -3 | 4, 4 => 1
  | _, _ => 0

private noncomputable def weightsOf (shape : Fin 5) : Nat.Partition 4 →₀ ℤ :=
  Finsupp.single p4 (weightCoeff shape 0) +
  Finsupp.single p31 (weightCoeff shape 1) +
  Finsupp.single p22 (weightCoeff shape 2) +
  Finsupp.single p211 (weightCoeff shape 3) +
  Finsupp.single p1111 (weightCoeff shape 4)

private lemma weightsOf_sum {M : Type*} [AddCommMonoid M] (shape : Fin 5)
    (f : Nat.Partition 4 → ℤ → M) (h0 : ∀ p, f p 0 = 0)
    (hadd : ∀ p a b, f p (a + b) = f p a + f p b) :
    (weightsOf shape).sum f =
      f p4 (weightCoeff shape 0) + f p31 (weightCoeff shape 1) +
      f p22 (weightCoeff shape 2) + f p211 (weightCoeff shape 3) +
      f p1111 (weightCoeff shape 4) := by
  unfold weightsOf
  simp only [Finsupp.sum_add_index' h0 hadd, Finsupp.sum_single_index (h0 _)]

private def weightedTraceC (shape : Fin 5) (u : Fin 24) : List ℤ :=
  pAdd (pAdd (pAdd (pAdd
    (pScale (weightCoeff shape 0) (traceTable 0 u))
    (pScale (weightCoeff shape 1) (traceTable 1 u)))
    (pScale (weightCoeff shape 2) (traceTable 2 u)))
    (pScale (weightCoeff shape 3) (traceTable 3 u)))
    (pScale (weightCoeff shape 4) (traceTable 4 u))

private def evalC (shape : Fin 5) (w : Fin 24) : List ℤ :=
  pTrim ((List.finRange 24).foldl
    (fun acc u =>
      let k := kTable u w
      if k.isEmpty then acc else pAdd acc (pMul k (weightedTraceC shape u))) [])

private def evalCheckPart (shape : Fin 5) : Bool :=
  (List.finRange 24).all fun w => pPosUnimodal (evalC shape w)

private lemma evalCheck0 : evalCheckPart 0 = true := by decide
private lemma evalCheck1 : evalCheckPart 1 = true := by decide
private lemma evalCheck2 : evalCheckPart 2 = true := by decide
private lemma evalCheck3 : evalCheckPart 3 = true := by decide
private lemma evalCheck4 : evalCheckPart 4 = true := by decide

private lemma evalC_posUnimodal (shape : Fin 5) (w : Fin 24) :
    pPosUnimodal (evalC shape w) = true := by
  have hs : evalCheckPart shape = true := by
    fin_cases shape
    · exact evalCheck0
    · exact evalCheck1
    · exact evalCheck2
    · exact evalCheck3
    · exact evalCheck4
  exact List.all_eq_true.mp hs w (List.mem_finRange w)

private lemma monomialEvaluation_eq (shape : Fin 5) (w : Fin 24) :
    monomialEvaluation K4 (fun u => reducedC (toIdx u)) (weightsOf shape) (ofIdx w) =
      toPoly (evalC shape w) := by
  unfold monomialEvaluation evalC
  rw [toPoly_pTrim, ← Equiv.sum_comp ePerm]
  have hfold : ∀ (l : List (Fin 24)) (acc : List ℤ),
      toPoly (l.foldl (fun acc u =>
        let k := kTable u w
        if k.isEmpty then acc else pAdd acc (pMul k (weightedTraceC shape u))) acc) =
        toPoly acc + (l.map fun u => toPoly (kTable u w) * toPoly (weightedTraceC shape u)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons u us ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      cases hk : kTable u w with
      | nil => simp [toPoly]
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, toPoly_pAdd, toPoly_pMul]
        ring
  have hev := hfold (List.finRange 24) []
  rw [show toPoly [] = 0 by rfl, zero_add, ← Fin.sum_univ_def] at hev
  rw [hev]
  refine Finset.sum_congr rfl ?_
  intro u _
  simp only [K4, ePerm_apply, toIdx_ofIdx]
  congr 1
  rw [weightsOf_sum shape _ (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
  simp only [weightedTraceC, toPoly_pAdd, toPoly_pScale]
  rw [← inducedTrivialTrace_reduced_eq 0 u, ← inducedTrivialTrace_reduced_eq 1 u,
    ← inducedTrivialTrace_reduced_eq 2 u, ← inducedTrivialTrace_reduced_eq 3 u,
    ← inducedTrivialTrace_reduced_eq 4 u]
  rfl

/-! ### Section 6: Exact `MonomialWeights` identities for all `alphabetSize : ℕ` -/

private lemma multiset_prod_map_X {k : ℕ} (m : Multiset (Fin k)) :
    (m.map (MvPolynomial.X (R := ℤ))).prod =
      MvPolynomial.monomial (Multiset.toFinsupp m) 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul,
      one_mul]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℤ)) ?_
    ext x
    simp only [Finsupp.add_apply, Multiset.toFinsupp_apply]
    by_cases hxa : a = x
    · subst hxa
      rw [Multiset.count_cons_self, Finsupp.single_eq_same]
      omega
    · rw [Multiset.count_cons_of_ne (Ne.symm hxa), Finsupp.single_eq_of_ne (Ne.symm hxa), zero_add]

private lemma toFinsupp_sum_eq_card {k : ℕ} (m : Multiset (Fin k)) :
    (Multiset.toFinsupp m).sum (fun _ v => v) = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hcons : Multiset.toFinsupp (a ::ₘ s) = Finsupp.single a 1 + Multiset.toFinsupp s := by
      ext x
      simp only [Finsupp.add_apply, Multiset.toFinsupp_apply]
      by_cases hxa : a = x
      · subst hxa
        rw [Multiset.count_cons_self, Finsupp.single_eq_same]
        omega
      · rw [Multiset.count_cons_of_ne (Ne.symm hxa), Finsupp.single_eq_of_ne (Ne.symm hxa), zero_add]
    rw [hcons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, ih, Multiset.card_cons]
    omega

private lemma dedup_map_count_eq_support_map {k : ℕ} (e : Fin k →₀ ℕ) :
    (Multiset.toFinsupp.symm e).dedup.map (Multiset.toFinsupp.symm e).count =
      e.support.val.map e := by
  set m := Multiset.toFinsupp.symm e
  have hcntx : ∀ x : Fin k, m.count x = e x := fun x => by
    have h := Multiset.toFinsupp_apply m x
    rw [AddEquiv.apply_symm_apply] at h
    exact h.symm
  have hcnt : m.count = e := funext hcntx
  have hdedup : m.dedup = e.support.val := by
    apply Multiset.ext.mpr
    intro x
    have hnodup1 : m.dedup.Nodup := Multiset.nodup_dedup m
    have hnodup2 : e.support.val.Nodup := e.support.nodup
    rw [Multiset.nodup_iff_count_le_one] at hnodup1 hnodup2
    have hiff : x ∈ m.dedup ↔ x ∈ e.support.val := by
      rw [Multiset.mem_dedup, ← Multiset.count_pos, hcntx]
      simp [Finset.mem_val, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
    by_cases hx : x ∈ m.dedup
    · have hx2 : x ∈ e.support.val := hiff.mp hx
      have c1 : 0 < m.dedup.count x := Multiset.count_pos.mpr hx
      have c2 : 0 < e.support.val.count x := Multiset.count_pos.mpr hx2
      have l1 := hnodup1 x
      have l2 := hnodup2 x
      omega
    · have hx2 : x ∉ e.support.val := mt hiff.mpr hx
      rw [Multiset.count_eq_zero.mpr hx, Multiset.count_eq_zero.mpr hx2]
  rw [hdedup, hcnt]

private lemma coeff_msymm_eq {k n : ℕ} (μ : Nat.Partition n) (e : Fin k →₀ ℕ) :
    (MvPolynomial.msymm (Fin k) ℤ μ).coeff e =
      if e.support.val.map e = μ.parts then 1 else 0 := by
  classical
  rw [MvPolynomial.msymm, MvPolynomial.coeff_sum]
  have hterm : ∀ s : {a : Sym (Fin k) n // Nat.Partition.ofSym a = μ},
      MvPolynomial.coeff e (s.1.1.map (MvPolynomial.X (R := ℤ))).prod =
        if Multiset.toFinsupp s.1.1 = e then 1 else 0 := by
    intro s
    rw [multiset_prod_map_X, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  split_ifs with h
  · set m := Multiset.toFinsupp.symm e
    have hcard : m.card = n := by
      have h1 : m.card = (e.support.val.map e).sum := by
        rw [← toFinsupp_sum_eq_card m, AddEquiv.apply_symm_apply]
        exact Finset.sum_eq_multiset_sum e.support e
      rw [h1, h, μ.parts_sum]
    let a0 : Sym (Fin k) n := ⟨m, hcard⟩
    have hof : Nat.Partition.ofSym a0 = μ := by
      ext
      simp only [Nat.Partition.ofSym, a0]
      rw [dedup_map_count_eq_support_map, h]
    let s0 : {a : Sym (Fin k) n // Nat.Partition.ofSym a = μ} := ⟨a0, hof⟩
    rw [Finset.sum_eq_single s0]
    · simp [s0, a0, m]
    · intro s _ hne
      have hne' : Multiset.toFinsupp s.1.1 ≠ e := by
        intro heq
        apply hne
        apply Subtype.ext
        apply Subtype.ext
        exact Multiset.toFinsupp.injective (by simpa [s0, a0, m] using heq)
      rw [if_neg hne']
    · intro habs
      exact absurd (Finset.mem_univ s0) habs
  · apply Finset.sum_eq_zero
    intro s _
    have hne : Multiset.toFinsupp s.1.1 ≠ e := by
      intro heq
      apply h
      have h1 : s.1.1 = Multiset.toFinsupp.symm e := by
        rw [← heq, AddEquiv.symm_apply_apply]
      have h2 : (Nat.Partition.ofSym s.1).parts = μ.parts := congrArg Nat.Partition.parts s.2
      simp only [Nat.Partition.ofSym] at h2
      rw [h1, dedup_map_count_eq_support_map] at h2
      exact h2
    rw [if_neg hne]

private lemma prod_X_eq_monomial {k d : ℕ} (word : Fin d → Fin k) :
    (∏ i : Fin d, MvPolynomial.X (R := ℤ) (word i)) =
      MvPolynomial.monomial (Multiset.toFinsupp (↑(List.ofFn word) : Multiset (Fin k))) 1 := by
  rw [← multiset_prod_map_X, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma coeff_completeHomogeneous_eq {k d : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k d).coeff e =
      if e.sum (fun _ v => v) = d then 1 else 0 := by
  classical
  rw [completeHomogeneous, MvPolynomial.coeff_sum]
  have hterm : ∀ word : Fin d → Fin k,
      MvPolynomial.coeff e (if Monotone word then
          ∏ i : Fin d, (MvPolynomial.X (word i) : MvPolynomial (Fin k) ℤ) else 0) =
        if Monotone word ∧ Multiset.toFinsupp (↑(List.ofFn word) : Multiset (Fin k)) = e
        then (1 : ℤ) else 0 := by
    intro word
    by_cases hm : Monotone word
    · rw [if_pos hm, prod_X_eq_monomial word, MvPolynomial.coeff_monomial]
      simp [hm]
    · rw [if_neg hm, MvPolynomial.coeff_zero, if_neg (fun h => hm h.1)]
  simp_rw [hterm]
  split_ifs with h
  · set m := Multiset.toFinsupp.symm e
    have hcard : m.card = d := by
      rw [← toFinsupp_sum_eq_card m]
      simpa [m] using h
    set l := m.sort (· ≤ ·)
    have hlen : l.length = d := by
      rw [Multiset.length_sort, hcard]
    let w0 : Fin d → Fin k := fun i => l.get (i.cast hlen.symm)
    have hpw : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort m (· ≤ ·)
    have hm0 : Monotone w0 := by
      intro i j hij
      have hlt : i = j ∨ i < j := eq_or_lt_of_le hij
      rcases hlt with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp hpw (i.cast hlen.symm) (j.cast hlen.symm) hlt
    have hof0 : List.ofFn w0 = l := by
      apply List.ext_get (by simp [hlen])
      intro n hn1 hn2
      simp [w0]
    have hsupp0 : Multiset.toFinsupp (↑(List.ofFn w0) : Multiset (Fin k)) = e := by
      rw [hof0, Multiset.sort_eq]
      simp [m]
    rw [Finset.sum_eq_single w0]
    · simp [hm0, hsupp0]
    · intro w _ hne
      rw [if_neg]
      rintro ⟨hmw, hsw⟩
      apply hne
      have hperm : (List.ofFn w).Perm l := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
        exact Multiset.toFinsupp.injective (by simpa [m] using hsw)
      have hpww : (List.ofFn w).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_get]
        intro i j hij
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact hmw (le_of_lt hij)
      have heql : List.ofFn w = l :=
        hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpww hpw
      funext i
      have := congrArg (fun xs => xs[i.val]?) heql
      rw [← hof0] at this
      simpa using this
    · intro habs
      exact absurd (Finset.mem_univ w0) habs
  · apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    rintro ⟨_, hsw⟩
    apply h
    rw [← hsw, toFinsupp_sum_eq_card]
    simp

private lemma completeHomogeneous_one {k : ℕ} :
    completeHomogeneous k 1 = ∑ i : Fin k, MvPolynomial.X i := by
  ext e
  rw [coeff_completeHomogeneous_eq, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs with h
  · have hsupp : e.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [Finsupp.sum, hempty] at h
    rcases hsupp with ⟨i0, hi0⟩
    have he0 : e = Finsupp.single i0 1 := by
      have hpos : 0 < e i0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi0)
      have hle : e i0 ≤ ∑ x ∈ e.support, e x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi0
      have hsum1 : ∑ x ∈ e.support, e x = 1 := h
      have heq1 : e i0 = 1 := by omega
      ext x
      by_cases hx : x = i0
      · subst hx; simp [heq1]
      · simp only [Finsupp.single_eq_of_ne hx]
        by_contra hne0
        have hxmem : x ∈ e.support := Finsupp.mem_support_iff.mpr hne0
        have hsub : ({i0, x} : Finset (Fin k)) ⊆ e.support := by
          intro y hy
          rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have hpair : e i0 + e x ≤ ∑ y ∈ e.support, e y := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => e y) hsub
            (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair (Ne.symm hx)] at this
        have : 0 < e x := Nat.pos_of_ne_zero hne0
        omega
    rw [Finset.sum_eq_single i0]
    · simp [he0]
    · intro i _ hne
      rw [if_neg]
      intro heq
      have := congrArg (fun f : Fin k →₀ ℕ => f i) (heq.trans he0)
      simp [Finsupp.single_eq_of_ne hne] at this
    · intro habs; exact absurd (Finset.mem_univ i0) habs
  · symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro heq
    apply h
    rw [← heq, Finsupp.sum_single_index rfl]

private lemma coeff_mul_h1 {k : ℕ} (f : MvPolynomial (Fin k) ℤ) (e : Fin k →₀ ℕ) :
    (f * completeHomogeneous k 1).coeff e =
      ∑ i ∈ e.support, f.coeff (e - Finsupp.single i 1) := by
  rw [completeHomogeneous_one, Finset.mul_sum, MvPolynomial.coeff_sum]
  have h1 : ∀ i : Fin k, (f * MvPolynomial.X i).coeff e =
      if i ∈ e.support then f.coeff (e - Finsupp.single i 1) else 0 := by
    intro i
    rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
    have hiff : Finsupp.single i 1 ≤ e ↔ i ∈ e.support := by
      constructor
      · intro hle
        rw [Finsupp.mem_support_iff]
        have := hle i
        simp at this
        omega
      · intro hi j
        by_cases hj : j = i
        · subst hj
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
    simp [hiff]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private noncomputable def p2 (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  ∑ i : Fin k, MvPolynomial.X i ^ 2

private lemma coeff_mul_p2 {k : ℕ} (f : MvPolynomial (Fin k) ℤ) (e : Fin k →₀ ℕ) :
    (f * p2 k).coeff e =
      ∑ i ∈ e.support.filter (fun i => 2 ≤ e i), f.coeff (e - Finsupp.single i 2) := by
  rw [p2, Finset.mul_sum, MvPolynomial.coeff_sum]
  have h1 : ∀ i : Fin k, (f * MvPolynomial.X i ^ 2).coeff e =
      if 2 ≤ e i then f.coeff (e - Finsupp.single i 2) else 0 := by
    intro i
    have hx2 : (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 =
        MvPolynomial.monomial (Finsupp.single i 2) 1 := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
    rw [hx2, MvPolynomial.coeff_mul_monomial']
    have hiff : Finsupp.single i 2 ≤ e ↔ 2 ≤ e i := by
      constructor
      · intro hle; simpa using hle i
      · intro hle j
        by_cases hj : j = i
        · subst hj; simpa using hle
        · simp [Finsupp.single_eq_of_ne hj]
    simp [hiff]
  simp_rw [h1]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
  omega

private lemma deg_sub_single {k : ℕ} (e : Fin k →₀ ℕ) (i : Fin k) (c : ℕ) (hc : c ≤ e i) :
    (e - Finsupp.single i c).sum (fun _ v => v) + c = e.sum (fun _ v => v) := by
  have hle : Finsupp.single i c ≤ e := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hc
    · simp [Finsupp.single_eq_of_ne hj]
  have hadd : (e - Finsupp.single i c) + Finsupp.single i c = e := tsub_add_cancel_of_le hle
  have := congrArg (fun g : Fin k →₀ ℕ => g.sum (fun _ v => v)) hadd
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  exact this

private lemma two_mul_h2 {k : ℕ} :
    MvPolynomial.C 2 * completeHomogeneous k 2 =
      completeHomogeneous k 1 * completeHomogeneous k 1 + p2 k := by
  ext e
  rw [MvPolynomial.coeff_add, coeff_mul_h1, MvPolynomial.coeff_C_mul, coeff_completeHomogeneous_eq]
  have hp2 : (p2 k).coeff e = if e.sum (fun _ v => v) = 2 ∧ e.support.card = 1 then 1 else 0 := by
    have := coeff_mul_p2 (1 : MvPolynomial (Fin k) ℤ) e
    rw [one_mul] at this
    rw [this]
    have h1 : ∀ i ∈ e.support.filter (fun i => 2 ≤ e i),
        (1 : MvPolynomial (Fin k) ℤ).coeff (e - Finsupp.single i 2) =
          if e.sum (fun _ v => v) = 2 then 1 else 0 := by
      intro i hi
      have hge : 2 ≤ e i := (Finset.mem_filter.mp hi).2
      rw [show (1 : MvPolynomial (Fin k) ℤ) = MvPolynomial.monomial 0 1 by rfl,
        MvPolynomial.coeff_monomial]
      set d : Fin k →₀ ℕ := e - Finsupp.single i 2
      have hdeg : d.sum (fun _ v => v) + 2 = e.sum (fun _ v => v) := deg_sub_single e i 2 hge
      have hiff : (0 : Fin k →₀ ℕ) = d ↔ e.sum (fun _ v => v) = 2 := by
        constructor
        · intro h0; rw [← h0] at hdeg; simpa using hdeg.symm
        · intro h2
          have hz : d.sum (fun _ v => v) = 0 := by omega
          ext j
          have hj : d j = 0 := by
            by_contra hne
            have hm : j ∈ d.support := Finsupp.mem_support_iff.mpr hne
            have hle : d j ≤ d.sum (fun _ v => v) :=
              Finset.single_le_sum (f := fun x => d x) (fun _ _ => Nat.zero_le _) hm
            have : 0 < d j := Nat.pos_of_ne_zero hne
            omega
          simp [hj]
      simp [hiff]
    rw [Finset.sum_congr rfl h1]
    by_cases h2 : e.sum (fun _ v => v) = 2
    · simp only [h2, ↓reduceIte, true_and, Finset.sum_const]
      by_cases hc : e.support.card = 1
      · rw [if_pos hc]
        rcases Finset.card_eq_one.mp hc with ⟨i0, hi0⟩
        have he0 : e i0 = 2 := by
          have : ∑ x ∈ e.support, e x = 2 := h2
          rw [hi0, Finset.sum_singleton] at this
          exact this
        have hflt : e.support.filter (fun i => 2 ≤ e i) = {i0} := by
          rw [hi0]; ext x
          simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; omega
        rw [hflt, Finset.card_singleton]; rfl
      · rw [if_neg hc]
        have hflt : e.support.filter (fun i => 2 ≤ e i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi hge
          have hcard : 2 ≤ e.support.card := by
            have hpos : 0 < e.support.card := Finset.card_pos.mpr ⟨i, hi⟩
            omega
          rcases Finset.one_lt_card.mp (by omega : 1 < e.support.card) with ⟨a, ha, b, hb, hab⟩
          have hge1 : ∀ x ∈ e.support, 1 ≤ e x := fun x hx =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
          have hsub : {a, b} ⊆ e.support := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have hsum2 : ∑ x ∈ e.support, e x = 2 := h2
          by_cases hia : i = a
          · subst hia
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => e x) hsub
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair hab] at this
            have := hge1 b hb
            omega
          · by_cases hib : i = b
            · subst hib
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => e x) hsub
                (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair hab] at this
              have := hge1 a ha
              omega
            · have hsub3 : {i, a} ⊆ e.support := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => e x) hsub3
                (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair hia] at this
              have := hge1 a ha
              omega
        rw [hflt, Finset.card_empty]; rfl
    · simp [h2]
  rw [hp2]
  have h11 : ∑ i ∈ e.support, (completeHomogeneous k 1).coeff (e - Finsupp.single i 1) =
      if e.sum (fun _ v => v) = 2 then (e.support.card : ℤ) else 0 := by
    have ht : ∀ i ∈ e.support, (completeHomogeneous k 1).coeff (e - Finsupp.single i 1) =
        if e.sum (fun _ v => v) = 2 then 1 else 0 := by
      intro i hi
      rw [coeff_completeHomogeneous_eq]
      have hge : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hdeg := deg_sub_single e i 1 hge
      have hiff : (e - Finsupp.single i 1).sum (fun _ v => v) = 1 ↔ e.sum (fun _ v => v) = 2 := by
        omega
      simp [hiff]
    rw [Finset.sum_congr rfl ht]
    split_ifs <;> simp
  rw [h11]
  by_cases h2 : e.sum (fun _ v => v) = 2
  · simp only [h2, ↓reduceIte, mul_one, true_and]
    have hcard_pos : 1 ≤ e.support.card := by
      by_contra h0
      have he : e.support = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [Finsupp.sum, he] at h2
    have hcard_le : e.support.card ≤ 2 := by
      have : e.support.card = ∑ _i ∈ e.support, 1 := by simp
      have hle : ∑ _i ∈ e.support, 1 ≤ ∑ i ∈ e.support, e i :=
        Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hsum2 : ∑ i ∈ e.support, e i = 2 := h2
      omega
    have hcases : e.support.card = 1 ∨ e.support.card = 2 := by omega
    rcases hcases with hc | hc <;> simp [hc]
  · simp [h2]

private def multisetStep (m : Multiset ℕ) (v : ℕ) : Multiset ℕ :=
  if v = 1 then m.erase v else (v - 1) ::ₘ m.erase v

private lemma support_map_sub_single_one {k : ℕ} (e : Fin k →₀ ℕ) (i : Fin k)
    (hi : i ∈ e.support) :
    (e - Finsupp.single i 1).support.val.map (e - Finsupp.single i 1 : Fin k →₀ ℕ) =
      multisetStep (e.support.val.map e) (e i) := by
  classical
  set d : Fin k →₀ ℕ := e - Finsupp.single i 1
  set s := e.support.erase i
  have hins : e.support = insert i s := (Finset.insert_erase hi).symm
  have hnot : i ∉ s := Finset.notMem_erase i e.support
  have hval : e.support.val = i ::ₘ s.val := by
    rw [hins, Finset.insert_val_of_notMem hnot]
  have hmap_eq : s.val.map (fun j => d j) = s.val.map e := by
    apply Multiset.map_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [d, Finsupp.single_eq_of_ne hji]
  have hmap_e : (e.support.val.map e).erase (e i) = s.val.map e := by
    rw [hval, Multiset.map_cons, Multiset.erase_cons_head]
  unfold multisetStep
  by_cases he1 : e i = 1
  · rw [if_pos he1, hmap_e]
    have hsupp : d.support = s := by
      ext j
      simp only [Finsupp.mem_support_iff, d, Finsupp.coe_tsub, Pi.sub_apply, s, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [he1]
      · simp [Finsupp.single_eq_of_ne hji, hji]
    rw [hsupp, hmap_eq]
  · rw [if_neg he1, hmap_e]
    have hpos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsupp : d.support = insert i s := by
      ext j
      simp only [Finsupp.mem_support_iff, d, Finsupp.coe_tsub, Pi.sub_apply, Finset.mem_insert,
        s, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Finsupp.single_eq_of_ne hji, hji]
    rw [hsupp, Finset.insert_val_of_notMem hnot, Multiset.map_cons, hmap_eq]
    simp [d]

private lemma coeff_h3_h1 {k : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k 3 * completeHomogeneous k 1).coeff e =
      if e.sum (fun _ v => v) = 4 then ((e.support.val.map e).card : ℤ) else 0 := by
  rw [coeff_mul_h1]
  have ht : ∀ i ∈ e.support, (completeHomogeneous k 3).coeff (e - Finsupp.single i 1) =
      if e.sum (fun _ v => v) = 4 then 1 else 0 := by
    intro i hi
    rw [coeff_completeHomogeneous_eq]
    have hdeg := deg_sub_single e i 1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hiff : (e - Finsupp.single i 1).sum (fun _ v => v) = 3 ↔ e.sum (fun _ v => v) = 4 := by
      omega
    simp [hiff]
  rw [Finset.sum_congr rfl ht]
  split_ifs <;> simp

private lemma coeff_h2_h1 {k : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k 2 * completeHomogeneous k 1).coeff e =
      if e.sum (fun _ v => v) = 3 then ((e.support.val.map e).card : ℤ) else 0 := by
  rw [coeff_mul_h1]
  have ht : ∀ i ∈ e.support, (completeHomogeneous k 2).coeff (e - Finsupp.single i 1) =
      if e.sum (fun _ v => v) = 3 then 1 else 0 := by
    intro i hi
    rw [coeff_completeHomogeneous_eq]
    have hdeg := deg_sub_single e i 1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hiff : (e - Finsupp.single i 1).sum (fun _ v => v) = 2 ↔ e.sum (fun _ v => v) = 3 := by
      omega
    simp [hiff]
  rw [Finset.sum_congr rfl ht]
  split_ifs <;> simp

private def stepCardSum (m : Multiset ℕ) : ℕ :=
  (m.map (fun v => (multisetStep m v).card)).sum

private lemma coeff_h2_h1_h1 {k : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k 2 * completeHomogeneous k 1 * completeHomogeneous k 1).coeff e =
      if e.sum (fun _ v => v) = 4 then (stepCardSum (e.support.val.map e) : ℤ) else 0 := by
  rw [coeff_mul_h1]
  have ht : ∀ i ∈ e.support,
      (completeHomogeneous k 2 * completeHomogeneous k 1).coeff (e - Finsupp.single i 1) =
        if e.sum (fun _ v => v) = 4 then
          ((multisetStep (e.support.val.map e) (e i)).card : ℤ)
        else 0 := by
    intro i hi
    rw [coeff_h2_h1, support_map_sub_single_one e i hi]
    have hdeg := deg_sub_single e i 1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hiff : (e - Finsupp.single i 1).sum (fun _ v => v) = 3 ↔ e.sum (fun _ v => v) = 4 := by
      omega
    simp [hiff]
  rw [Finset.sum_congr rfl ht]
  by_cases h4 : e.sum (fun _ v => v) = 4
  · simp only [h4, ↓reduceIte, stepCardSum]
    rw [← Nat.cast_sum, Finset.sum_eq_multiset_sum, Multiset.map_map]
    rfl
  · simp [h4]

private lemma coeff_h2_p2 {k : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k 2 * p2 k).coeff e =
      if e.sum (fun _ v => v) = 4 then (((e.support.val.map e).filter (2 ≤ ·)).card : ℤ) else 0 := by
  rw [coeff_mul_p2]
  have ht : ∀ i ∈ e.support.filter (fun i => 2 ≤ e i),
      (completeHomogeneous k 2).coeff (e - Finsupp.single i 2) =
        if e.sum (fun _ v => v) = 4 then 1 else 0 := by
    intro i hi
    rw [coeff_completeHomogeneous_eq]
    have hdeg := deg_sub_single e i 2 (Finset.mem_filter.mp hi).2
    have hiff : (e - Finsupp.single i 2).sum (fun _ v => v) = 2 ↔ e.sum (fun _ v => v) = 4 := by
      omega
    simp [hiff]
  rw [Finset.sum_congr rfl ht]
  by_cases h4 : e.sum (fun _ v => v) = 4
  · simp only [h4, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_def, Finset.filter_val, Multiset.filter_map]
    simp
  · simp [h4]

private lemma coeff_h1_sq {k : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k 1 * completeHomogeneous k 1).coeff e =
      if e.sum (fun _ v => v) = 2 then ((e.support.val.map e).card : ℤ) else 0 := by
  rw [coeff_mul_h1]
  have ht : ∀ i ∈ e.support, (completeHomogeneous k 1).coeff (e - Finsupp.single i 1) =
      if e.sum (fun _ v => v) = 2 then 1 else 0 := by
    intro i hi
    rw [coeff_completeHomogeneous_eq]
    have hdeg := deg_sub_single e i 1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hiff : (e - Finsupp.single i 1).sum (fun _ v => v) = 1 ↔ e.sum (fun _ v => v) = 2 := by
      omega
    simp [hiff]
  rw [Finset.sum_congr rfl ht]
  split_ifs <;> simp

private lemma coeff_h1_cube {k : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k 1 * completeHomogeneous k 1 * completeHomogeneous k 1).coeff e =
      if e.sum (fun _ v => v) = 3 then (stepCardSum (e.support.val.map e) : ℤ) else 0 := by
  rw [coeff_mul_h1]
  have ht : ∀ i ∈ e.support,
      (completeHomogeneous k 1 * completeHomogeneous k 1).coeff (e - Finsupp.single i 1) =
        if e.sum (fun _ v => v) = 3 then
          ((multisetStep (e.support.val.map e) (e i)).card : ℤ)
        else 0 := by
    intro i hi
    rw [coeff_h1_sq, support_map_sub_single_one e i hi]
    have hdeg := deg_sub_single e i 1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hiff : (e - Finsupp.single i 1).sum (fun _ v => v) = 2 ↔ e.sum (fun _ v => v) = 3 := by
      omega
    simp [hiff]
  rw [Finset.sum_congr rfl ht]
  by_cases h3 : e.sum (fun _ v => v) = 3
  · simp only [h3, ↓reduceIte, stepCardSum]
    rw [← Nat.cast_sum, Finset.sum_eq_multiset_sum, Multiset.map_map]
    rfl
  · simp [h3]

private def stepCardSum2 (m : Multiset ℕ) : ℕ :=
  (m.map (fun v => stepCardSum (multisetStep m v))).sum

private lemma coeff_h1_four {k : ℕ} (e : Fin k →₀ ℕ) :
    (completeHomogeneous k 1 * completeHomogeneous k 1 *
      completeHomogeneous k 1 * completeHomogeneous k 1).coeff e =
      if e.sum (fun _ v => v) = 4 then (stepCardSum2 (e.support.val.map e) : ℤ) else 0 := by
  rw [coeff_mul_h1]
  have ht : ∀ i ∈ e.support,
      (completeHomogeneous k 1 * completeHomogeneous k 1 * completeHomogeneous k 1).coeff
        (e - Finsupp.single i 1) =
        if e.sum (fun _ v => v) = 4 then
          (stepCardSum (multisetStep (e.support.val.map e) (e i)) : ℤ)
        else 0 := by
    intro i hi
    rw [coeff_h1_cube, support_map_sub_single_one e i hi]
    have hdeg := deg_sub_single e i 1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hiff : (e - Finsupp.single i 1).sum (fun _ v => v) = 3 ↔ e.sum (fun _ v => v) = 4 := by
      omega
    simp [hiff]
  rw [Finset.sum_congr rfl ht]
  by_cases h4 : e.sum (fun _ v => v) = 4
  · simp only [h4, ↓reduceIte, stepCardSum2]
    rw [← Nat.cast_sum, Finset.sum_eq_multiset_sum, Multiset.map_map]
    rfl
  · simp [h4]

private lemma support_map_cases_of_deg_four {k : ℕ} (e : Fin k →₀ ℕ)
    (h4 : e.sum (fun _ v => v) = 4) :
    e.support.val.map e = p4.parts ∨ e.support.val.map e = p31.parts ∨
      e.support.val.map e = p22.parts ∨ e.support.val.map e = p211.parts ∨
      e.support.val.map e = p1111.parts := by
  let μ : Nat.Partition 4 :=
    { parts := e.support.val.map e
      parts_pos := by
        intro v hv
        rcases Multiset.mem_map.mp hv with ⟨i, hi, rfl⟩
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      parts_sum := by
        rw [← Finset.sum_eq_multiset_sum]
        exact h4 }
  have h := partition4_cases μ
  rcases h with h | h | h | h | h
  · exact Or.inl (congrArg Nat.Partition.parts h)
  · exact Or.inr (Or.inl (congrArg Nat.Partition.parts h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Nat.Partition.parts h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Nat.Partition.parts h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Nat.Partition.parts h))))

private lemma support_map_ne_of_deg_ne_four {k : ℕ} (e : Fin k →₀ ℕ)
    (h4 : e.sum (fun _ v => v) ≠ 4) (μ : Nat.Partition 4) :
    e.support.val.map e ≠ μ.parts := by
  intro heq
  apply h4
  have := congrArg Multiset.sum heq
  rw [μ.parts_sum, ← Finset.sum_eq_multiset_sum] at this
  exact this

private lemma coeff_lincomb_msymm {k : ℕ} (a b c d f : ℤ) (e : Fin k →₀ ℕ) :
    (MvPolynomial.C a * MvPolynomial.msymm (Fin k) ℤ p4 +
     MvPolynomial.C b * MvPolynomial.msymm (Fin k) ℤ p31 +
     MvPolynomial.C c * MvPolynomial.msymm (Fin k) ℤ p22 +
     MvPolynomial.C d * MvPolynomial.msymm (Fin k) ℤ p211 +
     MvPolynomial.C f * MvPolynomial.msymm (Fin k) ℤ p1111).coeff e =
    (if e.support.val.map e = p4.parts then a else 0) +
    (if e.support.val.map e = p31.parts then b else 0) +
    (if e.support.val.map e = p22.parts then c else 0) +
    (if e.support.val.map e = p211.parts then d else 0) +
    (if e.support.val.map e = p1111.parts then f else 0) := by
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_msymm_eq, mul_ite, mul_one,
    mul_zero]

private lemma h_in_m_all (k : ℕ) :
    let h := completeHomogeneous k
    let m := MvPolynomial.msymm (Fin k) ℤ
    let C := MvPolynomial.C (σ := Fin k) (R := ℤ)
    h 4 = C 1 * m p4 + C 1 * m p31 + C 1 * m p22 + C 1 * m p211 + C 1 * m p1111 ∧
    h 3 * h 1 = C 1 * m p4 + C 2 * m p31 + C 2 * m p22 + C 3 * m p211 + C 4 * m p1111 ∧
    h 2 * h 2 = C 1 * m p4 + C 2 * m p31 + C 3 * m p22 + C 4 * m p211 + C 6 * m p1111 ∧
    h 2 * h 1 * h 1 = C 1 * m p4 + C 3 * m p31 + C 4 * m p22 + C 7 * m p211 + C 12 * m p1111 ∧
    h 1 * h 1 * h 1 * h 1 =
      C 1 * m p4 + C 4 * m p31 + C 6 * m p22 + C 12 * m p211 + C 24 * m p1111 := by
  dsimp only
  have h4_eq : completeHomogeneous k 4 =
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p4 +
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p31 +
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p22 +
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p211 +
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p1111 := by
    ext e
    rw [coeff_completeHomogeneous_eq, coeff_lincomb_msymm]
    by_cases h4 : e.sum (fun _ v => v) = 4
    · rw [if_pos h4]
      rcases support_map_cases_of_deg_four e h4 with h | h | h | h | h <;> rw [h] <;> decide
    · rw [if_neg h4, if_neg (support_map_ne_of_deg_ne_four e h4 p4),
        if_neg (support_map_ne_of_deg_ne_four e h4 p31),
        if_neg (support_map_ne_of_deg_ne_four e h4 p22),
        if_neg (support_map_ne_of_deg_ne_four e h4 p211),
        if_neg (support_map_ne_of_deg_ne_four e h4 p1111)]
      simp
  have h31_eq : completeHomogeneous k 3 * completeHomogeneous k 1 =
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p4 +
      MvPolynomial.C 2 * MvPolynomial.msymm (Fin k) ℤ p31 +
      MvPolynomial.C 2 * MvPolynomial.msymm (Fin k) ℤ p22 +
      MvPolynomial.C 3 * MvPolynomial.msymm (Fin k) ℤ p211 +
      MvPolynomial.C 4 * MvPolynomial.msymm (Fin k) ℤ p1111 := by
    ext e
    rw [coeff_h3_h1, coeff_lincomb_msymm]
    by_cases h4 : e.sum (fun _ v => v) = 4
    · rw [if_pos h4]
      rcases support_map_cases_of_deg_four e h4 with h | h | h | h | h <;> rw [h] <;> decide
    · rw [if_neg h4, if_neg (support_map_ne_of_deg_ne_four e h4 p4),
        if_neg (support_map_ne_of_deg_ne_four e h4 p31),
        if_neg (support_map_ne_of_deg_ne_four e h4 p22),
        if_neg (support_map_ne_of_deg_ne_four e h4 p211),
        if_neg (support_map_ne_of_deg_ne_four e h4 p1111)]
      simp
  have h211_eq : completeHomogeneous k 2 * completeHomogeneous k 1 * completeHomogeneous k 1 =
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p4 +
      MvPolynomial.C 3 * MvPolynomial.msymm (Fin k) ℤ p31 +
      MvPolynomial.C 4 * MvPolynomial.msymm (Fin k) ℤ p22 +
      MvPolynomial.C 7 * MvPolynomial.msymm (Fin k) ℤ p211 +
      MvPolynomial.C 12 * MvPolynomial.msymm (Fin k) ℤ p1111 := by
    ext e
    rw [coeff_h2_h1_h1, coeff_lincomb_msymm]
    by_cases h4 : e.sum (fun _ v => v) = 4
    · rw [if_pos h4]
      rcases support_map_cases_of_deg_four e h4 with h | h | h | h | h <;> rw [h] <;> decide
    · rw [if_neg h4, if_neg (support_map_ne_of_deg_ne_four e h4 p4),
        if_neg (support_map_ne_of_deg_ne_four e h4 p31),
        if_neg (support_map_ne_of_deg_ne_four e h4 p22),
        if_neg (support_map_ne_of_deg_ne_four e h4 p211),
        if_neg (support_map_ne_of_deg_ne_four e h4 p1111)]
      simp
  have h22_eq : completeHomogeneous k 2 * completeHomogeneous k 2 =
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p4 +
      MvPolynomial.C 2 * MvPolynomial.msymm (Fin k) ℤ p31 +
      MvPolynomial.C 3 * MvPolynomial.msymm (Fin k) ℤ p22 +
      MvPolynomial.C 4 * MvPolynomial.msymm (Fin k) ℤ p211 +
      MvPolynomial.C 6 * MvPolynomial.msymm (Fin k) ℤ p1111 := by
    have h2mul : MvPolynomial.C 2 * (completeHomogeneous k 2 * completeHomogeneous k 2) =
        completeHomogeneous k 2 * completeHomogeneous k 1 * completeHomogeneous k 1 +
          completeHomogeneous k 2 * p2 k := by
      calc MvPolynomial.C 2 * (completeHomogeneous k 2 * completeHomogeneous k 2)
          = completeHomogeneous k 2 * (MvPolynomial.C 2 * completeHomogeneous k 2) := by ring
        _ = completeHomogeneous k 2 * (completeHomogeneous k 1 * completeHomogeneous k 1 + p2 k) := by
            rw [two_mul_h2]
        _ = completeHomogeneous k 2 * completeHomogeneous k 1 * completeHomogeneous k 1 +
            completeHomogeneous k 2 * p2 k := by ring
    ext e
    have hcoeff := congrArg (MvPolynomial.coeff e) h2mul
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add, coeff_h2_h1_h1, coeff_h2_p2] at hcoeff
    rw [coeff_lincomb_msymm]
    by_cases h4 : e.sum (fun _ v => v) = 4
    · rw [if_pos h4, if_pos h4] at hcoeff
      rcases support_map_cases_of_deg_four e h4 with h | h | h | h | h <;> rw [h] at hcoeff ⊢
      · have hv : (stepCardSum p4.parts : ℤ) + ((p4.parts.filter (2 ≤ ·)).card : ℤ) = 2 := by decide
        have hr : (if p4.parts = p4.parts then (1 : ℤ) else 0) +
          (if p4.parts = p31.parts then 2 else 0) +
          (if p4.parts = p22.parts then 3 else 0) +
          (if p4.parts = p211.parts then 4 else 0) +
          (if p4.parts = p1111.parts then 6 else 0) = 1 := by decide
        omega
      · have hv : (stepCardSum p31.parts : ℤ) + ((p31.parts.filter (2 ≤ ·)).card : ℤ) = 4 := by decide
        have hr : (if p31.parts = p4.parts then (1 : ℤ) else 0) +
          (if p31.parts = p31.parts then 2 else 0) +
          (if p31.parts = p22.parts then 3 else 0) +
          (if p31.parts = p211.parts then 4 else 0) +
          (if p31.parts = p1111.parts then 6 else 0) = 2 := by decide
        omega
      · have hv : (stepCardSum p22.parts : ℤ) + ((p22.parts.filter (2 ≤ ·)).card : ℤ) = 6 := by decide
        have hr : (if p22.parts = p4.parts then (1 : ℤ) else 0) +
          (if p22.parts = p31.parts then 2 else 0) +
          (if p22.parts = p22.parts then 3 else 0) +
          (if p22.parts = p211.parts then 4 else 0) +
          (if p22.parts = p1111.parts then 6 else 0) = 3 := by decide
        omega
      · have hv : (stepCardSum p211.parts : ℤ) + ((p211.parts.filter (2 ≤ ·)).card : ℤ) = 8 := by decide
        have hr : (if p211.parts = p4.parts then (1 : ℤ) else 0) +
          (if p211.parts = p31.parts then 2 else 0) +
          (if p211.parts = p22.parts then 3 else 0) +
          (if p211.parts = p211.parts then 4 else 0) +
          (if p211.parts = p1111.parts then 6 else 0) = 4 := by decide
        omega
      · have hv : (stepCardSum p1111.parts : ℤ) + ((p1111.parts.filter (2 ≤ ·)).card : ℤ) = 12 := by decide
        have hr : (if p1111.parts = p4.parts then (1 : ℤ) else 0) +
          (if p1111.parts = p31.parts then 2 else 0) +
          (if p1111.parts = p22.parts then 3 else 0) +
          (if p1111.parts = p211.parts then 4 else 0) +
          (if p1111.parts = p1111.parts then 6 else 0) = 6 := by decide
        omega
    · rw [if_neg h4, if_neg h4] at hcoeff
      rw [if_neg (support_map_ne_of_deg_ne_four e h4 p4),
        if_neg (support_map_ne_of_deg_ne_four e h4 p31),
        if_neg (support_map_ne_of_deg_ne_four e h4 p22),
        if_neg (support_map_ne_of_deg_ne_four e h4 p211),
        if_neg (support_map_ne_of_deg_ne_four e h4 p1111)]
      omega
  have h1111_eq : completeHomogeneous k 1 * completeHomogeneous k 1 *
      completeHomogeneous k 1 * completeHomogeneous k 1 =
      MvPolynomial.C 1 * MvPolynomial.msymm (Fin k) ℤ p4 +
      MvPolynomial.C 4 * MvPolynomial.msymm (Fin k) ℤ p31 +
      MvPolynomial.C 6 * MvPolynomial.msymm (Fin k) ℤ p22 +
      MvPolynomial.C 12 * MvPolynomial.msymm (Fin k) ℤ p211 +
      MvPolynomial.C 24 * MvPolynomial.msymm (Fin k) ℤ p1111 := by
    ext e
    rw [coeff_h1_four, coeff_lincomb_msymm]
    by_cases h4 : e.sum (fun _ v => v) = 4
    · rw [if_pos h4]
      rcases support_map_cases_of_deg_four e h4 with h | h | h | h | h <;> rw [h] <;> decide
    · rw [if_neg h4, if_neg (support_map_ne_of_deg_ne_four e h4 p4),
        if_neg (support_map_ne_of_deg_ne_four e h4 p31),
        if_neg (support_map_ne_of_deg_ne_four e h4 p22),
        if_neg (support_map_ne_of_deg_ne_four e h4 p211),
        if_neg (support_map_ne_of_deg_ne_four e h4 p1111)]
      simp
  exact ⟨h4_eq, h31_eq, h22_eq, h211_eq, h1111_eq⟩

private lemma monomialWeights_ofPart (shape : Fin 5) :
    MonomialWeights (ofPart shape) (weightsOf shape) := by
  intro k
  rw [weightsOf_sum shape _ (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
  have hp4 : (p4.parts.map (completeHomogeneous k)).prod = completeHomogeneous k 4 := by
    simp [p4]
  have hp31 : (p31.parts.map (completeHomogeneous k)).prod =
      completeHomogeneous k 3 * completeHomogeneous k 1 := by
    simp [p31]
  have hp22 : (p22.parts.map (completeHomogeneous k)).prod =
      completeHomogeneous k 2 * completeHomogeneous k 2 := by
    simp [p22]
  have hp211 : (p211.parts.map (completeHomogeneous k)).prod =
      completeHomogeneous k 2 * completeHomogeneous k 1 * completeHomogeneous k 1 := by
    simp [p211, mul_assoc]
  have hp1111 : (p1111.parts.map (completeHomogeneous k)).prod =
      completeHomogeneous k 1 * completeHomogeneous k 1 *
        completeHomogeneous k 1 * completeHomogeneous k 1 := by
    simp [p1111, mul_assoc]
  rw [hp4, hp31, hp22, hp211, hp1111]
  rcases h_in_m_all k with ⟨e4, e31, e22, e211, e1111⟩
  rw [e4, e31, e22, e211, e1111]
  have hC : ∀ n : ℤ, (MvPolynomial.C n : MvPolynomial (Fin k) ℤ) = (n : MvPolynomial (Fin k) ℤ) :=
    fun n => by simp
  fin_cases shape <;> (simp only [ofPart, hC]; norm_num [weightCoeff]; ring)

end OMA.H2Proof

theorem OMA.solution : OMA.R_arxiv_2605_20131_R2.H2 := by
  refine ⟨OMA.H2Proof.R4, OMA.H2Proof.K4, fun w => OMA.H2Proof.reducedC (OMA.H2Proof.toIdx w),
    OMA.H2Proof.rPolynomials_R4, OMA.H2Proof.klPolynomials_R4_K4, ?_, ?_⟩
  · intro w
    have h := OMA.H2Proof.reducedExpression_ofIdx (OMA.H2Proof.toIdx w)
    rwa [OMA.H2Proof.ofIdx_toIdx] at h
  · intro shape
    have hpart : ∃ i : Fin 5, shape = OMA.H2Proof.ofPart i := by
      rcases OMA.H2Proof.partition4_cases shape with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    rcases hpart with ⟨i, rfl⟩
    refine ⟨OMA.H2Proof.weightsOf i, OMA.H2Proof.monomialWeights_ofPart i, ?_⟩
    intro w
    rw [← OMA.H2Proof.ofIdx_toIdx w, OMA.H2Proof.monomialEvaluation_eq]
    exact OMA.H2Proof.posUnimodal_of_pPosUnimodal _ (OMA.H2Proof.evalC_posUnimodal i _)
