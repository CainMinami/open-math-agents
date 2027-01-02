import OMAStatements.S_oeis_a007405

open Finset Matrix OMA.S_oeis_a007405

-- Fried's determinant identity for Irwin's matrix. Consecutive row differences
-- expose a Hessenberg matrix whose last row expansion gives the Dowling recurrence.
def H (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if j.1 = i.1 + 1 then -2 else (i.1.choose j.1 : ℤ) + if i = j then 1 else 0

theorem hc n (i j : Fin n) : H (n + 1) i.castSucc j.castSucc = H n i j := by
  simp [H]

def Mn (n : ℕ) (j : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  (H (n + 1)).submatrix Fin.castSucc j.succAbove

theorem ml n : Mn n (Fin.last n) = H n := by ext; simp [Mn, hc]

theorem md n (j : Fin (n + 1)) :
    (Mn n j).det = (-2 : ℤ) ^ (n - j.1) * (H j.1).det := by
  induction n with
  | zero => fin_cases j; simp
  | succ n ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [ml]
    · let A := Mn (n + 1) k.castSucc
      have hk : k.castSucc ≠ Fin.last (n + 1) := by simp
      have hentry (i : Fin (n + 1)) :
          A i (Fin.last n) = if i = Fin.last n then -2 else 0 := by
        simp only [A, Mn, submatrix_apply, Fin.succAbove_ne_last_last hk,
          H, Fin.val_last, Fin.val_castSucc]
        simp [Fin.ext_iff,Nat.choose_eq_zero_of_lt i.isLt,i.isLt.ne,eq_comm]
      have hminor : A.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = Mn n k := by
        ext; simp [A, Mn, hc]
      have hA : A.det = -2 * (Mn n k).det := by
        rw [det_succ_column A (Fin.last n)]
        simp only [Fin.succAbove_last] at hminor
        simp [hentry,mul_ite,ite_mul,hminor,← two_mul,pow_mul]
      change A.det = (-2 : ℤ) ^ ((n + 1) - k.1) * (H k.1).det
      rw [hA, ih k, show (n + 1) - k.1 = (n - k.1) + 1 by omega, pow_succ]
      ring

theorem dd (m : ℕ) : (H m).det = a m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [a]
    | succ n =>
      rw [a]
      rw [det_succ_row _ (Fin.last n)]
      have hentry (j : Fin (n + 1)) :
          H (n + 1) (Fin.last n) j = (n.choose j.1 : ℤ) + if j = Fin.last n then 1 else 0 := by
        simp [H, show j.1 ≠ n + 1 by omega, eq_comm]
      simp only [Fin.succAbove_last, Fin.val_last]
      change (∑ j : Fin (n + 1), (-1 : ℤ) ^ (n + j.1) *
        H (n + 1) (Fin.last n) j * (Mn n j).det) = _
      simp_rw [md, hentry]
      have hsign (j : Fin (n + 1)) :
          (-1 : ℤ) ^ (n + j.1) * (-2 : ℤ) ^ (n - j.1) = 2 ^ (n - j.1) := by
        rw [show (-2 : ℤ) = (-1) * 2 by decide, mul_pow, ← mul_assoc, ← pow_add,
          show n + j.1 + (n - j.1) = 2 * n by omega, pow_mul]
        norm_num
      have hm (j : Fin (n+1)) : (H j.val).det = a j.val := ih _ j.isLt
      simp_rw [hm]
      rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin (n+1) =>
        (n.choose k.val : ℤ)*2^k.val*a (n-k.val)),add_comm (a n),
        show a n = ∑ j : Fin (n+1), (if j = Fin.last n then a n else 0) by simp,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hj : j.val ≤ n := by omega
      rw [mul_mul_mul_comm,hsign,add_mul,mul_add]
      simp only [Fin.revPerm_apply,show j.rev.val = n-j.val by simp [Fin.val_rev],
        Nat.sub_sub_self hj,Nat.choose_symm hj]
      by_cases e : j = Fin.last n
      · subst j; simp
      · simp [e];ring

def Pm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.1 + 1 < j.1 then 1 else if i.1 + 1 = j.1 then -1 else (i.1.choose j.1 : ℤ)

theorem pr n :
    Pm n = reindex Fin.revPerm Fin.revPerm (binomialMatrix n)ᵀ := by
  ext i j
  change Pm n i j = binomialMatrix n (Fin.rev j) (Fin.rev i)
  simp only [Pm, binomialMatrix, Fin.val_rev]
  split_ifs <;> try first | rfl | omega
  all_goals
    rw [show n - 1 - (n - (i.1 + 1)) = i.1 by omega,
      show n - (j.1 + 1) - (n - (i.1 + 1)) = i.1 - j.1 by omega,
      Nat.choose_symm (show j.1 ≤ i.1 by omega)]

def Dm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then 1 else 0) - if j.1 + 1 = i.1 then 1 else 0

theorem rd n : (Dm n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [Dm]
  · intro i j hij
    have h : i.1 < j.1 := hij
    simp [Dm,Fin.ext_iff,h.ne,show j.1+1 ≠ i.1 by omega]

theorem p0 n (j : Fin (n + 1)) :
    (Dm (n + 1) * Pm (n + 1)) 0 j = Pm (n + 1) 0 j := by
  simp [mul_apply, Dm, ite_mul]

theorem ps n (i : Fin n) (j : Fin (n + 1)) :
    (Dm (n + 1) * Pm (n + 1)) i.succ j =
      Pm (n + 1) i.succ j - Pm (n + 1) i.castSucc j := by
  have h (k : Fin (n + 1)) : k.1 + 1 = i.succ.1 ↔ k = i.castSucc := by
    simp [Fin.ext_iff]
  simp_rw [mul_apply, Dm, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, h]
  simp

theorem pe n (i j : Fin n) :
    (Dm (n + 1) * Pm (n + 1)) i.succ j.succ = H n i j := by
  rw [ps]
  simp only [Pm, H, Fin.val_succ, Fin.val_castSucc]
  grind

theorem dp n : (Pm (n + 1)).det = (H n).det := by
  let D := Dm (n + 1) * Pm (n + 1)
  have hD : D.det = (Pm (n + 1)).det := by
    simp [D, det_mul, rd]
  have hentry (i : Fin (n + 1)) : D i 0 = if i = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [D, p0, Pm]
    · simp [D, ps, Pm]
  have hsub : D.submatrix Fin.succ Fin.succ = H n := by ext; apply pe
  rw [← hD, det_succ_column D 0]
  simp [hentry,mul_ite,ite_mul,hsub]

theorem OMA.solution : type_of% @OMA.S_oeis_a007405.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, ← dd, ← dp, pr,
    det_reindex_self, det_transpose]
