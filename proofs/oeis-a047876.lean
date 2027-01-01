import OMAStatements.S_oeis_a047876
import Mathlib

namespace OMA.S_oeis_a047876

-- Use the symmetric quarter-board distance formula of the A047877 proof.
private def f (i j : ℕ) : ℕ :=
  let a := max i j
  let b := min i j
  if a + b = 1 then 3
  else if 2 * b ≤ a then (a - b) - 2 * ((a - 2 * b) / 4)
  else if a = b ∧ a ≤ 2 then 4
  else (a - b) + 2 * ((2 * b - a + 2) / 3)

private lemma f_symm (i j : ℕ) : f i j = f j i := by simp only [f, max_comm, min_comm]

private lemma km_swap {i j i' j' : ℕ} (h : KnightMove (i', j') (i, j)) :
    KnightMove (j', i') (j, i) := by
  simp only [KnightMove] at h ⊢
  exact h.symm.imp And.symm And.symm

set_option maxHeartbeats 2000000 in
private lemma f_lip {i j i' j' : ℕ} (h : KnightMove (i, j) (i', j')) : f i' j' ≤ f i j + 1 := by
  simp only [KnightMove] at h
  dsimp [f]; split_ifs <;> omega

private lemma lower : ∀ (k : ℕ) (p : ℕ × ℕ), Reachable k p → f p.1 p.2 ≤ k
  | 0, _, h => by subst h; decide
  | k + 1, p, h => by
    obtain ⟨q, hq, hm⟩ := h
    have := lower k q hq
    have := f_lip (i := q.1) (j := q.2) (i' := p.1) (j' := p.2) hm
    omega

private lemma descentA (i j : ℕ) (h : 2 * j + 2 ≤ i) : f i (j + 1) + 1 = f (i + 2) j := by
  dsimp [f]; split_ifs <;> omega

private lemma descentB (i j : ℕ) (h : j ≤ i + 1) (h' : i < 2 * j + 4) (hi : 3 ≤ i) :
    f i j + 1 = f (i + 2) (j + 1) := by
  dsimp [f]; split_ifs <;> omega

private lemma descent_small : ∀ i : Fin 5, ∀ j : Fin 5, j.1 ≤ i.1 → 0 < i.1 →
    ∃ i' : Fin 5, ∃ j' : Fin 5,
      ((((i'.1 : ℤ) - i.1).natAbs = 1 ∧ ((j'.1 : ℤ) - j.1).natAbs = 2) ∨
       (((i'.1 : ℤ) - i.1).natAbs = 2 ∧ ((j'.1 : ℤ) - j.1).natAbs = 1)) ∧
      f i'.1 j'.1 + 1 = f i.1 j.1 := by decide

private lemma descent (i j : ℕ) (h : ¬(i = 0 ∧ j = 0)) :
    ∃ i' j', KnightMove (i', j') (i, j) ∧ f i' j' + 1 = f i j := by
  suffices hs : ∀ a b, b ≤ a → 0 < a → ∃ a' b', KnightMove (a', b') (a, b) ∧ f a' b' + 1 = f a b by
    rcases Nat.le_total j i with hji | hij
    · exact hs i j hji (by omega)
    · obtain ⟨a', b', hm, hf⟩ := hs j i hij (by omega)
      exact ⟨b', a', km_swap hm, by rwa [f_symm b' a', f_symm i j]⟩
  intro a b hba ha
  by_cases hs4 : a ≤ 4
  · obtain ⟨a', b', hm, hf⟩ := descent_small ⟨a, by omega⟩ ⟨b, by omega⟩ hba ha
    exact ⟨a'.1, b'.1, hm, hf⟩
  · by_cases h8 : 2 * b + 4 ≤ a
    · obtain ⟨i0, rfl⟩ : ∃ i0, a = i0 + 2 := ⟨a - 2, by omega⟩
      exact ⟨i0, b + 1, Or.inr ⟨by omega, by omega⟩, descentA i0 b (by omega)⟩
    · obtain ⟨i0, rfl⟩ : ∃ i0, a = i0 + 2 := ⟨a - 2, by omega⟩
      obtain ⟨j0, rfl⟩ : ∃ j0, b = j0 + 1 := ⟨b - 1, by omega⟩
      exact ⟨i0, j0, Or.inr ⟨by omega, by omega⟩, descentB i0 j0 (by omega) (by omega) (by omega)⟩

private lemma reach : ∀ (k i j : ℕ), f i j = k → Reachable k (i, j)
  | 0, i, j, h => by
    have hz : i = 0 ∧ j = 0 := by dsimp [f] at h; split_ifs at h <;> omega
    obtain ⟨rfl, rfl⟩ := hz; rfl
  | k + 1, i, j, h => by
    have hne : ¬(i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      have h0 : f 0 0 = 0 := by decide
      omega
    obtain ⟨i', j', hm, hf⟩ := descent i j hne
    exact ⟨(i', j'), reach k i' j' (by omega), hm⟩

private lemma T_eq (i j : ℕ) : T i j = f i j := by
  have hmem : f i j ∈ {k : ℕ | Reachable k (i, j)} := reach _ i j rfl
  exact le_antisymm (Nat.sInf_le hmem) (lower _ (i, j) (Nat.sInf_mem ⟨_, hmem⟩))

private def F (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), f i (n - i)
private def G (n i : ℕ) : ℕ := (n - 2 * i) - 2 * ((n - 3 * i) / 4)
private def L (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n / 3 + 1), G n i

private lemma a_eq_F (n) : a n = F n := by simp only [a,F,T_eq]

private lemma F_eq (n : ℕ) (hn : 5 ≤ n) :
    F n = 2 * L n + (n - 2 * (n / 3) - 1) * (n - 2 * (n / 3)) := by
  let m := n / 3
  have hs : ∑ i ∈ Finset.range (n + 1), f i (n - i) =
      ∑ i ∈ Finset.range (m + 1), f i (n - i) +
      ∑ i ∈ Finset.Ico (m + 1) (n - m), f i (n - i) +
      ∑ i ∈ Finset.range (m + 1), f (n - i) (n - (n - i)) := by
    have h1 := Finset.sum_Ico_consecutive (fun i => f i (n - i))
      (Nat.zero_le (m + 1)) (show m + 1 ≤ n - m by omega)
    have h2 := Finset.sum_Ico_consecutive (fun i => f i (n - i))
      (Nat.zero_le (n - m)) (show n - m ≤ n + 1 by omega)
    have h3 := Finset.sum_Ico_reflect (fun i => f i (n - i)) 0 (show m + 1 ≤ n + 1 by omega)
    rw [show n + 1 - (m + 1) = n - m by omega, Nat.sub_zero] at h3
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← h2, ← h1, h3]
  have hL : ∑ i ∈ Finset.range (m + 1), f i (n - i) = L n :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi; dsimp [f, G]; split_ifs <;> omega
  have hR : ∑ i ∈ Finset.range (m + 1), f (n - i) (n - (n - i)) = L n :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi; dsimp [f, G]; split_ifs <;> omega
  have hc : ∀ i ∈ Finset.Ico (m + 1) (n - m), f i (n - i) = n - 2 * m := fun i hi => by
    obtain ⟨_, _⟩ := Finset.mem_Ico.mp hi; dsimp [f]; split_ifs <;> omega
  have hM : ∑ i ∈ Finset.Ico (m + 1) (n - m), f i (n - i) = (n - 2 * m - 1) * (n - 2 * m) := by
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
  change ∑ i ∈ Finset.range (n + 1), f i (n - i) = _
  rw [hs, hL, hR, hM]; ring

private lemma F_step (n : ℕ) (hn : 5 ≤ n) :
    F (n + 3) = F n + (4 * n + 8 - 2 * (n / 3) - 4 * ((n + 3) / 4)) := by
  have hL : L (n + 3) = L n + (n / 3 + 1) + (n + 3 - 2 * ((n + 3) / 4)) := by
    unfold L
    rw [show (n + 3) / 3 + 1 = (n / 3 + 1) + 1 by omega, Finset.sum_range_succ',
      Finset.sum_congr rfl (fun i hi => by
        have := Finset.mem_range.mp hi; unfold G; omega :
        ∀ i ∈ Finset.range (n / 3 + 1), G (n + 3) (i + 1) = G n i + 1),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    unfold G; omega
  obtain ⟨c, hc⟩ : ∃ c, n - 2 * (n / 3) = c + 1 := ⟨n - 2 * (n / 3) - 1, by omega⟩
  rw [F_eq (n + 3) (by omega), F_eq n hn, hL,
    show n + 3 - 2 * ((n + 3) / 3) - 1 = c + 1 by omega,
    show n + 3 - 2 * ((n + 3) / 3) = c + 2 by omega,
    show n - 2 * (n / 3) - 1 = c by omega, hc,
    show (c + 1) * (c + 2) = c * (c + 1) + 2 * (c + 1) by ring]
  generalize c * (c + 1) = P; omega

private lemma recF (n : ℕ) (hn : 14 < n) :
    (F n : ℤ) = 2 * F (n - 3) + F (n - 4) - F (n - 6) - 2 * F (n - 7) + F (n - 10) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  simp only [Nat.reduceSubDiff,Nat.add_sub_cancel]
  have := F_step k (by omega)
  have := F_step (k+3) (by omega)
  have := F_step (k+4) (by omega)
  have := F_step (k+7) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

end OMA.S_oeis_a047876

open PowerSeries OMA.S_oeis_a047876 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047876.main := by
  have h (n : ℕ) (hn : 14 < n) :
    (a n : ℤ) = 2*a (n-3)+a (n-4)-a (n-6)-2*a (n-7)+a (n-10) := by
    simp only [a_eq_F]
    exact recF n hn
  refine ⟨h,?_⟩
  ring_nf
  ext n
  simp only [-eq_intCast,← map_ofNat C,map_add,map_sub,map_neg,coeff_mk,coeff_mul_X_pow',
    coeff_X_pow,coeff_mul_C,coeff_C_mul,coeff_X]
  by_cases hn : n < 15
  · interval_cases n <;> simp only [a_eq_F] <;> decide +kernel
  · simp (disch := omega) only [if_neg,if_pos]
    linarith only [h n (by omega)]
