import OMAReductions.R_oeis_a285797_R1_H2_R1_H2_R1_H2_R1
open Finset
namespace OddCorrelation

-- Two bits per entry, 0 for skipped indices, 1 for +1 and 2 for -1.
def table : ℕ := 0x404844880804088444804448844404444488008448484808844888808804440408488844408848448408804088808848484808448484804804888400484844804848840800448484808484484404888848004404888808440040804048808804448848404884448404480848404888448404888408408044848408484844408444844808444888804884888800448480408888488008848844804448048804884884408448044400408844404804848404848484800444888808844844808488884008844448404888444808848408408400884808880448408440444808848444404840488808088844804884844008844888808444448404448888804448840800888448408804448804848040404848888808444844808408848408844840808848448800848848808884
def signAt (n : ℕ) : ℤ :=
  let a := (table >>> (2*n)) % 4
  if a = 0 then 0 else if a = 1 then 1 else -1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table_ok : ∀ i : Fin 1201, signAt i.val =
    if i.val % 2 = 1 ∧ i.val.primeFactorsList.Nodup then
      (-1 : ℤ) ^ i.val.primeFactorsList.length else 0 := by decide +kernel

def weight (x : ℤ) : ℤ := 3*x - 2*x^2
def total (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => total n k + weight (signAt k * signAt (n-2*k))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem check : ∀ i : Fin 300, total (601+2*i.val) (301+i.val) < 0 := by
  -- Check blocks separately to limit the memory used by kernel reduction.
  have blocks : ∀ b : Fin 10, ∀ j : Fin 30,
      total (601+2*(30*b.val+j.val)) (301+(30*b.val+j.val)) < 0 := by
    intro b
    fin_cases b <;> decide +kernel
  intro i
  have h := blocks ⟨i.val / 30, by omega⟩ ⟨i.val % 30, by omega⟩
  dsimp only at h
  rwa [Nat.div_add_mod] at h

theorem sign_spec (n : ℕ) (hn : n ≤ 1200) :
    signAt n = if Odd n ∧ Squarefree n then (-1 : ℤ)^n.primeFactors.card else 0 := by
  have h := table_ok ⟨n, by omega⟩
  dsimp only at h
  have e : Odd n ∧ Squarefree n ↔ n % 2 = 1 ∧ n.primeFactorsList.Nodup := by
    rw [Nat.odd_iff]
    exact and_congr_right fun h => Nat.squarefree_iff_nodup_primeFactorsList (by omega)
  rw [h]
  by_cases a : Odd n ∧ Squarefree n
  · rw [if_pos a, if_pos (e.mp a), Nat.primeFactors, List.toFinset_card_of_nodup (e.mp a).2]
  · rw [if_neg a, if_neg (mt e.mpr a)]

theorem total_eq (n k : ℕ) : total n k =
    ∑ u ∈ range k, weight (signAt u * signAt (n-2*u)) := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih, sum_range_succ]

end OddCorrelation

open OddCorrelation in
theorem OMA.solution : OMA.R_oeis_a285797_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd
  let s := (range (n / 2 + 1)).filter fun u =>
    Odd u ∧ Odd (n - 2*u) ∧ Squarefree u ∧ Squarefree (n - 2*u)
  let f := fun u : ℕ => (-1 : ℤ)^u.primeFactors.card * (-1 : ℤ)^(n-2*u).primeFactors.card
  change 3 * (∑ u ∈ s, f u) < 2 * (s.card : ℤ)
  have hc : total n (n/2+1) < 0 := by
    rw [Nat.odd_iff] at odd
    have h := OddCorrelation.check ⟨n/2-300, by omega⟩
    dsimp only at h
    rwa [show 601+2*(n/2-300) = n by omega, show 301+(n/2-300) = n/2+1 by omega] at h
  have he : total n (n/2+1) = ∑ u ∈ s, (3 * f u - 2) := by
    rw [total_eq]
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.mp hu
    rw [sign_spec u (by omega), sign_spec (n-2*u) (by omega)]
    have hs : (f u)^2 = 1 := by
      unfold f
      rw [mul_pow, pow_right_comm (-1 : ℤ) _ 2, pow_right_comm (-1 : ℤ) _ 2]
      simp
    by_cases h : Odd u ∧ Odd (n-2*u) ∧ Squarefree u ∧ Squarefree (n-2*u)
    · rw [if_pos h, if_pos (And.intro h.1 h.2.2.1), if_pos (And.intro h.2.1 h.2.2.2)]
      change weight (f u) = _
      rw [weight, hs, mul_one]
    · rw [if_neg h]
      by_cases a : Odd u ∧ Squarefree u
      · have b : ¬ (Odd (n-2*u) ∧ Squarefree (n-2*u)) :=
          fun b => h ⟨a.1,b.1,a.2,b.2⟩
        rw [if_neg b, mul_zero]
        decide
      · rw [if_neg a, zero_mul]
        decide
  rw [he, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hc
  linarith


