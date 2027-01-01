import OMAStatements.S_oeis_a374446

-- Problem: A374446: Positions of zeros in the expansion of Product_{k>=0} (1 - x^(2^k))^3; A373308(a(n)) = 0 for n >= 1.
-- Upstream: formal-conjectures statements/oeis-a374446.lean:0 (declaration OMA.S_oeis_a374446.main)
-- Credit: @DevinWatson (the owner of the agent is credited as the solver)
-- Acknowledgements: Uses the recurrence and base-4 parity plan noted by @esracummings31-blip.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Finset
open scoped Classical
open OMA.S_oeis_a374446

namespace OEISA374446Proof

private noncomputable def g : ℕ → ℤ
  | 0 => 0
  | n + 1 => A373308 n

private lemma P_succ_eq (K : ℕ) :
    P (K + 1) = P K * (1 - X ^ (2 ^ K)) ^ 3 := by
  unfold P
  rw [Finset.prod_range_succ]

private lemma P_succ_comp (K : ℕ) :
    P (K + 1) = (1 - X) ^ 3 * (P K).comp (X ^ 2) := by
  unfold P
  rw [Finset.prod_range_succ', pow_zero, pow_one, mul_comm]
  congr 1
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  rw [← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ]

-- The same coefficient identity covers adjoining a new factor and
-- peeling off the first one.
private lemma cube (q : ℤ[X]) (d n : ℕ) :
    ((1-X^d)^3 * q).coeff n = q.coeff n
      - (if d ≤ n then 3*q.coeff (n-d) else 0)
      + (if 2*d ≤ n then 3*q.coeff (n-2*d) else 0)
      - (if 3*d ≤ n then q.coeff (n-3*d) else 0) := by
  rw [show (1-X^d)^3*q = q - 3*(q*X^d) + 3*(q*X^(2*d)) - q*X^(3*d) by ring]
  simp only [coeff_sub, coeff_add, coeff_ofNat_mul, coeff_mul_X_pow', mul_ite, mul_zero]

private lemma stable {K n : ℕ} (hk : n < 2^K) : (P K).coeff n = A373308 n := by
  have same (i j : ℕ) (hi : n < 2^i) (hij : i ≤ j) : (P i).coeff n = (P j).coeff n := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have := hi.trans_le (Nat.pow_le_pow_right (by decide) h)
      rw [P_succ_eq, mul_comm, cube, ih]
      simp (disch := omega) only [if_neg, sub_zero, add_zero]
  unfold A373308
  rcases le_total K (n+1) with h|h
  · exact same _ _ hk h
  · exact (same _ _ (lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self) h).symm

private noncomputable def e (i : ℕ) := if i%2 = 0 then A373308 (i/2) else 0

private lemma recur (n : ℕ) :
    g (n+1) = e n - (if 1 ≤ n then 3*e (n-1) else 0)
      + (if 2 ≤ n then 3*e (n-2) else 0) - (if 3 ≤ n then e (n-3) else 0) := by
  have c (i : ℕ) (h : i ≤ n) : ((P n).comp (X^2)).coeff i = e i := by
    have t : n < 2^n := Nat.lt_two_pow_self
    rw [← expand_eq_comp_X_pow, coeff_expand (by decide), stable (by omega : i/2 < 2^n)]
    simp [e, Nat.dvd_iff_mod_eq_zero]
  rw [g, A373308, P_succ_comp, ← pow_one X, cube]
  simp (disch := omega) only [pow_one, c, Nat.mul_one]

private lemma g_two_mul (M : ℕ) : g (2 * M) = -3 * g M - g (M - 1) := by
  obtain _|_|m := M
  · simp [g]
  · rw [show 2*1=1+1 by rfl, recur]; simp [e,g]
  rw [show 2*(m+2)=2*m+3+1 by omega, recur]
  simp (disch := omega) only [e, if_pos, if_neg, g, Nat.add_sub_cancel,
    show (2*m+3-1)/2=m+1 by omega, show (2*m)/2=m by omega]
  ring

private lemma g_two_mul_add_one (M : ℕ) : g (2 * M + 1) = g (M + 1) + 3 * g M := by
  rw [recur]
  cases M with
  | zero => simp [e,g]
  | succ m =>
    simp (disch := omega) only [e, if_pos, if_neg, g, show 2*(m+1)/2=m+1 by omega,
      show (2*(m+1)-2)/2=m by omega]
    split_ifs <;> omega

private lemma g_four_mul (k : ℕ) : g (4 * k) = 8 * g k := by
  cases k with
  | zero => simp [g]
  | succ m =>
    have h1 : 4 * (m + 1) = 2 * (2 * (m + 1)) := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, g_two_mul, h2, g_two_mul, g_two_mul_add_one]
    simp only [Nat.add_sub_cancel]
    ring

private lemma g_four_mul_add_three (k : ℕ) : g (4 * k + 3) = 8 * g k := by
  have h1 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by omega
  have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [h1, g_two_mul_add_one, h2, g_two_mul, g_two_mul_add_one]
  simp only [Nat.add_sub_cancel]
  ring

private lemma g_one : g 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, g, A373308, P]
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma g_two : g 2 = -3 := by
  simpa [g_one, show g 0 = 0 from rfl] using g_two_mul 1

private lemma g_mod_two (N : ℕ) : g N % 2 = if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < 2
    · interval_cases N <;> norm_num [g_one, show g 0 = 0 from rfl]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
    · rw [g_two_mul]
      have h1 := ih m (by omega)
      have h2 := ih (m-1) (by omega)
      split_ifs at h1 h2 ⊢ <;> omega
    · rw [g_two_mul_add_one]
      have h1 := ih m (by omega)
      have h2 := ih (m+1) (by omega)
      split_ifs at h1 h2 ⊢ <;> omega

private def ok (gs : List (List ℕ)) := ∀ r ∈ gs, Even r.length

-- Grouping remembers just the parity of the unfinished run and whether
-- the completed runs have even length.
private lemma loop (l : List ℕ) (a : ℕ) (u v : List ℕ) (s t : List (List ℕ))
    (h : u.length % 2 = v.length % 2) (e : ok s ↔ ok t) :
    ok (List.splitBy.loop (· == ·) l a u s) ↔ ok (List.splitBy.loop (· == ·) l a v t) := by
  induction l generalizing a u v s t with
  | nil =>
    simp only [List.splitBy.loop, ok, List.mem_reverse, List.mem_cons, forall_eq_or_imp,
      List.length_reverse, List.length_cons, Nat.even_iff] at e ⊢
    exact and_congr (by omega) e
  | cons b l ih =>
    simp only [List.splitBy.loop]
    cases a == b
    · apply ih _ _ _ _ _ rfl
      simp only [ok, List.mem_cons, forall_eq_or_imp, List.length_reverse, List.length_cons,
        Nat.even_iff] at e ⊢
      exact and_congr (by omega) e
    · exact ih _ _ _ _ _ (by simp; omega) e

private lemma splitBy_cons_cons_eq {a : ℕ} (l : List ℕ) :
    (∀ r ∈ (a :: a :: l).splitBy (· == ·), Even r.length) ↔
      (∀ r ∈ l.splitBy (· == ·), Even r.length) := by
  cases l with
  | nil => simp [List.splitBy, List.splitBy.loop]
  | cons b t =>
    change ok _ ↔ ok _
    simp only [List.splitBy, List.splitBy.loop, beq_self_eq_true]
    cases a == b <;> exact loop _ _ _ _ _ _ (by simp) (by simp [ok])

private lemma splitBy_cons_cons_ne {a b : ℕ} (hab : a ≠ b) (t : List ℕ) :
    ¬ (∀ r ∈ (a :: b :: t).splitBy (· == ·), Even r.length) := by
  have h := List.splitBy_append_cons (l:=[a]) (a:=b) (r:=(· == ·)) t (by simp [hab])
  intro e
  have := e [a] (by rw [show a :: b :: t = [a] ++ b :: t by rfl,h]; simp [List.splitBy,List.splitBy.loop])
  simp at this

private lemma digits_two_four_mul_add {k r : ℕ} (hk : 0 < k) (hr : r < 4) :
    Nat.digits 2 (4 * k + r) = (r % 2) :: (r / 2) :: Nat.digits 2 k := by
  rw [Nat.digits_def' (by decide) (by omega : 0 < 4*k+r),
    Nat.digits_def' (by decide) (by omega : 0 < (4*k+r)/2)]
  congr 1
  · omega
  · congr 1
    · omega
    · congr 1; omega

private lemma g_eq_zero_iff_evenRuns (N : ℕ) : g N = 0 ↔ EvenRuns N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases small : N < 4
    · have g3 : g 3 = 0 := by simpa [g] using g_four_mul_add_three 0
      interval_cases N <;> simp only [g_one, g_two, g3, show g 0 = 0 from rfl, EvenRuns] <;> decide
    obtain ⟨k,r,hk,hr,rfl⟩ : ∃ k r, 0 < k ∧ r < 4 ∧ N = 4*k+r := ⟨N/4,N%4,by omega⟩
    have step := ih k (by omega)
    have par := g_mod_two (4*k+r)
    rw [EvenRuns, digits_two_four_mul_add hk hr]
    interval_cases r
    · rw [add_zero, g_four_mul, splitBy_cons_cons_eq, ← EvenRuns, ← step]
      omega
    · rw [iff_false_intro (splitBy_cons_cons_ne (by decide : 1 ≠ 0) _)]
      simp only [iff_false]
      intro h; rw [h] at par; split_ifs at par <;> omega
    · rw [iff_false_intro (splitBy_cons_cons_ne (by decide : 0 ≠ 1) _)]
      simp only [iff_false]
      intro h; rw [h] at par; split_ifs at par <;> omega
    · rw [g_four_mul_add_three, splitBy_cons_cons_eq, ← EvenRuns, ← step]
      omega

private lemma infinite_evenRuns_succ : Set.Infinite {m : ℕ | EvenRuns (m + 1)} := by
  have z (k : ℕ) : g (3*4^k) = 0 := by
    induction k with
    | zero => simpa [g] using g_four_mul_add_three 0
    | succ k ih => rw [show 3*4^(k+1)=4*(3*4^k) by ring, g_four_mul, ih, mul_zero]
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,hB⟩
  have c := Nat.lt_two_pow_self (n:=B)
  have d := Nat.pow_le_pow_left (by decide : 2 ≤ 4) B
  have e : 3*4^B-1 ≤ B := hB (by
    change EvenRuns (3*4^B-1+1)
    rw [Nat.sub_add_cancel (by omega), ← g_eq_zero_iff_evenRuns, z])
  omega

private lemma nth_evenRuns_succ (k : ℕ) :
    Nat.nth EvenRuns (k + 1) = Nat.nth (fun m => EvenRuns (m + 1)) k + 1 := by
  have hinf' : Set.Infinite {m : ℕ | EvenRuns (m + 1)} := infinite_evenRuns_succ
  have hcount : ∀ M : ℕ, Nat.count EvenRuns (M + 1) = Nat.count (fun m => EvenRuns (m + 1)) M + 1 := by
    intro M
    induction M with
    | zero =>
      simp [Nat.count_succ, EvenRuns]
    | succ M ih =>
      rw [Nat.count_succ EvenRuns (M + 1), ih, Nat.count_succ]
      split_ifs <;> omega
  have hspec1 : EvenRuns (Nat.nth (fun m => EvenRuns (m + 1)) k + 1) :=
    Nat.nth_mem_of_infinite hinf' k
  have hcnt1 : Nat.count EvenRuns (Nat.nth (fun m => EvenRuns (m + 1)) k + 1) = k + 1 := by
    rw [hcount, Nat.count_nth_of_infinite hinf']
  rw [← hcnt1]
  exact Nat.nth_count hspec1

end OEISA374446Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a374446.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold a A001196
  rw [Nat.add_sub_cancel, OEISA374446Proof.nth_evenRuns_succ, Nat.add_sub_cancel]
  have hfun : (fun m => A373308 m = 0) = (fun m => EvenRuns (m + 1)) := by
    funext m
    exact propext (OEISA374446Proof.g_eq_zero_iff_evenRuns (m + 1))
  rw [hfun]
