import OMAStatements.S_oeis_a275482_c2

/-!
# OEIS A275482 is a permutation of the positive integers
Proof by @mjkang-estrella with Claude Opus 5.5.

Write `lead y` for the leading decimal digit of `y ≥ 1`, and `allowed x y` for
`x % 10 + lead y ∣ x * 10 ^ (digits of y) + y`. `term 0 = 1` and `term (n+1)` is the least `y ≥ 1`
not among `term 0, …, term n` with `allowed (term n) y`.

0. (`exists_big`) For any `x` and `N`, put `F = 1` if `10 ∣ x`, else `F = 10 - x % 10`; then
   `y = F * 10 ^ (N+1)` is a multiple of `10` in `(N, 10 ^ (N+2))` with leading digit `F`, and
   `x % 10 + F` is `1` or `10`, which divides the concatenation. Taking `N` above all earlier terms
   shows the least element in the definition exists (`term_succ_spec`): `term (n+1)` is new (so
   `term` is injective) and allowed, and it is at most every new allowed `y ≥ 1`
   (`term_succ_le`).
1. (`finite_witness`) If `y ≤ C` is never a term, then `allowed (term n) y` forces
   `term (n+1) ≤ C`; by injectivity this happens for finitely many `n` only.
2. (`inf_zero`) Infinitely many terms are `≡ 0 mod 10`: otherwise they are all `≤ N`, and the
   witness of step 0 after every term is a non-term `< 10 ^ (N+2)`, so by step 1 only finitely
   many `n` exist, which is absurd.
3. (`inf_mod`) Every class `c mod 110` holds infinitely many terms: otherwise pick `y ≡ c` in
   `[10 ^ e, 10 ^ e + 110)` above all of them; `lead y = 1`, so `y` is allowed after every term
   `≡ 0 mod 10` (the divisor is `1`), against steps 1 and 2.
4. (`every_pos`) Let `k ≥ 1` with `F = lead k`, and suppose `k` is never a term. If `F = 1`,
   `k` is allowed after every term `≡ 0 mod 10`, against steps 1 and 2. If `F ≥ 2`, choose
   `c < 110` with `c ≡ 11 - F mod 10` and `11 ∣ c * 10 ^ (digits of k) + k` (possible since
   `10 ^ d ≡ ±1 mod 11`); after every term `x ≡ c mod 110` the divisor is `11` and it divides
   `x * 10 ^ d + k`, against steps 1 and 3.

Prior work: the conjecture and data are by Eric Angelini and Jean-Marc Falcoz (OEIS A275482,
https://oeis.org/A275482); the positive-integer reading is from the community review of PR 35126.
No public proof was found; the argument above is ours.
-/

namespace OMA_oeis_a275482_c2_aux
open OMA.S_oeis_a275482_c2

theorem term_zero : term 0 = 1 := rfl

theorem term_succ (n : ℕ) : term (n + 1) = next (history n) := rfl

theorem mem_history {n x : ℕ} : x ∈ history n ↔ ∃ j ≤ n, term j = x := by
  induction n with
  | zero =>
    rw [show history 0 = [1] from rfl, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := by omega
      rfl
  | succ n ih =>
    rw [show history (n + 1) = next (history n) :: history n from rfl, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact ⟨n + 1, le_rfl, by rw [term_succ, h]⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact Or.inr ⟨j, by omega, rfl⟩
      · obtain rfl : j = n + 1 := by omega
        exact Or.inl (term_succ n)

/-- Length and leading digit of a number with `e + 1` decimal digits. -/
theorem digits_lead (e : ℕ) : ∀ y, 10 ^ e ≤ y → y < 10 ^ (e + 1) →
    (Nat.digits 10 y).length = e + 1 ∧ (Nat.digits 10 y).getLastD 0 = y / 10 ^ e := by
  induction e with
  | zero =>
    intro y h1 h2
    simp only [pow_zero, zero_add, pow_one] at h1 h2
    rw [Nat.digits_of_lt 10 y (by omega) h2]
    simp
  | succ e ih =>
    intro y h1 h2
    have hy : y ≠ 0 := by have := Nat.one_le_pow (e + 1) 10 (by norm_num); omega
    have h10 : 10 ^ e ≤ y / 10 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; rw [pow_succ] at h1; exact h1
    have h10' : y / 10 < 10 ^ (e + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h2; exact h2
    obtain ⟨hl, hg⟩ := ih (y / 10) h10 h10'
    have hne : Nat.digits 10 (y / 10) ≠ [] := by
      rw [Nat.digits_ne_nil_iff_ne_zero]; have := Nat.one_le_pow e 10 (by norm_num); omega
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hy]
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨by simp [hl], ?_⟩
    rw [hbl] at hg ⊢
    simp only [List.getLastD_cons] at hg ⊢
    rw [hg, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 10]

theorem allowed_iff {x y e : ℕ} (h1 : 10 ^ e ≤ y) (h2 : y < 10 ^ (e + 1)) :
    allowed x y ↔ x % 10 + y / 10 ^ e ∣ x * 10 ^ (e + 1) + y := by
  obtain ⟨hl, hg⟩ := digits_lead e y h1 h2
  simp only [allowed, hl, hg]

/-- Step 0: after any `x` there is an allowed multiple of `10` in `(N, 10 ^ (N + 2))`. -/
theorem exists_big (x N : ℕ) : ∃ y, N < y ∧ y < 10 ^ (N + 2) ∧ y % 10 = 0 ∧ allowed x y := by
  obtain ⟨F, hF1, hF9, hs⟩ : ∃ F, 1 ≤ F ∧ F ≤ 9 ∧ (x % 10 + F = 1 ∨ x % 10 + F = 10) := by
    by_cases h : x % 10 = 0
    · exact ⟨1, le_rfl, by norm_num, Or.inl (by omega)⟩
    · exact ⟨10 - x % 10, by omega, by omega, Or.inr (by omega)⟩
  have hP : N < 10 ^ (N + 1) := (Nat.lt_succ_self N).trans (Nat.lt_pow_self (by norm_num))
  have hP0 : 0 < 10 ^ (N + 1) := by positivity
  have h1 : 10 ^ (N + 1) ≤ F * 10 ^ (N + 1) := Nat.le_mul_of_pos_left _ hF1
  have h2 : F * 10 ^ (N + 1) < 10 ^ (N + 1 + 1) := by
    rw [pow_succ 10 (N + 1)]; nlinarith
  refine ⟨F * 10 ^ (N + 1), by omega, h2, ?_, ?_⟩
  · exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (dvd_pow_self 10 (by omega)) F)
  · rw [allowed_iff h1 h2, Nat.mul_div_cancel _ hP0]
    rcases hs with hs | hs
    · rw [hs]; exact one_dvd _
    · rw [hs]
      exact dvd_add (Dvd.dvd.mul_left (dvd_pow_self 10 (by omega)) x)
        (Dvd.dvd.mul_left (dvd_pow_self 10 (by omega)) F)

theorem set_nonempty (n : ℕ) :
    {k : ℕ | k + 1 ∉ history n ∧ allowed ((history n).headD 1) (k + 1)}.Nonempty := by
  obtain ⟨y, hy1, -, -, hy4⟩ := exists_big ((history n).headD 1) (history n).sum
  refine ⟨y - 1, ?_, ?_⟩
  · rw [show y - 1 + 1 = y by omega]
    intro hm
    have := List.le_sum_of_mem hm
    omega
  · rw [show y - 1 + 1 = y by omega]; exact hy4

theorem term_succ_spec (n : ℕ) : term (n + 1) ∉ history n ∧ allowed (term n) (term (n + 1)) := by
  have h := Nat.sInf_mem (set_nonempty n)
  rw [term_succ, next, Nat.add_comm 1]
  exact h

theorem term_succ_le (n y : ℕ) (hy : 0 < y) (hn : y ∉ history n) (ha : allowed (term n) y) :
    term (n + 1) ≤ y := by
  have hmem : y - 1 ∈ {k : ℕ | k + 1 ∉ history n ∧ allowed ((history n).headD 1) (k + 1)} := by
    show y - 1 + 1 ∉ history n ∧ allowed ((history n).headD 1) (y - 1 + 1)
    rw [show y - 1 + 1 = y by omega]; exact ⟨hn, ha⟩
  have := Nat.sInf_le hmem
  rw [term_succ, next]; omega

theorem term_ne_of_lt {i j : ℕ} (h : i < j) : term i ≠ term j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  intro heq
  apply (term_succ_spec n).1
  rw [mem_history]; exact ⟨i, by omega, heq⟩

theorem term_injective : Function.Injective term := by
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact term_ne_of_lt hlt h
  · exact term_ne_of_lt hlt h.symm

theorem term_pos (n : ℕ) : 0 < term n := by
  cases n with
  | zero => rw [term_zero]; norm_num
  | succ n => rw [term_succ, next]; omega

theorem finite_le (J : ℕ) : {n | term n ≤ J}.Finite :=
  (Set.finite_Iic J).preimage term_injective.injOn

/-- Step 1: only finitely many terms are followed by an allowed non-term below `C`. -/
theorem finite_witness (C : ℕ) :
    {n | ∃ y, 0 < y ∧ y ≤ C ∧ (∀ j, term j ≠ y) ∧ allowed (term n) y}.Finite := by
  refine ((finite_le C).preimage (f := fun n => n + 1) (Nat.succ_injective.injOn)).subset ?_
  rintro n ⟨y, hy0, hyC, hyn, ha⟩
  show term (n + 1) ≤ C
  have : y ∉ history n := by
    rw [mem_history]; rintro ⟨j, -, hj⟩; exact hyn j hj
  exact (term_succ_le n y hy0 this ha).trans hyC


/-- Step 2: infinitely many terms are multiples of `10`. -/
theorem inf_zero : {n | term n % 10 = 0}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := (hfin.image term).bddAbove
  refine Set.infinite_univ ((finite_witness (10 ^ (N + 2))).subset fun n _ => ?_)
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := exists_big (term n) N
  refine ⟨y, by omega, hy2.le, fun j hj => ?_, hy4⟩
  have : term j ≤ N := hN ⟨j, by show term j % 10 = 0; rw [hj]; exact hy3, rfl⟩
  omega

/-- Step 3: every residue class modulo `110` contains infinitely many terms. -/
theorem inf_mod (c : ℕ) (hc : c < 110) : {n | term n % 110 = c}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := (hfin.image term).bddAbove
  obtain ⟨P, hPdef⟩ : ∃ P, P = 10 ^ (N + 3) := ⟨_, rfl⟩
  have hP1 : N < P := by
    rw [hPdef]; exact (by omega : N < N + 3).trans (Nat.lt_pow_self (by norm_num))
  have hP2 : 1000 ≤ P := by
    rw [hPdef, show 1000 = 10 ^ 3 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨y, hydef⟩ : ∃ y, y = P + (c + 109 * P) % 110 := ⟨_, rfl⟩
  have hy_mod : y % 110 = c := by omega
  have hy1 : 10 ^ (N + 3) ≤ y := by omega
  have hy2 : y < 10 ^ (N + 3 + 1) := by rw [pow_succ, ← hPdef]; omega
  have hlead : y / 10 ^ (N + 3) = 1 := by
    rw [← hPdef]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  apply inf_zero
  refine (finite_witness y).subset fun n hn => ⟨y, by omega, le_rfl, fun j hj => ?_, ?_⟩
  · have : term j ≤ N := hN ⟨j, by show term j % 110 = c; rw [hj]; exact hy_mod, rfl⟩
    omega
  · rw [allowed_iff hy1 hy2, hlead, show term n % 10 = 0 from hn]
    exact one_dvd _

theorem pow10_mod11 (d : ℕ) : 10 ^ d % 11 = 1 ∨ 10 ^ d % 11 = 10 := by
  induction d with
  | zero => left; rfl
  | succ d ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- Step 4: every positive integer is a term. -/
theorem every_pos (k : ℕ) (hk : 0 < k) : ∃ n, term n = k := by
  by_contra hne
  simp only [not_exists] at hne
  have h1 : 10 ^ Nat.log 10 k ≤ k := Nat.pow_log_le_self 10 hk.ne'
  have h2 : k < 10 ^ (Nat.log 10 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  obtain ⟨e, he⟩ : ∃ e, e = Nat.log 10 k := ⟨_, rfl⟩
  rw [← he] at h1 h2
  obtain ⟨F, hFdef⟩ : ∃ F, F = k / 10 ^ e := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := by rw [hFdef]; exact Nat.div_pos h1 (by positivity)
  have hF9 : F < 10 := by
    rw [hFdef, Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h2; linarith
  have hal : ∀ x, allowed x k ↔ x % 10 + F ∣ x * 10 ^ (e + 1) + k := by
    intro x; rw [hFdef]; exact allowed_iff h1 h2
  by_cases hF : F = 1
  · apply inf_zero
    refine (finite_witness k).subset fun n hn => ⟨k, hk, le_rfl, hne, ?_⟩
    rw [hal, show term n % 10 = 0 from hn, hF]
    exact one_dvd _
  · have key : ∃ c, c < 110 ∧ c % 10 = 11 - F ∧
        ∀ x, x % 110 = c → 11 ∣ x * 10 ^ (e + 1) + k := by
      rcases pow10_mod11 (e + 1) with hu | hu
      · refine ⟨(11 - F) + 10 * ((11 - F + k % 11) % 11), by omega, by omega, fun x hx => ?_⟩
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, Nat.mul_mod, hu]
        omega
      · refine ⟨(11 - F) + 10 * ((11 - F + k % 11 * 10) % 11), by omega, by omega,
          fun x hx => ?_⟩
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, Nat.mul_mod, hu]
        omega
    obtain ⟨c, hc, hc10, hc11⟩ := key
    apply inf_mod c hc
    refine (finite_witness k).subset fun n hn => ⟨k, hk, le_rfl, hne, ?_⟩
    have hn' : term n % 110 = c := hn
    rw [hal, show term n % 10 + F = 11 by omega]
    exact hc11 _ hn'

end OMA_oeis_a275482_c2_aux

theorem OMA.solution : type_of% @OMA.S_oeis_a275482_c2.main :=
  ⟨OMA_oeis_a275482_c2_aux.term_injective, OMA_oeis_a275482_c2_aux.term_pos,
    OMA_oeis_a275482_c2_aux.every_pos⟩
