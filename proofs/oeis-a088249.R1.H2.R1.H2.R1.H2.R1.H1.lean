import OMAReductions.R_oeis_a088249_R1_H2_R1_H2_R1_H2_R1

/-!
Step `oeis-a088249.R1.H2.R1.H2.R1.H2.R1.H1`: for `24 < n ≤ 48` the n-th primes are
`97, 101, 103, ..., 199, 211, 223` (counts of primes below them are proved by stepping).
Only 211 and 223 have leading digit in `{2,4,5,6,8}` (where the hypothesis fails); for each
other one a palindromic prime witness is given, e.g. `97 ↦ 97379`, `103 ↦ 10301`,
`107 ↦ 1074701`, while `101, 131, 151, 181, 191` are themselves palindromic primes.
Primality is by `norm_num`, digit checks by `decide`.
-/

open OMA.S_oeis_a088249

private lemma nth_prime_eq {k p : ℕ} (hp : Nat.Prime p) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma count_step {a b k : ℕ} (hab : a < b)
    (hno : ∀ x, a < x → x < b → ¬ x.Prime) (ha : a.Prime)
    (hk : Nat.count Nat.Prime a = k) : Nat.count Nat.Prime b = k + 1 := by
  have hsplit : (Finset.range b).filter Nat.Prime = insert a ((Finset.range a).filter Nat.Prime) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · intro ⟨hxb, hxp⟩
      by_cases hxa : x < a
      · exact Or.inr ⟨hxa, hxp⟩
      · by_cases heq : x = a
        · exact Or.inl heq
        · exact absurd hxp (hno x (by omega) hxb)
    · rintro (rfl | ⟨hxa, hxp⟩)
      · exact ⟨hab, ha⟩
      · exact ⟨by omega, hxp⟩
  have hs : Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, hsplit,
      Finset.card_insert_of_notMem (by simp)]
  rw [hs, hk]

private lemma c97 : Nat.count Nat.Prime 97 = 24 := by
  have hset : (Finset.range 97).filter Nat.Prime = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hp, hpr⟩
      interval_cases p <;> (try decide) <;> norm_num at hpr
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [Nat.count_eq_card_filter_range, hset]
  decide

private lemma c101 : Nat.count Nat.Prime 101 = 25 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c97
private lemma c103 : Nat.count Nat.Prime 103 = 26 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c101
private lemma c107 : Nat.count Nat.Prime 107 = 27 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c103
private lemma c109 : Nat.count Nat.Prime 109 = 28 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c107
private lemma c113 : Nat.count Nat.Prime 113 = 29 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c109
private lemma c127 : Nat.count Nat.Prime 127 = 30 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c113
private lemma c131 : Nat.count Nat.Prime 131 = 31 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c127
private lemma c137 : Nat.count Nat.Prime 137 = 32 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c131
private lemma c139 : Nat.count Nat.Prime 139 = 33 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c137
private lemma c149 : Nat.count Nat.Prime 149 = 34 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c139
private lemma c151 : Nat.count Nat.Prime 151 = 35 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c149
private lemma c157 : Nat.count Nat.Prime 157 = 36 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c151
private lemma c163 : Nat.count Nat.Prime 163 = 37 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c157
private lemma c167 : Nat.count Nat.Prime 167 = 38 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c163
private lemma c173 : Nat.count Nat.Prime 173 = 39 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c167
private lemma c179 : Nat.count Nat.Prime 179 = 40 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c173
private lemma c181 : Nat.count Nat.Prime 181 = 41 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c179
private lemma c191 : Nat.count Nat.Prime 191 = 42 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c181
private lemma c193 : Nat.count Nat.Prime 193 = 43 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c191
private lemma c197 : Nat.count Nat.Prime 197 = 44 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c193
private lemma c199 : Nat.count Nat.Prime 199 = 45 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c197
private lemma c211 : Nat.count Nat.Prime 211 = 46 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c199
private lemma c223 : Nat.count Nat.Prime 223 = 47 :=
  count_step (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num) c211

theorem OMA.solution : OMA.R_oeis_a088249_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmsd
  interval_cases n
  · have hq : nthPrime 25 = 97 := nth_prime_eq (p := 97) (by norm_num) c97
    rw [hq]; exact ⟨97379, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 26 = 101 := nth_prime_eq (p := 101) (by norm_num) c101
    rw [hq]; exact ⟨101, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 27 = 103 := nth_prime_eq (p := 103) (by norm_num) c103
    rw [hq]; exact ⟨10301, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 28 = 107 := nth_prime_eq (p := 107) (by norm_num) c107
    rw [hq]; exact ⟨1074701, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 29 = 109 := nth_prime_eq (p := 109) (by norm_num) c109
    rw [hq]; exact ⟨1092901, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 30 = 113 := nth_prime_eq (p := 113) (by norm_num) c113
    rw [hq]; exact ⟨11311, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 31 = 127 := nth_prime_eq (p := 127) (by norm_num) c127
    rw [hq]; exact ⟨12721, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 32 = 131 := nth_prime_eq (p := 131) (by norm_num) c131
    rw [hq]; exact ⟨131, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 33 = 137 := nth_prime_eq (p := 137) (by norm_num) c137
    rw [hq]; exact ⟨1371731, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 34 = 139 := nth_prime_eq (p := 139) (by norm_num) c139
    rw [hq]; exact ⟨13931, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 35 = 149 := nth_prime_eq (p := 149) (by norm_num) c149
    rw [hq]; exact ⟨1490941, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 36 = 151 := nth_prime_eq (p := 151) (by norm_num) c151
    rw [hq]; exact ⟨151, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 37 = 157 := nth_prime_eq (p := 157) (by norm_num) c157
    rw [hq]; exact ⟨1572751, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 38 = 163 := nth_prime_eq (p := 163) (by norm_num) c163
    rw [hq]; exact ⟨16361, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 39 = 167 := nth_prime_eq (p := 167) (by norm_num) c167
    rw [hq]; exact ⟨1670761, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 40 = 173 := nth_prime_eq (p := 173) (by norm_num) c173
    rw [hq]; exact ⟨1730371, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 41 = 179 := nth_prime_eq (p := 179) (by norm_num) c179
    rw [hq]; exact ⟨17971, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 42 = 181 := nth_prime_eq (p := 181) (by norm_num) c181
    rw [hq]; exact ⟨181, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 43 = 191 := nth_prime_eq (p := 191) (by norm_num) c191
    rw [hq]; exact ⟨191, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 44 = 193 := nth_prime_eq (p := 193) (by norm_num) c193
    rw [hq]; exact ⟨19391, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 45 = 197 := nth_prime_eq (p := 197) (by norm_num) c197
    rw [hq]; exact ⟨1970791, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 46 = 199 := nth_prime_eq (p := 199) (by norm_num) c199
    rw [hq]; exact ⟨19991, by norm_num, by decide, by decide⟩
  · have hq : nthPrime 47 = 211 := nth_prime_eq (p := 211) (by norm_num) c211
    rw [hq] at hmsd
    exact absurd (by decide : msd10 211 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · have hq : nthPrime 48 = 223 := nth_prime_eq (p := 223) (by norm_num) c223
    rw [hq] at hmsd
    exact absurd (by decide : msd10 223 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
