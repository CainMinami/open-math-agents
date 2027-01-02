import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R2
import Mathlib

/-
Proof of `RowlandSequence.rowland_generates_all_odd_primes.R2.H2`: 26 certified giant-index
Rowland primes from jump steps 1..89 (reaching n = 3,891,771 for p = 31 and p = 3,891,467).
-/

open RowlandSequence OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R2

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel ((a * a) % m) (e / 2) m
      if e % 2 = 0 then half else (a * half) % m

private lemma powModFuel_lt (m : ℕ) (hm : 1 < m) :
    ∀ fuel a e : ℕ, powModFuel fuel a e m < m := by
  intro fuel
  induction fuel with
  | zero => intro _ _; exact hm
  | succ fuel ih =>
    intro a e
    simp only [powModFuel]
    split_ifs
    · exact Nat.mod_lt _ (by omega)
    · exact ih _ _
    · exact Nat.mod_lt _ (by omega)

private lemma powModFuel_spec (m : ℕ) :
    ∀ fuel e a : ℕ, e < 2 ^ fuel → (powModFuel fuel a e m : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e a he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    intro e a he
    simp only [powModFuel]
    split_ifs with he0 he2
    · subst he0; simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [ih (e / 2) ((a * a) % m) hlt, ZMod.natCast_mod]
      push_cast
      rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [ih (e / 2) ((a * a) % m) hlt, ZMod.natCast_mod]
      push_cast
      rw [← sq, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private lemma zmod_pow_eq_one {a e m : ℕ} (he : e < 2 ^ 24) (h : powModFuel 24 a e m = 1) :
    ((a : ℕ) : ZMod m) ^ e = 1 := by
  rw [← powModFuel_spec m 24 e a he, h]; simp

private lemma zmod_pow_ne_one {a e m : ℕ} (hm : 1 < m) (he : e < 2 ^ 24)
    (h2 : powModFuel 24 a e m ≠ 1) : ((a : ℕ) : ZMod m) ^ e ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [← powModFuel_spec m 24 e a he]
  intro heq
  rw [show (1 : ZMod m) = ((1 : ℕ) : ZMod m) by simp] at heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (powModFuel_lt m hm 24 a e), Nat.mod_eq_of_lt hm] at hval
  exact h2 hval

private def noDivRange (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if lo + 1 = hi then n % lo != 0
    else
      let mid := (lo + hi) / 2
      noDivRange n fuel lo mid && noDivRange n fuel mid hi

private lemma noDivRange_spec (n : ℕ) : ∀ fuel lo hi : ℕ,
    noDivRange n fuel lo hi = true → ∀ d, lo ≤ d → d < hi → ¬ d ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [noDivRange] at h
  | succ fuel ih =>
    intro lo hi h d hlo hhi
    simp only [noDivRange] at h
    split_ifs at h with h1 h2
    · omega
    · have hdeq : d = lo := by omega
      subst hdeq
      simp only [bne_iff_ne, ne_eq] at h
      intro hdvd
      exact h (Nat.mod_eq_zero_of_dvd hdvd)
    · simp only [Bool.and_eq_true] at h
      by_cases hdmid : d < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) h.1 d hlo hdmid
      · exact ih ((lo + hi) / 2) hi h.2 d (by omega) hhi

private lemma prime_of_noDivRange {p bound : ℕ} (hp : 2 ≤ p) (hb : p < bound * bound)
    (h : noDivRange p 10 2 bound = true) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp, fun d hd2 hdp hdvd => ?_⟩
  have hnd := noDivRange_spec p 10 2 bound h
  by_cases hdb : d < bound
  · exact hnd d hd2 hdb hdvd
  · rcases hdvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> omega
    have hkb : k < bound := by nlinarith
    exact hnd k hk2 hkb ⟨d, by linarith⟩

private lemma prime_1889 : Nat.Prime 1889 := by
  apply prime_of_lucas ((3 : ℕ) : ZMod 1889) [2, 2, 2, 2, 2, 59]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_3779 : Nat.Prime 3779 := by
  apply prime_of_lucas ((2 : ℕ) : ZMod 3779) [2, 1889]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact prime_1889
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_7559 : Nat.Prime 7559 := by
  apply prime_of_lucas ((13 : ℕ) : ZMod 7559) [2, 3779]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact prime_3779
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_15131 : Nat.Prime 15131 := by
  apply prime_of_lucas ((2 : ℕ) : ZMod 15131) [2, 5, 17, 89]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_15161 : Nat.Prime 15161 := by
  apply prime_of_lucas ((3 : ℕ) : ZMod 15161) [2, 2, 2, 5, 379]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_25601 : Nat.Prime 25601 := by
  apply prime_of_lucas ((3 : ℕ) : ZMod 25601) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_30323 : Nat.Prime 30323 := by
  apply prime_of_lucas ((2 : ℕ) : ZMod 30323) [2, 15161]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact prime_15161
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_51203 : Nat.Prime 51203 := by
  apply prime_of_lucas ((2 : ℕ) : ZMod 51203) [2, 25601]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact prime_25601
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_60647 : Nat.Prime 60647 := by
  apply prime_of_lucas ((5 : ℕ) : ZMod 60647) [2, 30323]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact prime_30323
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_102407 : Nat.Prime 102407 := by
  apply prime_of_lucas ((5 : ℕ) : ZMod 102407) [2, 51203]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact prime_51203
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_121403 : Nat.Prime 121403 := by
  apply prime_of_lucas ((2 : ℕ) : ZMod 121403) [2, 101, 601]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · exact prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)
    · exact prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_242807 : Nat.Prime 242807 := by
  apply prime_of_lucas ((5 : ℕ) : ZMod 242807) [2, 121403]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact prime_121403
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_486041 : Nat.Prime 486041 := by
  apply prime_of_lucas ((6 : ℕ) : ZMod 486041) [2, 2, 2, 5, 29, 419]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_972533 : Nat.Prime 972533 := by
  apply prime_of_lucas ((2 : ℕ) : ZMod 972533) [2, 2, 11, 23, 31, 31]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_1945649 : Nat.Prime 1945649 := by
  apply prime_of_lucas ((3 : ℕ) : ZMod 1945649) [2, 2, 2, 2, 277, 439]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)
    · exact prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

private lemma prime_3891467 : Nat.Prime 3891467 := by
  apply prime_of_lucas ((2 : ℕ) : ZMod 3891467) [2, 19, 102407]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_102407
  · decide
  · exact zmod_pow_eq_one (by norm_num) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)
    · exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide)

theorem OMA.solution : OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R2.H2 := by
  have h0 : rowlandSeq 3 = 3 * 3 := rowlandSeq_three
  obtain ⟨h1, d1⟩ := rowland_jump_prime (m := 3) (by norm_num) h0 (by decide)
  obtain ⟨h2, d2⟩ := rowland_jump_composite (m := 5) (p := 3) (by norm_num) h1 (by decide) (by decide) (noDivRange_spec 9 12 2 3 (by decide))
  obtain ⟨h3, d3⟩ := rowland_jump_prime (m := 6) (by norm_num) h2 (by decide)
  obtain ⟨h4, d4⟩ := rowland_jump_composite (m := 11) (p := 3) (by norm_num) h3 (by decide) (by decide) (noDivRange_spec 21 12 2 3 (by decide))
  obtain ⟨h5, d5⟩ := rowland_jump_prime (m := 12) (by norm_num) h4 (by decide)
  obtain ⟨h6, d6⟩ := rowland_jump_composite (m := 23) (p := 3) (by norm_num) h5 (by decide) (by decide) (noDivRange_spec 45 12 2 3 (by decide))
  obtain ⟨h7, d7⟩ := rowland_jump_prime (m := 24) (by norm_num) h6 (by decide)
  obtain ⟨h8, d8⟩ := rowland_jump_composite (m := 47) (p := 3) (by norm_num) h7 (by decide) (by decide) (noDivRange_spec 93 12 2 3 (by decide))
  obtain ⟨h9, d9⟩ := rowland_jump_composite (m := 48) (p := 5) (by norm_num) h8 (by decide) (by decide) (noDivRange_spec 95 12 2 5 (by decide))
  obtain ⟨h10, d10⟩ := rowland_jump_composite (m := 50) (p := 3) (by norm_num) h9 (by decide) (by decide) (noDivRange_spec 99 12 2 3 (by decide))
  obtain ⟨h11, d11⟩ := rowland_jump_prime (m := 51) (by norm_num) h10 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide))
  obtain ⟨h12, d12⟩ := rowland_jump_composite (m := 101) (p := 3) (by norm_num) h11 (by decide) (by decide) (noDivRange_spec 201 12 2 3 (by decide))
  obtain ⟨h13, d13⟩ := rowland_jump_composite (m := 102) (p := 7) (by norm_num) h12 (by decide) (by decide) (noDivRange_spec 203 12 2 7 (by decide))
  obtain ⟨h14, d14⟩ := rowland_jump_composite (m := 105) (p := 11) (by norm_num) h13 (by decide) (by decide) (noDivRange_spec 209 12 2 11 (by decide))
  obtain ⟨h15, d15⟩ := rowland_jump_composite (m := 110) (p := 3) (by norm_num) h14 (by decide) (by decide) (noDivRange_spec 219 12 2 3 (by decide))
  obtain ⟨h16, d16⟩ := rowland_jump_composite (m := 111) (p := 13) (by norm_num) h15 (by decide) (by decide) (noDivRange_spec 221 12 2 13 (by decide))
  obtain ⟨h17, d17⟩ := rowland_jump_prime (m := 117) (by norm_num) h16 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide))
  obtain ⟨h18, d18⟩ := rowland_jump_composite (m := 233) (p := 3) (by norm_num) h17 (by decide) (by decide) (noDivRange_spec 465 12 2 3 (by decide))
  obtain ⟨h19, d19⟩ := rowland_jump_prime (m := 234) (by norm_num) h18 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide))
  obtain ⟨h20, d20⟩ := rowland_jump_composite (m := 467) (p := 3) (by norm_num) h19 (by decide) (by decide) (noDivRange_spec 933 12 2 3 (by decide))
  obtain ⟨h21, d21⟩ := rowland_jump_composite (m := 468) (p := 5) (by norm_num) h20 (by decide) (by decide) (noDivRange_spec 935 12 2 5 (by decide))
  obtain ⟨h22, d22⟩ := rowland_jump_composite (m := 470) (p := 3) (by norm_num) h21 (by decide) (by decide) (noDivRange_spec 939 12 2 3 (by decide))
  obtain ⟨h23, d23⟩ := rowland_jump_prime (m := 471) (by norm_num) h22 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide))
  obtain ⟨h24, d24⟩ := rowland_jump_composite (m := 941) (p := 3) (by norm_num) h23 (by decide) (by decide) (noDivRange_spec 1881 12 2 3 (by decide))
  obtain ⟨h25, d25⟩ := rowland_jump_composite (m := 942) (p := 7) (by norm_num) h24 (by decide) (by decide) (noDivRange_spec 1883 12 2 7 (by decide))
  obtain ⟨h26, d26⟩ := rowland_jump_prime (m := 945) (by norm_num) h25 prime_1889
  obtain ⟨h27, d27⟩ := rowland_jump_composite (m := 1889) (p := 3) (by norm_num) h26 (by decide) (by decide) (noDivRange_spec 3777 12 2 3 (by decide))
  obtain ⟨h28, d28⟩ := rowland_jump_prime (m := 1890) (by norm_num) h27 prime_3779
  obtain ⟨h29, d29⟩ := rowland_jump_composite (m := 3779) (p := 3) (by norm_num) h28 (by decide) (by decide) (noDivRange_spec 7557 12 2 3 (by decide))
  obtain ⟨h30, d30⟩ := rowland_jump_prime (m := 3780) (by norm_num) h29 prime_7559
  obtain ⟨h31, d31⟩ := rowland_jump_composite (m := 7559) (p := 3) (by norm_num) h30 (by decide) (by decide) (noDivRange_spec 15117 12 2 3 (by decide))
  obtain ⟨h32, d32⟩ := rowland_jump_composite (m := 7560) (p := 13) (by norm_num) h31 (by decide) (by decide) (noDivRange_spec 15119 12 2 13 (by decide))
  obtain ⟨h33, d33⟩ := rowland_jump_prime (m := 7566) (by norm_num) h32 prime_15131
  obtain ⟨h34, d34⟩ := rowland_jump_composite (m := 15131) (p := 3) (by norm_num) h33 (by decide) (by decide) (noDivRange_spec 30261 12 2 3 (by decide))
  obtain ⟨h35, d35⟩ := rowland_jump_composite (m := 15132) (p := 53) (by norm_num) h34 (by decide) (by decide) (noDivRange_spec 30263 12 2 53 (by decide))
  obtain ⟨h36, d36⟩ := rowland_jump_composite (m := 15158) (p := 3) (by norm_num) h35 (by decide) (by decide) (noDivRange_spec 30315 12 2 3 (by decide))
  obtain ⟨h37, d37⟩ := rowland_jump_composite (m := 15159) (p := 7) (by norm_num) h36 (by decide) (by decide) (noDivRange_spec 30317 12 2 7 (by decide))
  obtain ⟨h38, d38⟩ := rowland_jump_prime (m := 15162) (by norm_num) h37 prime_30323
  obtain ⟨h39, d39⟩ := rowland_jump_composite (m := 30323) (p := 3) (by norm_num) h38 (by decide) (by decide) (noDivRange_spec 60645 12 2 3 (by decide))
  obtain ⟨h40, d40⟩ := rowland_jump_prime (m := 30324) (by norm_num) h39 prime_60647
  obtain ⟨h41, d41⟩ := rowland_jump_composite (m := 60647) (p := 3) (by norm_num) h40 (by decide) (by decide) (noDivRange_spec 121293 12 2 3 (by decide))
  obtain ⟨h42, d42⟩ := rowland_jump_composite (m := 60648) (p := 5) (by norm_num) h41 (by decide) (by decide) (noDivRange_spec 121295 12 2 5 (by decide))
  obtain ⟨h43, d43⟩ := rowland_jump_composite (m := 60650) (p := 3) (by norm_num) h42 (by decide) (by decide) (noDivRange_spec 121299 12 2 3 (by decide))
  obtain ⟨h44, d44⟩ := rowland_jump_composite (m := 60651) (p := 101) (by norm_num) h43 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)) (by decide) (noDivRange_spec 121301 12 2 101 (by decide))
  obtain ⟨h45, d45⟩ := rowland_jump_composite (m := 60701) (p := 3) (by norm_num) h44 (by decide) (by decide) (noDivRange_spec 121401 12 2 3 (by decide))
  obtain ⟨h46, d46⟩ := rowland_jump_prime (m := 60702) (by norm_num) h45 prime_121403
  obtain ⟨h47, d47⟩ := rowland_jump_composite (m := 121403) (p := 3) (by norm_num) h46 (by decide) (by decide) (noDivRange_spec 242805 12 2 3 (by decide))
  obtain ⟨h48, d48⟩ := rowland_jump_prime (m := 121404) (by norm_num) h47 prime_242807
  obtain ⟨h49, d49⟩ := rowland_jump_composite (m := 242807) (p := 3) (by norm_num) h48 (by decide) (by decide) (noDivRange_spec 485613 12 2 3 (by decide))
  obtain ⟨h50, d50⟩ := rowland_jump_composite (m := 242808) (p := 5) (by norm_num) h49 (by decide) (by decide) (noDivRange_spec 485615 12 2 5 (by decide))
  obtain ⟨h51, d51⟩ := rowland_jump_composite (m := 242810) (p := 3) (by norm_num) h50 (by decide) (by decide) (noDivRange_spec 485619 12 2 3 (by decide))
  obtain ⟨h52, d52⟩ := rowland_jump_composite (m := 242811) (p := 19) (by norm_num) h51 (by decide) (by decide) (noDivRange_spec 485621 12 2 19 (by decide))
  obtain ⟨h53, d53⟩ := rowland_jump_composite (m := 242820) (p := 7) (by norm_num) h52 (by decide) (by decide) (noDivRange_spec 485639 12 2 7 (by decide))
  obtain ⟨h54, d54⟩ := rowland_jump_composite (m := 242823) (p := 5) (by norm_num) h53 (by decide) (by decide) (noDivRange_spec 485645 12 2 5 (by decide))
  obtain ⟨h55, d55⟩ := rowland_jump_composite (m := 242825) (p := 3) (by norm_num) h54 (by decide) (by decide) (noDivRange_spec 485649 12 2 3 (by decide))
  obtain ⟨h56, d56⟩ := rowland_jump_composite (m := 242826) (p := 47) (by norm_num) h55 (by decide) (by decide) (noDivRange_spec 485651 12 2 47 (by decide))
  obtain ⟨h57, d57⟩ := rowland_jump_composite (m := 242849) (p := 3) (by norm_num) h56 (by decide) (by decide) (noDivRange_spec 485697 12 2 3 (by decide))
  obtain ⟨h58, d58⟩ := rowland_jump_composite (m := 242850) (p := 37) (by norm_num) h57 (by decide) (by decide) (noDivRange_spec 485699 12 2 37 (by decide))
  obtain ⟨h59, d59⟩ := rowland_jump_composite (m := 242868) (p := 5) (by norm_num) h58 (by decide) (by decide) (noDivRange_spec 485735 12 2 5 (by decide))
  obtain ⟨h60, d60⟩ := rowland_jump_composite (m := 242870) (p := 3) (by norm_num) h59 (by decide) (by decide) (noDivRange_spec 485739 12 2 3 (by decide))
  obtain ⟨h61, d61⟩ := rowland_jump_composite (m := 242871) (p := 17) (by norm_num) h60 (by decide) (by decide) (noDivRange_spec 485741 12 2 17 (by decide))
  obtain ⟨h62, d62⟩ := rowland_jump_composite (m := 242879) (p := 3) (by norm_num) h61 (by decide) (by decide) (noDivRange_spec 485757 12 2 3 (by decide))
  obtain ⟨h63, d63⟩ := rowland_jump_composite (m := 242880) (p := 199) (by norm_num) h62 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)) (by decide) (noDivRange_spec 485759 12 2 199 (by decide))
  obtain ⟨h64, d64⟩ := rowland_jump_composite (m := 242979) (p := 53) (by norm_num) h63 (by decide) (by decide) (noDivRange_spec 485957 12 2 53 (by decide))
  obtain ⟨h65, d65⟩ := rowland_jump_composite (m := 243005) (p := 3) (by norm_num) h64 (by decide) (by decide) (noDivRange_spec 486009 12 2 3 (by decide))
  obtain ⟨h66, d66⟩ := rowland_jump_composite (m := 243006) (p := 29) (by norm_num) h65 (by decide) (by decide) (noDivRange_spec 486011 12 2 29 (by decide))
  obtain ⟨h67, d67⟩ := rowland_jump_composite (m := 243020) (p := 3) (by norm_num) h66 (by decide) (by decide) (noDivRange_spec 486039 12 2 3 (by decide))
  obtain ⟨h68, d68⟩ := rowland_jump_prime (m := 243021) (by norm_num) h67 prime_486041
  obtain ⟨h69, d69⟩ := rowland_jump_composite (m := 486041) (p := 3) (by norm_num) h68 (by decide) (by decide) (noDivRange_spec 972081 12 2 3 (by decide))
  obtain ⟨h70, d70⟩ := rowland_jump_composite (m := 486042) (p := 7) (by norm_num) h69 (by decide) (by decide) (noDivRange_spec 972083 12 2 7 (by decide))
  obtain ⟨h71, d71⟩ := rowland_jump_composite (m := 486045) (p := 421) (by norm_num) h70 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)) (by decide) (noDivRange_spec 972089 12 2 421 (by decide))
  obtain ⟨h72, d72⟩ := rowland_jump_composite (m := 486255) (p := 23) (by norm_num) h71 (by decide) (by decide) (noDivRange_spec 972509 12 2 23 (by decide))
  obtain ⟨h73, d73⟩ := rowland_jump_composite (m := 486266) (p := 3) (by norm_num) h72 (by decide) (by decide) (noDivRange_spec 972531 12 2 3 (by decide))
  obtain ⟨h74, d74⟩ := rowland_jump_prime (m := 486267) (by norm_num) h73 prime_972533
  obtain ⟨h75, d75⟩ := rowland_jump_composite (m := 972533) (p := 3) (by norm_num) h74 (by decide) (by decide) (noDivRange_spec 1945065 12 2 3 (by decide))
  obtain ⟨h76, d76⟩ := rowland_jump_composite (m := 972534) (p := 577) (by norm_num) h75 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)) (by decide) (noDivRange_spec 1945067 12 2 577 (by decide))
  obtain ⟨h77, d77⟩ := rowland_jump_composite (m := 972822) (p := 7) (by norm_num) h76 (by decide) (by decide) (noDivRange_spec 1945643 12 2 7 (by decide))
  obtain ⟨h78, d78⟩ := rowland_jump_prime (m := 972825) (by norm_num) h77 prime_1945649
  obtain ⟨h79, d79⟩ := rowland_jump_composite (m := 1945649) (p := 3) (by norm_num) h78 (by decide) (by decide) (noDivRange_spec 3891297 12 2 3 (by decide))
  obtain ⟨h80, d80⟩ := rowland_jump_composite (m := 1945650) (p := 163) (by norm_num) h79 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)) (by decide) (noDivRange_spec 3891299 12 2 163 (by decide))
  obtain ⟨h81, d81⟩ := rowland_jump_composite (m := 1945731) (p := 7) (by norm_num) h80 (by decide) (by decide) (noDivRange_spec 3891461 12 2 7 (by decide))
  obtain ⟨h82, d82⟩ := rowland_jump_prime (m := 1945734) (by norm_num) h81 prime_3891467
  obtain ⟨h83, d83⟩ := rowland_jump_composite (m := 3891467) (p := 3) (by norm_num) h82 (by decide) (by decide) (noDivRange_spec 7782933 12 2 3 (by decide))
  obtain ⟨h84, d84⟩ := rowland_jump_composite (m := 3891468) (p := 5) (by norm_num) h83 (by decide) (by decide) (noDivRange_spec 7782935 12 2 5 (by decide))
  obtain ⟨h85, d85⟩ := rowland_jump_composite (m := 3891470) (p := 3) (by norm_num) h84 (by decide) (by decide) (noDivRange_spec 7782939 12 2 3 (by decide))
  obtain ⟨h86, d86⟩ := rowland_jump_composite (m := 3891471) (p := 127) (by norm_num) h85 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)) (by decide) (noDivRange_spec 7782941 12 2 127 (by decide))
  obtain ⟨h87, d87⟩ := rowland_jump_composite (m := 3891534) (p := 443) (by norm_num) h86 (prime_of_noDivRange (bound := 32) (by norm_num) (by norm_num) (by decide)) (by decide) (noDivRange_spec 7783067 12 2 443 (by decide))
  obtain ⟨h88, d88⟩ := rowland_jump_composite (m := 3891755) (p := 3) (by norm_num) h87 (by decide) (by decide) (noDivRange_spec 7783509 12 2 3 (by decide))
  obtain ⟨h89, d89⟩ := rowland_jump_composite (m := 3891756) (p := 31) (by norm_num) h88 (by decide) (by decide) (noDivRange_spec 7783511 12 2 31 (by decide))
  intro p _ _ hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3891771, by norm_num, d89⟩
  · exact ⟨242868, by norm_num, d58⟩
  · exact ⟨47, by norm_num, d7⟩
  · exact ⟨15158, by norm_num, d35⟩
  · exact ⟨101, by norm_num, d11⟩
  · exact ⟨3891534, by norm_num, d86⟩
  · exact ⟨1945731, by norm_num, d80⟩
  · exact ⟨242979, by norm_num, d63⟩
  · exact ⟨233, by norm_num, d17⟩
  · exact ⟨486255, by norm_num, d71⟩
  · exact ⟨3891755, by norm_num, d87⟩
  · exact ⟨467, by norm_num, d19⟩
  · exact ⟨972822, by norm_num, d76⟩
  · exact ⟨941, by norm_num, d23⟩
  · exact ⟨1889, by norm_num, d26⟩
  · exact ⟨3779, by norm_num, d28⟩
  · exact ⟨7559, by norm_num, d30⟩
  · exact ⟨15131, by norm_num, d33⟩
  · exact ⟨30323, by norm_num, d38⟩
  · exact ⟨60647, by norm_num, d40⟩
  · exact ⟨121403, by norm_num, d46⟩
  · exact ⟨242807, by norm_num, d48⟩
  · exact ⟨486041, by norm_num, d68⟩
  · exact ⟨972533, by norm_num, d74⟩
  · exact ⟨1945649, by norm_num, d78⟩
  · exact ⟨3891467, by norm_num, d82⟩
