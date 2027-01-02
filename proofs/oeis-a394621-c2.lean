import OMAStatements.S_oeis_a394621_c2

namespace OMA.S_oeis_a394621_c2

private theorem squares {m : ℕ} : InA001481 m ↔ EvenExponents m :=
  Nat.eq_sq_add_sq_iff

private theorem term_iff {k : ℕ} :
    IsTerm k ↔ ∃ p : ℕ, p.Prime ∧ (k - p).Prime ∧ p ^ 2 ≤ k ∧ InA001481 (k - p ^ 2) := by
  constructor
  · rintro ⟨p, q, hp, hq, e, x, y, h⟩
    have hnat : k = x.natAbs ^ 2 + y.natAbs ^ 2 + p ^ 2 := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      simpa only [Int.natCast_natAbs, sq_abs] using h
    refine ⟨p, hp, by simpa [e] using hq, by omega, x.natAbs, y.natAbs, by omega⟩
  · rintro ⟨p, hp, hq, hle, x, y, h⟩
    have hpk : p ≤ k := le_trans (by nlinarith [hp.two_le] : p ≤ p ^ 2) hle
    refine ⟨p, k - p, hp, hq, by omega, x, y, ?_⟩
    exact_mod_cast (show k = x ^ 2 + y ^ 2 + p ^ 2 by omega)

private theorem square_mod (a : ℕ) :
    a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> decide

private theorem odd_sum {m : ℕ} (h : InA001481 m) (ho : m % 2 = 1) :
    m % 4 = 1 := by
  obtain ⟨x, y, hx⟩ := h
  have := square_mod x
  have := square_mod y
  omega

private theorem odd_term {k : ℕ} (hk : Odd k) :
    IsTerm k ↔ (k - 2).Prime ∧ InA001481 (k - 4) := by
  rw [term_iff]
  obtain ⟨t, ht⟩ := hk
  constructor
  · rintro ⟨p, hp, hq, hle, hs⟩
    have h2 : p = 2 := by
      by_contra hn
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpodd := hp.eq_two_or_odd.resolve_left hn
      have hq2 : k - p = 2 := by have := hq.eq_two_or_odd; omega
      have e : k = p + 2 := by omega
      nlinarith
    subst p
    exact ⟨hq, hs⟩
  · rintro ⟨hq, hs⟩
    exact ⟨2, Nat.prime_two, hq, by have := hq.two_le; norm_num; omega, hs⟩

private theorem odd_residue {k : ℕ} (hk : Odd k) (h : IsTerm k) : k % 4 = 1 := by
  obtain ⟨hp, hs⟩ := (odd_term hk).mp h
  obtain ⟨t, ht⟩ := hk
  have := hp.two_le
  have := odd_sum hs (by omega)
  omega

private theorem odd_shift {k : ℕ} (hk : Odd k) : IsTerm k ↔ InA079739 (k - 2) := by
  rw [odd_term hk]
  constructor
  · rintro ⟨hp, x, y, h⟩
    exact ⟨hp, x, y, by have := hp.two_le; omega⟩
  · rintro ⟨hp, x, y, h⟩
    exact ⟨hp, x, y, by omega⟩

private theorem four_term : IsTerm 4 :=
  ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl, 0, 0, by norm_num⟩

private theorem five_term : IsTerm 5 :=
  ⟨2, 3, Nat.prime_two, Nat.prime_three, rfl, 1, 0, by norm_num⟩

private theorem even_form {k : ℕ} (hk : Even k) :
    IsTerm k ↔ k = 4 ∨ ∃ n, Odd n ∧ k = 2 * n + 4 ∧ IndexTest n := by
  obtain ⟨t, ht⟩ := hk
  constructor
  · intro h
    obtain ⟨p, hp, hq, hle, hs⟩ := term_iff.mp h
    rcases hp.eq_two_or_odd with h2 | hodd
    · left
      have := hq.eq_two_or_odd
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hps : p ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have hd : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hd with h1 | h3
      · rw [h1]
      · rw [h3]
    have hs1 := odd_sum hs (by omega)
    have hk4 : k % 4 = 2 := by omega
    have hk9 : 9 ≤ k := by nlinarith
    let n := (k - 4) / 2
    have he : k = 2 * n + 4 := by dsimp [n]; omega
    have hn : Odd n := by rw [Nat.odd_iff]; dsimp [n]; omega
    right
    refine ⟨n, hn, he, ?_⟩
    unfold IndexTest
    rw [← he]
    exact ⟨p, Finset.mem_Icc.mpr ⟨hp3, Nat.le_sqrt'.mpr hle⟩, hp, hq, squares.mp hs⟩
  · rintro (rfl | ⟨n, _, rfl, p, hmem, hp, hq, hs⟩)
    · exact four_term
    · exact term_iff.mpr ⟨p, hp, hq, Nat.le_sqrt'.mp (Finset.mem_Icc.mp hmem).2, squares.mpr hs⟩

private theorem preimage {k : ℕ} (hk : Even k) (n : ℕ) :
    A145979 n = k ↔ (n % 4 = 2 ∧ k = n + 2) ∨ (n % 2 = 1 ∧ k = 2 * n + 4) := by
  obtain ⟨t, ht⟩ := hk
  unfold A145979
  rw [Nat.gcd_comm n 4, Nat.gcd_rec 4 n]
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hn with h | h | h | h
  · rw [h, show Nat.gcd 0 4 = 4 by decide]
    omega
  · rw [h, show Nat.gcd 1 4 = 1 by decide]
    omega
  · rw [h, show Nat.gcd 2 4 = 2 by decide]
    omega
  · rw [h, show Nat.gcd 3 4 = 1 by decide]
    omega

private theorem even_index {k : ℕ} (hk : Even k) :
    IsTerm k ↔ ∃ n : ℕ, A145979 n = k ∧ (∀ m, A145979 m = k → m = n) ∧
      (n = 2 ∨ (Odd n ∧ IndexTest n)) := by
  rw [even_form hk]
  constructor
  · rintro (h | ⟨n, hn, he, hs⟩)
    · refine ⟨2, (preimage hk 2).mpr (by omega), ?_, Or.inl rfl⟩
      intro m hm
      have := (preimage hk m).mp hm
      omega
    · refine ⟨n, (preimage hk n).mpr (Or.inr ⟨Nat.odd_iff.mp hn, he⟩), ?_, Or.inr ⟨hn, hs⟩⟩
      intro m hm
      have := (preimage hk m).mp hm
      obtain ⟨s, hs'⟩ := hn
      omega
  · rintro ⟨n, ha, _, hn⟩
    have := (preimage hk n).mp ha
    rcases hn with rfl | ⟨ho, hs⟩
    · left; omega
    · right
      exact ⟨n, ho, by have := Nat.odd_iff.mp ho; omega, hs⟩

private theorem adjacent (k : ℕ) :
    IsTerm k ∧ IsTerm (k + 1) ↔
      k = 4 ∨ ∃ n : ℕ, Odd n ∧ k = 2 * n + 3 ∧ IndexTest n ∧
        (2 * n + 1).Prime ∧ EvenExponents (2 * n - 1) := by
  constructor
  · rintro ⟨h, h'⟩
    rcases Nat.even_or_odd k with hk | hk
    · have ho : Odd (k + 1) := by rw [Nat.odd_iff]; obtain ⟨s, hs⟩ := hk; omega
      have h1 := odd_residue ho h'
      rcases (even_form hk).mp h with h4 | ⟨n, ⟨s, hs⟩, e, _⟩
      · exact Or.inl h4
      · omega
    · obtain ⟨hp, hs⟩ := (odd_term hk).mp h
      have he : Even (k + 1) := by rw [Nat.even_iff]; obtain ⟨s, ht⟩ := hk; omega
      rcases (even_form he).mp h' with h4 | ⟨n, hn, e, ht⟩
      · have := hp.two_le
        omega
      · right
        refine ⟨n, hn, by omega, ht, ?_, ?_⟩
        · rwa [show 2 * n + 1 = k - 2 by omega]
        · rw [show 2 * n - 1 = k - 4 by omega]
          exact squares.mp hs
  · rintro (rfl | ⟨n, hn, e, ht, hp, hs⟩)
    · exact ⟨four_term, five_term⟩
    · have ho : Odd k := ⟨n + 1, by omega⟩
      have he : Even (k + 1) := ⟨n + 2, by omega⟩
      refine ⟨(odd_term ho).mpr ?_, (even_form he).mpr (Or.inr ⟨n, hn, by omega, ht⟩)⟩
      rw [show k - 2 = 2 * n + 1 by omega, show k - 4 = 2 * n - 1 by omega]
      exact ⟨hp, squares.mpr hs⟩

end OMA.S_oeis_a394621_c2

open OMA.S_oeis_a394621_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a394621_c2.main := by
  refine ⟨?_, fun _ hk => even_index hk, adjacent⟩
  intro k hk
  refine ⟨odd_shift hk, odd_term hk, ?_⟩
  constructor
  · intro h
    obtain ⟨hp, hs⟩ := (odd_term hk).mp h
    exact ⟨odd_residue hk h, hp, squares.mp hs⟩
  · rintro ⟨_, hp, hs⟩
    exact (odd_term hk).mpr ⟨hp, squares.mpr hs⟩
