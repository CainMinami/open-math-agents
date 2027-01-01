import OMAStatements.S_oeis_a059799_c2
import Mathlib

namespace PfA059799
open OMA.S_oeis_a059799_c2

theorem rev_mod (L : List ℕ) :
    (10 * Nat.ofDigits 10 L.reverse) ≡ 10 ^ L.length * Nat.ofDigits 10 L [MOD 99] := by
  induction L with
  | nil => simp [Nat.ModEq]
  | cons q M ih =>
    rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.ofDigits_cons, List.length_reverse, List.length_cons]
    have h : 100 * (10 ^ M.length * Nat.ofDigits 10 M) ≡ 1 * (10 ^ M.length * Nat.ofDigits 10 M) [MOD 99] :=
      Nat.ModEq.mul_right _ (by decide)
    calc 10 * (Nat.ofDigits 10 M.reverse + 10 ^ M.length * q)
        = 10 * Nat.ofDigits 10 M.reverse + 10 ^ (M.length+1) * q := by ring
      _ ≡ 10 ^ M.length * Nat.ofDigits 10 M + 10 ^ (M.length+1) * q [MOD 99] := ih.add_right _
      _ ≡ 100 * (10 ^ M.length * Nat.ofDigits 10 M) + 10 ^ (M.length+1) * q [MOD 99] := by
          rw [one_mul] at h; exact h.symm.add_right _
      _ = 10 ^ (M.length + 1) * ((q:ℕ) + 10 * Nat.ofDigits 10 M) := by ring

theorem rev_mod' (n : ℕ) : (10 * rev n) ≡ 10 ^ numDigits n * n [MOD 99] := by
  have := rev_mod (Nat.digits 10 n)
  rwa [Nat.ofDigits_digits] at this

theorem p100 (j : ℕ) : 10 ^ (2*j) % 99 = 1 := by rw [pow_mul, Nat.pow_mod]; simp

theorem odd99 (n : ℕ) (h : Odd (numDigits n)) : rev n % 99 = n % 99 := by
  obtain ⟨j, hj⟩ := h
  have h1 := rev_mod' n
  rw [hj, pow_succ, mul_assoc] at h1
  have h2 : 10^(2*j) * (10 * n) ≡ 1 * (10 * n) [MOD 99] := Nat.ModEq.mul_right _ (p100 j)
  have h3 := h1.trans h2
  unfold Nat.ModEq at h3; omega

theorem even99 (n : ℕ) (h : Even (numDigits n)) : 10 * rev n % 99 = n % 99 := by
  obtain ⟨j, hj⟩ := h
  have h1 := rev_mod' n
  rw [hj, ← two_mul] at h1
  have h2 : 10^(2*j) * n ≡ 1 * n [MOD 99] := Nat.ModEq.mul_right _ (p100 j)
  have h3 := h1.trans h2
  unfold Nat.ModEq at h3; omega

theorem mod3 (n : ℕ) : rev n % 3 = n % 3 := by
  rcases Nat.even_or_odd (numDigits n) with h | h
  · have := even99 n h; omega
  · have := odd99 n h; omega

theorem rev_small (n : ℕ) (h : n < 10) : rev n = n := by interval_cases n <;> decide

theorem struct (n : ℕ) (h : 10 ≤ n) : ∃ k : ℕ, ∃ c : ℕ, rev n % 10 = c ∧ 0 < c ∧
    c * 10^k ≤ n ∧ n < (c+1) * 10^k ∧ (n % 10) * 10^k ≤ rev n := by
  have hd : Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n/10) := Nat.digits_def' (by norm_num) (by omega)
  have hne : Nat.digits 10 (n/10) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  set M := (Nat.digits 10 (n/10)).dropLast with hM
  set c := (Nat.digits 10 (n/10)).getLast hne with hc
  have hs : Nat.digits 10 (n/10) = M ++ [c] := (List.dropLast_append_getLast hne).symm
  have hc0 : c ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega : n/10 ≠ 0)
  have hM10 : ∀ x ∈ M, x < 10 := fun x hx =>
    Nat.digits_lt_base (b := 10) (m := n/10) (by norm_num) (by rw [hs]; simp [hx])
  have hc10 : c < 10 := Nat.digits_lt_base (b := 10) (m := n/10) (by norm_num) (by rw [hs]; simp)
  have hlt : Nat.ofDigits 10 M < 10 ^ M.length := Nat.ofDigits_lt_base_pow_length (by norm_num) hM10
  have hn : n / 10 = Nat.ofDigits 10 M + 10^M.length * c := by
    have := Nat.ofDigits_digits 10 (n/10)
    rw [hs, Nat.ofDigits_append, Nat.ofDigits_singleton] at this; exact this.symm
  have hr : rev n = c + 10 * Nat.ofDigits 10 M.reverse + 10^(M.length+1) * (n%10) := by
    unfold rev
    rw [hd, hs, List.reverse_cons, List.reverse_append, Nat.ofDigits_append]
    simp [Nat.ofDigits_cons]
  refine ⟨M.length + 1, c, ?_, by omega, ?_, ?_, ?_⟩
  · rw [hr, pow_succ, mul_assoc, mul_left_comm]; omega
  · rw [pow_succ]
    have : c * (10^M.length*10) = 10 * (10^M.length * c) := by ring
    rw [this]; omega
  · have : (c+1) * 10^(M.length+1) = 10 * (10^M.length * c) + 10 * 10^M.length := by ring
    rw [this]; omega
  · rw [hr, mul_comm (n%10)]; omega

theorem e121 (p : ℕ) (h : IsSquare (p + rev p)) (he : Even (numDigits p)) : 121 ∣ p + rev p := by
  have h1 := even99 p he
  have h2 : 11 ∣ p + rev p := by omega
  obtain ⟨x, hx⟩ := h
  rw [hx] at h2 ⊢
  have : 11 ∣ x := by rcases (Nat.Prime.dvd_mul (by norm_num)).1 h2 with h | h <;> exact h
  exact mul_dvd_mul this this

theorem m3 (p : ℕ) (hp : p.Prime) (h : IsSquare (p + rev p)) : p % 3 = 2 := by
  have h3 := mod3 p
  obtain ⟨x, hx⟩ := h
  have h1 : (x * x) % 3 = 0 ∨ (x*x) % 3 = 1 := by
    rw [Nat.mul_mod]; have := Nat.mod_lt x (show 0 < 3 by norm_num)
    interval_cases x % 3 <;> simp
  have h0 : p % 3 ≠ 0 := by
    intro h0
    have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
    subst this
    rw [rev_small 3 (by norm_num)] at hx
    have : x < 3 := by nlinarith
    interval_cases x <;> omega
  omega

theorem sq8 (x : ℕ) (h : x % 2 = 1) : (x*x) % 8 = 1 := by
  rw [Nat.mul_mod]
  have h1 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h1 with h | h | h | h <;> rw [h]

theorem sqpar (x : ℕ) (h : x % 2 = 0) : (x*x) % 4 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [show 2*k*(2*k) = 4*(k*k) by ring]; omega

theorem sq10 (x : ℕ) : (x*x) % 10 = 0 ∨ (x*x) % 10 = 1 ∨ (x*x) % 10 = 4 ∨ (x*x) % 10 = 5 ∨ (x*x) % 10 = 6 ∨ (x*x) % 10 = 9 := by
  rw [Nat.mul_mod]; have := Nat.mod_lt x (show 0 < 10 by norm_num)
  interval_cases x % 10 <;> simp

theorem digs (c q Y X : ℕ) (h1 : c < 10) (h2 : q < 10) (h3 : 0 < c) (h4 : c % 2 = 0) (h5 : q % 2 = 1) (h6 : q ≠ 5)
    (h7 : q ≤ c) (h8 : (Y + c) % 10 = q) (h9 : X = (q + c) % 10) (hX : X = 0 ∨ X = 1 ∨ X = 4 ∨ X = 5 ∨ X = 6 ∨ X = 9)
    (hY : Y = 0 ∨ Y = 1 ∨ Y = 4 ∨ Y = 5 ∨ Y = 6 ∨ Y = 9) : c = 8 ∧ (q = 3 ∨ q = 7) := by
  have h10 : c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 := by omega
  have h11 : q = 1 ∨ q = 3 ∨ q = 7 ∨ q = 9 := by omega
  rcases h10 with rfl | rfl | rfl | rfl <;> rcases h11 with rfl | rfl | rfl | rfl <;> omega

theorem sq1089 (p r y : ℕ) (e : r + y * y = p) (h : r % 99 = p % 99) : 1089 ∣ p - r := by
  have e2 : p - r = y * y := by omega
  have h99' : 99 ∣ y * y := by omega
  have d3 : 3 ∣ y := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 ((by norm_num : 3 ∣ 99).trans h99') with h | h <;> exact h
  have d11 : 11 ∣ y := by
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 11)).1 ((by norm_num : 11 ∣ 99).trans h99') with h | h <;> exact h
  have d33 : 33 ∣ y := by omega
  rw [e2]
  exact mul_dvd_mul d33 d33

/-- the endgame on last digits, kept apart from the main proof -/
theorem digs' (p r c x y : ℕ) (hx : p + r = x * x) (e : r + y * y = p) (hc : r % 10 = c) (hc0 : 0 < c)
    (b3 : c % 2 = 0) (b4 : (p % 10) % 2 = 1) (b5 : p % 10 ≠ 5) (hq : p % 10 ≤ c) : c = 8 ∧ (p % 10 = 3 ∨ p % 10 = 7) := by
  have a1 := sq10 x
  have a2 := sq10 y
  have b1 : (x*x) % 10 = (p % 10 + c) % 10 := by omega
  have b2 : ((y*y) % 10 + c) % 10 = p % 10 := by omega
  exact digs c (p % 10) ((y*y) % 10) ((x*x) % 10) (by omega) (by omega) hc0 b3 b4 b5 hq b2 b1 a1 a2

theorem rare (p : ℕ) (hp : p.Prime) (hne : rev p ≠ p) (hx : IsSquare (p + rev p))
    (hy : IsSquare |(p : ℤ) - (rev p : ℤ)|) :
      rev p < p ∧ p % 12 = 5 ∧ 4 ∣ rev p ∧
      (∃ k : ℕ, 8 * 10 ^ k ≤ p ∧ p < 9 * 10 ^ k) ∧ (p % 10 = 3 ∨ p % 10 = 7) ∧
      (Odd (numDigits p) → 1089 ∣ p - rev p) ∧ (Even (numDigits p) → 121 ∣ p + rev p) := by
  have h10 : 10 ≤ p := by by_contra h; exact hne (rev_small p (by omega))
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have hm3 := m3 p hp hx
  have h121 := e121 p hx
  obtain ⟨k, c, hc, hc0, k1, k2, k3⟩ := struct p h10
  have h99 := odd99 p
  have h5 : p % 5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y', hy⟩ := hy
  obtain ⟨y, hy⟩ : ∃ y : ℕ, |(p : ℤ) - (rev p : ℤ)| = ((y * y : ℕ) : ℤ) :=
    ⟨y'.natAbs, by rw [hy]; push_cast; exact (abs_mul_abs_self y').symm⟩
  generalize rev p = r at *
  have hlt : r < p := by
    by_contra hge
    have e : p + y * y = r := by
      rw [abs_of_nonpos (by omega)] at hy; omega
    rcases Nat.mod_two_eq_zero_or_one x with a | a <;> rcases Nat.mod_two_eq_zero_or_one y with b | b
    · have := sqpar x a; have := sqpar y b; omega
    · have := sqpar x a; have := sq8 y b; omega
    · have := sq8 x a; have := sqpar y b; omega
    · have := sq8 x a; have := sq8 y b; omega
  have e : r + y * y = p := by
    rw [abs_of_nonneg (by omega)] at hy; omega
  have hx1 : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with a | a
    · have := sqpar x a
      rcases Nat.mod_two_eq_zero_or_one y with b | b
      · have := sqpar y b; omega
      · have := sq8 y b; omega
    · exact a
  have hx8 := sq8 x hx1
  have hy1 : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with b | b
    · have := sqpar y b; omega
    · exact b
  have hy8 := sq8 y hy1
  have hq : p % 10 ≤ c := by
    have : (p % 10) * 10^k < (c+1) * 10^k := by omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hfin : c = 8 ∧ (p % 10 = 3 ∨ p % 10 = 7) :=
    digs' p r c x y hx e hc hc0 (by omega) (by omega) (by omega) hq
  clear hy
  refine ⟨hlt, by omega, by omega, ⟨k, by rw [hfin.1] at k1; exact k1, by rw [hfin.1] at k2; exact k2⟩, hfin.2, ?_, h121⟩
  exact fun ho => sq1089 p r y e (h99 ho)

theorem pal (p : ℕ) (h : IsTerm p) (hr : rev p = p) : p = 2 := by
  obtain ⟨hp, x, hx⟩ := h
  rw [hr] at hx
  rcases hp.eq_two_or_odd with h | h
  · exact h
  · rcases Nat.mod_two_eq_zero_or_one x with a | a
    · have := sqpar x a; omega
    · have := sq8 x a; omega

def r3 (n : ℕ) : ℕ := if n < 10 then n else if n < 100 then 10*(n%10) + n/10 else 100*(n%10) + 10*(n/10%10) + n/100

theorem rev3 (n : ℕ) (h : n < 1000) : rev n = r3 n := by
  unfold r3
  split_ifs with h1 h2
  · exact rev_small n h1
  · unfold rev
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega : 0 < n/10),
      show n/10/10 = 0 by omega]
    simp [Nat.ofDigits_cons]; omega
  · unfold rev
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega : 0 < n/10),
      Nat.digits_def' (by norm_num) (by omega : 0 < n/10/10), show n/10/10/10 = 0 by omega]
    simp [Nat.ofDigits_cons]; omega

def Q : List ℕ := [0, 2, 8, 29, 38, 47, 56, 65, 74, 83, 92, 110, 143, 164, 198, 242, 263, 297, 341, 362, 396, 440, 461, 495, 560, 594, 693, 792, 891, 990]

theorem Qall : (List.range 1000).all (fun p => (List.range 45).all fun k => !(Nat.beq (p + r3 p) (k*k)) || Q.contains p) = true := by
  decide +kernel

theorem small (p : ℕ) (hp : p < 1000) : IsTerm p ↔ p ∈ ({2, 29, 47, 83, 263, 461} : Finset ℕ) := by
  constructor
  · rintro ⟨h1, k, hk⟩
    rw [rev3 p hp] at hk
    have hr : r3 p < 1000 := by unfold r3; split_ifs <;> omega
    have hk45 : k < 45 := by by_contra h; push Not at h; nlinarith
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 Qall p (List.mem_range.2 hp)) k (List.mem_range.2 hk45)
    rw [hk, Nat.beq_refl] at h2
    have h3 : p ∈ Q := by simpa using h2
    unfold Q at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | (exfalso; revert h1; norm_num)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 2, by rw [rev3 _ (by norm_num)]; decide⟩
    · exact ⟨by norm_num, 11, by rw [rev3 _ (by norm_num)]; decide⟩
    · exact ⟨by norm_num, 11, by rw [rev3 _ (by norm_num)]; decide⟩
    · exact ⟨by norm_num, 11, by rw [rev3 _ (by norm_num)]; decide⟩
    · exact ⟨by norm_num, 25, by rw [rev3 _ (by norm_num)]; decide⟩
    · exact ⟨by norm_num, 25, by rw [rev3 _ (by norm_num)]; decide⟩

end PfA059799

theorem OMA.solution : type_of% @OMA.S_oeis_a059799_c2.main :=
  ⟨fun p h => ⟨PfA059799.m3 p h.1 h.2, PfA059799.e121 p h.2, PfA059799.pal p h⟩, PfA059799.rare, PfA059799.small⟩
