import OMAStatements.S_oeis_a078132_c2
import Mathlib

namespace PfA078132
open OMA.S_oeis_a078132_c2

lemma rep (k x : ℕ) : ((List.replicate k x).map (· ^ 3)).sum = k * x ^ 3 := by
  simp

lemma toPrime : ∀ l : List ℕ, (∀ x ∈ l, 1 < x) →
    ∃ m : List ℕ, (l ≠ [] → m ≠ []) ∧ (∀ x ∈ m, x.Prime) ∧ (m.map (· ^ 3)).sum = (l.map (· ^ 3)).sum := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], by simp, by simp, rfl⟩
  | cons a l ih =>
    intro h
    obtain ⟨m, _, h2, h3⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha : 1 < a := h a List.mem_cons_self
    obtain ⟨k, hk⟩ := Nat.minFac_dvd a
    have hk0 : k ≠ 0 := by rintro rfl; omega
    refine ⟨List.replicate (k^3) a.minFac ++ m, ?_, ?_, ?_⟩
    · intro _ he
      have := (List.append_eq_nil_iff.1 he).1
      have h5 := congrArg List.length this
      rw [List.length_replicate, List.length_nil] at h5
      exact hk0 (pow_eq_zero_iff (by norm_num) |>.1 h5)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; exact Nat.minFac_prime (by omega)
      · exact h2 x hx
    · rw [List.map_append, List.sum_append, rep, h3, List.map_cons, List.sum_cons]
      congr 1
      conv_rhs => rw [hk]
      ring

lemma small : ∀ l : List ℕ, (∀ x ∈ l, 1 < x) → (l.map (· ^ 3)).sum < 216 →
    ∃ a b c, (l.map (· ^ 3)).sum = 8*a+27*b+125*c := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨0,0,0,rfl⟩
  | cons x l ih =>
    intro h hs
    rw [List.map_cons, List.sum_cons] at hs ⊢
    obtain ⟨a, b, c, he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)
    have hx : 1 < x := h x List.mem_cons_self
    have hx6 : x < 6 := by
      by_contra hc
      have : 6^3 ≤ x^3 := Nat.pow_le_pow_left (by omega) 3
      omega
    rw [he]
    interval_cases x
    · exact ⟨a+1, b, c, by ring⟩
    · exact ⟨a, b+1, c, by ring⟩
    · exact ⟨a+8, b, c, by ring⟩
    · exact ⟨a, b, c+1, by ring⟩

lemma mk (n a b c : ℕ) (h : 8*a+27*b+125*c = n) (hn : n ≠ 0) : IsSumOfCubes n := by
  refine ⟨List.replicate a 2 ++ (List.replicate b 3 ++ List.replicate c 5), ?_, ?_, ?_⟩
  · intro he
    simp only [List.append_eq_nil_iff, List.replicate_eq_nil_iff] at he
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    omega
  · rw [List.map_append, List.map_append, List.sum_append, List.sum_append, rep, rep, rep]
    omega

lemma large (n : ℕ) (hn : 182 ≤ n) : IsSumOfCubes n := by
  have h : ∃ b < 8, 27*b ≤ n ∧ (n - 27*b) % 8 = 0 := by
    have h8 := Nat.mod_lt n (show 0 < 8 by norm_num)
    refine ⟨(3*(n%8))%8, Nat.mod_lt _ (by norm_num), by omega, by omega⟩
  obtain ⟨b, _, h1, h2⟩ := h
  exact mk n ((n-27*b)/8) b 0 (by omega) (by omega)

lemma table : ∀ p < 182, p.Prime → p ∉ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 61, 71, 73, 79, 101, 103, 109, 127} :
        Finset ℕ) → ∃ a < 23, ∃ b < 7, ∃ c < 2, 8*a+27*b+125*c = p := by decide +kernel

lemma cls (p : ℕ) (hp : p.Prime) : IsTerm p ↔
      p ∉ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 61, 71, 73, 79, 101, 103, 109, 127} :
        Finset ℕ) := by
  constructor
  · rintro ⟨_, l, _, h1, h2⟩ hm
    have hlt : p < 216 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    obtain ⟨a, b, c, h⟩ := small l h1 (by omega)
    rw [h2] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    clear h1 h2 hp
    rcases hm with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 |
      h3 | h3 | h3 | h3 | h3 | h3 <;> subst h3 <;> clear hlt <;>
      (rcases (show c = 0 ∨ c = 1 by omega) with h4 | h4 <;> subst h4 <;>
        first | omega | (exfalso; have hb : b < 5 := by omega
                         interval_cases b <;> omega))
  · intro hm
    refine ⟨hp, ?_⟩
    by_cases h : 182 ≤ p
    · exact large p h
    have key := table
    obtain ⟨a, _, b, _, c, _, he⟩ := key p (by omega) hp hm
    exact mk p a b c he hp.ne_zero

lemma res (p : ℕ) (hp : p.Prime) (h7 : 7 < p) :
    p^3 % 2 = 1 ∧ (p^3 % 9 = 1 ∨ p^3 % 9 = 8) ∧ (p^3 % 7 = 1 ∨ p^3 % 7 = 6) := by
  have h2 : p % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h); omega
  have h3 : p % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h); omega
  have h7' : p % 7 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp).1 (Nat.dvd_of_mod_eq_zero h); omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.pow_mod, show p % 2 = 1 by omega]
  · rw [Nat.pow_mod]
    have h9 := Nat.mod_lt p (show 0 < 9 by norm_num)
    have : p % 9 % 3 ≠ 0 := by omega
    generalize p % 9 = r at *
    interval_cases r <;> simp at this ⊢
  · rw [Nat.pow_mod]
    have h9 := Nat.mod_lt p (show 0 < 7 by norm_num)
    generalize p % 7 = r at *
    interval_cases r <;> simp at h7' ⊢

lemma s9 (P Q R S : ℕ) (a : P % 9 = 1 ∨ P % 9 = 8) (b : Q % 9 = 1 ∨ Q % 9 = 8)
    (c : R % 9 = 1 ∨ R % 9 = 8) (d : S % 9 = 1 ∨ S % 9 = 8) :
    (P + Q + R + S) % 9 ∈ ({0, 2, 4, 5, 7} : Finset ℕ) := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp [Nat.add_mod, a, b, c, d]

lemma s7 (P Q R S : ℕ) (a : P % 7 = 1 ∨ P % 7 = 6) (b : Q % 7 = 1 ∨ Q % 7 = 6)
    (c : R % 7 = 1 ∨ R % 7 = 6) (d : S % 7 = 1 ∨ S % 7 = 6) :
    (P + Q + R + S) % 7 ∈ ({0, 2, 3, 4, 5} : Finset ℕ) := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp [Nat.add_mod, a, b, c, d]

end PfA078132

theorem OMA.solution : type_of% @OMA.S_oeis_a078132_c2.main := by
  refine ⟨fun n => ⟨?_, ?_⟩, PfA078132.cls, ?_⟩
  · rintro ⟨l, h0, h1, h2⟩
    obtain ⟨m, h3, h4, h5⟩ := PfA078132.toPrime l h1
    exact ⟨m, h3 h0, h4, h5.trans h2⟩
  · rintro ⟨l, h0, h1, h2⟩
    exact ⟨l, h0, fun x hx => (h1 x hx).one_lt, h2⟩
  · intro p q r s hp hq hr hs p7 q7 r7 s7
    obtain ⟨a1, a2, a3⟩ := PfA078132.res p hp p7
    obtain ⟨b1, b2, b3⟩ := PfA078132.res q hq q7
    obtain ⟨c1, c2, c3⟩ := PfA078132.res r hr r7
    obtain ⟨d1, d2, d3⟩ := PfA078132.res s hs s7
    exact ⟨Nat.even_iff.2 (by omega), PfA078132.s9 _ _ _ _ a2 b2 c2 d2, PfA078132.s7 _ _ _ _ a3 b3 c3 d3⟩
