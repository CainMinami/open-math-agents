import OMAStatements.S_oeis_a109864_c2
import Mathlib


namespace A109864
open OMA.S_oeis_a109864_c2

lemma last (d n p : ℕ) (hd : d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9]) (h1 : BeginsWith d n)
    (h2 : IsPal p) (h3 : BeginsWith n p) : p % 10 = d := by
  have h := h1.trans h3
  rw [h2] at h
  have e : (Nat.digits 10 d).reverse = [d] := by
    fin_cases hd <;> simp
  rw [e] at h
  obtain ⟨t, ht⟩ := h
  have : p = Nat.ofDigits 10 (Nat.digits 10 p) := (Nat.ofDigits_digits 10 p).symm
  rw [this, ← ht]
  simp only [List.singleton_append, Nat.ofDigits_cons]
  fin_cases hd <;> simp [Nat.add_mul_mod_self_left]

lemma one (q n : ℕ) (hq : q = 2 ∨ q = 5) (hn : 1 ≤ n) (h : BeginsWith n q) : n = q := by
  have e : (Nat.digits 10 q).reverse = [q] := by rcases hq with rfl | rfl <;> simp
  rw [BeginsWith, e] at h
  have h0 : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have h1 : (Nat.digits 10 n).reverse = [q] := by
    refine h.eq_of_length (le_antisymm h.length_le ?_)
    have := List.length_pos_iff.2 h0
    rw [List.length_reverse, List.length_singleton]; exact this
  have h2 : Nat.digits 10 n = [q] := by
    have := congrArg List.reverse h1
    simpa using this
  rw [← Nat.ofDigits_digits 10 n, h2]; simp

lemma zero (n : ℕ) (hn : 1 ≤ n) (h2 : n ≠ 2) (h5 : n ≠ 5)
    (h : BeginsWith 2 n ∨ BeginsWith 4 n ∨ BeginsWith 5 n ∨ BeginsWith 6 n ∨ BeginsWith 8 n) :
    a n = 0 := by
  have : {p : ℕ | p.Prime ∧ IsPal p ∧ BeginsWith n p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hpal, hb⟩
    have h25 : p = 2 ∨ p = 5 := by
      have : p % 2 = 0 ∨ p % 5 = 0 := by
        rcases h with h | h | h | h | h <;>
        · have := last _ n p (by simp) h hpal hb
          omega
      rcases this with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have := one p n h25 hn hb
    omega
  rw [a, this, Nat.sInf_empty]

lemma mem (n : ℕ) (h : a n ≠ 0) : (a n).Prime ∧ IsPal (a n) ∧ BeginsWith n (a n) := by
  refine Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ IsPal p ∧ BeginsWith n p}) ?_
  by_contra hc
  rw [Set.not_nonempty_iff_eq_empty] at hc
  exact h (by rw [a, hc, Nat.sInf_empty])

lemma odd (n : ℕ) (h : a n ≠ 0) (h11 : a n ≠ 11) : Odd (Nat.digits 10 (a n)).length := by
  obtain ⟨hp, hpal, _⟩ := mem n h
  by_contra hc
  have := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal) (Nat.not_odd_iff_even.1 hc)
  exact h11 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this).symm

lemma iff (n : ℕ) : a n ≠ 0 ↔ ∃ p : ℕ, p.Prime ∧ IsPal p ∧ BeginsWith n p := by
  refine ⟨fun h => ⟨_, mem n h⟩, fun ⟨p, hp⟩ h => ?_⟩
  rcases Nat.sInf_eq_zero.1 h with h | h
  · exact Nat.not_prime_zero h.1
  · have : p ∈ (∅ : Set ℕ) := h ▸ hp
    exact this

instance (n m : ℕ) : Decidable (BeginsWith n m) := by unfold BeginsWith; infer_instance
instance (n : ℕ) : Decidable (IsPal n) := by unfold IsPal; infer_instance

lemma val (n v : ℕ) (h0 : v.Prime) (h : decide (IsPal v ∧ BeginsWith n v) = true)
    (h' : (List.range v).all (fun p => !(decide (IsPal p ∧ BeginsWith n p) && decide (2 ≤ p) &&
      (List.range p).all (fun d => decide (d < 2) || p % d != 0))) = true) : a n = v := by
  have h := of_decide_eq_true h
  refine le_antisymm (Nat.sInf_le ⟨h0, h⟩) ?_
  by_contra hc
  obtain ⟨hp, h1, h2⟩ : (a n).Prime ∧ IsPal (a n) ∧ BeginsWith n (a n) :=
    Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ IsPal p ∧ BeginsWith n p}) ⟨v, h0, h⟩
  have h3 := (List.all_eq_true.1 h') _ (List.mem_range.2 (not_le.1 hc))
  have h4 : (List.range (a n)).all (fun d => decide (d < 2) || (a n) % d != 0) = true := by
    rw [List.all_eq_true]
    intro d hd
    have hd := List.mem_range.1 hd
    by_cases h5 : d < 2
    · simp [h5]
    · have h6 : ¬ a n % d = 0 := fun h => by
        rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h) with h | h
        · omega
        · exact absurd h hd.ne
      simp [h6]
  rw [h4, decide_eq_true ⟨h1, h2⟩, decide_eq_true hp.two_le] at h3
  exact absurd h3 (by decide)

lemma vals : a 1 = 11 ∧ a 2 = 2 ∧ a 3 = 3 ∧ a 5 = 5 ∧ a 7 = 7 ∧ a 9 = 919 ∧ a 10 = 101 :=
  ⟨val _ _ (by norm_num) (by decide +kernel) (by decide +kernel),
    val _ _ (by norm_num) (by decide +kernel) (by decide +kernel),
    val _ _ (by norm_num) (by decide +kernel) (by decide +kernel),
    val _ _ (by norm_num) (by decide +kernel) (by decide +kernel),
    val _ _ (by norm_num) (by decide +kernel) (by decide +kernel),
    val _ _ (by norm_num) (by decide +kernel) (by decide +kernel),
    val _ _ (by norm_num) (by decide +kernel) (by decide +kernel)⟩
end A109864

theorem OMA.solution : type_of% @OMA.S_oeis_a109864_c2.main :=
  ⟨A109864.zero, A109864.iff, A109864.odd, A109864.vals⟩
