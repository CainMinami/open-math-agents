import OMAReductions.R_mo_268590_R2_H2_R1_H1_R1_H2_R1

/-!
Eliminate 600 < N <= 2400 by finite palindrome check over bases 2..8, and split 2400 < N
by parity of the base-b digit length, deriving (b + 1), (b + 2), (b + 3) divisibility in the even case.
-/

namespace OMA.R_mo_268590_R2_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_268590

private def digitsAux (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | k + 1, n => (n % b) :: digitsAux b k (n / b)

private lemma digitsAux_eq (b : ℕ) (hb : 2 ≤ b) :
    ∀ k n : ℕ, n < b ^ k → digitsAux b k n = Nat.digits b n
  | 0, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; simp [digitsAux]
  | k + 1, 0, _ => by simp [digitsAux]
  | k + 1, n + 1, hn => by
    simp only [digitsAux]
    rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < n + 1)]
    congr 1
    apply digitsAux_eq b hb k ((n + 1) / b)
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
    simpa [pow_succ] using hn

private def isPalB (b n : ℕ) : Bool :=
  if n % b == 0 then false
  else
    let d := digitsAux b 12 n
    d == d.reverse

private def checkRange (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n =>
    if isPalB b n && isPalB (b + 1) n && isPalB (b + 2) n then false
    else checkRange b k (n + 1)

private lemma checkRange_sound (b : ℕ) :
    ∀ k s n : ℕ, checkRange b k s = true → s ≤ n → n < s + k →
      ¬ (isPalB b n = true ∧ isPalB (b + 1) n = true ∧ isPalB (b + 2) n = true)
  | 0, _, _, _, _, _ => by omega
  | k + 1, s, n, hchk, hle, hlt => by
    unfold checkRange at hchk
    split at hchk
    · cases hchk
    · rename_i hne
      by_cases hEq : n = s
      · subst hEq
        rintro ⟨h1, h2, h3⟩
        exact hne (by simp [h1, h2, h3])
      · exact checkRange_sound b k (s + 1) n hchk (by omega) (by omega)

private lemma check_b2 : checkRange 2 1800 601 = true := by decide +kernel
private lemma check_b3 : checkRange 3 1800 601 = true := by decide +kernel
private lemma check_b4 : checkRange 4 1800 601 = true := by decide +kernel
private lemma check_b5 : checkRange 5 1800 601 = true := by decide +kernel
private lemma check_b6 : checkRange 6 1800 601 = true := by decide +kernel
private lemma check_b7 : checkRange 7 1800 601 = true := by decide +kernel
private lemma check_b8 : checkRange 8 1800 601 = true := by decide +kernel

private lemma pal_mod_ne_zero {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N)
    (hpal : (Nat.digits b N).reverse = Nat.digits b N) : N % b ≠ 0 := by
  have hne : Nat.digits b N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits b N).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero b (by omega)
  have hhead : (Nat.digits b N).head? = some (N % b) := by
    rw [Nat.digits_def' (by omega : 1 < b) hN]; rfl
  have hget : (Nat.digits b N).getLast? = some ((Nat.digits b N).getLast hne) :=
    List.getLast?_eq_getLast_of_ne_nil hne
  have hrev : (Nat.digits b N).reverse.head? = (Nat.digits b N).getLast? := List.head?_reverse
  rw [hpal, hhead, hget] at hrev
  have heq : N % b = (Nat.digits b N).getLast hne := Option.some.inj hrev
  rw [heq]; exact hlast

private lemma isPalB_of_nontriv {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) (hlt : N < b ^ 12)
    (hp : NontrivPalindrome b N) : isPalB b N = true := by
  have hmod : N % b ≠ 0 := pal_mod_ne_zero hb hN hp.2
  simp only [isPalB, beq_iff_eq, hmod, ↓reduceIte]
  rw [digitsAux_eq b hb 12 N hlt, hp.2]

private lemma odd_pow_add_one_dvd (B m : ℕ) : (B + 1 : ℤ) ∣ (B : ℤ) ^ (2 * m + 1) + 1 := by
  have h : ((B : ℤ) ^ (2 * m + 1) + 1) ≡ ((-1 : ℤ) ^ (2 * m + 1) + 1) [ZMOD (B + 1 : ℤ)] := by
    refine Int.ModEq.add_right 1 (Int.ModEq.pow (2 * m + 1) ?_)
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  have hneg : (-1 : ℤ) ^ (2 * m + 1) + 1 = 0 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hneg] at h
  exact Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq] using h)

private lemma ofDigits_append_singleton (B : ℕ) (l : List ℕ) (a : ℕ) :
    Nat.ofDigits B (l ++ [a]) = Nat.ofDigits B l + B ^ l.length * a := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ']
    ring

private lemma even_pal_list_dvd (B : ℕ) :
    ∀ n (l : List ℕ), l.length = 2 * n → l.reverse = l → (B + 1 : ℤ) ∣ ((Nat.ofDigits (α := ℕ) B l : ℕ) : ℤ)
  | 0, l, hlen, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [Nat.ofDigits]
  | n + 1, l, hlen, hrev => by
    cases l with
    | nil => simp at hlen
    | cons a t =>
      cases htr : t.reverse with
      | nil =>
        have : t = [] := List.reverse_eq_nil_iff.mp htr
        subst this; simp at hlen; omega
      | cons c mr =>
        have ht_eq : t = mr.reverse ++ [c] := by
          have := congrArg List.reverse htr
          simpa [List.reverse_cons] using this
        set m := mr.reverse
        subst ht_eq
        have hrev' : c :: m.reverse ++ [a] = a :: (m ++ [c]) := by
          simpa [List.reverse_cons, List.reverse_append] using hrev
        have hac : c = a := (List.cons.inj hrev').1
        subst hac
        have hm_rev : m.reverse = m := by
          have h1 : m.reverse ++ [c] = m ++ [c] := (List.cons.inj hrev').2
          exact List.append_inj_left' h1 rfl
        have hm_len : m.length = 2 * n := by
          simp at hlen; omega
        have hih := even_pal_list_dvd B n m hm_len hm_rev
        simp only [Nat.ofDigits, ofDigits_append_singleton, hm_len, Nat.cast_id]
        have hcast : ((c + B * (Nat.ofDigits (α := ℕ) B m + B ^ (2 * n) * c) : ℕ) : ℤ) =
            (c : ℤ) * ((B : ℤ) ^ (2 * n + 1) + 1) + (B : ℤ) * ((Nat.ofDigits (α := ℕ) B m : ℕ) : ℤ) := by
          push_cast; rw [pow_succ']; ring
        rw [hcast]
        exact dvd_add (dvd_mul_of_dvd_right (odd_pow_add_one_dvd B n) _) (dvd_mul_of_dvd_right hih _)

private lemma even_pal_dvd (B N : ℕ)
    (heven : Even (Nat.digits B N).length)
    (hpal : (Nat.digits B N).reverse = Nat.digits B N) :
    B + 1 ∣ N := by
  obtain ⟨k, hk⟩ := heven
  have h2k : (Nat.digits B N).length = 2 * k := by omega
  have hdvdZ := even_pal_list_dvd B k (Nat.digits B N) h2k hpal
  rw [Nat.ofDigits_digits] at hdvdZ
  exact_mod_cast hdvdZ

private lemma digits_len_antitone {b₁ b₂ N : ℕ} (hb₁ : 2 ≤ b₁) (hle : b₁ ≤ b₂) (hN : 0 < N) :
    (Nat.digits b₂ N).length ≤ (Nat.digits b₁ N).length := by
  rw [Nat.length_digits b₂ N (by omega) (by omega), Nat.length_digits b₁ N hb₁ (by omega)]
  exact Nat.add_le_add_right (Nat.log_anti_left (by omega) hle) 1

private lemma small_N_elim :
    ∀ N b : ℕ, 600 < N → N ≤ 2400 → 2 ≤ b →
      b < 3 * ((Nat.digits b N).length - 1) →
      ¬ (∀ i < 4, NontrivPalindrome (b + i) N) := by
  intro N b hlo hhi hb hblt hall
  have hN0 : N ≠ 0 := by omega
  have hblen : (Nat.digits b N).length = Nat.log b N + 1 := Nat.length_digits b N hb hN0
  have hb8 : b ≤ 8 := by
    by_contra hgt
    have hb9 : 9 ≤ b := by omega
    have hlt4 : N < b ^ 4 := by
      have : 9 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb9 4
      omega
    have hlog4 : Nat.log b N < 4 := Nat.log_lt_of_lt_pow hN0 hlt4
    omega
  have hp0 : isPalB b N = true :=
    isPalB_of_nontriv hb (by omega) (by
      have : 2 ^ 12 ≤ b ^ 12 := Nat.pow_le_pow_left hb 12; omega) (by simpa using hall 0 (by omega))
  have hp1 : isPalB (b + 1) N = true :=
    isPalB_of_nontriv (by omega) (by omega) (by
      have : 2 ^ 12 ≤ (b + 1) ^ 12 := Nat.pow_le_pow_left (by omega) 12; omega) (hall 1 (by omega))
  have hp2 : isPalB (b + 2) N = true :=
    isPalB_of_nontriv (by omega) (by omega) (by
      have : 2 ^ 12 ≤ (b + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12; omega) (hall 2 (by omega))
  have hchk : checkRange b 1800 601 = true := by
    interval_cases b
    · exact check_b2
    · exact check_b3
    · exact check_b4
    · exact check_b5
    · exact check_b6
    · exact check_b7
    · exact check_b8
  exact checkRange_sound b 1800 601 N hchk (by omega) (by omega) ⟨hp0, hp1, hp2⟩

/-- Odd digit length in base b with 2400 < N. -/
def H1 : Prop :=
  ∀ N b : ℕ, 2400 < N → 2 ≤ b →
    Odd (Nat.digits b N).length →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length = (Nat.digits b N).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

/-- Even digit length in base b with 2400 < N, forcing (b+1), (b+2), (b+3) divisibility. -/
def H2 : Prop :=
  ∀ N b : ℕ, 2400 < N → 2 ≤ b →
    Even (Nat.digits b N).length →
    (b + 1) ∣ N → (b + 2) ∣ N → (b + 3) ∣ N →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length = (Nat.digits b N).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 N b hlo hb hlt3 hblt heq2 hall
  by_cases hle : N ≤ 2400
  · exact small_N_elim N b hlo hle hb hblt hall
  · have hN2400 : 2400 < N := by omega
    rcases Nat.even_or_odd (Nat.digits b N).length with heven | hodd
    · have hlen1_le : (Nat.digits (b + 1) N).length ≤ (Nat.digits b N).length :=
        digits_len_antitone hb (by omega) (by omega)
      have hlen2_le : (Nat.digits (b + 2) N).length ≤ (Nat.digits (b + 1) N).length :=
        digits_len_antitone (by omega) (by omega) (by omega)
      have heq1 : (Nat.digits (b + 1) N).length = (Nat.digits b N).length := by omega
      have hd1 : b + 1 ∣ N := even_pal_dvd b N heven (by simpa using (hall 0 (by omega)).2)
      have hd2 : b + 2 ∣ N := even_pal_dvd (b + 1) N (heq1 ▸ heven) (hall 1 (by omega)).2
      have hd3 : b + 3 ∣ N := even_pal_dvd (b + 2) N (heq2 ▸ heven) (hall 2 (by omega)).2
      exact h2 N b hN2400 hb heven hd1 hd2 hd3 hlt3 hblt heq2 hall
    · exact h1 N b hN2400 hb hodd hlt3 hblt heq2 hall


end OMA.R_mo_268590_R2_H2_R1_H1_R1_H2_R1_H2_R1
