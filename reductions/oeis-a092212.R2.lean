import OMAStatements.S_oeis_a092212

-- Reduction oeis-a092212.R2 of A092212: a(n) = smallest non-palindromic k such that the base-2 Reverse and Add! trajectory of k is palindrome-free and joins the trajector
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a092212_R2

/-!
Binary reverse-and-add, OEIS A092212 (Klaus Brockhaus).

Write F for the step. Consider a palindrome F²(y) with a nonpalindromic
positive starting value y. The main digit lemma, triple_preimage, forces
F²(y) = 3p for a palindrome p of exactly the width of y. Thus y and p
are different words with the same two-step image. We track only these
collisions. Five consecutive visits spaced two steps apart are impossible
by the leading-bit obstruction from R1.

We also settle every positive all-ones start M = 2^n - 1. For n at least four,
the sixth iterate is 3(2^3+1)M. At later even steps the same form
3(2^i+1)M persists. Either i increases or n increases at the boundary
i = n-1. Neither phase contains a palindrome. In particular the start
1 reaches 255 in ten steps and has no palindrome from step 16 on.

The remaining two graphs have vertices p with both p and 3p palindromic.
Each vertex has at most one successor, found by a first return from 3p.
H1 concerns returns without an extra carry in the final addition. H2
concerns consecutive returns with that carry, stopping when the other
kind intervenes. A decreasing natural number on each graph suffices.
The last palindrome time plus one gives such numbers if the conjecture
holds, as verified by ranks_of_tails.

The enumeration of true representatives, the short-run obstruction,
and the extraction of a least candidate use Cameron-Lyons's R1. We
use no unproved hypothesis from R1 or experimentally listed seed.
-/

open OMA.S_oeis_a092212 Nat

/-- For a collision (p,y), the odd word y maps first to a word one
bit wider. Here the sum at the second step still fits that width.
Only the first subsequent collision of this kind gives an edge. -/
def H1 : Prop :=
  let hit := fun p y : ℕ => 0 < p ∧ IsBaseTwoPalindrome p ∧ IsBaseTwoPalindrome (3*p) ∧
    (∀ n : ℕ, p+1 ≠ 2^n ∧ 3*p+1 ≠ 2^n) ∧
    ¬ IsBaseTwoPalindrome y ∧ (digits 2 p).length = (digits 2 y).length ∧
    reverseAddBaseTwo^[2] y = 3*p
  let E := fun p y : ℕ => hit p y ∧ 3*p < 2^((digits 2 p).length + 1)
  ∃ rank : ℕ → ℕ, ∀ p y r i : ℕ, E p y →
    E r (reverseAddBaseTwo^[i] (3*p)) →
    (∀ j < i, ∀ v, ¬ E v (reverseAddBaseTwo^[j] (3*p))) → rank r < rank p

/-- Here the second sum gains another bit. An edge requires the
next collision of either kind to gain this bit as well. -/
def H2 : Prop :=
  let hit := fun p y : ℕ => 0 < p ∧ IsBaseTwoPalindrome p ∧ IsBaseTwoPalindrome (3*p) ∧
    (∀ n : ℕ, p+1 ≠ 2^n ∧ 3*p+1 ≠ 2^n) ∧
    ¬ IsBaseTwoPalindrome y ∧ (digits 2 p).length = (digits 2 y).length ∧
    reverseAddBaseTwo^[2] y = 3*p
  let E := fun p y : ℕ => hit p y ∧ 2^((digits 2 p).length + 1) ≤ 3*p
  ∃ rank : ℕ → ℕ, ∀ p y r i : ℕ, E p y →
    E r (reverseAddBaseTwo^[i] (3*p)) →
    (∀ j < i, ∀ v, ¬ hit v (reverseAddBaseTwo^[j] (3*p))) → rank r < rank p

-- Source: reductions/oeis-a092212.R1.lean, https://lefttosolve.com/r/114915
-- Credit: @Cameron-Lyons
-- The following lemmas through term_spec are the unconditional
-- enumeration argument from R1, along with the two-step formula for palindromes.

lemma ones_value (k : ℕ) :
    ofDigits 2 (List.replicate k 1) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, ofDigits_cons, pow_succ, ← ih]
    ring

lemma doubles {x : ℕ} (pal : IsBaseTwoPalindrome x) : reverseAddBaseTwo x = x+x := by
  unfold reverseAddBaseTwo reverseBaseTwo
  unfold IsBaseTwoPalindrome at pal
  rw [← pal, ofDigits_digits]

lemma step_word (l : List ℕ) (hl : ∀ i ∈ l, i < 2)
    (hlast : ∀ h, l.getLast h ≠ 0) (x y : ℕ)
    (hx : ofDigits 2 l = x) (hy : ofDigits 2 l.reverse = y) : reverseAddBaseTwo x = x + y := by
  rw [reverseAddBaseTwo, reverseBaseTwo, ← hx, digits_ofDigits 2 (by decide) l hl hlast, hy]

lemma padded_value (d x : ℕ) : ofDigits 2 (digitsAppend 2 d x) = x := by
  rw [digitsAppend, ofDigits_append_replicate_zero, ofDigits_digits]

/-- In most significant bit first order, the word is 10, k ones, d bits
encoding a, and k zeros. The leading zero bits of the middle block matter. -/
lemma step_low (d a k q : ℕ) (ha : a < 2^d) (hq : q+1 = 2^k) :
    let x := (a + 2^d * (3*q+2))*(q+1)
    reverseAddBaseTwo x = x + (1 + 4*(q + (q+1)*ofDigits 2 (digitsAppend 2 d a).reverse)) := by
  have ones : ofDigits 2 (List.replicate k 1) = q :=
    Nat.add_right_cancel ((ones_value k).trans hq.symm)
  have len := length_digitsAppend (b := 2) (by decide) d ha
  apply step_word (((List.replicate k 0 ++ digitsAppend 2 d a) ++
    List.replicate k 1) ++ [0,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    by_cases hm : i ∈ digitsAppend 2 d a
    · exact lt_of_mem_digitsAppend (b := 2) (n := a) (by decide) d i hm
    · simp only [hm, or_false] at hi
      omega
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  · simp only [ofDigits_append, List.length_append, List.length_replicate, len,
      ofDigits_replicate_zero, padded_value, ones, ofDigits_cons, ofDigits_nil, pow_add, ← hq]
    ring
  · simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_reverse, List.length_replicate, len, ones,
      ofDigits_replicate_zero, ← hq]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      ofDigits_cons, ofDigits_nil, List.length_cons, List.length_nil]
    ring

/-- The other phase is 11, k zeros, e bits encoding b, k ones, 01. -/
lemma step_high (e b k q : ℕ) (hb : b < 2^e) (hq : q+1 = 2^k) :
    let y := 1+4*(q+(q+1)*(b+2^e*(q+1)*3))
    reverseAddBaseTwo y = y + (3+4*(q+1)*(ofDigits 2 (digitsAppend 2 e b).reverse + 2^e*(3*q+2))) := by
  have ones : ofDigits 2 (List.replicate k 1) = q :=
    Nat.add_right_cancel ((ones_value k).trans hq.symm)
  have len := length_digitsAppend (b := 2) (by decide) e hb
  apply step_word (((([1,0] ++ List.replicate k 1) ++ digitsAppend 2 e b) ++
    List.replicate k 0) ++ [1,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    by_cases hm : i ∈ digitsAppend 2 e b
    · exact lt_of_mem_digitsAppend (b := 2) (n := b) (by decide) e i hm
    · simp only [hm, or_false] at hi
      omega
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  · simp only [ofDigits_append, List.length_append, List.length_replicate, len,
      ofDigits_replicate_zero, padded_value, ones, ofDigits_cons, ofDigits_nil, pow_add, ← hq,
      List.length_cons, List.length_nil]
    ring
  · simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_reverse, List.length_replicate, len, ones,
      ofDigits_replicate_zero, ← hq]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      ofDigits_cons, ofDigits_nil, List.length_cons, List.length_nil]
    ring

/-- Two reverse-and-add steps can be certified by two identities between
fixed-width middle blocks, independently of the run length k. The first
step crosses a threshold which does not depend on the middle block. -/
lemma two_steps (f a b c k q : ℕ) (ha : a < 2^(f+2)) (hb : b < 2^f)
    (hab : a + 4 * ofDigits 2 (digitsAppend 2 (f+2) a).reverse = 2^(f+2) + 4*b)
    (hbc : c = 2^(f+2) + 4*(b + ofDigits 2 (digitsAppend 2 f b).reverse + 1))
    (hc : c < 2^(f+3)) (hq : q+1 = 2^k) :
    let x := (a + 2^(f+2) * (3*q+2))*(q+1)
    reverseAddBaseTwo^[2] x = (c + 2^(f+3)*(3*q+2))*(q+1) ∧
    3*2^(f+2)*(q+1)^2 ≤ reverseAddBaseTwo x ∧
    ¬ IsBaseTwoPalindrome x ∧ ¬ IsBaseTwoPalindrome (reverseAddBaseTwo x) := by
  dsimp only
  have h : reverseAddBaseTwo ((a + 2^(f+2) * (3*q+2))*(q+1)) =
      1+4*(q+(q+1)*(b+2^f*(q+1)*3)) := by
    rw [step_low _ _ k q ha hq]
    rw [pow_add] at hab ⊢
    linear_combination (q+1)*hab
  let x := (a + 2^(f+2) * (3*q+2))*(q+1)
  have eq : reverseAddBaseTwo (reverseAddBaseTwo x) = (c + 2^(f+3)*(3*q+2))*(q+1) := by
    unfold x
    rw [h, step_high _ _ k q hb hq, hbc, pow_add, pow_add]
    ring
  have cross : 3*2^(f+2)*(q+1)^2 ≤ reverseAddBaseTwo x := by
    unfold x
    rw [h, pow_add]
    nlinarith [Nat.zero_le (b*(q+1))]
  refine ⟨eq, cross, ?_, ?_⟩
  · intro pal
    rw [doubles pal] at h
    omega
  · intro pal
    rw [doubles pal] at eq
    have lt := Nat.mul_lt_mul_of_pos_right
      (Nat.add_lt_add_right hc (2^(f+3)*(3*q+2))) (Nat.succ_pos q)
    have rhs : (2^(f+3) + 2^(f+3)*(3*q+2))*(q+1) =
        2*(3*2^(f+2)*(q+1)^2) := by
      rw [pow_succ 2 (f+2)]
      ring
    rw [rhs, ← eq, ← two_mul] at lt
    exact (not_lt_of_ge (Nat.mul_le_mul_left 2 cross)) lt

/-- After four steps both runs have grown by one bit, and the
same two block certificates apply again. -/
lemma four_steps (f a b c e k q : ℕ) (hq : q+1 = 2^k)
    (h : a < 2^(f+2) ∧ b < 2^f ∧
      a + 4 * ofDigits 2 (digitsAppend 2 (f+2) a).reverse = 2^(f+2) + 4*b ∧
      c = 2^(f+2) + 4*(b + ofDigits 2 (digitsAppend 2 f b).reverse + 1) ∧
      c < 2^(f+3) ∧ e < 2^(f+1) ∧
      c + 4 * ofDigits 2 (digitsAppend 2 (f+3) c).reverse = 2^(f+3) + 4*e ∧
      2*2^(f+2)+2*a = 2^(f+3) + 4*(e + ofDigits 2 (digitsAppend 2 (f+1) e).reverse + 1)) :
    let x := (a + 2^(f+2) * (3*q+2))*(q+1)
    reverseAddBaseTwo^[4] x = (a + 2^(f+2)*(3*(2*q+1)+2))*((2*q+1)+1) ∧
    3*2^(f+2)*(q+1)^2 ≤ reverseAddBaseTwo x ∧
    ∀ j < 4, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[j] x) := by
  rcases h with ⟨ha,hb,hab,hbc,hc,he,hce,hea⟩
  obtain ⟨u, hu, p0, p1⟩ := two_steps f a b c k q ha hb hab hbc hc hq
  have hnext : 2*2^(f+2)+2*a < 2^(f+4) := by
    rw [show f+4 = f+2+2 by omega, pow_add 2 (f+2)]
    omega
  obtain ⟨v, _, p2, p3⟩ :=
    two_steps (f+1) c e (2*2^(f+2)+2*a) k q hc he hce hea hnext hq
  refine ⟨?_, hu, ?_⟩
  · change reverseAddBaseTwo^[2] (reverseAddBaseTwo^[2] _) = _
    rw [u]
    refine v.trans ?_
    simp only [pow_add]
    ring
  · intro j hj
    rw [← u] at p2 p3
    interval_cases j
    · exact p0
    · exact p1
    · exact p2
    · exact p3

/-- The two middle blocks are m copies of 100 and 110, respectively.
Lists of digits below are little-endian. -/
lemma repetitions (m : ℕ) :
    ∃ r : ℕ, 2^(3*m) = 7*r+1 ∧ ∃ u v : List ℕ,
      u.length = 3*m ∧ (∀ i ∈ u, i < 2) ∧
      ofDigits 2 u = 4*r ∧ ofDigits 2 u.reverse = r ∧
      v.length = 3*m ∧ (∀ i ∈ v, i < 2) ∧
      ofDigits 2 v = 6*r ∧ ofDigits 2 v.reverse = 3*r := by
  induction m with
  | zero => exact ⟨0, by decide, [], [], by simp⟩
  | succ m ih =>
    obtain ⟨r, hr, u, v, hu, hbu, h1, h2, hv, hbv, h3, h4⟩ := ih
    refine ⟨8*r+1, ?_, [0,0,1] ++ u, [0,1,1] ++ v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ, pow_add, hr]
      ring
    · simp only [List.length_append, List.length_cons, List.length_nil, hu]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, h1]
      norm_num [ofDigits_cons]
      ring
    · rw [List.reverse_append, ofDigits_append, h2, List.length_reverse, hu, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.length_append, List.length_cons, List.length_nil, hv]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, h3]
      norm_num [ofDigits_cons]
      ring
    · rw [List.reverse_append, ofDigits_append, h4, List.length_reverse, hv, hr]
      norm_num [ofDigits_cons]
      ring

lemma fixed_word (w : List ℕ) {d x y : ℕ}
    (len : w.length = d) (valid : ∀ i ∈ w, i < 2)
    (lo : ofDigits 2 w = x) (hi : ofDigits 2 w.reverse = y) :
    x < 2^d ∧ ofDigits 2 (digitsAppend 2 d x).reverse = y := by
  rw [← lo]
  refine ⟨mapsTo_ofDigits (b := 2) (by decide) d ⟨len, valid⟩, ?_⟩
  rw [(setInvOn_digitsAppend_ofDigits (b := 2) (by decide) d).1
    (show w ∈ {L : List ℕ | L.length = d ∧ ∀ x ∈ L, x < 2} from ⟨len, valid⟩)]
  exact hi

/-- In most significant digit order, the four middle blocks are
(100)^(m+1)0100, 000(110)^m10, 101(110)^m01100, and 1000(100)^m00. -/
lemma family_rule (m : ℕ) :
    ∃ r : ℕ, 2^(3*m) = 7*r+1 ∧
    ∀ k q : ℕ, q+1 = 2^k →
      let x := ((68+512*r) + 2^(3*m+7)*(3*q+2))*(q+1)
      reverseAddBaseTwo^[4] x =
        ((68+512*r) + 2^(3*m+7)*(3*(2*q+1)+2))*((2*q+1)+1) ∧
      3*2^(3*m+7)*(q+1)^2 ≤ reverseAddBaseTwo x ∧
      ∀ j < 4, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[j] x) := by
  obtain ⟨r, hr, u, v, hu, hbu, h1, h2, hv, hbv, h3, h4⟩ := repetitions m
  have ha : 68+512*r < 2^(3*m+7) ∧
      ofDigits 2 (digitsAppend 2 (3*m+7) (68+512*r)).reverse = 17+120*r := by
    apply fixed_word ([0,0,1,0] ++ (u ++ [0,0,1]))
    · simp [hu, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h1, hu, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h2, hu, pow_add, hr]
      norm_num [ofDigits_cons]
      ring
  have hb : 2+24*r < 2^(3*m+5) ∧
      ofDigits 2 (digitsAppend 2 (3*m+5) (2+24*r)).reverse = 8+80*r := by
    apply fixed_word ([0,1] ++ (v ++ [0,0,0]))
    · simp [hv, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h3, hv, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h4, hv, pow_add, hr]
      norm_num [ofDigits_cons]
      ring
  have hc : 172+1312*r < 2^(3*m+8) ∧
      ofDigits 2 (digitsAppend 2 (3*m+8) (172+1312*r)).reverse = 53+360*r := by
    apply fixed_word ([0,0,1,1,0] ++ (v ++ [1,0,1]))
    · simp [hv, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h3, hv, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h4, hv, pow_add, hr]
      norm_num [ofDigits_cons]
      ring
  have he : 32+240*r < 2^(3*m+6) ∧
      ofDigits 2 (digitsAppend 2 (3*m+6) (32+240*r)).reverse = 1+16*r := by
    apply fixed_word ([0,0] ++ (u ++ [0,0,0,1]))
    · simp [hu, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h1, hu, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h2, hu, pow_add, hr]
      norm_num [ofDigits_cons]
  refine ⟨r, hr, ?_⟩
  intro k q hq
  apply four_steps (3*m+5) (68+512*r) (2+24*r) (172+1312*r) (32+240*r) k q hq
  refine ⟨ha.1,hb.1,?_,?_,hc.1,he.1,?_,?_⟩
  all_goals
    simp only [show 3*m+5+2 = 3*m+7 by omega, show 3*m+5+3 = 3*m+8 by omega,
      show 3*m+5+1 = 3*m+6 by omega, ha.2,hb.2,hc.2,he.2, pow_add, hr]
    ring

/-- For each n the deficit at the crossing of 3·2^(2(k+3n)+7) has
exactly k+2 trailing zeros, for every k. This separates the orbits
without assuming any particular order of their initial values. -/
lemma family (n : ℕ) :
    ∃ s : ℕ, 0 < s ∧ (∀ i, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] s)) ∧
    ∀ k : ℕ, ∃ w : ℕ,
      reverseAddBaseTwo^[4*k] s + (2*w+1)*2^(k+2) = 3*2^(2*(k+3*n)+7) ∧
      reverseAddBaseTwo^[4*k] s < 3*2^(2*(k+3*n)+7) ∧
      3*2^(2*(k+3*n)+7) ≤ reverseAddBaseTwo (reverseAddBaseTwo^[4*k] s) := by
  obtain ⟨r, hr, rule⟩ := family_rule (2*n)
  let s := 2*2^(3*(2*n)+7) + (68+512*r)
  have run (k q : ℕ) (hq : q+1 = 2^k) :
      reverseAddBaseTwo^[4*k] s = ((68+512*r) + 2^(3*(2*n)+7)*(3*q+2))*(q+1) := by
    induction k generalizing q with
    | zero =>
      have hzero : q = 0 := by rw [pow_zero] at hq; omega
      rw [hzero, mul_zero, Function.iterate_zero_apply]
      unfold s
      ring
    | succ k ih =>
      obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q'+1 = 2^k :=
        ⟨2^k-1, Nat.sub_add_cancel (show 0 < 2^k by positivity)⟩
      have hnext : q = 2*q'+1 := by rw [pow_succ, ← hq'] at hq; omega
      rw [show 4*(k+1) = 4+4*k by omega, Function.iterate_add_apply, ih q' hq', hnext]
      exact (rule k q' hq').1
  refine ⟨s, by unfold s; positivity, ?_, ?_⟩
  · intro i
    obtain ⟨q,hq⟩ : ∃ q : ℕ, q+1 = 2^(i/4) :=
      ⟨2^(i/4)-1, Nat.sub_add_cancel (show 0 < 2^(i/4) by positivity)⟩
    have h := (rule (i/4) q hq).2.2 (i%4) (by omega)
    rw [← run (i/4) q hq, ← Function.iterate_add_apply, Nat.mod_add_div] at h
    exact h
  intro k
  obtain ⟨q,hq⟩ : ∃ q : ℕ, q+1 = 2^k :=
    ⟨2^k-1, Nat.sub_add_cancel (show 0 < 2^k by positivity)⟩
  have hscale : 2^(2*(k+3*n)+7) = 2^(3*(2*n)+7)*(q+1)^2 := by
    rw [hq, ← pow_mul, ← pow_add]
    congr 1
    omega
  refine ⟨7+48*r, ?_⟩
  rw [run k q hq, hscale, ← mul_assoc 3 (2^(3*(2*n)+7)) ((q+1)^2)]
  refine ⟨?_, ?_, (rule k q hq).2.1⟩
  · rw [pow_add 2 k 2, ← hq, pow_add 2 (3*(2*n)) 7, hr]
    ring
  · rw [pow_add 2 (3*(2*n)) 7, hr]
    nlinarith [Nat.zero_le (r*q)]

/-- Once trajectories meet, the whole subsequent tail is shared. -/
lemma shared {s t i j : ℕ} (hit : reverseAddBaseTwo^[i] s = reverseAddBaseTwo^[j] t) {u : ℕ} (hu : i ≤ u) :
    reverseAddBaseTwo^[u] s = reverseAddBaseTwo^[(u-i)+j] t := by
  have h := congrArg (reverseAddBaseTwo^[u-i]) hit
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hu,
    ← Function.iterate_add_apply] at h

/-- On a single orbit there is at most one step crossing a given threshold. -/
lemma unique_crossing (s M i j : ℕ) (hi : reverseAddBaseTwo^[i] s < M) (hi' : M ≤ reverseAddBaseTwo (reverseAddBaseTwo^[i] s))
    (hj : reverseAddBaseTwo^[j] s < M) (hj' : M ≤ reverseAddBaseTwo (reverseAddBaseTwo^[j] s)) : i = j := by
  have mono : Monotone (fun n : ℕ => reverseAddBaseTwo^[n] s) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact Nat.le_add_right _ _
  rw [← Function.iterate_succ_apply' reverseAddBaseTwo] at hi' hj'
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (hj.not_ge (hi'.trans (mono hij))).elim
  · exact hij
  · exact (hi.not_ge (hj'.trans (mono hij))).elim

lemma odd_part {a b k l : ℕ} (eq : (2*a+1)*2^k = (2*b+1)*2^l) : k = l := by
  have aux {c d i j : ℕ} (lt : i < j)
      (h : (2*c+1)*2^i = (2*d+1)*2^j) : False := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le lt
    have hmul : (2*c+1)*2^i = ((2*d+1)*2^z*2)*2^i := by
      rw [h, hz, pow_add, pow_succ]
      ring
    have hh := Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    omega
  exact le_antisymm (le_of_not_gt fun t => aux t eq.symm) (le_of_not_gt fun t => aux t eq)

lemma join_self (x : ℕ) : BaseTwoTrajectoriesJoin x x := ⟨0, 0, rfl⟩

lemma join_symm {x y : ℕ} (h : BaseTwoTrajectoriesJoin x y) : BaseTwoTrajectoriesJoin y x := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

lemma join_trans {x y z : ℕ} (h : BaseTwoTrajectoriesJoin x y)
    (g : BaseTwoTrajectoriesJoin y z) : BaseTwoTrajectoriesJoin x z := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨k, l, g⟩ := g
  refine ⟨k+i, j+l, ?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply,
    add_comm k j, Function.iterate_add_apply, g, Function.iterate_add_apply]

lemma representative {s : ℕ} (hs : 0 < s) :
    ∃ x, IsA092210Term x ∧ BaseTwoTrajectoriesJoin x s := by
  classical
  let P := fun x => 0 < x ∧ BaseTwoTrajectoriesJoin x s
  have h : ∃ x, P x := ⟨s, hs, join_self s⟩
  obtain ⟨pos, hit⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ⟨pos, ?_⟩, hit⟩
  intro m hm hlt join
  exact Nat.find_min h hlt ⟨hm, join_trans join hit⟩

lemma least_candidate {n : ℕ} (existsK : ∃ k, IsA092212Candidate n k) :
    ∃! k, IsA092212Candidate n k ∧ ∀ j, IsA092212Candidate n j → k ≤ j := by
  classical
  refine ⟨Nat.find existsK, ⟨Nat.find_spec existsK, ?_⟩, ?_⟩
  · exact fun _ hj => Nat.find_min' existsK hj
  · exact fun _ hj => le_antisymm (hj.2 _ (Nat.find_spec existsK)) (Nat.find_min' existsK hj.1)

/-- Infinitely many different classes have a palindrome-free orbit. -/
lemma good_classes :
    {x : ℕ | IsA092210Term x ∧ ∃ s, (∀ i, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] s)) ∧
      BaseTwoTrajectoriesJoin s x}.Infinite := by
  choose s hs pal cross using family
  choose f hf joins using fun n => representative (hs n)
  have inj : Function.Injective f := by
    intro n m hnm
    have hit : BaseTwoTrajectoriesJoin (s n) (s m) := by
      have h := join_symm (joins n)
      rw [hnm] at h
      exact join_trans h (joins m)
    obtain ⟨i,j,hit⟩ := hit
    let k := i+3*m
    let l := i+3*n
    obtain ⟨u, eu, lu, ru⟩ := cross n k
    obtain ⟨v, ev, lv, rv⟩ := cross m l
    have sameScale : l+3*m = k+3*n := by omega
    rw [sameScale] at ev lv rv
    have share := shared hit (show i ≤ 4*k by omega)
    rw [share] at eu lu ru
    have align := unique_crossing (s m) _ (4*k-i+j) (4*l) lu ru lv rv
    rw [align] at eu
    have := odd_part (Nat.add_left_cancel (eu.trans ev.symm))
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨hf n, s n, pal n, join_symm (joins n)⟩

/-- Thus the enumeration of true minimal seeds never runs out. -/
lemma infinitely_many_classes : (Set.ofPred IsA092210Term).Infinite :=
  good_classes.mono fun _ hx => hx.1

lemma term_spec {n : ℕ} (hn : 0 < n) : IsA092210Term (A092210Term n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Nat.nth_mem_of_infinite infinitely_many_classes k

lemma tripled {x : ℕ} (hx : 0 < x) (pal : IsBaseTwoPalindrome x) :
    reverseAddBaseTwo^[2] x = 3*x := by
  change reverseAddBaseTwo (reverseAddBaseTwo x) = _
  rw [doubles pal, ← two_mul]
  unfold reverseAddBaseTwo reverseBaseTwo
  rw [digits_base_mul (by decide) hx, ofDigits_reverse_cons]
  unfold IsBaseTwoPalindrome at pal
  rw [← pal, ofDigits_digits]
  ring

-- Source: reductions/oeis-a092212.R1.lean, https://lefttosolve.com/r/114915
-- Credit: @Cameron-Lyons
-- The leading-bit obstruction to five consecutive two-step visits.

/-- A palindrome with at least three digits has leading three bits
determined by its residue modulo eight, with zeros kept in the block. -/
lemma leading_three {x : ℕ} (hx : 4 ≤ x) (pal : IsBaseTwoPalindrome x) :
    let c := ofDigits 2 (digitsAppend 2 3 (x%8)).reverse
    4 ≤ c ∧ ∃ k : ℕ, c*2^k ≤ x ∧ x < (c+1)*2^k := by
  let u := (digits 2 x).take 3
  let v := (digits 2 x).drop 3
  have hd : 2 < (digits 2 x).length := (lt_digits_length_iff (by decide) x).mpr hx
  have hu : u.length = 3 := by simp [u]; exact hd
  have huv : u ++ v = digits 2 x := List.take_append_drop _ _
  have bu : ∀ a ∈ u, a < 2 :=
    fun _ h => digits_lt_base (by decide) (List.mem_of_mem_take h)
  have bv : ∀ a ∈ v.reverse, a < 2 :=
    fun _ h => digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_reverse.mp h))
  have low : ofDigits 2 u = x%8 := by
    have hlo : ofDigits 2 u < 2^3 := mapsTo_ofDigits (by decide) 3 ⟨hu,bu⟩
    have eq : ofDigits 2 (u ++ v) = x := by rw [huv, ofDigits_digits]
    rw [ofDigits_append, hu] at eq
    omega
  have ueq : digitsAppend 2 3 (x%8) = u := by
    rw [← low]
    exact (setInvOn_digitsAppend_ofDigits (by decide) 3).1 ⟨hu,bu⟩
  have val : ofDigits 2 (u ++ v).reverse = x := by
    unfold IsBaseTwoPalindrome at pal
    rw [huv, ← pal, ofDigits_digits]
  rw [List.reverse_append, ofDigits_append, List.length_reverse, mul_comm] at val
  have lt := ofDigits_lt_base_pow_length (by decide : 1 < 2) bv
  rw [List.length_reverse] at lt
  have lo : 2^(v.length+2) ≤ x := by
    apply (lt_digits_length_iff (by decide) x).mp
    rw [← huv, List.length_append, hu]
    omega
  dsimp only
  rw [ueq]
  have hi : x < (ofDigits 2 u.reverse+1)*2^v.length := by
    rw [add_mul, one_mul]
    omega
  refine ⟨?_, v.length, by omega, hi⟩
  by_contra! h
  rw [pow_add, mul_comm] at lo
  have : (ofDigits 2 u.reverse+1)*2^v.length ≤ 2^2*2^v.length :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Multiplication by 81 leaves the bottom three bits fixed but cannot
leave the top three bits fixed. -/
lemma no_eighty_one {x : ℕ} (hx : 0 < x) (p : IsBaseTwoPalindrome x) :
    ¬ IsBaseTwoPalindrome (81*x) := by
  by_cases small : x < 4
  · interval_cases x <;> unfold IsBaseTwoPalindrome <;> decide
  intro p'
  obtain ⟨hc,k,lk,rk⟩ := leading_three (show 4 ≤ x by omega) p
  obtain ⟨_,l,ll,rl⟩ := leading_three (show 4 ≤ 81*x by omega) p'
  rw [show 81*x%8 = x%8 by omega] at ll rl
  let c := ofDigits 2 (digitsAppend 2 3 (x%8)).reverse
  by_cases h : l ≤ k+6
  · have c1 : 64*(c+1) ≤ 81*c := by unfold c; omega
    apply (not_lt_of_ge (Nat.mul_le_mul_left 81 lk))
    calc
      81*x < (c+1)*2^l := rl
      _ ≤ (c+1)*2^(k+6) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
      _ = 64*(c+1)*2^k := by rw [pow_add]; ring
      _ ≤ 81*c*2^k := Nat.mul_le_mul_right _ c1
      _ = _ := by rw [mul_assoc]
  · have c2 : 81*(c+1) ≤ 128*c := by unfold c; omega
    apply (not_lt_of_ge ll)
    calc
      81*x < 81*((c+1)*2^k) := Nat.mul_lt_mul_of_pos_left rk (by decide)
      _ = 81*(c+1)*2^k := by rw [mul_assoc]
      _ ≤ 128*c*2^k := Nat.mul_le_mul_right _ c2
      _ = c*2^(k+7) := by rw [pow_add]; ring
      _ ≤ c*2^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma pos_iter {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < reverseAddBaseTwo^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

lemma peel_bit {t a x U X o n : ℕ} (ht : t < 3) (ha : a < 2) (hx : x < 2)
    (h : t + 2*U + a = x + 2*X + 2^(n+1)*o) :
    ∃ b : ℕ, b < 2 ∧ t + a = x + 2*b ∧ U + b = X + 2^n*o := by
  rw [pow_succ, mul_right_comm] at h
  exact ⟨(t+a)/2, by omega⟩

lemma peel_top {t b x U X n : ℕ} (hU : U < 2*2^n-1) (hX : X < 2^n)
    (h : U + 2^n*t = X + 2^n*x + 2^(n+1)*b) :
    ∃ a : ℕ, a < 2 ∧ t + a = x + 2*b ∧ U = X + 2^n*a := by
  rw [pow_succ, mul_assoc, add_assoc X, ← mul_add] at h
  have h₁ : t ≤ x + 2*b := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left (2^n) (show x+2*b+1 ≤ t from hh)
    rw [mul_add, mul_one] at hh'
    omega
  have h₂ : x + 2*b ≤ t + 1 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left (2^n) (show t+2 ≤ x+2*b from hh)
    rw [mul_add] at hh'
    omega
  rcases (show t = x + 2*b ∨ t+1 = x + 2*b by omega) with hh|hh
  · exact ⟨0, by rw [hh] at h; simp; omega⟩
  · rw [← hh, mul_add, mul_one] at h
    exact ⟨1, by simp; omega⟩

lemma top_cols {s t l : List ℕ} {i j k n b : ℕ}
    (hs : ∀ a ∈ s, a < 2) (ht : ∀ a ∈ t, a < 2) (hl : ∀ a ∈ l, a < 2)
    (ls : s.length = n) (lt : t.length = n) (ll : l.length = n)
    (h : ofDigits 2 (i::s).reverse + ofDigits 2 (j::t).reverse =
      ofDigits 2 (k::l).reverse + 2^(n+1)*b) :
    ∃ a : ℕ, a < 2 ∧ i+j+a = k + 2*b ∧
      ofDigits 2 s.reverse + ofDigits 2 t.reverse = ofDigits 2 l.reverse + 2^n*a := by
  have bound (u : List ℕ) (hu : ∀ a ∈ u, a < 2) (len : u.length = n) :
      ofDigits 2 u.reverse < 2^n := by
    have e := ofDigits_lt_base_pow_length (by decide : 1 < 2)
      (l := u.reverse) (fun i hi => hu i (List.mem_reverse.mp hi))
    rwa [List.length_reverse, len] at e
  simp only [ofDigits_reverse_cons, ls, lt, ll] at h
  apply peel_top
  · have := bound s hs ls
    have := bound t ht lt
    omega
  · exact bound l hl ll
  · rw [mul_add]
    omega

lemma bit_cols {s t l : List ℕ} {i j k n a o : ℕ}
    (hi : i < 2) (hj : j < 2) (hk : k < 2) (ha : a < 2)
    (h : ofDigits 2 (i::s) + ofDigits 2 (j::t) + a = ofDigits 2 (k::l) + 2^(n+1)*o) :
    ∃ b : ℕ, b < 2 ∧ i+j+a = k + 2*b ∧
      ofDigits 2 s + ofDigits 2 t + b = ofDigits 2 l + 2^n*o := by
  simp only [ofDigits_cons] at h
  apply peel_bit (by omega) ha hk
  omega

lemma take_digit {n : ℕ} {u : List ℕ} (len : u.length = n+1) (vu : ∀ i ∈ u, i < 2) :
    ∃ i s, u = i::s ∧ i < 2 ∧ s.length = n ∧ ∀ j ∈ s, j < 2 := by
  cases u with
  | nil => simp at len
  | cons i s =>
    exact ⟨i, s, rfl, vu i (by simp), Nat.succ.inj len, fun j hj => vu j (by simp [hj])⟩

lemma add_no_carry {s t q : List ℕ} {i j k n : ℕ}
    (hs : ∀ a ∈ s, a < 2) (ht : ∀ a ∈ t, a < 2) (hq : ∀ a ∈ q, a < 2)
    (ls : s.length = n) (lt : t.length = n) (lq : q.length = n)
    (low : ofDigits 2 (i::s) + ofDigits 2 (j::t) = ofDigits 2 (k::q))
    (high : ofDigits 2 (i::s).reverse + ofDigits 2 (j::t).reverse = ofDigits 2 (k::q).reverse) :
    i+j = k ∧ ofDigits 2 s + ofDigits 2 t = ofDigits 2 q ∧
    ofDigits 2 s.reverse + ofDigits 2 t.reverse = ofDigits 2 q.reverse := by
  obtain ⟨a, ha, eq, rest⟩ := top_cols (b := 0) (i:=i) (j:=j) (k:=k)
    hs ht hq ls lt lq (by simpa using high)
  simp only [ofDigits_cons] at low
  have : a = 0 := by omega
  rw [this, mul_zero, add_zero] at rest
  exact ⟨by omega, by omega, rest⟩

lemma extend_pair {s t v : List ℕ} {i j p q n : ℕ} (ls : s.length = n+1)
    (lt : t.length = n+1) (lv : v.length = n) (col : i+j = p+q)
    (e : ofDigits 2 s + ofDigits 2 t = q + 3 * ofDigits 2 v)
    (f : ofDigits 2 s.reverse + ofDigits 2 t.reverse = 2^n*q + 3 * ofDigits 2 v.reverse) :
    ofDigits 2 (i::s) + ofDigits 2 (j::t) = p + 3 * ofDigits 2 (q::v) ∧
    ofDigits 2 (i::s).reverse + ofDigits 2 (j::t).reverse =
      2^(n+1)*p + 3 * ofDigits 2 (q::v).reverse := by
  constructor
  · simp only [ofDigits_cons]
    omega
  · simp only [ofDigits_reverse_cons, ls, lt, lv, pow_succ]
    linear_combination f + 2 * 2^n * col

/-- If a sum and the reflected sum agree with opposite readings of a
word one place longer, their raw column sums are sums of consecutive
bits. The invariant r+p=c+d links the exposed bit and both carries. -/
lemma overflow_cols (n : ℕ) (s t l : List ℕ) (r p c d : ℕ)
    (ls : s.length = n+1) (lt : t.length = n+1) (ll : l.length = n+1)
    (vs : ∀ i ∈ s, i < 2) (vt : ∀ i ∈ t, i < 2) (vl : ∀ i ∈ l, i < 2)
    (hr : r < 2) (hp : p < 2) (hc : c < 2) (hd : d < 2)
    (state : r+p = c+d)
    (low : ofDigits 2 s + ofDigits 2 t + c = ofDigits 2 (r::l))
    (high : ofDigits 2 s.reverse + ofDigits 2 t.reverse = ofDigits 2 l.reverse + 2^(n+1)*d) :
    ∃ v : List ℕ, v.length = n ∧ (∀ i ∈ v, i < 2) ∧
      ofDigits 2 s + ofDigits 2 t = p + 3 * ofDigits 2 v ∧
      ofDigits 2 s.reverse + ofDigits 2 t.reverse = 2^n*p + 3 * ofDigits 2 v.reverse := by
  induction n generalizing s t l r p c d with
  | zero =>
    obtain ⟨i,s,rfl,hi,ls,_⟩ := take_digit ls vs
    obtain ⟨j,t,rfl,hj,lt,_⟩ := take_digit lt vt
    obtain ⟨k,l,rfl,hk,ll,_⟩ := take_digit ll vl
    simp only [List.length_eq_zero_iff] at ls lt ll
    subst s t l
    refine ⟨[], by simp, by simp, ?_⟩
    simp [ofDigits_cons] at low high ⊢
    omega
  | succ n ih =>
    obtain ⟨i,s,rfl,hi,ls',vs'⟩ := take_digit ls vs
    obtain ⟨j,t,rfl,hj,lt',vt'⟩ := take_digit lt vt
    obtain ⟨k,l,rfl,hk,ll',vl'⟩ := take_digit ll vl
    obtain ⟨D,hD,eqD,restD⟩ := top_cols vs' vt' vl' ls' lt' ll' high
    simp only [ofDigits_cons] at low
    have col : i+j = p+d := by omega
    have next : ofDigits 2 s + ofDigits 2 t + p = ofDigits 2 (k::l) := by
      rw [ofDigits_cons]
      omega
    obtain ⟨v,lv,vv,e,f⟩ := ih s t l k d p D ls' lt' ll' vs' vt' vl' hk hd hp hD
      (by omega) next restD
    refine ⟨d::v, by simp [lv], by simp only [List.forall_mem_cons]; exact ⟨hd,vv⟩, ?_⟩
    exact extend_pair ls' lt' lv col e f

/- In the equal-width case the final addition is carry-free. The
first addition is read in both directions, one place apart. A putative
carry mismatch would force the next p above one, excluded by induction. -/
set_option maxHeartbeats 800000 in
lemma same_cols (n : ℕ) (u v s t l : List ℕ) (h p a b : ℕ)
    (lu : u.length = n) (lv : v.length = n) (ls : s.length = n+1)
    (lt : t.length = n) (ll : l.length = n+1)
    (vu : ∀ i ∈ u, i < 2) (vv : ∀ i ∈ v, i < 2)
    (vs : ∀ i ∈ s, i < 2) (vt : ∀ i ∈ t, i < 2) (vl : ∀ i ∈ l, i < 2)
    (hh : h < 2) (ha : a < 2) (hb : b < 2) (state : h+a = b+p)
    (first : ofDigits 2 u + ofDigits 2 v + a = ofDigits 2 s)
    (back : ofDigits 2 u.reverse + ofDigits 2 v.reverse = ofDigits 2 t.reverse + 2^n*b)
    (low : ofDigits 2 s + ofDigits 2 (h::t) = ofDigits 2 l)
    (high : ofDigits 2 s.reverse + ofDigits 2 (h::t).reverse = ofDigits 2 l.reverse) :
    p < 2 ∧ ∃ w : List ℕ, w.length = n ∧ (∀ i ∈ w, i < 2) ∧
      ofDigits 2 s + ofDigits 2 (h::t) = p + 3 * ofDigits 2 w ∧
      ofDigits 2 s.reverse + ofDigits 2 (h::t).reverse = 2^n*p + 3 * ofDigits 2 w.reverse := by
  induction n generalizing u v s t l h p a b with
  | zero =>
    obtain ⟨i,s,rfl,hi,ls',_⟩ := take_digit ls vs
    obtain ⟨k,l,rfl,hk,ll',_⟩ := take_digit ll vl
    simp only [List.length_eq_zero_iff] at lu lv lt ls' ll'
    subst u v t s l
    simp [ofDigits_cons] at first back low
    refine ⟨by omega, [], by simp, by simp, ?_⟩
    simp [ofDigits_cons]
    omega
  | succ n ih =>
    obtain ⟨i,u,rfl,hi,lu',vu'⟩ := take_digit lu vu
    obtain ⟨j,v,rfl,hj,lv',vv'⟩ := take_digit lv vv
    obtain ⟨z,s,rfl,hz,ls',vs'⟩ := take_digit ls vs
    obtain ⟨H,t,rfl,hH,lt',vt'⟩ := take_digit lt vt
    obtain ⟨k,l,rfl,hk,ll',vl'⟩ := take_digit ll vl
    obtain ⟨B,hB,eqB,restB⟩ := top_cols vu' vv' vt' lu' lv' lt' back
    obtain ⟨A,hA,eqA,restA⟩ := bit_cols (n:=n) (s:=u) (t:=v) (l:=s) (o:=0)
      hi hj hz ha (by simpa using first)
    simp only [mul_zero, add_zero] at restA
    obtain ⟨eq,lo,up⟩ := add_no_carry vs' vt vl' ls' lt ll' low high
    let P := H+A-B
    have st : H+A = B+P := by unfold P; omega
    obtain ⟨hP,w,lw,vw,e,f⟩ := ih u v s t l H P A B lu' lv' ls' lt' ll'
      vu' vv' vs' vt' vl' hH hA hB st restA restB lo up
    have col : z+h = p+P := by omega
    refine ⟨by omega, P::w, by simp [lw], by simp only [List.forall_mem_cons]; exact ⟨hP,vw⟩, ?_⟩
    exact extend_pair ls' lt lw col e f

lemma high_bit {x : ℕ} (hx : 0 < x) :
    ∃ t : List ℕ, (digits 2 x).reverse = 1 :: t := by
  obtain ⟨i,t,h⟩ := List.exists_cons_of_ne_nil (show (digits 2 x).reverse ≠ [] by
    simpa using (digits_ne_nil_iff_ne_zero (b:=2)).2 hx.ne')
  have hi : i < 2 := digits_lt_base (by decide)
    (show i ∈ digits 2 x from List.mem_reverse.mp (by rw [h]; simp))
  have e : digits 2 x = (i::t).reverse := by simp [← h]
  have ne := getLast_digit_ne_zero 2 hx.ne'
  simp only [e, List.getLast_reverse, List.head_cons] at ne
  exact ⟨t, by rwa [show 1 = i by omega]⟩

lemma pal_from_cols {n x : ℕ} {w : List ℕ}
    (lw : w.length = n) (vw : ∀ i ∈ w, i < 2)
    (hx : x % 2 = 1) (e : x = 3 * ofDigits 2 w)
    (f : x = 3 * ofDigits 2 w.reverse) :
    ∃ p, 0 < p ∧ IsBaseTwoPalindrome p ∧ x = 3*p ∧ (digits 2 p).length = n := by
  have eq : ofDigits 2 w = ofDigits 2 w.reverse := by omega
  have pal : w = w.reverse := by
    have inv := (setInvOn_digitsAppend_ofDigits (b := 2) (by decide) n).1
    have l : digitsAppend 2 n (ofDigits 2 w) = w := inv ⟨lw, vw⟩
    have r : digitsAppend 2 n (ofDigits 2 w.reverse) = w.reverse :=
      inv ⟨by simp [lw], fun i hi => vw i (List.mem_reverse.mp hi)⟩
    rw [eq] at l
    exact l.symm.trans r
  have last : ∀ h, w.getLast h ≠ 0 := by
    intro h
    obtain ⟨i,t,ht⟩ := List.exists_cons_of_ne_nil h
    have hp : (i::t).reverse = i::t := by rw [← ht, ← pal]
    subst w
    have hh : (i::t).getLast h = i := by
      have he := List.getLast_reverse (l := i :: t) (by simp)
      simp only [hp, List.head_cons] at he
      exact he
    rw [hh]
    intro hi
    rw [hi,ofDigits_cons] at e
    omega
  have hw := digits_ofDigits 2 (by decide) w vw last
  exact ⟨ofDigits 2 w, by omega, by unfold IsBaseTwoPalindrome; rw [hw]; exact pal,
    e, by rwa [hw]⟩

lemma rev_odd {x : ℕ} (hx : 0 < x) : reverseBaseTwo x % 2 = 1 := by
  obtain ⟨t,ht⟩ := high_bit hx
  rw [reverseBaseTwo, ht, ofDigits_cons]
  omega

lemma pal_odd {x : ℕ} (hx : 0 < x) (pal : IsBaseTwoPalindrome x) : x % 2 = 1 := by
  have h := rev_odd hx
  unfold reverseBaseTwo at h
  unfold IsBaseTwoPalindrome at pal
  rwa [← pal, ofDigits_digits] at h

lemma rev_small (x : ℕ) : reverseBaseTwo x < 2^(digits 2 x).length := by
  have h := ofDigits_lt_base_pow_length (by decide : 1 < 2) (l := (digits 2 x).reverse)
    (fun _ hi => digits_lt_base (by decide) (List.mem_reverse.mp hi))
  rwa [List.length_reverse] at h

lemma add_width {y : ℕ} (hy : y % 2 = 1) :
    (digits 2 (reverseAddBaseTwo y)).length = (digits 2 y).length + 1 := by
  have yp : 0 < y := by omega
  obtain ⟨a,b⟩ : ∃ a, digits 2 y = 1::a := ⟨_, by rw [digits_def' (by decide) yp,hy]⟩
  have zl : reverseBaseTwo y = ofDigits 2 a.reverse + 2^a.length := by
    rw [reverseBaseTwo,b,ofDigits_reverse_cons,mul_one]
  have hi := (digits_length_le_iff (b:=2) (by decide) y).mp (le_refl _)
  have hr := rev_small y
  have lo := (lt_digits_length_iff (b:=2) (by decide) y (k:=a.length)).mp (by simp [b])
  refine le_antisymm ((digits_length_le_iff (b:=2) (by decide) _).mpr ?_)
    ((lt_digits_length_iff (b:=2) (by decide) _).mpr ?_)
  · rw [reverseAddBaseTwo,pow_succ]
    omega
  · rw [b,List.length_cons,pow_succ,reverseAddBaseTwo]
    omega

lemma between_widths {x : ℕ} (_hx : 0 < x) :
    (digits 2 (reverseAddBaseTwo x)).length = (digits 2 x).length ∨
    (digits 2 (reverseAddBaseTwo x)).length = (digits 2 x).length + 1 := by
  have hi := (digits_length_le_iff (b:=2) (by decide) x).mp (le_refl _)
  have hr := rev_small x
  have upper : (digits 2 (reverseAddBaseTwo x)).length ≤ (digits 2 x).length+1 :=
    (digits_length_le_iff (b:=2) (by decide) _).mpr (by rw [pow_succ,reverseAddBaseTwo]; omega)
  have lower : (digits 2 x).length ≤ (digits 2 (reverseAddBaseTwo x)).length := by
    apply (digits_length_le_iff (b:=2) (by decide) x).mpr
    have l := (digits_length_le_iff (b:=2) (by decide) (reverseAddBaseTwo x)).mp (le_refl _)
    unfold reverseAddBaseTwo at *
    omega
  omega

/- Every binary palindrome reached in two steps from an odd number
is a triple of a binary palindrome, even if the starting number is not
one. The two width cases use different carry identities. -/
set_option maxHeartbeats 800000 in
lemma triple_preimage {y : ℕ} (hy : y % 2 = 1)
    (pal : IsBaseTwoPalindrome (reverseAddBaseTwo^[2] y)) :
    ∃ p, 0 < p ∧ IsBaseTwoPalindrome p ∧ reverseAddBaseTwo^[2] y = 3*p ∧
      (digits 2 p).length = (digits 2 y).length := by
  let u := digits 2 y
  let n := u.length
  let z := reverseAddBaseTwo y
  let s := digits 2 z
  let x := reverseAddBaseTwo z
  let l := digits 2 x
  have hz : 0 < z := by unfold z reverseAddBaseTwo; omega
  have hx : 0 < x := by unfold x reverseAddBaseTwo; omega
  have px : x % 2 = 1 := pal_odd hx pal
  have ps : l = l.reverse := pal
  have vs : ∀ i ∈ s, i < 2 := fun _ h => digits_lt_base (by decide) h
  have vu : ∀ i ∈ u, i < 2 := fun _ h => digits_lt_base (by decide) h
  have vl : ∀ i ∈ l, i < 2 := fun _ h => digits_lt_base (by decide) h
  have ls : s.length = n+1 := add_width hy
  have es : ofDigits 2 s + ofDigits 2 s.reverse = x := by
    unfold s
    rw [ofDigits_digits]
    rfl
  have er : ofDigits 2 s.reverse + ofDigits 2 s.reverse.reverse = x := by
    rw [List.reverse_reverse,add_comm,es]
  have el : ofDigits 2 l = x := ofDigits_digits _ _
  have el' : ofDigits 2 l.reverse = x := by rw [← ps,el]
  have vr : ∀ i ∈ s.reverse, i < 2 := fun i h => vs i (List.mem_reverse.mp h)
  rcases between_widths hz with h | h
  · have ll : l.length = n+1 := h.trans ls
    obtain ⟨t,ht⟩ := high_bit hz
    change s.reverse = 1::t at ht
    have lt : t.length = n := by
      have he := congrArg List.length ht
      simp only [List.length_reverse,List.length_cons,ls] at he
      omega
    have eu : ofDigits 2 u + ofDigits 2 u.reverse + 0 = ofDigits 2 s := by
      unfold u s
      rw [add_zero,ofDigits_digits,ofDigits_digits]
      rfl
    have eb : ofDigits 2 u.reverse + ofDigits 2 u.reverse.reverse = ofDigits 2 t.reverse + 2^n*1 := by
      rw [List.reverse_reverse, add_comm, ← add_zero (ofDigits 2 u + _), eu]
      have e := congrArg List.reverse ht
      rw [List.reverse_reverse] at e
      rw [e, ofDigits_reverse_cons,lt]
    rw [ht] at es er vr
    obtain ⟨_,w,lw,vw,e,f⟩ := same_cols n u u.reverse s t l 1 0 0 1 rfl
      (by simp [n]) ls lt ll vu (fun i hi => vu i (List.mem_reverse.mp hi)) vs
      (fun i hi => vr i (by simp [hi])) vl (by decide) (by decide) (by decide) rfl eu eb
      (es.trans el.symm) (by rw [ht]; exact er.trans el'.symm)
    rw [es,zero_add] at e
    rw [ht,er,mul_zero,zero_add] at f
    exact pal_from_cols lw vw px e f
  · have ll : l.length = n+1+1 := by rw [show l.length = s.length + 1 from h,ls]
    obtain ⟨r,t,ht,hr,lt,vt⟩ := take_digit ll vl
    have low : ofDigits 2 s + ofDigits 2 s.reverse + 0 = ofDigits 2 (r::t) := by
      rw [← ht,add_zero,es,el]
    have up : ofDigits 2 s.reverse + ofDigits 2 s.reverse.reverse =
        ofDigits 2 t.reverse + 2^(n+1)*r := by
      rw [er, ← el', ht,ofDigits_reverse_cons,lt]
    obtain ⟨w,lw,vw,e,f⟩ := overflow_cols n s s.reverse t r 0 0 r ls
      (by simp [ls]) lt vs vr vt hr (by decide) (by decide) hr (by omega) low up
    rw [es,zero_add] at e
    rw [er,mul_zero,zero_add] at f
    exact pal_from_cols lw vw px e f

lemma pre_odd {y : ℕ} (hy : 0 < y) (h : IsBaseTwoPalindrome (reverseAddBaseTwo^[2] y)) :
    y % 2 = 1 := by
  have h' : 0 < reverseAddBaseTwo y := by unfold reverseAddBaseTwo; omega
  have h'' : 0 < reverseAddBaseTwo (reverseAddBaseTwo y) := by unfold reverseAddBaseTwo; omega
  have a := pal_odd h'' h
  have b := rev_odd h'
  have c := rev_odd hy
  unfold reverseAddBaseTwo at a b
  omega

/-- Reading fixed blocks from Cameron-Lyons's R1, adapted here
to compute the reversal itself as well as a step. -/
lemma read_word (l : List ℕ) (hl : ∀ i ∈ l, i < 2)
    (hlast : ∀ h, l.getLast h ≠ 0) (x y : ℕ)
    (hx : ofDigits 2 l = x) (hy : ofDigits 2 l.reverse = y) : reverseBaseTwo x = y := by
  rw [reverseBaseTwo, ← hx, digits_ofDigits 2 (by decide) l hl hlast, hy]

lemma shift_rev {x : ℕ} (hx : 0 < x) (k : ℕ) :
    reverseBaseTwo (2^k*x) = reverseBaseTwo x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', mul_assoc]
    refine Eq.trans ?_ ih
    rw [reverseBaseTwo, digits_base_mul (by decide) (by positivity), ofDigits_reverse_cons,
      mul_zero, add_zero]
    rfl

lemma rev_m3 (j a : ℕ)
    (ha : 2^j = a+1) :
    reverseBaseTwo (3*(4*a+3)) = 3*(4*a+3) := by
  have va := Nat.add_right_cancel ((ones_value j).trans ha)
  apply read_word ([1,0] ++ List.replicate j 1 ++ [0,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    grind (splits := 20)
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  all_goals
    simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_append, List.length_replicate,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, ofDigits_nil,
      ofDigits_cons, List.length_cons, List.length_nil, pow_add, ha, va]
    ring

lemma rev_m9 (j a : ℕ)
    (ha : 2^j = a+1) :
    reverseBaseTwo (9*(16*a+15)) = 15*(16*a+15) := by
  have va := Nat.add_right_cancel ((ones_value j).trans ha)
  apply read_word ([1,1,1,0] ++ List.replicate j 1 ++ [0,0,0,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    grind (splits := 20)
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  all_goals
    simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_append, List.length_replicate,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, ofDigits_nil,
      ofDigits_cons, List.length_cons, List.length_nil, pow_add, ha, va]
    ring

lemma rev_inner (j k a b : ℕ)
    (ha : 2^j = a+1) (hb : 2^k = b+1) :
    reverseBaseTwo (3*(4*a+5)*(16*a*b+16*a+16*b+15)) = 3*(4*a+3)*(16*a*b+16*a+16*b+15) := by
  have va := Nat.add_right_cancel ((ones_value j).trans ha)
  have vb := Nat.add_right_cancel ((ones_value k).trans hb)
  apply read_word ([1,0] ++ List.replicate j 1 ++ [0,0] ++ List.replicate k 1 ++ [0,1] ++ List.replicate j 0 ++ [1,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    grind (splits := 20)
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  all_goals
    simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_append, List.length_replicate, ofDigits_replicate_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, ofDigits_nil,
      ofDigits_cons, List.length_cons, List.length_nil, pow_add, ha, va, hb, vb]
    ring

lemma rev_border (j a : ℕ)
    (ha : 2^j = a+1) :
    reverseBaseTwo (3*(4*a+5)*(8*a+7)) = 96*a^2+168*a+75 := by
  have va := Nat.add_right_cancel ((ones_value j).trans ha)
  apply read_word ([1,0] ++ List.replicate j 1 ++ [0] ++ [1,0] ++ List.replicate j 0 ++ [1,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    grind (splits := 20)
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  all_goals
    simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_append, List.length_replicate, ofDigits_replicate_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, ofDigits_nil,
      ofDigits_cons, List.length_cons, List.length_nil, pow_add, ha, va]
    ring

lemma three_mersenne {n M : ℕ} (hn : 2 ≤ n) (hm : M+1=2^n) :
    reverseBaseTwo (3*M) = 3*M := by
  obtain ⟨j,hj⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 2^j = a+1 := ⟨2^j-1, (Nat.sub_add_cancel (by positivity : 0 < _)).symm⟩
  rw [hj,pow_add,ha] at hm
  rw [show M = 4*a+3 by omega]
  exact rev_m3 j a ha

lemma nine_mersenne {n M : ℕ} (hn : 4 ≤ n) (hm : M+1=2^n) :
    reverseBaseTwo (9*M) = 15*M := by
  obtain ⟨j,hj⟩ : ∃ j, n = j+4 := ⟨n-4, by omega⟩
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 2^j = a+1 := ⟨2^j-1, (Nat.sub_add_cancel (by positivity : 0 < _)).symm⟩
  rw [hj,pow_add,ha] at hm
  rw [show M = 16*a+15 by omega]
  exact rev_m9 j a ha

set_option maxHeartbeats 600000 in
lemma grow_run {n i M : ℕ} (hn : 4 ≤ n) (hi : 3 ≤ i) (hin : i < n) (hm : M+1 = 2^n) :
    let x := 3*(2^i+1)*M
    ¬ IsBaseTwoPalindrome x ∧ ¬ IsBaseTwoPalindrome (reverseAddBaseTwo x) ∧
    ∃ n' i' M' : ℕ, 4 ≤ n' ∧ 3 ≤ i' ∧ i' < n' ∧ M'+1 = 2^n' ∧
      reverseAddBaseTwo^[2] x = 3*(2^i'+1)*M' := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 2^j = a+1 := ⟨2^j-1, (Nat.sub_add_cancel (by positivity : 0 < _)).symm⟩
  have pa : 2^(j+2) = 4*a+4 := by rw [pow_add,ha]; ring
  dsimp only
  have step : ∃ n' i' M' : ℕ, 4 ≤ n' ∧ 3 ≤ i' ∧ i' < n' ∧ M'+1 = 2^n' ∧
      reverseAddBaseTwo (3*(2^(j+2)+1)*M) = 2^i'*(3*M') ∧
      2^i'*(3*M') < 2*(3*(2^(j+2)+1)*M) := by
    by_cases edge : n = j+3
    · have hm' : M=8*a+7 := by rw [edge,pow_add,ha] at hm; omega
      refine ⟨n+1,j+2,2*M+1,by omega,hi,by omega,by rw [pow_succ, ← hm]; ring, ?_, ?_⟩
      · rw [reverseAddBaseTwo,pa,hm',rev_border j a ha]
        ring
      · rw [pa,hm']
        nlinarith
    · obtain ⟨k,rfl⟩ : ∃ k, n=j+k+4 := ⟨n-j-4, by omega⟩
      obtain ⟨b,hb⟩ : ∃ b : ℕ, 2^k = b+1 := ⟨2^k-1, (Nat.sub_add_cancel (by positivity : 0 < _)).symm⟩
      have hm' : M=16*a*b+16*a+16*b+15 := by
        suffices M+1 = (16*a*b+16*a+16*b+15)+1 from Nat.add_right_cancel this
        rw [hm,pow_add,pow_add,ha,hb]
        ring
      refine ⟨j+k+4,j+2+1,M,hn,by omega,by omega,hm,?_,?_⟩
      · rw [reverseAddBaseTwo,pow_succ 2 (j+2),pa,hm',rev_inner j k a b ha hb]
        ring
      · rw [pow_succ 2 (j+2)]
        have : 0 < M := by omega
        nlinarith
  obtain ⟨n',i',M',hn',hi',hin',hm',hs,lt⟩ := step
  have pos : 0 < M' := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn'
    omega
  refine ⟨?_,?_,n',i',M',hn',hi',hin',hm',?_⟩
  · intro pal
    rw [doubles pal] at hs
    omega
  · rw [hs]
    intro pal
    have hp := pal_odd (by positivity) pal
    obtain ⟨d,hd⟩ : ∃ d, i'=d+1 := ⟨i'-1,by omega⟩
    rw [hd,_root_.pow_succ',mul_assoc] at hp
    omega
  · rw [show reverseAddBaseTwo^[2] (3*(2^(j+2)+1)*M) =
          reverseAddBaseTwo (reverseAddBaseTwo (3*(2^(j+2)+1)*M)) by rfl,
        hs,reverseAddBaseTwo,shift_rev (by positivity),three_mersenne (by omega) hm']
    ring

lemma stable_run (u n i M : ℕ) (hn : 4 ≤ n) (hi : 3 ≤ i) (hin : i < n) (hm : M+1=2^n) :
    ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[u] (3*(2^i+1)*M)) := by
  induction u using Nat.strong_induction_on generalizing n i M with
  | h u ih =>
    obtain ⟨h0,h1,n',i',M',hn',hi',hin',hm',hs⟩ := grow_run hn hi hin hm
    match u with
    | 0 => exact h0
    | 1 => exact h1
    | u+2 =>
      rw [Function.iterate_add_apply,hs]
      exact ih u (by omega) n' i' M' hn' hi' hin' hm'

lemma mersenne_tail {n M : ℕ} (hn : 4 ≤ n) (hm : M+1 = 2^n) (pal : IsBaseTwoPalindrome M)
    (u : ℕ) : ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[u+6] M) := by
  have pos : 0 < M := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have first : reverseAddBaseTwo^[2] M = 3*M := tripled pos pal
  have third : reverseAddBaseTwo (3*M) = 2^1*(3*M) := by
    rw [reverseAddBaseTwo, three_mersenne (by omega) hm]; ring
  have fourth : reverseAddBaseTwo (2^1*(3*M)) = 9*M := by
    rw [reverseAddBaseTwo, shift_rev (by positivity), three_mersenne (by omega) hm]; ring
  have fifth : reverseAddBaseTwo (9*M) = 2^3*(3*M) := by
    rw [reverseAddBaseTwo, nine_mersenne hn hm]; ring
  have sixth : reverseAddBaseTwo (2^3*(3*M)) = 3*(2^3+1)*M := by
    rw [reverseAddBaseTwo, shift_rev (by positivity), three_mersenne (by omega) hm]; ring
  rw [Function.iterate_add_apply]
  change ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[u] (reverseAddBaseTwo (reverseAddBaseTwo
    (reverseAddBaseTwo (reverseAddBaseTwo (reverseAddBaseTwo^[2] M))))))
  rw [first,third,fourth,fifth,sixth]
  exact stable_run u n 3 M hn (by decide) hn hm

set_option maxRecDepth 4000 in
lemma first_class (u : ℕ) : ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[u+16] 1) := by
  have h : reverseAddBaseTwo^[10] 1 = 255 := by decide +kernel
  rw [show u+16 = u+6+10 by omega, Function.iterate_add_apply, h]
  exact mersenne_tail (n:=8) (by decide) (by decide) (by unfold IsBaseTwoPalindrome; decide) u

lemma all_ones_stop {M n : ℕ} (hp : 0 < M) (hm : M+1 = 2^n) (pal : IsBaseTwoPalindrome M) :
    ∃ B : ℕ, ∀ i ≥ B, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] M) := by
  by_cases hn : 4 ≤ n
  · refine ⟨6, fun i hi => ?_⟩
    simpa only [Nat.sub_add_cancel hi] using mersenne_tail hn hm pal (i-6)
  have small : n ≤ 3 := by omega
  interval_cases n
  · norm_num at hm; omega
  · norm_num at hm
    rw [show M = 1 by omega]
    refine ⟨16, fun i hi => ?_⟩
    simpa only [Nat.sub_add_cancel hi] using first_class (i-16)
  · norm_num at hm
    rw [show M = 3 by omega]
    refine ⟨14, fun i hi => ?_⟩
    have he : reverseAddBaseTwo^[2] 1 = 3 := by decide +kernel
    rw [← he, ← Function.iterate_add_apply]
    rw [show i+2=i-14+16 by omega]
    exact first_class _
  · norm_num at hm
    rw [show M = 7 by omega]
    refine ⟨10, fun i hi => ?_⟩
    have he : reverseAddBaseTwo^[4] 7 = 63 := by decide +kernel
    rw [show i = (i-10+6)+4 by omega, Function.iterate_add_apply,he]
    exact mersenne_tail (n:=6) (by decide) (by decide) (by unfold IsBaseTwoPalindrome; decide) (i-10)

/-- A decreasing measure on first returns gives a tail without such
returns. An extra blocker allows us to work after the last event of
a different kind. -/
lemma rank_tail (E D : ℕ → ℕ → Prop)
    (desc : ∃ rank : ℕ → ℕ, ∀ p y r i : ℕ, E p y →
      E r (reverseAddBaseTwo^[i] (3*p)) →
      (∀ j < i, ∀ v, ¬ D v (reverseAddBaseTwo^[j] (3*p))) → rank r < rank p)
    (jump : ∀ p y, E p y → reverseAddBaseTwo^[2] y = 3*p)
    (s N : ℕ)
    (block : ∀ t ≥ N, ∀ v, D v (reverseAddBaseTwo^[t] s) → E v (reverseAddBaseTwo^[t] s)) :
    ∃ B : ℕ, ∀ t ≥ B, ∀ p, ¬ E p (reverseAddBaseTwo^[t] s) := by
  classical
  obtain ⟨rank,down⟩ := desc
  by_contra! inf
  let R := fun k => ∃ t ≥ N, ∃ p, E p (reverseAddBaseTwo^[t] s) ∧ rank p = k
  have hex : ∃ k, R k := by
    obtain ⟨t,ht,p,hp⟩ := inf N
    exact ⟨rank p,t,ht,p,hp,rfl⟩
  obtain ⟨t,ht,p,hp,hk⟩ := Nat.find_spec hex
  have eq (j : ℕ) : reverseAddBaseTwo^[j] (3*p) = reverseAddBaseTwo^[j+(2+t)] s := by
    rw [← jump p _ hp, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    try rw [Nat.add_assoc]
  have next : ∃ j, ∃ v, E v (reverseAddBaseTwo^[j] (3*p)) := by
    obtain ⟨i,hi,v,hv⟩ := inf (2+t)
    refine ⟨i-(2+t),v,?_⟩
    rwa [eq,Nat.sub_add_cancel hi]
  obtain ⟨r,hr⟩ := Nat.find_spec next
  have lt := down p _ r _ hp hr (by
    intro j hj v hv
    rw [eq] at hv
    apply Nat.find_min next hj
    exact ⟨v, by rw [eq]; exact block _ (by omega) v hv⟩)
  rw [hk] at lt
  apply Nat.find_min hex lt
  rw [eq] at hr
  exact ⟨Nat.find next+(2+t),by omega,r,hr,rfl⟩

lemma pass_tail {x y a b : ℕ} (h : reverseAddBaseTwo^[a] x = reverseAddBaseTwo^[b] y)
    (tail : ∃ B : ℕ, ∀ i ≥ B, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] y)) :
    ∃ B : ℕ, ∀ i ≥ B, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] x) := by
  obtain ⟨B,hB⟩ := tail
  refine ⟨a+B, fun i hi => ?_⟩
  have hi' : a ≤ i := by omega
  have u := congrArg (reverseAddBaseTwo^[i-a]) h
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi', ← Function.iterate_add_apply] at u
  rw [u]
  exact hB _ (by omega)

lemma stop_hits (h₁ : H1) (h₂ : H2) (s : ℕ) :
    let hit := fun p y : ℕ => 0 < p ∧ IsBaseTwoPalindrome p ∧ IsBaseTwoPalindrome (3*p) ∧
    (∀ n : ℕ, p+1 ≠ 2^n ∧ 3*p+1 ≠ 2^n) ∧
    ¬ IsBaseTwoPalindrome y ∧ (digits 2 p).length = (digits 2 y).length ∧
    reverseAddBaseTwo^[2] y = 3*p
    ∃ B : ℕ, ∀ i ≥ B, ∀ p, ¬ hit p (reverseAddBaseTwo^[i] s) := by
  let hit := fun p y : ℕ => 0 < p ∧ IsBaseTwoPalindrome p ∧ IsBaseTwoPalindrome (3*p) ∧
    (∀ n : ℕ, p+1 ≠ 2^n ∧ 3*p+1 ≠ 2^n) ∧
    ¬ IsBaseTwoPalindrome y ∧ (digits 2 p).length = (digits 2 y).length ∧
    reverseAddBaseTwo^[2] y = 3*p
  let A := fun p y : ℕ => hit p y ∧ 3*p < 2^((digits 2 p).length + 1)
  let B := fun p y : ℕ => hit p y ∧ 2^((digits 2 p).length + 1) ≤ 3*p
  have jump : ∀ p y, hit p y → reverseAddBaseTwo^[2] y = 3*p :=
    fun _ _ h => h.2.2.2.2.2.2
  obtain ⟨a,ha⟩ := rank_tail A A h₁ (fun p y h => jump p y h.1) s 0
    (fun _ _ _ h => h)
  have rem (i : ℕ) (hi : a ≤ i) (p : ℕ) (h : hit p (reverseAddBaseTwo^[i] s)) :
      B p (reverseAddBaseTwo^[i] s) :=
    ⟨h, le_of_not_gt (fun e => ha i hi p ⟨h,e⟩)⟩
  obtain ⟨b,hb⟩ := rank_tail B hit h₂ (fun p y h => jump p y h.1) s a rem
  exact ⟨a+b, fun i hi p h => hb i (by omega) p (rem i (by omega) p h)⟩

lemma from_ranks (h₁ : H1) (h₂ : H2) {s : ℕ} (hs : 0 < s) :
    ∃ B : ℕ, ∀ i ≥ B, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] s) := by
  obtain ⟨b,hb⟩ := stop_hits h₁ h₂ s
  by_contra never
  have back (i : ℕ) (hi : b ≤ i)
      (pal : IsBaseTwoPalindrome (reverseAddBaseTwo^[i+2] s)) :
      IsBaseTwoPalindrome (reverseAddBaseTwo^[i] s) := by
    rw [add_comm i 2, Function.iterate_add_apply] at pal
    by_contra bad
    obtain ⟨p,hp,pp,eq,hw⟩ := triple_preimage (pre_odd (pos_iter hs _) pal) pal
    have p3 : IsBaseTwoPalindrome (3*p) := by rw [← eq]; exact pal
    apply hb i hi p
    refine ⟨hp,pp,p3,?_,bad,hw,eq⟩
    rw [← Function.iterate_add_apply] at eq
    intro n
    constructor
    · intro hm
      exact never (pass_tail (eq.trans (tripled hp pp).symm) (all_ones_stop hp hm pp))
    · intro hm
      exact never (pass_tail (y:=3*p) (b:=0) eq (all_ones_stop (by positivity) hm p3))
  apply never
  refine ⟨b+8, fun i hi pal => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, i = j+8 := ⟨i-8,by omega⟩
  have p6 := back (j+6) (by omega) pal
  have p4 := back (j+4) (by omega) p6
  have p2 := back (j+2) (by omega) p4
  have p0 := back j (by omega) p2
  have triple (u : ℕ) (h : IsBaseTwoPalindrome (reverseAddBaseTwo^[u] s)) :
      reverseAddBaseTwo^[u+2] s = 3*reverseAddBaseTwo^[u] s := by
    rw [add_comm u 2, Function.iterate_add_apply,tripled (pos_iter hs _) h]
  have he : reverseAddBaseTwo^[j+8] s = 81*reverseAddBaseTwo^[j] s := by
    have e := triple (j+6) p6
    rw [triple (j+4) p4, triple (j+2) p2, triple j p0] at e
    exact e.trans (by ring)
  rw [he] at pal
  exact no_eighty_one (pos_iter hs _) p0 pal

/-- Necessity check. If all positive starts have a clean tail, even
the time of the last palindrome plus one works on both graphs.
There is no assumption of a uniform bound on the number of returns. -/
lemma ranks_of_tails (tails : ∀ x : ℕ, 0 < x → ∃ B : ℕ, ∀ i ≥ B,
    ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] x)) : H1 ∧ H2 := by
  classical
  let clear := fun p B : ℕ => 0 < p → ∀ i ≥ B, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] (3*p))
  have ex (p : ℕ) : ∃ B, clear p B := by
    by_cases hp : 0 < p
    · obtain ⟨B,hB⟩ := tails (3*p) (by omega)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  let rank := fun p => Nat.find (ex p)
  have drop (p r i : ℕ) (hp : 0 < p) (pal : IsBaseTwoPalindrome (3*r))
      (h : reverseAddBaseTwo^[2] (reverseAddBaseTwo^[i] (3*p)) = 3*r) :
      rank r < rank p := by
    rw [← Function.iterate_add_apply] at h
    have bound := Nat.find_spec (ex p) hp
    have lt : 2+i < rank p := by
      by_contra! he
      apply bound _ he
      rwa [h]
    have hh : clear r (rank p-(2+i)) := by
      intro _ j hj
      rw [← h, ← Function.iterate_add_apply]
      exact bound _ (show rank p ≤ j+(2+i) by omega)
    exact lt_of_le_of_lt (Nat.find_min' (ex r) hh) (by omega)
  constructor
  · refine ⟨rank, ?_⟩
    intro p y r i hp hr _
    exact drop p r i hp.1.1 hr.1.2.2.1 hr.1.2.2.2.2.2.2
  · refine ⟨rank, ?_⟩
    intro p y r i hp hr _
    exact drop p r i hp.1.1 hr.1.2.2.1 hr.1.2.2.2.2.2.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092212.main := by
  intro h₁ h₂ n hn
  obtain ⟨B,hB⟩ := from_ranks h₁ h₂ (term_spec hn).1
  refine least_candidate ⟨reverseAddBaseTwo^[B] (A092210Term n), hB B le_rfl, ?_, 0, B, rfl⟩
  intro i
  rw [← Function.iterate_add_apply]
  exact hB (i+B) (by omega)

end OMA.R_oeis_a092212_R2
