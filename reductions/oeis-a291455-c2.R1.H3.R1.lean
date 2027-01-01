import OMAReductions.R_oeis_a291455_c2_R1

-- Credit: @al5ar8
-- Zhi-Wei Sun, OEIS A291455. Corrected statement by @thatoneguy006.
-- First statement by @keiichisince1986-bot. The merged reduction is by @al5ar8.
-- Explicit numerical witnesses found independently. Prior searches on LTS
-- were reported by @isaiahadams7 and @perturbedmuffin.
-- The factor estimates below concern separate marginal counts on the
-- same sifted set. They are sufficient conditions and remain open.
namespace OMA.R_oeis_a291455_c2_R1_H3_R1

open OMA.S_oeis_a291455_c2
open scoped Classical

/-- Existence after sieving each form through its own cube root. -/
def H1 : Prop :=
  ∀ n : ℕ, 210 < n → Nat.gcd n 42 = 1 →
    let B := Finset.range (n / 3 + 1) ×ˢ
        (Finset.range (n / 5 + 1) ×ˢ Finset.range (n / 7 + 1))
    let s := fun t : ℕ × ℕ × ℕ => 3 * t.1 + 5 * t.2.1 + 7 * t.2.2
    let V := fun (k : ℕ) (t : ℕ × ℕ × ℕ) =>
      (n - s t)^k + 3*t.1^k + 5*t.2.1^k + 7*t.2.2^k
    let T := B.filter fun t => s t ≤ n ∧
      V 3 t < (V 3 t).minFac ^ 3 ∧ V 7 t < (V 7 t).minFac ^ 3
    T.Nonempty

/-- On a nonempty sifted set, fewer than half the cubics are products
of two primes. Squares of primes are included. -/
def H2 : Prop :=
  ∀ n : ℕ, 210 < n → Nat.gcd n 42 = 1 →
    let B := Finset.range (n / 3 + 1) ×ˢ
        (Finset.range (n / 5 + 1) ×ˢ Finset.range (n / 7 + 1))
    let s := fun t : ℕ × ℕ × ℕ => 3 * t.1 + 5 * t.2.1 + 7 * t.2.2
    let V := fun (k : ℕ) (t : ℕ × ℕ × ℕ) =>
      (n - s t)^k + 3*t.1^k + 5*t.2.1^k + 7*t.2.2^k
    let T := B.filter fun t => s t ≤ n ∧
      V 3 t < (V 3 t).minFac ^ 3 ∧ V 7 t < (V 7 t).minFac ^ 3
    T.Nonempty →
      2 * (T.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ V 3 t = p*q).card < T.card

/-- At most half the septics in the sifted set are products of two primes. -/
def H3 : Prop :=
  ∀ n : ℕ, 210 < n → Nat.gcd n 42 = 1 →
    let B := Finset.range (n / 3 + 1) ×ˢ
        (Finset.range (n / 5 + 1) ×ˢ Finset.range (n / 7 + 1))
    let s := fun t : ℕ × ℕ × ℕ => 3 * t.1 + 5 * t.2.1 + 7 * t.2.2
    let V := fun (k : ℕ) (t : ℕ × ℕ × ℕ) =>
      (n - s t)^k + 3*t.1^k + 5*t.2.1^k + 7*t.2.2^k
    let T := B.filter fun t => s t ≤ n ∧
      V 3 t < (V 3 t).minFac ^ 3 ∧ V 7 t < (V 7 t).minFac ^ 3
    2 * (T.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ V 7 t = p*q).card ≤ T.card

/-- If a composite has no divisor from 2 through its cube root,
then its least prime divisor has prime cofactor. -/
lemma twoFactors (a : ℕ) (ha : 2 ≤ a) (hr : a < a.minFac ^ 3)
    (hc : ¬ a.Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q := by
  have hp := Nat.minFac_prime (n := a) (by omega)
  have hl := (Nat.not_prime_iff_minFac_lt ha).mp hc
  obtain ⟨q, he⟩ := Nat.minFac_dvd a
  have hq : 2 ≤ q := by
    by_contra! h
    have hu := Nat.mul_le_mul_left a.minFac (show q ≤ 1 by omega)
    rw [mul_one, ← he] at hu
    omega
  refine ⟨a.minFac, q, hp, ?_, he⟩
  by_contra h
  have hqa : q ∣ a := ⟨a.minFac, he.trans (Nat.mul_comm _ _)⟩
  have hd := Nat.dvd_trans (Nat.minFac_dvd q) hqa
  have hm := Nat.minFac_le_of_dvd (Nat.minFac_prime (n := q) (by omega)).two_le hd
  have hs := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) h)
  have ht := Nat.mul_le_mul_left a.minFac hs
  rw [← he, Nat.mul_comm, ← Nat.pow_succ] at ht
  exact (Nat.not_le_of_gt hr) ht

lemma grows (x k : ℕ) (hk : 0 < k) : x ≤ x^k := by
  by_cases h : x = 0
  · subst x
    exact Nat.zero_le _
  simpa using Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ k from hk)

/-- Union bound on the two different semiprime populations. -/
lemma escape (T A D : Finset (ℕ × ℕ × ℕ)) (ha : 2*A.card < T.card)
    (hd : 2*D.card ≤ T.card) : ∃ t ∈ T, t ∉ A ∧ t ∉ D := by
  by_contra! h
  have sub : T ⊆ A ∪ D := by
    intro t ht
    by_cases hta : t ∈ A
    · exact Finset.mem_union.mpr (Or.inl hta)
    exact Finset.mem_union.mpr (Or.inr (h t ht hta))
  have hle := (Finset.card_le_card sub).trans (Finset.card_union_le A D)
  omega

/-- Test only divisors of the forms 6j+5 and 6j+7 in a balanced tree. -/
lemma primeSix (p k : ℕ) (hp : 2 ≤ p) (hd : ¬ 2 ∣ p ∧ ¬ 3 ∣ p)
    (hs : p < (5 + 6 * 2 ^ k) ^ 2)
    (hc : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun j => !(Nat.beq (p % (6*j + 5)) 0) && !(Nat.beq (p % (6*j + 7)) 0))
      (fun i f j => f j && f (j + 2 ^ i)) k 0 = true) : Nat.Prime p := by
  have aux : ∀ i j : ℕ, Nat.rec (motive := fun _ => ℕ → Bool)
      (fun a => !(Nat.beq (p % (6*a + 5)) 0) && !(Nat.beq (p % (6*a + 7)) 0))
      (fun b f a => f a && f (a + 2 ^ b)) i j = true →
      ∀ m : ℕ, 6*j + 5 ≤ m → m < 6*(j + 2^i) + 5 →
        (m % 6 = 1 ∨ m % 6 = 5) → ¬ m ∣ p := by
    intro i
    induction i with
    | zero =>
      intro j h m hm hl hr he
      rw [pow_zero] at hl
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      have hmd : m = 6*j + 5 ∨ m = 6*j + 7 := by omega
      rcases hmd with rfl | rfl
      · change (!Nat.beq (p % (6*j + 5)) 0) = true at ha
        rw [Nat.dvd_iff_mod_eq_zero.mp he] at ha
        contradiction
      · change (!Nat.beq (p % (6*j + 7)) 0) = true at hb
        rw [Nat.dvd_iff_mod_eq_zero.mp he] at hb
        contradiction
    | succ i ih =>
      intro j h m hm hl hr
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [pow_succ] at hl
      by_cases hm' : m < 6*(j + 2^i) + 5
      · exact ih j ha m hm hm' hr
      · exact ih (j + 2 ^ i) hb m (by omega) (by omega) hr
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp, ?_⟩
  intro m hm hms he
  have h2 : ¬ 2 ∣ m := fun h => hd.1 (dvd_trans h he)
  have h3 : ¬ 3 ∣ m := fun h => hd.2 (dvd_trans h he)
  have hh2 := Nat.mod_mod_of_dvd m (show 2 ∣ 6 by decide)
  have hh3 := Nat.mod_mod_of_dvd m (show 3 ∣ 6 by decide)
  have hr : m % 6 = 1 ∨ m % 6 = 5 := by omega
  rw [pow_two] at hs
  have hl := lt_of_le_of_lt hms (Nat.sqrt_lt.mpr hs)
  exact aux k 0 hc m (by omega) (by omega) hr he

lemma p337 : Nat.Prime 337 :=
  (primeSix 337 2 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p587 : Nat.Prime 587 :=
  (primeSix 587 2 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p691 : Nat.Prime 691 :=
  (primeSix 691 2 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p701 : Nat.Prime 701 :=
  (primeSix 701 2 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1009 : Nat.Prime 1009 :=
  (primeSix 1009 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1229 : Nat.Prime 1229 :=
  (primeSix 1229 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1259 : Nat.Prime 1259 :=
  (primeSix 1259 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1303 : Nat.Prime 1303 :=
  (primeSix 1303 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1597 : Nat.Prime 1597 :=
  (primeSix 1597 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p2141 : Nat.Prime 2141 :=
  (primeSix 2141 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p2203 : Nat.Prime 2203 :=
  (primeSix 2203 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p2357 : Nat.Prime 2357 :=
  (primeSix 2357 3 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p3221 : Nat.Prime 3221 :=
  (primeSix 3221 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p4091 : Nat.Prime 4091 :=
  (primeSix 4091 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p4093 : Nat.Prime 4093 :=
  (primeSix 4093 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p4273 : Nat.Prime 4273 :=
  (primeSix 4273 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p4409 : Nat.Prime 4409 :=
  (primeSix 4409 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p4651 : Nat.Prime 4651 :=
  (primeSix 4651 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p5209 : Nat.Prime 5209 :=
  (primeSix 5209 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p5693 : Nat.Prime 5693 :=
  (primeSix 5693 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p6737 : Nat.Prime 6737 :=
  (primeSix 6737 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p6793 : Nat.Prime 6793 :=
  (primeSix 6793 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p8233 : Nat.Prime 8233 :=
  (primeSix 8233 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p8527 : Nat.Prime 8527 :=
  (primeSix 8527 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p9857 : Nat.Prime 9857 :=
  (primeSix 9857 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p10193 : Nat.Prime 10193 :=
  (primeSix 10193 4 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p10589 : Nat.Prime 10589 :=
  (primeSix 10589 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p10627 : Nat.Prime 10627 :=
  (primeSix 10627 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p11927 : Nat.Prime 11927 :=
  (primeSix 11927 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p13297 : Nat.Prime 13297 :=
  (primeSix 13297 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p13709 : Nat.Prime 13709 :=
  (primeSix 13709 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p14251 : Nat.Prime 14251 :=
  (primeSix 14251 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p14699 : Nat.Prime 14699 :=
  (primeSix 14699 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p16069 : Nat.Prime 16069 :=
  (primeSix 16069 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p18223 : Nat.Prime 18223 :=
  (primeSix 18223 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p19973 : Nat.Prime 19973 :=
  (primeSix 19973 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p20477 : Nat.Prime 20477 :=
  (primeSix 20477 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p21727 : Nat.Prime 21727 :=
  (primeSix 21727 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p22817 : Nat.Prime 22817 :=
  (primeSix 22817 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p24697 : Nat.Prime 24697 :=
  (primeSix 24697 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p24793 : Nat.Prime 24793 :=
  (primeSix 24793 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p26263 : Nat.Prime 26263 :=
  (primeSix 26263 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p26297 : Nat.Prime 26297 :=
  (primeSix 26297 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p29167 : Nat.Prime 29167 :=
  (primeSix 29167 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p29201 : Nat.Prime 29201 :=
  (primeSix 29201 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p30869 : Nat.Prime 30869 :=
  (primeSix 30869 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p32779 : Nat.Prime 32779 :=
  (primeSix 32779 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p34651 : Nat.Prime 34651 :=
  (primeSix 34651 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p36341 : Nat.Prime 36341 :=
  (primeSix 36341 5 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p125627 : Nat.Prime 125627 :=
  (primeSix 125627 6 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p134371 : Nat.Prime 134371 :=
  (primeSix 134371 6 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p146381 : Nat.Prime 146381 :=
  (primeSix 146381 6 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p409729 : Nat.Prime 409729 :=
  (primeSix 409729 7 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p609149 : Nat.Prime 609149 :=
  (primeSix 609149 8 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p637543 : Nat.Prime 637543 :=
  (primeSix 637543 8 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p645179 : Nat.Prime 645179 :=
  (primeSix 645179 8 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p865357 : Nat.Prime 865357 :=
  (primeSix 865357 8 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p2183117 : Nat.Prime 2183117 :=
  (primeSix 2183117 8 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p2350181 : Nat.Prime 2350181 :=
  (primeSix 2350181 8 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p2356363 : Nat.Prime 2356363 :=
  (primeSix 2356363 8 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p6159221 : Nat.Prime 6159221 :=
  (primeSix 6159221 9 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p7197011 : Nat.Prime 7197011 :=
  (primeSix 7197011 9 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p9140893 : Nat.Prime 9140893 :=
  (primeSix 9140893 9 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p10755211 : Nat.Prime 10755211 :=
  (primeSix 10755211 10 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p12369529 : Nat.Prime 12369529 :=
  (primeSix 12369529 10 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p15087073 : Nat.Prime 15087073 :=
  (primeSix 15087073 10 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p15119969 : Nat.Prime 15119969 :=
  (primeSix 15119969 10 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p18550373 : Nat.Prime 18550373 :=
  (primeSix 18550373 10 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p26005633 : Nat.Prime 26005633 :=
  (primeSix 26005633 10 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p27269537 : Nat.Prime 27269537 :=
  (primeSix 27269537 10 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p44028553 : Nat.Prime 44028553 :=
  (primeSix 44028553 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p45086287 : Nat.Prime 45086287 :=
  (primeSix 45086287 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p59138993 : Nat.Prime 59138993 :=
  (primeSix 59138993 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p64510627 : Nat.Prime 64510627 :=
  (primeSix 64510627 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p80772257 : Nat.Prime 80772257 :=
  (primeSix 80772257 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p82956389 : Nat.Prime 82956389 :=
  (primeSix 82956389 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p95503607 : Nat.Prime 95503607 :=
  (primeSix 95503607 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p123931229 : Nat.Prime 123931229 :=
  (primeSix 123931229 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p134365291 : Nat.Prime 134365291 :=
  (primeSix 134365291 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p136446059 : Nat.Prime 136446059 :=
  (primeSix 136446059 11 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p151602337 : Nat.Prime 151602337 :=
  (primeSix 151602337 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p192981589 : Nat.Prime 192981589 :=
  (primeSix 192981589 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p248211343 : Nat.Prime 248211343 :=
  (primeSix 248211343 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p292307693 : Nat.Prime 292307693 :=
  (primeSix 292307693 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p294404717 : Nat.Prime 294404717 :=
  (primeSix 294404717 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p395115977 : Nat.Prime 395115977 :=
  (primeSix 395115977 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p431645047 : Nat.Prime 431645047 :=
  (primeSix 431645047 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p488459593 : Nat.Prime 488459593 :=
  (primeSix 488459593 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p538300663 : Nat.Prime 538300663 :=
  (primeSix 538300663 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p594845177 : Nat.Prime 594845177 :=
  (primeSix 594845177 12 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p740233687 : Nat.Prime 740233687 :=
  (primeSix 740233687 13 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p813540869 : Nat.Prime 813540869 :=
  (primeSix 813540869 13 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p856356041 : Nat.Prime 856356041 :=
  (primeSix 856356041 13 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1036815979 : Nat.Prime 1036815979 :=
  (primeSix 1036815979 13 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1086324451 : Nat.Prime 1086324451 :=
  (primeSix 1086324451 13 (by decide) (by decide) (by decide) (by decide +kernel))

lemma p1193725301 : Nat.Prime 1193725301 :=
  (primeSix 1193725301 13 (by decide) (by decide) (by decide) (by decide +kernel))

set_option maxHeartbeats 3000000 in
lemma linear84 (n : ℕ) (h : 42 < n) (h' : n ≤ 84) (hg : n.gcd 42 = 1) :
    ∃ x y z w : ℕ, n = x + 3*y + 5*z + 7*w ∧ HigherPrimes x y z w := by
  have hn : n ∈ ({43, 47, 53, 55, 59, 61, 65, 67, 71, 73, 79, 83} : Finset ℕ) := by
    interval_cases n <;> first | exact (absurd hg (by decide)) | decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, 3, 2, 3, rfl, p337, p24697⟩
  · exact ⟨1, 1, 3, 4, rfl, p587, p125627⟩
  · exact ⟨0, 4, 4, 3, rfl, p701, p146381⟩
  · exact ⟨3, 3, 3, 4, rfl, p691, p134371⟩
  · exact ⟨4, 0, 4, 5, rfl, p1259, p645179⟩
  · exact ⟨5, 5, 4, 3, rfl, p1009, p409729⟩
  · exact ⟨3, 4, 3, 5, rfl, p1229, p609149⟩
  · exact ⟨3, 3, 4, 5, rfl, p1303, p637543⟩
  · exact ⟨1, 1, 5, 6, rfl, p2141, p2350181⟩
  · exact ⟨3, 5, 4, 5, rfl, p1597, p865357⟩
  · exact ⟨3, 6, 6, 4, rfl, p2203, p2356363⟩
  · exact ⟨3, 5, 6, 5, rfl, p2357, p2183117⟩

set_option maxHeartbeats 3000000 in
lemma linear126 (n : ℕ) (h : 84 < n) (h' : n ≤ 126) (hg : n.gcd 42 = 1) :
    ∃ x y z w : ℕ, n = x + 3*y + 5*z + 7*w ∧ HigherPrimes x y z w := by
  have hn : n ∈ ({85, 89, 95, 97, 101, 103, 107, 109, 113, 115, 121, 125} : Finset ℕ) := by
    interval_cases n <;> first | exact (absurd hg (by decide)) | decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4, 0, 5, 8, rfl, p4273, p15087073⟩
  · exact ⟨5, 5, 4, 7, rfl, p3221, p6159221⟩
  · exact ⟨2, 4, 5, 8, rfl, p4409, p15119969⟩
  · exact ⟨7, 7, 4, 7, rfl, p4093, p9140893⟩
  · exact ⟨6, 6, 7, 6, rfl, p4091, p7197011⟩
  · exact ⟨7, 4, 7, 7, rfl, p4651, p10755211⟩
  · exact ⟨0, 7, 6, 8, rfl, p5693, p18550373⟩
  · exact ⟨4, 7, 7, 7, rfl, p5209, p12369529⟩
  · exact ⟨8, 3, 8, 8, rfl, p6737, p27269537⟩
  · exact ⟨1, 6, 8, 8, rfl, p6793, p26005633⟩
  · exact ⟨0, 9, 9, 7, rfl, p8233, p44028553⟩
  · exact ⟨6, 3, 8, 10, rfl, p9857, p80772257⟩

set_option maxHeartbeats 3000000 in
lemma linear168 (n : ℕ) (h : 126 < n) (h' : n ≤ 168) (hg : n.gcd 42 = 1) :
    ∃ x y z w : ℕ, n = x + 3*y + 5*z + 7*w ∧ HigherPrimes x y z w := by
  have hn : n ∈ ({127, 131, 137, 139, 143, 145, 149, 151, 155, 157, 163, 167} : Finset ℕ) := by
    interval_cases n <;> first | exact (absurd hg (by decide)) | decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, 6, 8, 9, rfl, p8527, p45086287⟩
  · exact ⟨0, 7, 8, 10, rfl, p10589, p82956389⟩
  · exact ⟨7, 9, 8, 9, rfl, p10193, p59138993⟩
  · exact ⟨7, 8, 9, 9, rfl, p10627, p64510627⟩
  · exact ⟨7, 10, 10, 8, rfl, p11927, p95503607⟩
  · exact ⟨9, 8, 7, 11, rfl, p13297, p151602337⟩
  · exact ⟨4, 10, 9, 10, rfl, p13709, p123931229⟩
  · exact ⟨4, 9, 10, 10, rfl, p14251, p134365291⟩
  · exact ⟨8, 9, 10, 10, rfl, p14699, p136446059⟩
  · exact ⟨6, 8, 10, 11, rfl, p16069, p192981589⟩
  · exact ⟨4, 9, 11, 11, rfl, p18223, p248211343⟩
  · exact ⟨2, 11, 11, 11, rfl, p19973, p292307693⟩

set_option maxHeartbeats 3000000 in
lemma linear210 (n : ℕ) (h : 168 < n) (h' : n ≤ 210) (hg : n.gcd 42 = 1) :
    ∃ x y z w : ℕ, n = x + 3*y + 5*z + 7*w ∧ HigherPrimes x y z w := by
  have hn : n ∈ ({169, 173, 179, 181, 185, 187, 191, 193, 197, 199, 205, 209} : Finset ℕ) := by
    interval_cases n <;> first | exact (absurd hg (by decide)) | decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, 6, 12, 12, rfl, p21727, p431645047⟩
  · exact ⟨8, 11, 11, 11, rfl, p20477, p294404717⟩
  · exact ⟨12, 11, 10, 12, rfl, p22817, p395115977⟩
  · exact ⟨4, 11, 12, 12, rfl, p24793, p488459593⟩
  · exact ⟨6, 10, 13, 12, rfl, p26297, p594845177⟩
  · exact ⟨7, 12, 12, 12, rfl, p26263, p538300663⟩
  · exact ⟨10, 11, 10, 14, rfl, p29201, p856356041⟩
  · exact ⟨13, 13, 10, 13, rfl, p29167, p740233687⟩
  · exact ⟨8, 11, 13, 13, rfl, p30869, p813540869⟩
  · exact ⟨14, 9, 12, 14, rfl, p32779, p1036815979⟩
  · exact ⟨13, 13, 11, 14, rfl, p34651, p1086324451⟩
  · exact ⟨13, 15, 12, 13, rfl, p36341, p1193725301⟩

theorem linearThrough210 (n : ℕ) (hn : 1 < n) (h : n ≤ 210) (hg : n.gcd 42 = 1) :
    ∃ x y z w : ℕ, n = x + 3*y + 5*z + 7*w ∧ HigherPrimes x y z w := by
  rcases le_or_gt n 42 with a|a
  · exact OMA.R_oeis_a291455_c2_R1.first_block n hn a hg
  rcases le_or_gt n 84 with b|b
  · exact linear84 n a b hg
  rcases le_or_gt n 126 with c|c
  · exact linear126 n b c hg
  rcases le_or_gt n 168 with d|d
  · exact linear168 n c d hg
  exact linear210 n d h hg

theorem initialH3 (n : ℕ) (hn : 42 < n) (h : n ≤ 210) (hg : n.gcd 42 = 1) :
    ∃ t ∈ (Finset.range (n / 3 + 1) ×ˢ
        (Finset.range (n / 5 + 1) ×ˢ Finset.range (n / 7 + 1))),
      let s := 3 * t.1 + 5 * t.2.1 + 7 * t.2.2
      s ≤ n ∧ HigherPrimes (n - s) t.1 t.2.1 t.2.2 :=
  (OMA.R_oeis_a291455_c2_R1.linear_completion n).mpr (linearThrough210 n (by omega) h hg)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a291455_c2_R1.H3 := by
  intro h1 h2 h3 n hn hg
  rcases le_or_gt n 210 with h|h
  · exact initialH3 n hn h hg
  let B := Finset.range (n / 3 + 1) ×ˢ
      (Finset.range (n / 5 + 1) ×ˢ Finset.range (n / 7 + 1))
  let s := fun t : ℕ × ℕ × ℕ => 3 * t.1 + 5 * t.2.1 + 7 * t.2.2
  let V := fun (k : ℕ) (t : ℕ × ℕ × ℕ) =>
    (n - s t)^k + 3*t.1^k + 5*t.2.1^k + 7*t.2.2^k
  let T := B.filter fun t => s t ≤ n ∧
    V 3 t < (V 3 t).minFac ^ 3 ∧ V 7 t < (V 7 t).minFac ^ 3
  let A := (T.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ V 3 t = p*q)
  let D := (T.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ V 7 t = p*q)
  have ht : T.Nonempty := h1 n h hg
  have ha : 2*A.card < T.card := h2 n h hg ht
  have hd : 2*D.card ≤ T.card := h3 n h hg
  obtain ⟨t, hmem, hA, hD⟩ := escape T A D ha hd
  obtain ⟨hb, hs, hc, hv⟩ := Finset.mem_filter.mp hmem
  have hlow (k : ℕ) (hk : 0 < k) : 2 ≤ V k t := by
    have hx := grows (n - s t) k hk
    have hy := grows t.1 k hk
    have hz := grows t.2.1 k hk
    have hw := grows t.2.2 k hk
    change 3*t.1 + 5*t.2.1 + 7*t.2.2 ≤ n at hs
    dsimp only [V, s] at hx ⊢
    omega
  refine ⟨t, hb, hs, ?_, ?_⟩
  · change (V 3 t).Prime
    by_contra hnot
    exact hA (Finset.mem_filter.mpr ⟨hmem, twoFactors _ (hlow 3 (by decide)) hc hnot⟩)
  · change (V 7 t).Prime
    by_contra hnot
    exact hD (Finset.mem_filter.mpr ⟨hmem, twoFactors _ (hlow 7 (by decide)) hv hnot⟩)

end OMA.R_oeis_a291455_c2_R1_H3_R1
