import OMAStatements.S_oeis_a382121_c2
import Mathlib
-- ID: oeis-a382121-c2
-- UTC: 2027-01-01T03:07:14Z
-- SHA: 7a946ee1b30269982fff9ee5fb77ad32c3f50fc3
-- Model: GPT-6

open OMA.S_oeis_a382121_c2 Polynomial
set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382121_c2.main) := by
  intro h
  have st (b : K) : step b ^ 2 + step b = b := by
    unfold step
    generalize_proofs H
    exact Classical.choose_spec H
  have qs (n : ℕ) : q (n+1) = q n * q n := by
    unfold q
    rw [pow_succ, mul_two, pow_add]
  have add (n : ℕ) (x y : K) : (x+y)^q n = x^q n + y^q n :=
    add_pow_expChar_pow x y 2 _
  have dbl (x : K) : x+x = 0 := CharTwo.add_self_eq_zero x
  have sw (x : K) (n : ℕ) : (x^q n)^2 = (x^2)^q n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  have tr (n : ℕ) (x : K) (hx : x^2+x = top n) : x^q n + x = 1 := by
    induction n generalizing x with
    | zero => exact hx
    | succ n ih =>
      have ht := ih _ (st (top n))
      have ft : (top n)^q n = top n := by
        calc
          _ = (step (top n)^2 + step (top n))^q n := by rw [st]
          _ = _ := by
            rw [add, ← sw, show step (top n)^q n = 1 + step (top n) by
              rw [← ht, add_assoc, dbl, add_zero]]
            have hh : (1 + step (top n))^2 = 1 + step (top n)^2 := by simpa using add_pow_expChar_pow (1 : K) (step (top n)) 2 1
            rw [hh, show ∀ a b : K, 1+a+(1+b) = (1+1)+(a+b) by intros; ring, dbl, zero_add, st]
      have u := ih (x^q n + x) (by
        rw [show ∀ a b : K, (a+b)^2 = a^2+b^2 from fun a b => by
          simpa using add_pow_expChar_pow a b 2 1, sw]
        calc
          _ = (x^2+x)^q n + (x^2+x) := by rw [add]; ring
          _ = _ := by
            rw [hx, top, mul_pow, ft, ← mul_add, ht, mul_one])
      rw [add, add_assoc, ← add_assoc (x^q n), dbl, zero_add] at u
      rw [qs, pow_mul]
      exact u
  have conj (n : ℕ) : step (top n)^q n = 1 + step (top n) := by
    rw [← tr n _ (st (top n)), add_assoc, dbl, add_zero]
  have fixed (n : ℕ) : (top n)^q n = top n ∧ (word n)^q n = word n := by
    induction n with
    | zero => simp [top, word]
    | succ n ih =>
      have s : step (top n)^q (n+1) = step (top n) := by
        rw [qs, pow_mul, conj, add, one_pow, conj, ← add_assoc, dbl, zero_add]
      have lift (x : K) (hx : x^q n = x) : x^q (n+1) = x := by
        rw [qs, pow_mul, hx, hx]
      rw [top, word, mul_pow, mul_pow, lift _ ih.1, lift _ ih.2, s, add, one_pow, s]
      exact ⟨rfl,rfl⟩
  have prod (n : ℕ) : (1 + step (top n)) * step (top n) = top n := by
    rw [add_mul, one_mul, ← sq, add_comm, st]
  have nt (n : ℕ) : top (n+1)^(q n+1) = top n ^ 3 := by
    rw [pow_succ, top, mul_pow, (fixed n).1, conj, mul_mul_mul_comm, prod]
    ring
  have nw (n : ℕ) : word (n+1)^(q n+1) = word n ^ 2 * top n := by
    rw [pow_succ', word, mul_pow, (fixed n).2, add, one_pow, conj, ← add_assoc, dbl,
      zero_add, mul_mul_mul_comm, prod, sq]
  have norm (n : ℕ) : ∃ e b : ℕ, e*255+1 = q (3+n) ∧ b+2^n = 3^n ∧
      top (3+n)^e = top 3^(3^n) ∧ word (3+n)^e = word 3^(2^n)*top 3^b := by
    induction n with
    | zero => exact ⟨1,0,by decide,by decide,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨e,b,he,hb,ht,hw⟩ := ih
      refine ⟨(q (3+n)+1)*e,b*2+3^n,?_,?_,?_,?_⟩
      · rw [← Nat.add_assoc, qs, Nat.mul_assoc]
        nlinarith
      · rw [pow_succ, pow_succ (3 : ℕ)]
        omega
      · rw [← Nat.add_assoc, pow_mul, nt, ← pow_mul, Nat.mul_comm 3 e, pow_mul, ht,
          pow_succ (3 : ℕ) n, pow_mul]
      · rw [← Nat.add_assoc, pow_mul, nw, mul_pow, ← pow_mul, Nat.mul_comm 2 e,
          pow_mul, hw, ht, mul_pow, pow_succ (2 : ℕ) n, pow_mul, pow_add, pow_mul, mul_assoc]
  have nz (n : ℕ) : top n ≠ 0 := by
    intro hz
    have hh := tr n 0 (by simp [hz])
    simp [q, zero_pow (by positivity : 2^2^n ≠ (0 : ℕ))] at hh
  have wn (n : ℕ) : word n ≠ 0 := by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      rw [word]
      exact mul_ne_zero ih (left_ne_zero_of_mul (by rw [prod]; exact nz n))
  have small : (word 3 * top 3)^15 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (wn 3) (nz 3))
    rw [← pow_succ, one_mul, show word 3 * top 3 = word 2 * top 2 * top 2 by
      rw [top, word, mul_mul_mul_comm, prod]]
    change (word 2 * top 2 * top 2)^q 2 = _
    rw [mul_pow, mul_pow, (fixed 2).1, (fixed 2).2]
  have big : top 3^255 = 1 := by
    apply mul_right_cancel₀ (nz 3)
    rw [← pow_succ, one_mul]
    exact (fixed 3).1
  -- Kulkov's counterexample (OEIS A382121): the norm lands in GF(16).
  obtain ⟨e,b,he,hb,_,hw⟩ := norm 10
  change e*255+1 = q 13 at he
  have ep : 0 < e := by
    by_contra! hh
    have ee : e = 0 := by omega
    rw [ee] at he
    have high : 1 < q 13 := one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by positivity : (2 : ℕ)^13 ≠ 0)
    exact (ne_of_lt high) he
  apply (h 13 (by decide)).2 (e*15) (by omega) (by rw [← he]; omega)
  apply minpoly.dvd
  rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero, pow_mul]
  change word 13^e = word 3^1024 * top 3^b at hw
  have be : b = 1024 + 57001 := by norm_num at hb; omega
  rw [hw, be, pow_add, ← mul_assoc, ← mul_pow, mul_pow,
    ← pow_mul, Nat.mul_comm 1024 15, pow_mul, small, one_pow, one_mul,
    ← pow_mul, show 57001*15 = 255*3353 by decide, pow_mul, big, one_pow]
