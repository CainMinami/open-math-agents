import OMAReductions.R_oeis_a381464_c2_R1_H1_R1_H2_R1

namespace GapPower

def test (u h : ℕ) : Bool :=
  let n := 4*u^3*(u+h)^5
  let p := 128*u^4+320*h*u^3+240*h^2*u^2+40*h^3*u-5*h^4
  let b := if u = 8 ∧ h = 8 then 46340 else (p+(4096*n-p*p)/(2*p))/64
  decide (b*b ≤ n ∧ n+81 < (b+1)*(b+1))

def block (h a : ℕ) : ℕ → Bool
  | 0 => test a h
  | k+1 => block h a k && block h (a+2^k) k

lemma getTest (h a k u : ℕ) (hu : a ≤ u) (hv : u < a + 2^k)
    (ok : block h a k = true) : test u h = true := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at hv
    have := show u = a by omega
    subst u
    exact ok
  | succ k ih =>
    rw [block, Bool.and_eq_true] at ok
    rw [pow_succ] at hv
    by_cases g : u < a+2^k
    · exact ih a hu g ok.1
    · exact ih (a+2^k) (by omega) (by omega) ok.2

lemma exclude (u h t d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 9)
    (ok : test u h = true) (e : t*(t+d) = u^3*(u+h)^5) : False := by
  unfold test at ok
  dsimp only at ok
  obtain ⟨l,r⟩ := of_decide_eq_true ok
  generalize (if u = 8 ∧ h = 8 then 46340 else _) = b at l r
  rcases le_or_gt (2*t+d) b with g|g
  · nlinarith [Nat.mul_self_le_mul_self g]
  · have j : b+1 ≤ 2*t+d := g
    nlinarith [Nat.mul_self_le_mul_self j]

lemma gap (u h t d : ℤ) (hu : 7 ≤ u) (lh : 1 ≤ h) (hh : h ≤ 9)
    (ld : 1 ≤ d) (hd : d ≤ 9) (eq : t*(t+d) = u^3*(u+h)^5)
    (ht : 0 ≤ t) (big : 3*h^5+100 ≤ 10*u) : False := by
  have h0 : 0 < h := by omega
  have u0 : 0 < u := by omega
  have d0 : 0 < d := by omega
  let p := 128*u^4+320*h*u^3+240*h^2*u^2+40*h^3*u-5*h^4
  let y := 128*t+64*d
  have yp : 0 < y := by unfold y; omega
  have e : y^2 - p^2 =
      384*h^5*u^3+800*h^6*u^2+400*h^7*u-25*h^8+4096*d^2 := by
    unfold y p
    linear_combination 16384 * eq
  have posdiff : 0 < y^2-p^2 := by
    have q := mul_nonneg (show 0 ≤ 400*u-25*h by omega) (show 0 ≤ h^7 by positivity)
    have r : 0 < y^2-p^2 := by
      linarith only [e,q,show 0 < 384*h^5*u^3 by positivity,
        show 0 < 800*h^6*u^2 by positivity, show 0 < d^2 by positivity]
    exact r
  have l : p < y := by
    by_contra! hle
    nlinarith only [posdiff, mul_self_le_mul_self yp.le hle]
  have ul : y < p+5 := by
    have q := mul_le_mul_of_nonneg_right big (show 0 ≤ 128*u^3+267*h*u^2+134*h^2*u by positivity)
    have j : h^4 ≤ 9^4 := pow_le_pow_left₀ (by omega) hh 4
    have k : (7:ℤ)^3 ≤ u^3 := pow_le_pow_left₀ (by decide) hu 3
    have dd : d^2 ≤ 9^2 := pow_le_pow_left₀ (by omega) hd 2
    have r : y^2-p^2 < 10*p := by
      unfold p at e ⊢
      linarith only [e,q,j,k,dd,show 0 < h^6*u^2 by positivity,show 0 < h^7*u by positivity,
        show 0 < h*u^3 by positivity,show 0 < h^2*u^2 by positivity,
        show 0 < h^3*u by positivity,show 0 < h^8 by positivity,
        show 0 < h*u^2 by positivity,show 0 < h^2*u by positivity]
    have pp : 0 < p := by linarith only [r, posdiff]
    by_contra! hn
    nlinarith only [r,mul_self_le_mul_self (show 0 ≤ p+5 by omega) hn]
  have m : (y-p)%8 = 5*h^4%8 := by
    have a : y-p = 5*h^4+8*(16*t+8*d-16*u^4-40*h*u^3-30*h^2*u^2-5*h^3*u) := by
      unfold p y
      ring
    rw [a, Int.add_mul_emod_self_left]
  have n : 5*h^4%8 = 0 ∨ 5*h^4%8 = 5 := by interval_cases h <;> norm_num
  omega

lemma test1 : block 1 7 2 = true := by decide +kernel

lemma test2 : block 2 7 4 = true := by decide +kernel

lemma test3 : block 3 7 7 = true := by decide +kernel

lemma test4 : block 4 7 9 = true := by decide +kernel

lemma test5 : block 5 7 10 = true := by decide +kernel

lemma test6 : block 6 7 12 = true := by decide +kernel

lemma test7 : block 7 7 13 = true := by decide +kernel

lemma test8 : block 8 7 14 = true := by decide +kernel

lemma test9 : block 9 7 15 = true := by decide +kernel

end GapPower

open GapPower

theorem OMA.solution : OMA.R_oeis_a381464_c2_R1_H1_R1_H2_R1.H2 := by
  intro u v t d hu uv hv prod hd hd' _ _ _ e
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le uv.le
  apply exclude u h t d hd hd' _ e
  have lu : 7 ≤ u := by nlinarith
  have lh : 1 ≤ h := by omega
  have hh : h ≤ 9 := by omega
  by_cases small : 10*u < 3*h^5+100
  · interval_cases h
    · exact getTest 1 7 2 u lu (by norm_num at small ⊢ <;> omega) test1
    · exact getTest 2 7 4 u lu (by norm_num at small ⊢ <;> omega) test2
    · exact getTest 3 7 7 u lu (by norm_num at small ⊢ <;> omega) test3
    · exact getTest 4 7 9 u lu (by norm_num at small ⊢ <;> omega) test4
    · exact getTest 5 7 10 u lu (by norm_num at small ⊢ <;> omega) test5
    · exact getTest 6 7 12 u lu (by norm_num at small ⊢ <;> omega) test6
    · exact getTest 7 7 13 u lu (by norm_num at small ⊢ <;> omega) test7
    · exact getTest 8 7 14 u lu (by norm_num at small ⊢ <;> omega) test8
    · exact getTest 9 7 15 u lu (by norm_num at small ⊢ <;> omega) test9
  exfalso
  exact gap u h t d (by exact_mod_cast lu) (by exact_mod_cast lh)
    (by exact_mod_cast hh) (by exact_mod_cast hd) (by exact_mod_cast hd')
    (by exact_mod_cast e) (by positivity) (by exact_mod_cast le_of_not_gt small)

