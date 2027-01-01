import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1
import Mathlib
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1

/-!
# A069748, an exceptional digit in the central palindrome

On the 2908680 branch write the root as a low block of 2g digits,
a central palindrome of h digits (padded with zeros), and the reversal
of the low block. The low block consists of 7 and zeros followed by a
block a over the alphabet 0,2,9, in increasing place order.

H1 detects a digit outside this alphabet in the second block of u.
Its proof uses the carry transitions of the linear part together with
the quadratic correction at scale 2g, allowing a full extra unit of
error for the cubic term. Reflection places the digit strictly inside
the central palindrome. This eliminates the previously admissible
h = 5 for all g. Direct overlaps rule out 6 through 14.

H2 is the residual problem in terms of the two blocks a and b alone.
Here R x k reads the first k digits of x in reverse, including zeros.
-/

namespace OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H1_R1

private lemma mirrorGap (g u N : ℕ) (hg : 17 ≤ g)
    (hj : u / 10^g % 10^8 = 2908680)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (len : (Nat.digits 10 (7+10^g*u)).length = N) (low : 4*g+5 ≤ N) :
    N = 4*g+5 ∨ 4*g+15 ≤ N := by
  let n := 7+10^g*u
  have hh : 7 < 10^g := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hg
    omega
  have dd : n / 10^(2*g) = u / 10^g := by
    unfold n
    rw [two_mul, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hh, zero_add]
  have val (j : ℕ) (hj' : j < 8) :
      n / 10^(2*g+j) % 10 = 2908680 / 10^j % 10 := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, dd]
    interval_cases j <;> norm_num <;> omega
  have pair (i j : ℕ) (hi : i < 8) (hj' : j < 8) (e : N = 4*g+i+j+1) :
      2908680 / 10^i % 10 = 2908680 / 10^j % 10 := by
    rw [← val i hi, ← val j hj']
    have q := digit_reflect pal len (by omega : 2*g+i < N)
    rwa [show N-1-(2*g+i)=2*g+j by omega] at q
  by_contra! hn
  let d := N-4*g
  have lo : 6 ≤ d := by unfold d; omega
  have hi : d ≤ 14 := by unfold d; omega
  have eq : N = 4*g+d := by unfold d; omega
  interval_cases d
  · exact (by decide : 2908680 / 10^0 % 10 ≠ 2908680 / 10^5 % 10)
      (pair 0 5 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^0 % 10 ≠ 2908680 / 10^6 % 10)
      (pair 0 6 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^1 % 10 ≠ 2908680 / 10^6 % 10)
      (pair 1 6 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^1 % 10 ≠ 2908680 / 10^7 % 10)
      (pair 1 7 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^2 % 10 ≠ 2908680 / 10^7 % 10)
      (pair 2 7 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^3 % 10 ≠ 2908680 / 10^7 % 10)
      (pair 3 7 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^5 % 10 ≠ 2908680 / 10^6 % 10)
      (pair 5 6 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^5 % 10 ≠ 2908680 / 10^7 % 10)
      (pair 5 7 (by decide) (by decide) (by omega))
  · exact (by decide : 2908680 / 10^6 % 10 ≠ 2908680 / 10^7 % 10)
      (pair 6 7 (by decide) (by decide) (by omega))


private lemma internalJ (g u N i : ℕ) (hg : 17 ≤ g) (hi : i < g)
    (ad : ∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9)
    (bad : u/10^g/10^i%10 ∉ [0,2,9])
    (len : (Nat.digits 10 (7+10^g*u)).length = N) (low : 4*g+5 ≤ N)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u)) :
    4*g+i < N := by
  by_contra! endAt
  let d := N-1-(g+(g+i))-g
  have hd : d < g := by unfold d; omega
  have hh : 7 < 10^g := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hg
    omega
  have dig (j : ℕ) :
      (7+10^g*u)/10^(g+j)%10 = u/10^j%10 := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hh, zero_add]
  have href := digit_reflect pal len (by omega : g+(g+i) < N)
  rw [show N-1-(g+(g+i))=g+d by unfold d; omega, dig, dig, pow_add,
    ← Nat.div_div_eq_div_mul] at href
  apply bad
  rw [href]
  simpa using ad d hd

private lemma digitModJ (u g d : ℕ) (hd : d < g) :
    (u%10^g)/10^d%10 = u/10^d%10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self u, ← pow_succ,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 hd)]

def H1 : Prop :=
  ∀ g u : ℕ, 17 ≤ g → u%10^8=292 →
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →
    u/10^(g-2)%100=92 → u/10^g%10^8=2908680 →
    let n := 7+10^g*u
    4*g+5 ≤ (Nat.digits 10 n).length →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse = Nat.digits 10 (n^3) →
    ∃ i, 8 ≤ i ∧ i < g ∧ u/10^g/10^i%10 ∉ [0,2,9]

def H2 : Prop :=
  ∀ R : ℕ → ℕ → ℕ, (∀ n, R n 0 = 0) →
    (∀ n i, R n (i+1) = 10*R n i+n/10^i%10) →
  ∀ g h a b : ℕ, 17 ≤ g → 15 ≤ h → a < 10^g → b < 10^h →
    a%10^8=292 → (∀ d < g, a/10^d%10 ∈ [0,2,9]) →
    a/10^(g-2)=92 → b%10^8=2908680 → R b h = b →
    (∃ i, 8 ≤ i ∧ i < min g h ∧ b/10^i%10 ∉ [0,2,9]) →
    let x := 7+10^g*a
    let n := x+10^(2*g)*(R x (2*g)*10^h+b)
    (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

theorem main : H1 → H2 → OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 g u hg hu ad pair hj n len pal cp
  let N := (Nat.digits 10 n).length
  let h := N - 4*g
  let a := u % 10^g
  let b := u / 10^g % 10^h
  let x := 7+10^g*a
  change 4*g+5 ≤ N at len
  obtain ⟨i,hi,ig,bad⟩ := h1 g u hg hu ad pair hj len pal cp
  have ii := internalJ g u N i hg ig ad bad rfl len pal
  have hl : 15 ≤ h := by
    have := mirrorGap g u N hg hj pal rfl len
    unfold h
    omega
  have hN : N = 4*g+h := by unfold h; omega
  obtain ⟨R,rz,rs⟩ := reader_exists
  have hh : 7 < 10^g := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hg
    omega
  have quot : n / 10^(2*g) = u / 10^g := by
    unfold n
    rw [two_mul, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hh, zero_add]
  have remn : n % 10^(2*g) = x := by
    unfold n x a
    rw [two_mul, pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hh, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hh, zero_add]
  have read := reader_from_high rz rs pal (rfl : (Nat.digits 10 n).length=N)
    (by omega : 2*g+h ≤ N)
  rw [show N-(2*g+h)=2*g by omega, reader_split rz rs, quot, ← reader_mod rz rs n (2*g),
    remn, ← reader_mod rz rs (u/10^g) h] at read
  change R x (2*g)*10^h+R b h = u/10^g at read
  have symmB : R b h = b := by
    have r := congrArg (fun y : ℕ => y % 10^h) read
    change (R x (2*g)*10^h+R b h)%10^h = b at r
    rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (reader_bound rz rs b h)] at r
  have form : x+10^(2*g)*(R x (2*g)*10^h+b) = n := by
    rw [symmB] at read
    rw [read, ← quot, ← remn, Nat.mod_add_div]
  have da (d : ℕ) (hd : d < g) : a/10^d%10 ∈ [0,2,9] := by
    unfold a
    rw [digitModJ _ _ _ hd]
    simpa using ad d hd
  have tailA : a / 10^(g-2) = 92 := by
    unfold a
    rw [show 10^g=(10:ℕ)^(g-2)*100 by rw [← show 10^2=100 by decide, ← pow_add, Nat.sub_add_cancel (by omega)],
      Nat.mod_mul_right_div_self]
    exact pair
  have startA : a%10^8 = 292 := by
    unfold a
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : 8 ≤ g))]
  have startB : b%10^8 = 2908680 := by
    unfold b
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : 8 ≤ h))]
  have ih' : i < h := by omega
  have badB : b/10^i%10 ∉ [0,2,9] := by
    unfold b
    rwa [digitModJ _ _ _ ih']
  have last := h2 R rz rs g h a b hg hl (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    startA da tailA startB symmB ⟨i, hi, lt_min ig ih', badB⟩
  dsimp only at last
  exact last (by rw [show 7+10^g*a+10^(2*g)*(R (7+10^g*a) (2*g)*10^h+b) = n from form]; exact cp)

end OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H1_R1
