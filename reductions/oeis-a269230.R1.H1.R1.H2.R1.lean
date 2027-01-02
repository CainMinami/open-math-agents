import OMAReductions.R_oeis_a269230_R1_H1_R1

-- Reduction oeis-a269230.R1.H1.R1.H2.R1 of step oeis-a269230.R1.H1.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a269230_R1_H1_R1_H2_R1

-- If m = i+1, the candidate is a * 10^(i+j+2) + b * 10^m + 1.
-- Look for any prime power in the family, with the cut 32^m ≥ 10^(n+3).
def H1 : Prop :=
  ∀ n : ℕ, 500 < n →
    ∃ i j a b p k : ℕ, i + j = n ∧ 1 ≤ a ∧ a < 10 ∧ 1 ≤ b ∧ b < 10 ∧
      10^(n+3) ≤ (2^(i+1))^5 ∧ p.Prime ∧ 0 < k ∧
      p^k = 1 + 10^(i+1) * (b + 10^(j+1) * a)

-- Only a narrow band of middle positions requires a square exclusion.
-- This problem is purely Diophantine and makes no primality assumption.
def H2 : Prop :=
  ∀ i j a b r : ℕ, 500 < i+j → 1 ≤ a → a < 10 → 1 ≤ b → b < 10 →
    10^(i+j+3) ≤ (2^(i+1))^5 → (5^(i+1)-1)^2 < 10^(i+j+3) →
    5^(i+1) ≤ r+1 →
    r^2 ≠ 1 + 10^(i+1) * (b + 10^(j+1) * a)

theorem decimal (i j a b : ℕ) (ha : 1 ≤ a) (ha' : a < 10)
    (hb : 1 ≤ b) (hb' : b < 10) :
    let q := 1 + 10^(i+1) * (b + 10^(j+1) * a)
    (Nat.digits 10 q).count 0 = i+j ∧ q < 10^(i+j+3) := by
  have append (d k t : ℕ) (hd : 1 ≤ d) (hd' : d < 10) (ht : 0 < t) :
      Nat.digits 10 (d + 10^(k+1) * t) =
        [d] ++ List.replicate k 0 ++ Nat.digits 10 t := by
    have w := Nat.digits_append_zeroes_append_digits (n := d) (k := k)
      (by decide : 1 < 10) ht
    rw [Nat.digits_of_lt 10 d (by omega) hd', List.length_singleton, Nat.add_comm 1 k] at w
    exact w.symm
  dsimp only
  rw [← Nat.digits_length_le_iff (by decide : 1 < 10), append 1 i _ (by decide)
    (by decide) (by omega), append b j a hb hb' ha, Nat.digits_of_lt 10 a (by omega) ha']
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  simp [List.count_append, ha0, hb0]
  omega

theorem odd_cofactor (x : ℕ) (hx : Odd x) (hpos : 1 ≤ x) (j : ℕ) :
    ∃ y : ℕ, Odd y ∧ x^(2*j+1) = 1 + (x-1)*y := by
  induction j with
  | zero => exact ⟨1, by decide, by simp; omega⟩
  | succ j ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨y*x^2 + (x+1), ?_, ?_⟩
    · obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      rw [hu,hv]
      exact ⟨v*(2*u+1)^2+2*u^2+3*u+1, by ring⟩
    · rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, he]
      have h : x-1+1 = x := by omega
      have hsq : x^2 = 1 + (x-1)*(x+1) := by
        generalize x-1 = z at *
        rw [← h]; ring
      calc
        _ = x^2 + (x-1)*y*x^2 := by ring
        _ = _ := by linear_combination hsq

theorem cube_coprime (x : ℕ) : Nat.Coprime 5 (x^2+x+1) := by
  apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (x^2), Nat.pow_mod]
  have hx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hx with h|h|h|h|h <;> rw [h] <;> decide

theorem square_size (m r : ℕ) (hr : 1 < r) (hd : 5^m ∣ r^2-1) : 5^m ≤ r+1 := by
  have he : r^2 - 1 = (r-1)*(r+1) := by
    have ht : r - 1 + 1 = r := by omega
    generalize r-1 = u at *
    rw [← ht]; exact Nat.sub_eq_of_eq_add (by ring)
  rw [he] at hd
  have h5 : Nat.Prime 5 := by decide
  rcases Nat.coprime_or_dvd_of_prime h5 (r+1) with hc|hc
  · have h := (hc.pow_left m).dvd_of_dvd_mul_right hd
    exact (Nat.le_of_dvd (by omega : 0 < r-1) h).trans (by omega)
  · have h : Nat.Coprime 5 (r-1) := h5.coprime_iff_not_dvd.mpr (by omega)
    exact Nat.le_of_dvd (by omega) ((h.pow_left m).dvd_of_dvd_mul_left hd)

-- Odd powers of degree ≥ 5 would have a base exceeding 2^m.
-- In degree 3 use 5^m instead, since x^2 + x + 1 is coprime to 5.
theorem odd_degree {p k m : ℕ} (hp : p.Prime) (hk : Odd k)
    (hm : 0 < m) (hd : 10^m ∣ p^k-1) (hl : p^k < (2^m)^5) : k = 1 := by
  have hp2 := hp.two_le
  have hd2 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) m) hd
  have hd5 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) m) hd
  obtain ⟨j,hj⟩ := hk
  have hkpos : 0 < k := by omega
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd' with heq|ho
    · subst p
      have h := dvd_trans (dvd_pow_self 2 (by omega : m ≠ 0)) hd2
      have hh := dvd_pow_self 2 (by omega : k ≠ 0)
      have ht : 0 < 2^k := Nat.pow_pos (by decide)
      omega
    · exact ho
  by_cases h1 : k = 1
  · exact h1
  exfalso
  by_cases h3 : k = 3
  · rw [h3] at hd5 hl
    have he : p^3-1 = (p-1)*(p^2+p+1) := by
      have ht : p-1+1 = p := by omega
      generalize p-1 = u at *
      rw [← ht]; exact Nat.sub_eq_of_eq_add (by ring)
    rw [he] at hd5
    have hw := ((cube_coprime p).pow_left m).dvd_of_dvd_mul_right hd5
    have hpl := Nat.le_of_dvd (show 0 < p-1 by omega) hw
    have hpow : (2^m)^5 ≤ (5^m)^3 := by
      rw [← pow_mul, Nat.mul_comm m 5, pow_mul, ← pow_mul 5 m 3, Nat.mul_comm m 3, pow_mul]
      exact Nat.pow_le_pow_left (by decide : 2^5 ≤ (5:ℕ)^3) m
    exact (Nat.not_lt.mpr (hpow.trans (Nat.pow_le_pow_left (by omega) 3))) hl
  · obtain ⟨y,hy,he⟩ := odd_cofactor p hodd (by omega) j
    rw [← hj] at he
    rw [he, Nat.add_sub_cancel_left] at hd2
    have hw := ((Nat.coprime_two_left.mpr hy).pow_left m).dvd_of_dvd_mul_right hd2
    have hpl := Nat.le_of_dvd (show 0 < p-1 by omega) hw
    exact (Nat.not_lt.mpr ((Nat.pow_le_pow_left (show 2^m ≤ p by omega) 5).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))) hl

theorem main : H1 → H2 → OMA.R_oeis_a269230_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨i,j,a,b,p,k,he,ha,ha',hb,hb',hcut,hp,hk,eq⟩ := h1 n hn
  subst n
  let q := 1 + 10^(i+1) * (b + 10^(j+1) * a)
  obtain ⟨hdig,hsize⟩ := decimal i j a b ha ha' hb hb'
  refine ⟨q, ?_, hdig, hsize⟩
  have hd : 10^(i+1) ∣ p^k - 1 := by
    rw [eq, Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  change p^k = q at eq
  change q < 10^(i+j+3) at hsize
  have hp2 := hp.two_le
  rcases Nat.even_or_odd k with heven|hodd
  · obtain ⟨t,ht⟩ := heven
    have hr : 1 < p^t := by
      have he : p^1 ≤ p^t := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at he
      omega
    have he : p^k = (p^t)^2 := by rw [ht,pow_add,pow_two]
    rw [he] at hd eq
    have hs := square_size (i+1) (p^t) hr
      (dvd_trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _) hd)
    have hc : (5^(i+1)-1)^2 < 10^(i+j+3) :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (show 5^(i+1)-1 ≤ p^t by omega) 2)
        (eq.trans_lt hsize)
    exact False.elim (h2 i j a b (p^t) hn ha ha' hb hb' hcut hc hs eq)
  · have hk1 := odd_degree hp hodd (by omega : 0 < i+1) hd
      (eq.trans_lt (lt_of_lt_of_le hsize hcut))
    rwa [← eq, hk1, pow_one]

end OMA.R_oeis_a269230_R1_H1_R1_H2_R1
