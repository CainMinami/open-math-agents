import OMAReductions.R_oeis_a006960_R2_H2_R1_H2_R1
import Mathlib

/-!
# Recover the carries of the preceding same-length step

Use the column computation from step A006960.R2. If the preceding
step increased the length, the leading 1 makes the outer digit sum
an integer between 1 and 10, which is impossible here.
-/
open OMA.S_oeis_a006960 OMA.R_oeis_a006960_R2

set_option maxHeartbeats 550000 in
theorem OMA.solution : OMA.R_oeis_a006960_R2_H2_R1_H2_R1.H1 := by
  intro n hn _ _ _ pair
  let L := (Nat.digits 10 n).length
  let r := reverse n
  let m := n + r
  let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
  let y := fun i : ℕ => m / 10 ^ i % 10
  -- Truncating the sum includes the carry from the columns below i.
  let c := fun i : ℕ => m / 10 ^ i - (n / 10 ^ i + r / 10 ^ i)
  have hL : 0 < L := by
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hnlt : n < 10 ^ L := Nat.lt_base_pow_length_digits (by decide)
  have hrlt : r < 10 ^ L := by
    have hdigits (d : ℕ) (hd : d ∈ (Nat.digits 10 n).reverse) : d < 10 :=
      Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
    simpa only [r, reverse, L, List.length_reverse] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits
  have hmlt : m < 10 ^ (L + 1) := by
    rw [Nat.pow_succ]
    dsimp [m]
    omega
  have hlenLower : L ≤ (Nat.digits 10 m).length :=
    Nat.le_length_digits_le 10 n m (by dsimp [m]; omega)
  have hlenUpper : (Nat.digits 10 m).length ≤ L + 1 :=
    (Nat.digits_length_le_iff (b := 10) (by decide) m).2 hmlt
  have hs (i : ℕ) (hi : i < L) : s i = s (L - 1 - i) := by
    have hindex : L - 1 - (L - 1 - i) = i := by omega
    dsimp only [s]
    rw [hindex, Nat.add_comm]
  have hrev (i : ℕ) (hi : i < L) : r / 10 ^ i % 10 = n / 10 ^ (L - 1 - i) % 10 := by
    dsimp [r, reverse]
    rw [ofDigits_column _ _ (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)),
      List.getD_reverse i hi, Nat.getD_digits (b := 10) n _ (by decide)]
  have hc (i : ℕ) : c i ≤ 1 := by
    dsimp [c, m]
    rw [Nat.add_div (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < 10)))]
    split <;> omega
  have hc₀ : (c 0) = 0 := by simp [c, m]
  have hcL : c L = m / 10 ^ L := by
    simp [c, Nat.div_eq_of_lt hnlt, Nat.div_eq_of_lt hrlt]
  have hquot (i : ℕ) : m / 10 ^ i = n / 10 ^ i + r / 10 ^ i + c i := by
    have hle := Nat.div_add_div_le_add_div (x := n) (y := r) (z := 10 ^ i)
    change n / 10 ^ i + r / 10 ^ i ≤ m / 10 ^ i at hle
    dsimp only [c]
    omega
  have hdigit (a i : ℕ) : a / 10 ^ i % 10 + 10 * (a / 10 ^ (i + 1)) = a / 10 ^ i := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ _
  have hcol (i : ℕ) (hi : i < L) : y i + 10 * c (i + 1) = s i + c i := by
    have ha := hdigit n i
    have hb := hdigit r i
    have hm := hdigit m i
    have hq := hquot i
    have hq' := hquot (i + 1)
    rw [hrev i hi] at hb
    dsimp only [y, s]
    omega
  have hylt (i : ℕ) : y i < 10 := Nat.mod_lt _ (by decide)

  have ml : (Nat.digits 10 m).length = L := by
    by_contra h
    have e : (Nat.digits 10 m).length = L+1 := by omega
    have hlarge := (Nat.lt_digits_length_iff (b := 10) (by decide) m).1
      (show L < (Nat.digits 10 m).length by omega)
    have hb : m / 10^L = 1 := by
      have h := hc L
      rw [hcL] at h
      have hpos : 0 < m / 10 ^ L := Nat.div_pos hlarge (by positivity)
      omega
    have t := pair 0 (show 0 < (Nat.digits 10 m).length by omega)
    change y 0 + y ((Nat.digits 10 m).length - 1 - 0) = 0 ∨
      y 0 + y ((Nat.digits 10 m).length - 1 - 0) = 11 at t
    have hyL : y L = 1 := by simp [y,hb]
    rw [e,Nat.add_sub_cancel,Nat.sub_zero,hyL] at t
    have := hylt 0
    omega
  have mc : c L = 0 := hcL.trans (Nat.div_eq_of_lt (by
    have h : m < 10^(Nat.digits 10 m).length := Nat.lt_base_pow_length_digits (by decide)
    rwa [ml] at h))
  change ∃ c s : ℕ → ℕ, c 0 = 0 ∧ c (Nat.digits 10 m).length = 0 ∧ (∀ i, c i ≤ 1) ∧
      (∀ i < (Nat.digits 10 m).length, s i = s ((Nat.digits 10 m).length-1-i)) ∧
      (∀ i < (Nat.digits 10 m).length, s i ≤ 18) ∧
      ∀ i < (Nat.digits 10 m).length, y i + 10*c (i+1) = s i + c i
  rw [ml]
  refine ⟨c,s,hc₀,mc,hc,hs,?_,hcol⟩
  intro i _
  unfold s
  omega
