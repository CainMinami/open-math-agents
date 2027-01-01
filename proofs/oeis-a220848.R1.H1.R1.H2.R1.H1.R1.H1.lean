import OMAReductions.R_oeis_a220848_R1_H1_R1_H2_R1_H1_R1
import Mathlib

private def rhs (p b : ℕ) := b*(1+p^2+p^3*b+p^5*b^2)

private lemma upper {p b h : ℕ} (hp : p.Prime) (hb : b.Prime) (hb2 : b < p^2)
    (eq : h*(1+p*h) = rhs p b) : h < p^5 := by
  have hp2 := hp.two_le
  have h1 : 1+p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp2]
  have h2 : 2*p^3 ≤ p^5 := by
    have := Nat.mul_le_mul_right (p^3) (show 2 ≤ p^2 by nlinarith)
    nlinarith
  have h3 : (1+p^2)*b+p^3*b^2 ≤ p^5*b^2 := by
    have b1 := hb.one_le
    nlinarith only [Nat.mul_le_mul_right b h1, Nat.mul_le_mul_right (b^2) h2,
      Nat.mul_le_mul_left (p^3) (show b ≤ b^2 by nlinarith)]
  have bound : rhs p b < p * (p^5)^2 := by
    calc
      rhs p b ≤ p^5 * (b^2 * (b+1)) := by unfold rhs; nlinarith only [h3]
      _ < p^5 * ((p^2)^2 * (p^2)) := by
        have := hp.pos
        have := hb.pos
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_le
          (Nat.pow_lt_pow_left hb2 (by decide : 2 ≠ 0)) hb2 (by omega)) (by positivity)
      _ = p * (p^5)^2 := by ring
  by_contra! hi
  nlinarith only [bound, eq, Nat.mul_le_mul_left p (Nat.mul_self_le_mul_self hi), Nat.zero_le h]

private def lift (p b : ℤ) (k : ℕ) : ℤ := (fun x : ℤ => b*(1+p^2+p^3*b)-p*x^2)^[k] 0

private lemma lift_mod (p b h : ℤ) (eq : h*(1+p*h) = b*(1+p^2+p^3*b+p^5*b^2))
    (k : ℕ) (hk : k ≤ 5) : p^k ∣ h-lift p b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    obtain ⟨c,hc⟩ := pow_dvd_pow p hk
    refine ⟨c*b^3 - a*(h+lift p b k), ?_⟩
    rw [show lift p b (k+1) = b*(1+p^2+p^3*b)-p*(lift p b k)^2 from Function.iterate_succ_apply' _ _ _]
    linear_combination eq + b^3 * hc - p*(h+lift p b k)*ha

private lemma lower {p b h : ℕ} (hb : b.Prime)
    (eq : h*(1+p*h) = rhs p b) : p^2*b < h := by
  by_contra! hl
  have hle := Nat.mul_le_mul_left p (Nat.mul_self_le_mul_self hl)
  have ge : b^2 ≤ b^3 := Nat.pow_le_pow_right hb.one_le (by decide)
  unfold rhs at eq
  nlinarith only [eq, hl, hle, Nat.mul_le_mul_left (p^5) ge, hb.pos, Nat.zero_le (p^3*b^2)]

theorem OMA.solution : OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p b h hp hb hb2 eq
  refine ⟨lower hb eq, ?_⟩
  have ub := upper hp hb hb2 eq
  have hi : (h:ℤ)*(1+(p:ℤ)*h) = (b:ℤ)*(1+(p:ℤ)^2+(p:ℤ)^3*b+(p:ℤ)^5*(b:ℤ)^2) := by
    exact_mod_cast eq
  have ht : lift p b 5 ≡ (h:ℤ) [ZMOD (p:ℤ)^5] :=
    Int.modEq_iff_dvd.mpr (lift_mod p b h hi 5 le_rfl)
  change h = (lift p b 5 % (p:ℤ)^5).toNat
  unfold Int.ModEq at ht
  rw [ht, Int.emod_eq_of_lt (by omega) (by exact_mod_cast ub), Int.toNat_natCast]
