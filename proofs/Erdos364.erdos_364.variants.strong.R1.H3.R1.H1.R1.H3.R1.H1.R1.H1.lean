import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
Credit: @Dominik-O22

Elementary proof that `T_n(a)` is not a square for `4 ∣ a`, `n > 1`, `n` coprime to 6. The even square
case `a = b ^ 2` is part of Ljunggren's 1942 theorem on `x ^ 4 - D y ^ 2 = 1`.

Write `n = ε + 3 ^ c * q` with `ε = ±1`, `c ≥ 1`, `3 ∤ q`, and put `k = 3 ^ c`, `M = 2 T_k(a) + 1`. Modulo `M`
the sequence `T` has period `3k`, so `T_n ≡ T_{k+1}` or `T_{k-1}`. Let `V_r` be the integers with
`T_{2r+1} = (a + 1) V_r ^ 2 - 1` and `k = 2r + 1`. Then `T_{k±1} ≡ -(a + 1) V_r V_{r∓1} (mod M)`, and quadratic
reciprocity with `D = 4 a ^ 2 - 3` evaluates the Jacobi symbol to `-1` for `k ≡ 3, 9 (mod 24)`,
which every `3 ^ c` satisfies.
-/

namespace SqCheb

open Polynomial Polynomial.Chebyshev

/-- `T_n(a)`. -/
noncomputable def tr (a n : ℤ) : ℤ := (T ℤ n).eval a

lemma tr_step (a n : ℤ) : tr a (n + 2) = 2 * a * tr a (n + 1) - tr a n := by
  simp [tr, T_add_two]

lemma tr_neg (a n : ℤ) : tr a (-n) = tr a n := by simp [tr, T_neg]

/-- `V_r` and `V_{r+1} - V_r`, for `a = d + 1`. -/
def VD (d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 2 * d)
  | r + 1 => ((VD d r).1 + (VD d r).2, (VD d r).2 + 2 * d * ((VD d r).1 + (VD d r).2))

def V (d r : ℕ) : ℕ := (VD d r).1

lemma V_add_two (d r : ℕ) : (V d (r + 2) : ℤ) = 2 * (d + 1) * V d (r + 1) - V d r := by
  simp only [V, VD]; push_cast; ring

lemma V_odd (d r : ℕ) : Odd (V d r) ∧ Even (VD d r).2 := by
  induction r with
  | zero => exact ⟨odd_one, even_two_mul d⟩
  | succ r ih => exact ⟨ih.1.add_even ih.2, ih.2.add ((even_two_mul d).mul_right _)⟩

lemma norm_eq (d r : ℕ) :
    (V d r : ℤ) ^ 2 + V d (r + 1) ^ 2 + 2 * d = 2 * (d + 1) * V d r * V d (r + 1) := by
  induction r with
  | zero => simp [V, VD]; ring
  | succ r ih => rw [V_add_two]; linear_combination ih

lemma tr_odd (d r : ℕ) :
    tr (d + 1) (2 * r + 1) = (d + 2) * V d r ^ 2 - 1 ∧
    tr (d + 1) (2 * r + 2) = (d + 2) * V d r * V d (r + 1) - (d + 1) := by
  induction r with
  | zero => refine ⟨?_, ?_⟩ <;> simp [tr, T_two, V, VD] <;> ring
  | succ r ih =>
    have h : tr (d + 1) (2 * (r + 1 : ℕ) + 1) = (d + 2) * V d (r + 1) ^ 2 - 1 := by
      rw [show 2 * ((r + 1 : ℕ) : ℤ) + 1 = 2 * r + 1 + 2 by push_cast; ring, tr_step,
        show (2 * r + 1 + 1 : ℤ) = 2 * r + 2 by ring, ih.1, ih.2]
      linear_combination -((d : ℤ) + 2) * norm_eq d r
    refine ⟨h, ?_⟩
    rw [show 2 * ((r + 1 : ℕ) : ℤ) + 2 = 2 * r + 2 + 2 by push_cast; ring, tr_step,
      show (2 * r + 2 + 1 : ℤ) = 2 * (r + 1 : ℕ) + 1 by push_cast; ring, h, ih.2, V_add_two]
    ring

/-- Modulo `2 T_k + 1` the sequence `T` has period `3k`. -/
lemma period (a k i : ℤ) : 2 * tr a k + 1 ∣ tr a (i + 3 * k) - tr a i := by
  have h : ∀ m, 2 * tr a m * tr a k = tr a (m + k) + tr a (m - k) := fun m => by
    simpa [tr] using congrArg (Polynomial.eval a) (T_mul_T ℤ m k)
  have h1 := h (i + k)
  have h2 := h (i + k + k)
  rw [add_sub_cancel_right] at h1 h2
  rw [show i + 3 * k = i + k + k + k by ring]
  exact ⟨tr a (i + k + k) - tr a (i + k), by linear_combination h1 - h2⟩

lemma V_chi {d : ℕ} (hd : d % 4 = 3) (r : ℕ) : ZMod.χ₄ (V d r) = if (r + 1) % 4 < 2 then 1 else -1 := by
  have h4 : (d : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hd]; rfl
  induction r using Nat.twoStepInduction with
  | zero => simp [V, VD]
  | one => simp [V, VD, h4]; rfl
  | more r ih _ =>
    have e : (V d (r + 2) : ZMod 4) = -1 * V d r := by
      have := congrArg (Int.cast : ℤ → ZMod 4) (V_add_two d r)
      push_cast at this
      rw [this, h4, show (2 * (3 + 1) : ZMod 4) = 0 from rfl]; ring
    rw [e, map_mul, ih, show ZMod.χ₄ (-1) = -1 from rfl]
    split_ifs <;> omega

/-- The Jacobi symbol computation, with everything the sequences contribute as hypotheses. -/
lemma core {d v G : ℕ} {x ε : ℤ} (hd : d % 4 = 3) (hv : Odd v) (hG : Odd G)
    (hrel : (G : ℤ) ∣ v ^ 2 + 2 * d)
    (hx : (2 * (d + 2) * v ^ 2 - 1 : ℤ) ∣ x + (d + 2) * v * G)
    (hD : jacobiSym G (4 * d ^ 2 + 8 * d + 1) = ε)
    (hsign : ZMod.χ₄ v * ZMod.χ₄ G * ε = -1) :
    jacobiSym x (2 * (d + 2) * v ^ 2 - 1) = -1 := by
  have hdv : Odd ((d + 2) * v) := (Nat.odd_iff.mpr (by omega : (d + 2) % 2 = 1)).mul hv
  obtain ⟨t, ht⟩ := hdv.mul hv
  have htZ : ((d : ℤ) + 2) * v * v = 2 * t + 1 := by exact_mod_cast ht
  have hm : 2 * (d + 2) * v ^ 2 - 1 = 4 * t + 1 := by
    rw [show 2 * (d + 2) * v ^ 2 = 2 * ((d + 2) * v * v) by ring]; omega
  have hm4 : (4 * t + 1) % 4 = 1 := by omega
  have hmo : Odd (4 * t + 1) := Nat.odd_iff.mpr (by omega)
  have e1 : jacobiSym x (4 * t + 1) = jacobiSym (-1 * ((d + 2) * v : ℕ) * G) (4 * t + 1) := by
    rw [show (2 * (d + 2) * v ^ 2 - 1 : ℤ) = (4 * t + 1 : ℕ) by push_cast; linear_combination 2 * htZ] at hx
    exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr (by convert hx using 1; push_cast; ring)).symm
  have e2 : jacobiSym ((d + 2) * v : ℕ) (4 * t + 1) = ZMod.χ₄ v := by
    have h : ((4 * t + 1 : ℕ) : ℤ) ≡ -1 [ZMOD ((d + 2) * v : ℕ)] :=
      (Int.modEq_iff_dvd.mpr ⟨2 * v, by push_cast; linear_combination -2 * htZ⟩).symm
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hdv hm4, jacobiSym.mod_left' h,
      jacobiSym.at_neg_one hdv, Nat.cast_mul, map_mul,
      ZMod.χ₄_nat_one_mod_four (by omega : (d + 2) % 4 = 1), one_mul]
  have e3 : jacobiSym G (4 * t + 1) = ZMod.χ₄ G * ε := by
    have h : ((4 * t + 1 : ℕ) : ℤ) ≡ -(4 * d ^ 2 + 8 * d + 1 : ℕ) [ZMOD G] :=
      (Int.modEq_iff_dvd.mpr ((hrel.mul_left (2 * ((d : ℤ) + 2))).trans
        (dvd_of_eq (by push_cast; linear_combination 2 * htZ)))).symm
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hG hm4, jacobiSym.mod_left' h, jacobiSym.neg _ hG,
      jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hG, hD]
  rw [hm, e1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hmo,
    ZMod.χ₄_nat_one_mod_four hm4, e2, e3]
  linear_combination hsign

/-- The symbols `(V_s | D)` at the four residues needed. -/
lemma V_symbol_D {d : ℕ} (hd : d % 4 = 3) (j : ℕ) :
    jacobiSym (V d (j * 12)) (4 * d ^ 2 + 8 * d + 1) = 1 ∧
    jacobiSym (V d (j * 12 + 2)) (4 * d ^ 2 + 8 * d + 1) = -1 ∧
    jacobiSym (V d (j * 12 + 3)) (4 * d ^ 2 + 8 * d + 1) = -1 ∧
    jacobiSym (V d (j * 12 + 5)) (4 * d ^ 2 + 8 * d + 1) = 1 := by
  have hDo : Odd (4 * d ^ 2 + 8 * d + 1) := Nat.odd_iff.mpr (by omega)
  have hD4 : (4 * d ^ 2 + 8 * d + 1) % 4 = 1 := by omega
  have hD8 : (4 * d ^ 2 + 8 * d + 1) % 8 = 5 := by
    have : d ^ 2 % 2 = 1 := by rw [Nat.pow_mod]; simp [show d % 2 = 1 by omega]
    omega
  have h2d : jacobiSym (2 * d) (4 * d ^ 2 + 8 * d + 1) = -1 := by
    have h : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) ≡ 1 [ZMOD d] :=
      (Int.modEq_iff_dvd.mpr ⟨4 * d + 8, by push_cast; ring⟩).symm
    rw [jacobiSym.mul_left, jacobiSym.at_two hDo,
      jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) hD4,
      jacobiSym.mod_left' h, jacobiSym.one_left, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hD8]; omega
  have h0 : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ZMod (4 * d ^ 2 + 8 * d + 1)) = 0 := ZMod.natCast_self _
  push_cast at h0
  have h6 : ∀ r, (V d (r + 6) : ZMod (4 * d ^ 2 + 8 * d + 1)) = -V d r := fun r => by
    have h : ∀ i, (V d (i + 2) : ZMod (4 * d ^ 2 + 8 * d + 1)) = 2 * (d + 1) * V d (i + 1) - V d i := fun i => by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod (4 * d ^ 2 + 8 * d + 1)) (V_add_two d i)
    rw [h (r + 4), h (r + 3), h (r + 2), h (r + 1), h r]
    linear_combination (2 * (d + 1) * (4 * (d + 1) ^ 2 - 1) * V d (r + 1) - 4 * (d + 1) ^ 2 * V d r) * h0
  have per : Function.Periodic (fun r => (V d r : ZMod (4 * d ^ 2 + 8 * d + 1))) 12 :=
    fun r => (h6 (r + 6)).trans (by rw [h6, neg_neg])
  have key : ∀ s (y : ℤ), (V d s : ZMod (4 * d ^ 2 + 8 * d + 1)) = y →
      jacobiSym (V d (j * 12 + s)) (4 * d ^ 2 + 8 * d + 1) = jacobiSym y (4 * d ^ 2 + 8 * d + 1) :=
    fun s y h => jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).mp (by
      rw [← h, Nat.add_comm (j * 12)]; exact_mod_cast per.nat_mul j s))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (key 0 1 (by simp [V, VD])).trans (jacobiSym.one_left _)
  · rw [key 2 (-(2 * d)) ?_, jacobiSym.neg _ hDo, ZMod.χ₄_nat_one_mod_four hD4, h2d]; rfl
    simp only [V, VD]; push_cast; linear_combination h0
  · rw [key 3 (2 * d) ?_, h2d]
    simp only [V, VD]; push_cast; linear_combination (2 * (d : ZMod (4 * d ^ 2 + 8 * d + 1)) + 1) * h0
  · rw [key 5 (-1) ?_, jacobiSym.at_neg_one hDo, ZMod.χ₄_nat_one_mod_four hD4]
    simp only [V, VD]; push_cast
    linear_combination 2 * ((d : ZMod (4 * d ^ 2 + 8 * d + 1)) + 1) * (4 * d ^ 2 + 6 * d + 1) * h0

/-- `T_{k±1}(a)` is a nonresidue modulo `2 T_k(a) + 1` for `k ≡ 3, 9 (mod 24)`. -/
lemma symbol {d r : ℕ} (hd : d % 4 = 3) (hr : r % 12 = 1 ∨ r % 12 = 4) :
    jacobiSym (tr (d + 1) (2 * r + 2)) (2 * (d + 2) * V d r ^ 2 - 1) = -1 ∧
    jacobiSym (tr (d + 1) (2 * r)) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  have h := norm_eq d R
  have rel1 : (V d R : ℤ) ∣ V d (R + 1) ^ 2 + 2 * d :=
    ⟨2 * (d + 1) * V d (R + 1) - V d R, by linear_combination h⟩
  have rel2 : (V d (R + 2) : ℤ) ∣ V d (R + 1) ^ 2 + 2 * d :=
    ⟨V d R, by rw [V_add_two]; linear_combination h⟩
  have dplus : (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) ∣
      tr (d + 1) (2 * (R + 1 : ℕ) + 2) + (d + 2) * V d (R + 1) * V d R :=
    ⟨d + 1, by rw [(tr_odd d (R + 1)).2, V_add_two]; ring⟩
  have dminus : (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) ∣
      tr (d + 1) (2 * (R + 1 : ℕ)) + (d + 2) * V d (R + 1) * V d (R + 2) :=
    ⟨d + 1, by
      rw [show 2 * ((R + 1 : ℕ) : ℤ) = 2 * R + 2 by push_cast; ring, (tr_odd d R).2, V_add_two]; ring⟩
  rcases hr with hr | hr
  · obtain ⟨j, rfl⟩ : ∃ j, R = j * 12 := ⟨R / 12, by omega⟩
    obtain ⟨s0, s2, -, -⟩ := V_symbol_D hd j
    exact ⟨core hd (V_odd _ _).1 (V_odd _ _).1 rel1 dplus s0 (by simp only [V_chi hd]; split_ifs <;> omega),
      core hd (V_odd _ _).1 (V_odd _ _).1 rel2 dminus s2 (by simp only [V_chi hd]; split_ifs <;> omega)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, R = j * 12 + 3 := ⟨R / 12, by omega⟩
    obtain ⟨-, -, s3, s5⟩ := V_symbol_D hd j
    exact ⟨core hd (V_odd _ _).1 (V_odd _ _).1 rel1 dplus s3 (by simp only [V_chi hd]; split_ifs <;> omega),
      core hd (V_odd _ _).1 (V_odd _ _).1 rel2 dminus s5 (by simp only [V_chi hd]; split_ifs <;> omega)⟩

theorem tr_not_square {d n : ℕ} (hd : d % 4 = 3) (hn1 : 1 < n) (hn2 : n % 2 = 1) (hn3 : n % 3 ≠ 0)
    (x : ℤ) : tr (d + 1) n ≠ x ^ 2 := by
  intro hx
  -- `n = ε + 3 ^ c * q` with `ε = ±1`, `c ≥ 1`, `3 ∤ q`
  obtain ⟨ε, N, hε, hN, hN0, hN3⟩ : ∃ (ε : ℤ) (N : ℕ), (ε = 1 ∨ ε = -1) ∧ (n : ℤ) = ε + N ∧ N ≠ 0 ∧ 3 ∣ N := by
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h
    · exact ⟨1, n - 1, .inl rfl, by omega, by omega, by omega⟩
    · exact ⟨-1, n + 1, .inr rfl, by omega, by omega, by omega⟩
  obtain ⟨c, q, hq, hNq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 3 (by norm_num)
  obtain ⟨c, rfl⟩ : ∃ m, c = m + 1 := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero (by rintro rfl; omega))
  have h24 : ∀ m, 3 ^ (m + 1) % 24 = 3 ∨ 3 ^ (m + 1) % 24 = 9 := fun m => by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  obtain ⟨r, hr⟩ : Odd (3 ^ (c + 1)) := Odd.pow (by decide)
  have hk := h24 c
  rw [hr] at hk hNq
  obtain ⟨Q, s, hs, rfl⟩ : ∃ Q s, (s = 1 ∨ s = 2) ∧ q = 3 * Q + s := ⟨q / 3, q % 3, by omega, by omega⟩
  obtain ⟨hp, hm⟩ := symbol hd (show r % 12 = 1 ∨ r % 12 = 4 by omega)
  have hv : 0 < V d r := (V_odd d r).1.pos
  have hmod : ((2 * (d + 2) * V d r ^ 2 - 1 : ℕ) : ℤ) = 2 * tr (d + 1) (2 * r + 1) + 1 := by
    rw [Nat.cast_pred (by positivity), (tr_odd d r).1]; push_cast; ring
  have hper : Function.Periodic (fun i => jacobiSym (tr (d + 1) i) (2 * (d + 2) * V d r ^ 2 - 1))
      (3 * (2 * r + 1)) :=
    fun i => jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr (by rw [hmod]; exact period _ _ _)).symm
  have hg : ∀ e : ℤ, e = 1 ∨ e = -1 →
      jacobiSym (tr (d + 1) (2 * r + 1 + e)) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by
    rintro e (rfl | rfl)
    · exact hp
    · rwa [add_neg_cancel_right]
  have hn : jacobiSym (tr (d + 1) n) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by
    rcases hs with rfl | rfl
    · rw [show (n : ℤ) = 2 * r + 1 + ε + Q * (3 * (2 * r + 1)) by rw [hN, hNq]; push_cast; ring]
      exact (hper.nat_mul Q _).trans (hg ε hε)
    · rw [show (n : ℤ) = -(2 * r + 1 + -ε) + (Q + 1 : ℕ) * (3 * (2 * r + 1)) by rw [hN, hNq]; push_cast; ring]
      refine (hper.nat_mul _ _).trans ?_
      simp only [tr_neg]; exact hg (-ε) (by omega)
  rw [hx, jacobiSym.pow_left] at hn
  linarith [sq_nonneg (jacobiSym x (2 * (d + 2) * V d r ^ 2 - 1))]

end SqCheb

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 :=
  by
  intro p b x hp hp8 hb hb2 h
  obtain ⟨d, hd⟩ : ∃ d, b ^ 2 = d + 1 := Nat.exists_eq_add_one.mpr (by positivity)
  have h4 : 4 ∣ b ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero hb2) 2
  refine SqCheb.tr_not_square (d := d) (n := p) (by omega) hp.one_lt (by omega) (fun h3 => ?_) x ?_
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3)
    omega
  · rw [SqCheb.tr, show (d : ℤ) + 1 = (b : ℤ) ^ 2 by exact_mod_cast hd.symm]
    exact h
