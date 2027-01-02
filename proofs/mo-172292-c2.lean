import OMAStatements.S_mo_172292_c2
import Mathlib

namespace W5_172292

open Finset

/-- `P f e c L = ∏_{k < L} f (c + e k)`. -/
def P (f : ℤ → ℤ) (e c : ℤ) (L : ℕ) : ℤ := ∏ k ∈ range L, f (c + e * (k : ℤ))

lemma P_add (f : ℤ → ℤ) (e c : ℤ) (a b : ℕ) :
    P f e c (a + b) = P f e c a * P f e (c + e * a) b := by
  unfold P; rw [prod_range_add]; congr 1
  refine prod_congr rfl fun k _ => ?_
  congr 1; push_cast; ring

lemma P_succ (f : ℤ → ℤ) (e c : ℤ) (L : ℕ) :
    P f e c (L + 1) = P f e c L * f (c + e * L) := by
  unfold P; rw [prod_range_succ]

lemma P_shift (f : ℤ → ℤ) (e c D M : ℤ) (L : ℕ) (h : ∀ x, f (x + D) ≡ f x [ZMOD M]) :
    P f e (c + D) L ≡ P f e c L [ZMOD M] := by
  unfold P; refine Int.ModEq.prod fun k _ => ?_
  have := h (c + e * k); rwa [show c + e * (k:ℤ) + D = c + D + e * k by ring] at this

lemma double (A B : ℤ) (m : ℕ) (hA : A ≡ 1 [ZMOD 2 ^ (m + 1)]) (hB : B ≡ A [ZMOD 2 ^ (m + 2)]) :
    A * B ≡ 1 [ZMOD 2 ^ (m + 2)] := by
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨u, hu⟩ := hA; obtain ⟨w, hw⟩ := hB
  have hA' : A = 1 - 2 ^ (m + 1) * u := by linarith
  have hB' : B = A - 2 ^ (m + 2) * w := by linarith
  exact ⟨u - 2 ^ m * u ^ 2 + A * w, by rw [hB', hA']; ring⟩

lemma odd_add_even {c e : ℤ} (hc : Odd c) (he : Even e) (k : ℤ) : Odd (c + e * k) :=
  hc.add_even (he.mul_right k)

/-- blocks of length `2^n` repeat: `t` blocks give `1` as well. -/
lemma P_mul (f : ℤ → ℤ) (e M : ℤ) (n : ℕ) (he : Even e)
    (h : ∀ c, Odd c → P f e c (2 ^ n) ≡ 1 [ZMOD M]) :
    ∀ t : ℕ, ∀ c, Odd c → P f e c (2 ^ n * t) ≡ 1 [ZMOD M] := by
  intro t; induction t with
  | zero => intro c _; simp [P]
  | succ t ih =>
    intro c hc
    rw [show 2 ^ n * (t + 1) = 2 ^ n * t + 2 ^ n by ring, P_add]
    simpa using (ih c hc).mul (h _ (odd_add_even hc he _))

/-- `∏_{k < 2^n} (c + 4k) ≡ 1 (mod 2^(n+1))` for odd `c`. -/
lemma G (n : ℕ) : ∀ c, Odd c → P (fun x => x) 4 c (2 ^ n) ≡ 1 [ZMOD 2 ^ (n + 1)] := by
  induction n with
  | zero =>
    intro c hc
    simp only [pow_zero, zero_add, pow_one, P, range_one, prod_singleton]
    push_cast; simp only [add_zero]
    exact Int.odd_iff.mp hc
  | succ n ih =>
    intro c hc
    rw [show (2:ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, P_add]
    refine double _ _ _ (ih c hc) ?_
    have := P_shift (fun x => x) 4 c (2 ^ (n + 2)) (2 ^ (n + 2)) (2 ^ n)
      (fun x => by simp [Int.ModEq, Int.add_emod_right])
    convert this using 2
    push_cast; ring

/-- pairs of consecutive odd numbers: `∏_{k<L} (c+4k)(c+4k+2)`. -/
def pr (x : ℤ) : ℤ := x * (x + 2)

lemma O_eq_H (c : ℤ) (L : ℕ) : P (fun x => x) 2 c (2 * L) = P pr 4 c L := by
  induction L with
  | zero => simp [P]
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, P_succ, P_succ, ih, P_succ]
    simp only [pr]; push_cast; ring

lemma H (n : ℕ) : ∀ c, Odd c → P pr 4 c (2 ^ (n + 1)) ≡ 1 [ZMOD 2 ^ (n + 3)] := by
  induction n with
  | zero =>
    intro c hc
    obtain ⟨a, rfl⟩ := hc
    simp only [P, pr, zero_add, pow_one, prod_range_succ, range_zero, prod_empty]
    rw [Int.modEq_iff_dvd]
    refine ⟨-((2*a^2+8*a+3)*(a^2+4*a+2) + 4*a^2+16*a+7), ?_⟩
    norm_num; ring
  | succ n ih =>
    intro c hc
    rw [show (2:ℕ) ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) by ring, P_add]
    refine double _ _ (n + 2) (ih c hc) ?_
    have := P_shift pr 4 c (2 ^ (n + 3)) (2 ^ (n + 4)) (2 ^ (n + 1))
      (fun x => by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(x + 1 + 2 ^ (n + 2)), by simp only [pr]; ring⟩)
    convert this using 2
    push_cast; ring

/-- `2^(n+2)` consecutive odd numbers multiply to `1 (mod 2^(n+3))`. -/
lemma O (n : ℕ) (c : ℤ) (hc : Odd c) : P (fun x => x) 2 c (2 ^ (n + 2)) ≡ 1 [ZMOD 2 ^ (n + 3)] := by
  rw [show (2:ℕ) ^ (n + 2) = 2 * 2 ^ (n + 1) by ring, O_eq_H]; exact H n c hc

lemma P_odd (c e : ℤ) (hc : Odd c) (he : Even e) (L : ℕ) : Odd (P (fun x => x) e c L) := by
  unfold P; induction L with
  | zero => simp
  | succ L ih => rw [prod_range_succ]; exact ih.mul (odd_add_even hc he _)

lemma coprime_of_odd (k : ℕ) {v : ℤ} (hv : Odd v) : IsCoprime ((2:ℤ) ^ k) v := by
  obtain ⟨a, rfl⟩ := hv
  exact IsCoprime.pow_left ⟨-a, 1, by ring⟩

lemma cross {x y : ℚ} {u v u' v' : ℤ} (k : ℕ) (hv : Odd v) (hv' : Odd v')
    (hx : x * v = u) (hy : y * v' = u') (h : u * v' ≡ u' * v [ZMOD 2 ^ k]) :
    OMA.S_mo_172292_c2.ratCongruent (2 ^ k) x y := by
  unfold OMA.S_mo_172292_c2.ratCongruent
  have hx' : x.num * v = u * x.den := by
    have : (x.num : ℚ) * v = u * x.den := by
      rw [← hx]; nth_rw 2 [← Rat.num_div_den x]; field_simp
    exact_mod_cast this
  have hy' : y.num * v' = u' * y.den := by
    have : (y.num : ℚ) * v' = u' * y.den := by
      rw [← hy]; nth_rw 2 [← Rat.num_div_den y]; field_simp
    exact_mod_cast this
  rw [Int.modEq_iff_dvd] at h ⊢
  push_cast
  have key : (v * v') * (y.num * x.den - x.num * y.den) = (x.den * y.den) * (u' * v - u * v') := by
    linear_combination (↑x.den * v) * hy' - (↑y.den * v') * hx'
  have hd : (2:ℤ) ^ k ∣ (v * v') * (y.num * x.den - x.num * y.den) := by
    rw [key]; exact h.mul_left _
  exact (coprime_of_odd k (hv.mul hv')).dvd_of_dvd_mul_left hd

end W5_172292

open W5_172292 in
theorem OMA.solution : type_of% @OMA.S_mo_172292_c2.main := by
  intro b ⟨h0, hr⟩
  -- axis i = 0
  have ax0 : ∀ j, b 0 j * (P (fun x => x) 2 3 j : ℚ) = (((-1 : ℤ) ^ j : ℤ) : ℚ) := by
    intro j; induction j with
    | zero => simp [P, h0]
    | succ j ih =>
      have r := hr 0 (j + 1)
      simp only [CharP.cast_eq_zero, mul_zero, zero_add, zero_mul, zero_sub, Nat.add_sub_cancel] at r
      push_cast at r
      have hj : (j : ℚ) + 1 ≠ 0 := by positivity
      have r' : (2 * (j : ℚ) + 3) * b 0 (j + 1) = - b 0 j := by
        apply mul_left_cancel₀ hj; linear_combination r
      rw [P_succ]; push_cast at ih ⊢
      rw [pow_succ, ← ih]; linear_combination (P (fun x => x) 2 3 j : ℚ) * r'
  -- axis j = 0
  have ax1 : ∀ i, b i 0 * (P (fun x => x) 4 5 i : ℚ) = 1 := by
    intro i; induction i with
    | zero => simp [P, h0]
    | succ i ih =>
      have r := hr (i + 1) 0
      simp only [CharP.cast_eq_zero, mul_zero, add_zero, zero_mul, sub_zero, Nat.add_sub_cancel] at r
      push_cast at r
      have hi : 2 * ((i : ℚ) + 1) ≠ 0 := by positivity
      have r' : (4 * (i : ℚ) + 5) * b (i + 1) 0 = b i 0 := by
        apply mul_left_cancel₀ hi; linear_combination r
      rw [P_succ]; push_cast
      rw [← ih]; linear_combination (P (fun x => x) 4 5 i : ℚ) * r'
  have odd3 : Odd (3:ℤ) := by decide
  have odd5 : Odd (5:ℤ) := by decide
  have ev2 : Even (2:ℤ) := by decide
  have ev4 : Even (4:ℤ) := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro n j j₂ hn hj
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    wlog hle : j ≤ j₂ generalizing j j₂
    · exact (this j₂ j hj.symm (by omega)).symm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hj
    obtain rfl : j₂ = j + 2 ^ (m + 2) * t := by omega
    refine cross (m + 2 + 1) (P_odd _ _ odd3 ev2 _) (P_odd _ _ odd3 ev2 _) (ax0 j) (ax0 _) ?_
    rw [P_add, pow_add (-1 : ℤ) j, pow_mul, show (-1:ℤ) ^ 2 ^ (m + 2) = 1 by
      rw [pow_succ', pow_mul]; simp]
    simp only [one_pow, mul_one]
    have hQ := P_mul (fun x => x) 2 _ (m + 2) ev2 (O m) t (3 + 2 * j)
      (odd3.add_even (ev2.mul_right _))
    calc (-1) ^ j * (P (fun x => x) 2 3 j * P (fun x => x) 2 (3 + 2 * ↑j) (2 ^ (m + 2) * t))
        ≡ (-1) ^ j * (P (fun x => x) 2 3 j * 1) [ZMOD 2 ^ (m + 2 + 1)] :=
          (hQ.mul_left _).mul_left _
      _ = _ := by ring
  · intro n i i₂ hi
    wlog hle : i ≤ i₂ generalizing i i₂
    · exact (this i₂ i hi.symm (by omega)).symm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hi
    obtain rfl : i₂ = i + 2 ^ n * t := by omega
    refine cross (n + 1) (P_odd _ _ odd5 ev4 _) (P_odd _ _ odd5 ev4 _) (ax1 i) (ax1 _) ?_
    rw [P_add]
    have hQ := P_mul (fun x => x) 4 _ n ev4 (G n) t (5 + 4 * i)
      (odd5.add_even (ev4.mul_right _))
    calc 1 * (P (fun x => x) 4 5 i * P (fun x => x) 4 (5 + 4 * ↑i) (2 ^ n * t))
        ≡ 1 * (P (fun x => x) 4 5 i * 1) [ZMOD 2 ^ (n + 1)] := (hQ.mul_left _).mul_left _
      _ = _ := by ring
  · have e2 : b 0 2 = 1 / 15 := by
      have := ax0 2
      simp [P, Finset.prod_range_succ] at this
      linarith
    rw [e2, h0]
    unfold OMA.S_mo_172292_c2.ratCongruent
    rw [one_div, Rat.inv_ofNat_num, Rat.inv_ofNat_den]
    decide
