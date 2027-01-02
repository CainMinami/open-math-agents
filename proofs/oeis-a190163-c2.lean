import OMAStatements.S_oeis_a190163_c2
import Mathlib

open PowerSeries

noncomputable abbrev pA : PowerSeries ℚ := (1 - 5 * X + 7 * X ^ 2 - 3 * X ^ 3 + 5 * X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6 : ℚ⟦X⟧)
noncomputable abbrev pB : PowerSeries ℚ := (X - 4 * X ^ 2 + 4 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5 - 4 * X ^ 6 + X ^ 7 : ℚ⟦X⟧)
noncomputable abbrev pC : PowerSeries ℚ := (2 * X - 8 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 4 + 8 * X ^ 5 - 8 * X ^ 6 + 2 * X ^ 7 : ℚ⟦X⟧)

-- Problem: A190163: Number of subwords of type dh^ju (j>=1), where u=(1,1), h=(1,0), and d=(1,-1), in all peakless Motzkin paths of length n (can be easily expressed using RNA secondary structure terminology).
-- Upstream: formal-conjectures statements/oeis-a190163.lean:0 (declaration OMA.S_oeis_a190163.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The generating function G satisfies a polynomial equation Phi(x, G) = 0. Differentiating it
repeatedly expresses the derivatives of G through G, with the partial derivative of Phi in G as
denominator. Substituting into the differential operator read off the recurrence and reducing
modulo Phi gives a polynomial identity, so the operator maps G to a polynomial rho. The
recurrence is the coefficient of a power of x in that equation, beyond the degree of rho. -/

namespace A190163Aux

open PowerSeries

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem key (G : ℚ⟦X⟧)
    (hP : (-X ^ 7 : ℚ⟦X⟧) + pA * G + pB * G ^ 2 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) :
    (-4 * X ^ 2 + 13 * X ^ 3 - 7 * X ^ 4 + 5 * X ^ 5 - 13 * X ^ 6 + 7 * X ^ 7 - X ^ 8) * derivative ℚ (derivative ℚ G) + (20 * X - 46 * X ^ 2 + 17 * X ^ 3 - 6 * X ^ 4 - 14 * X ^ 5 + 13 * X ^ 6 - 2 * X ^ 7) * derivative ℚ G + (28 - 44 * X + 35 * X ^ 2 - 11 * X ^ 3 + 7 * X ^ 4) * G =
      0 := by
  have hd1 := congrArg (derivative ℚ) hP
  simp only [pA,pB,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,map_add,map_sub,
    map_neg,map_zero,Derivation.map_one_eq_zero,derivative_X,dnum,
    mul_one,mul_zero,add_zero,Nat.cast_ofNat,Nat.reduceSub] at hd1
  have hd2 := congrArg (derivative ℚ) hd1
  simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,map_add,map_sub,
    map_neg,map_zero,Derivation.map_one_eq_zero,derivative_X,dnum,
    mul_one,mul_zero,add_zero,Nat.cast_ofNat,Nat.reduceSub] at hd2
  have hfull : (pA + pC * G) ^ 3 * ((-4 * X ^ 2 + 13 * X ^ 3 - 7 * X ^ 4 + 5 * X ^ 5 - 13 * X ^ 6 + 7 * X ^ 7 - X ^ 8) * derivative ℚ (derivative ℚ G) + (20 * X - 46 * X ^ 2 + 17 * X ^ 3 - 6 * X ^ 4 - 14 * X ^ 5 + 13 * X ^ 6 - 2 * X ^ 7) * derivative ℚ G + (28 - 44 * X + 35 * X ^ 2 - 11 * X ^ 3 + 7 * X ^ 4) * G - (0)) = 0 := by
    simp only [pA,pB,pC] at *
    linear_combination ((28 - 224 * X + 413 * X ^ 2 + 1190 * X ^ 3 - 6223 * X ^ 4 + 12467 * X ^ 5 - 21553 * X ^ 6 + 39179 * X ^ 7 - 54439 * X ^ 8 + 60865 * X ^ 9 - 73213 * X ^ 10 + 79555 * X ^ 11 - 66493 * X ^ 12 + 55979 * X ^ 13 - 47824 * X ^ 14 + 30485 * X ^ 15 - 16576 * X ^ 16 + 9926 * X ^ 17 - 4522 * X ^ 18 + 1078 * X ^ 19 - 98 * X ^ 20 : ℚ⟦X⟧) + (120 * X - 786 * X ^ 2 + 812 * X ^ 3 + 5302 * X ^ 4 - 19012 * X ^ 5 + 34390 * X ^ 6 - 60308 * X ^ 7 + 100484 * X ^ 8 - 125264 * X ^ 9 + 134996 * X ^ 10 - 151104 * X ^ 11 + 145972 * X ^ 12 - 111016 * X ^ 13 + 80734 * X ^ 14 - 57772 * X ^ 15 + 31046 * X ^ 16 - 10316 * X ^ 17 + 1862 * X ^ 18 - 140 * X ^ 19 : ℚ⟦X⟧) * G + (120 * X ^ 2 - 666 * X ^ 3 + 266 * X ^ 4 + 5022 * X ^ 5 - 14270 * X ^ 6 + 24862 * X ^ 7 - 44974 * X ^ 8 + 70844 * X ^ 9 - 84060 * X ^ 10 + 92140 * X ^ 11 - 101820 * X ^ 12 + 93436 * X ^ 13 - 70116 * X ^ 14 + 51518 * X ^ 15 - 35470 * X ^ 16 + 17878 * X ^ 17 - 5606 * X ^ 18 + 966 * X ^ 19 - 70 * X ^ 20 : ℚ⟦X⟧) * G ^ 2) * hP +
      ((20 * X - 286 * X ^ 2 + 1699 * X ^ 3 - 5486 * X ^ 4 + 10969 * X ^ 5 - 16451 * X ^ 6 + 24505 * X ^ 7 - 35831 * X ^ 8 + 41575 * X ^ 9 - 41341 * X ^ 10 + 43861 * X ^ 11 - 42319 * X ^ 12 + 31681 * X ^ 13 - 22829 * X ^ 14 + 17236 * X ^ 15 - 10049 * X ^ 16 + 4270 * X ^ 17 - 1754 * X ^ 18 + 670 * X ^ 19 - 154 * X ^ 20 + 14 * X ^ 21 : ℚ⟦X⟧) + (8 * X ^ 3 - 98 * X ^ 4 + 496 * X ^ 5 - 1366 * X ^ 6 + 2400 * X ^ 7 - 3450 * X ^ 8 + 5132 * X ^ 9 - 6956 * X ^ 10 + 7432 * X ^ 11 - 7284 * X ^ 12 + 7448 * X ^ 13 - 6556 * X ^ 14 + 4600 * X ^ 15 - 3138 * X ^ 16 + 2136 * X ^ 17 - 1094 * X ^ 18 + 344 * X ^ 19 - 58 * X ^ 20 + 4 * X ^ 21 : ℚ⟦X⟧) * (derivative ℚ G) + (96 * X ^ 2 - 1204 * X ^ 3 + 6254 * X ^ 4 - 17698 * X ^ 5 + 31788 * X ^ 6 - 45876 * X ^ 7 + 67974 * X ^ 8 - 93226 * X ^ 9 + 100994 * X ^ 10 - 98758 * X ^ 11 + 100990 * X ^ 12 - 90266 * X ^ 13 + 63970 * X ^ 14 - 43434 * X ^ 15 + 29784 * X ^ 16 - 15648 * X ^ 17 + 5086 * X ^ 18 - 890 * X ^ 19 + 64 * X ^ 20 : ℚ⟦X⟧) * G + (16 * X ^ 4 - 180 * X ^ 5 + 828 * X ^ 6 - 2068 * X ^ 7 + 3396 * X ^ 8 - 4908 * X ^ 9 + 7348 * X ^ 10 - 9480 * X ^ 11 + 9816 * X ^ 12 - 9800 * X ^ 13 + 9864 * X ^ 14 - 8280 * X ^ 15 + 5752 * X ^ 16 - 3972 * X ^ 17 + 2604 * X ^ 18 - 1252 * X ^ 19 + 372 * X ^ 20 - 60 * X ^ 21 + 4 * X ^ 22 : ℚ⟦X⟧) * G * (derivative ℚ G) + (104 * X ^ 3 - 1190 * X ^ 4 + 5590 * X ^ 5 - 14302 * X ^ 6 + 23946 * X ^ 7 - 34626 * X ^ 8 + 51722 * X ^ 9 - 67628 * X ^ 10 + 70828 * X ^ 11 - 70428 * X ^ 12 + 71108 * X ^ 13 - 60628 * X ^ 14 + 42412 * X ^ 15 - 29166 * X ^ 16 + 19326 * X ^ 17 - 9542 * X ^ 18 + 2930 * X ^ 19 - 490 * X ^ 20 + 34 * X ^ 21 : ℚ⟦X⟧) * G ^ 2) * hd1 +
      ((-4 * X ^ 2 + 53 * X ^ 3 - 293 * X ^ 4 + 886 * X ^ 5 - 1680 * X ^ 6 + 2445 * X ^ 7 - 3571 * X ^ 8 + 5039 * X ^ 9 - 5633 * X ^ 10 + 5441 * X ^ 11 - 5567 * X ^ 12 + 5159 * X ^ 13 - 3697 * X ^ 14 + 2472 * X ^ 15 - 1734 * X ^ 16 + 949 * X ^ 17 - 317 * X ^ 18 + 56 * X ^ 19 - 4 * X ^ 20 : ℚ⟦X⟧) + (-16 * X ^ 3 + 196 * X ^ 4 - 992 * X ^ 5 + 2732 * X ^ 6 - 4800 * X ^ 7 + 6900 * X ^ 8 - 10264 * X ^ 9 + 13912 * X ^ 10 - 14864 * X ^ 11 + 14568 * X ^ 12 - 14896 * X ^ 13 + 13112 * X ^ 14 - 9200 * X ^ 15 + 6276 * X ^ 16 - 4272 * X ^ 17 + 2188 * X ^ 18 - 688 * X ^ 19 + 116 * X ^ 20 - 8 * X ^ 21 : ℚ⟦X⟧) * G + (-16 * X ^ 4 + 180 * X ^ 5 - 828 * X ^ 6 + 2068 * X ^ 7 - 3396 * X ^ 8 + 4908 * X ^ 9 - 7348 * X ^ 10 + 9480 * X ^ 11 - 9816 * X ^ 12 + 9800 * X ^ 13 - 9864 * X ^ 14 + 8280 * X ^ 15 - 5752 * X ^ 16 + 3972 * X ^ 17 - 2604 * X ^ 18 + 1252 * X ^ 19 - 372 * X ^ 20 + 60 * X ^ 21 - 4 * X ^ 22 : ℚ⟦X⟧) * G ^ 2) * hd2
  have hPG : pA + pC * G ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [pA, pC, h0] at h'
  have h2 := (mul_eq_zero.mp hfull).resolve_left (pow_ne_zero 3 hPG)
  linear_combination h2

end A190163Aux


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Mathar's recurrence for the coefficients of every such G (the former edition's theorem; the
proof is the one on main). -/
theorem pa_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (T - 1) ^ 2 →
    ∀ n : ℕ, 6 ≤ n →
      (28 + 24 * (n : ℚ) - 4 * (n : ℚ) ^ 2) * coeff n G + (28 - 85 * (n : ℚ) + 13 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-41 + 52 * (n : ℚ) - 7 * (n : ℚ) ^ 2) * coeff (n - 2) G + (67 - 41 * (n : ℚ) + 5 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-197 + 103 * (n : ℚ) - 13 * (n : ℚ) ^ 2) * coeff (n - 4) G + (145 - 64 * (n : ℚ) + 7 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (-30 + 11 * (n : ℚ) - (n : ℚ) ^ 2) * coeff (n - 6) G = 0 := by
  intro T G hT hG n hn
  have hN1 : ((1) + (-1) * X + (-1) * X ^ 2 * T ^ 2 + (1) * X ^ 3 * T ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [] at h'
  have hM : ((-1 : PowerSeries ℚ) * X ^ 14) * (((1) + (-1) * X + (-1) * X ^ 2 * T ^ 2 + (1) * X ^ 3 * T ^ 2) ^ 2 * ((-X ^ 7 : PowerSeries ℚ) + pA * G + pB * G ^ 2)) = 0 := by
    simp only [pA, pB] at *
    linear_combination ((1) * X ^ 19 * T ^ 2 + (-1) * X ^ 19 * T ^ 3 + (-6) * X ^ 20 * T ^ 2 + (5) * X ^ 20 * T ^ 3 + (-1) * X ^ 21 + (-1) * X ^ 21 * T + (11) * X ^ 21 * T ^ 2 + (-6) * X ^ 21 * T ^ 3 + (-2) * X ^ 21 * T ^ 4 + (1) * X ^ 21 * T ^ 5 + (2) * X ^ 22 + (3) * X ^ 22 * T + (-6) * X ^ 22 * T ^ 2 + (-3) * X ^ 22 * T ^ 3 + (10) * X ^ 22 * T ^ 4 + (-5) * X ^ 22 * T ^ 5 + (-1) * X ^ 23 + (-4) * X ^ 23 * T + (3) * X ^ 23 * T ^ 2 + (5) * X ^ 23 * T ^ 3 + (-13) * X ^ 23 * T ^ 4 + (5) * X ^ 23 * T ^ 5 + (1) * X ^ 23 * T ^ 6 + (3) * X ^ 24 * T + (-8) * X ^ 24 * T ^ 2 + (4) * X ^ 24 * T ^ 3 + (6) * X ^ 24 * T ^ 5 + (-4) * X ^ 24 * T ^ 6 + (-1) * X ^ 25 * T + (4) * X ^ 25 * T ^ 2 + (1) * X ^ 25 * T ^ 3 + (-6) * X ^ 25 * T ^ 5 + (4) * X ^ 25 * T ^ 6 + (2) * X ^ 26 * T ^ 2 + (-9) * X ^ 26 * T ^ 3 + (10) * X ^ 26 * T ^ 4 + (-2) * X ^ 26 * T ^ 5 + (-2) * X ^ 26 * T ^ 6 + (-1) * X ^ 27 * T ^ 2 + (2) * X ^ 27 * T ^ 3 + (2) * X ^ 27 * T ^ 4 + (-7) * X ^ 27 * T ^ 5 + (4) * X ^ 27 * T ^ 6 + (3) * X ^ 28 * T ^ 3 + (-10) * X ^ 28 * T ^ 4 + (11) * X ^ 28 * T ^ 5 + (-4) * X ^ 28 * T ^ 6 + (-1) * X ^ 29 * T ^ 3 + (3) * X ^ 29 * T ^ 4 + (-3) * X ^ 29 * T ^ 5 + (1) * X ^ 29 * T ^ 6) * hT +
      ((-1) * X ^ 14 + (6) * X ^ 15 + (-1) * X ^ 15 * G + (-12) * X ^ 16 + (1) * X ^ 16 * T ^ 2 + (5) * X ^ 16 * G + (10) * X ^ 17 + (-6) * X ^ 17 * T ^ 2 + (-8) * X ^ 17 * G + (1) * X ^ 17 * G * T ^ 2 + (-8) * X ^ 18 + (12) * X ^ 18 * T ^ 2 + (6) * X ^ 18 * G + (-5) * X ^ 18 * G * T ^ 2 + (12) * X ^ 19 + (-10) * X ^ 19 * T ^ 2 + (-6) * X ^ 19 * G + (8) * X ^ 19 * G * T ^ 2 + (-9) * X ^ 20 + (7) * X ^ 20 * T ^ 2 + (2) * X ^ 20 * T ^ 3 + (-1) * X ^ 20 * T ^ 4 + (8) * X ^ 20 * G + (-6) * X ^ 20 * G * T ^ 2 + (2) * X ^ 21 + (-8) * X ^ 21 * T ^ 2 + (-8) * X ^ 21 * T ^ 3 + (4) * X ^ 21 * T ^ 4 + (-5) * X ^ 21 * G + (6) * X ^ 21 * G * T ^ 2 + (5) * X ^ 22 * T ^ 2 + (8) * X ^ 22 * T ^ 3 + (-4) * X ^ 22 * T ^ 4 + (1) * X ^ 22 * G + (-8) * X ^ 22 * G * T ^ 2 + (-4) * X ^ 23 * T ^ 3 + (2) * X ^ 23 * T ^ 4 + (5) * X ^ 23 * G * T ^ 2 + (-4) * X ^ 24 * T ^ 2 + (8) * X ^ 24 * T ^ 3 + (-4) * X ^ 24 * T ^ 4 + (-1) * X ^ 24 * G * T ^ 2 + (4) * X ^ 25 * T ^ 2 + (-8) * X ^ 25 * T ^ 3 + (4) * X ^ 25 * T ^ 4 + (-1) * X ^ 26 * T ^ 2 + (2) * X ^ 26 * T ^ 3 + (-1) * X ^ 26 * T ^ 4) * hG
  have hLne : ((-1 : PowerSeries ℚ) * X ^ 14) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 14 X_ne_zero)
  have hP : (-X ^ 7 : PowerSeries ℚ) + pA * G + pB * G ^ 2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hM).resolve_left hLne)).resolve_left (pow_ne_zero 2 hN1)
  have h0c : constantCoeff G = (0 : ℚ) := by
    have h := congrArg constantCoeff hG
    simpa using h
  have e := congrArg (coeff n) (A190163Aux.key G hP h0c)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul,sub_mul,mul_assoc,← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul',coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero] <;>
    linear_combination e

namespace OMA.P_oeis_a190163_c2

open OMA.S_oeis_a190163_c2 PowerSeries

/-- Paths from height `h` after a step `s`. -/
def W (s : Step) (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ Peakless (s :: p)

lemma W_nil (s : Step) (h : ℕ) : W s h [] ↔ h = 0 := by cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_U (s : Step) (h : ℕ) (p : List Step) : W s h (Step.U :: p) ↔ W Step.U (h + 1) p := by
  cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_H (s : Step) (h : ℕ) (p : List Step) : W s h (Step.H :: p) ↔ W Step.H h p := by
  cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_D (s : Step) (h : ℕ) (p : List Step) :
    W s (h + 1) (Step.D :: p) ↔ s ≠ Step.U ∧ W Step.H h p := by
  cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_D0 (s : Step) (p : List Step) : ¬ W s 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_UD (h : ℕ) (p : List Step) : ¬ W Step.U h (Step.D :: p) := by
  rcases h with _ | h
  · exact W_D0 _ _
  · simp [W_D]

/-- The first step is H and the rest starts with H's and a U. -/
def hu1 : List Step → Bool
  | Step.H :: q => hThenU q
  | _ => false

lemma dhu_U (p : List Step) : dhu (Step.U :: p) = dhu p := by simp [dhu]
lemma dhu_H (p : List Step) : dhu (Step.H :: p) = dhu p := by
  rcases p with _ | ⟨s, q⟩
  · simp [dhu]
  · simp [dhu]
lemma dhu_D (p : List Step) : dhu (Step.D :: p) = dhu p + (if hu1 p then 1 else 0) := by
  rcases p with _ | ⟨s, q⟩
  · simp [dhu, hu1]
  · rcases s
    · simp [dhu, hu1]
    · cases hb : hThenU q <;> (simp [dhu, hu1, dhu_H, hb]; try omega)
    · simp [dhu, hu1]

lemma dhu_le : ∀ p : List Step, dhu p ≤ p.length
  | [] => by simp [dhu]
  | Step.U :: r => by have := dhu_le r; rw [dhu_U]; simp only [List.length_cons]; omega
  | Step.H :: r => by have := dhu_le r; rw [dhu_H]; simp only [List.length_cons]; omega
  | Step.D :: r => by
    have := dhu_le r
    have h1 : (if hu1 r then 1 else 0) ≤ r.length := by
      rcases r with _ | ⟨s, q⟩
      · simp [hu1]
      · split_ifs <;> simp
    rw [dhu_D]; simp only [List.length_cons]
    split_ifs at h1 ⊢ <;> omega

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H)
      ++ (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (s :: q) => by
    have ih := mem_ws n q
    cases s <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · intro a ha hb
      simp only [List.mem_append, List.mem_map] at ha hb
      obtain ⟨c, _, rfl⟩ := hb
      rcases ha with ⟨b, _, hb⟩ | ⟨b, _, hb⟩ <;> cases hb

lemma sum_ite_add1 (l : List (List Step)) (P : List Step → Prop) [DecidablePred P]
    (F G : List Step → ℕ) :
    (l.map fun p => if P p then F p + G p else 0).sum
      = (l.map fun p => if P p then F p else 0).sum + (l.map fun p => if P p then G p else 0).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases hq : P q <;> simp [hq] <;> ring

open Classical in
/-- The paths of length `L` from height `h` after a step `s`. -/
noncomputable def f (s : Step) (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W s h p then 1 else 0)).sum

open Classical in
/-- Their subwords dh^ju. -/
noncomputable def T (s : Step) (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W s h p then dhu p else 0)).sum

open Classical in
/-- The paths after an H step that start with H's and a U. -/
noncomputable def K (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W Step.H h p then (if hThenU p then 1 else 0) else 0)).sum

open Classical in
/-- The paths after an H step that start with an H, then H's and a U. -/
noncomputable def N (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W Step.H h p then (if hu1 p then 1 else 0) else 0)).sum

lemma f_zero (s : Step) (h : ℕ) : f s 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [f, ws, W_nil, h0]

lemma T_zero (s : Step) (h : ℕ) : T s 0 h = 0 := by
  classical
  simp [T, ws, dhu]

lemma K_zero (h : ℕ) : K 0 h = 0 := by
  classical
  simp [K, ws, hThenU]

lemma N_zero (h : ℕ) : N 0 h = 0 := by
  classical
  simp [N, ws, hu1]

lemma fU_succ (L h : ℕ) : f Step.U (L + 1) h = f Step.U L (h + 1) + f Step.H L h := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_UD]

lemma fH_succ (L h : ℕ) :
    f Step.H (L + 1) (h + 1) = f Step.U L (h + 2) + f Step.H L (h + 1) + f Step.H L h := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D, add_assoc]

lemma fH_succ0 (L : ℕ) : f Step.H (L + 1) 0 = f Step.U L 1 + f Step.H L 0 := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0]

lemma TU_succ (L h : ℕ) : T Step.U (L + 1) h = T Step.U L (h + 1) + T Step.H L h := by
  classical
  simp [T, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_UD, dhu_U, dhu_H]

lemma TH_succ (L h : ℕ) :
    T Step.H (L + 1) (h + 1) = T Step.U L (h + 2) + T Step.H L (h + 1) + (T Step.H L h + N L h) := by
  classical
  simp only [T, N, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_H,
    W_D, dhu_U, dhu_H, dhu_D]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  rw [sum_ite_add1]

lemma TH_succ0 (L : ℕ) : T Step.H (L + 1) 0 = T Step.U L 1 + T Step.H L 0 := by
  classical
  simp [T, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0, dhu_U, dhu_H]

lemma K_succ (L h : ℕ) : K (L + 1) h = f Step.U L (h + 1) + K L h := by
  classical
  rcases h with _ | h
  all_goals simp [K, f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0, W_D, hThenU, hu1]
  all_goals (congr 1; try (apply List.map_congr_left; intro p _; split_ifs <;> first | rfl | simp_all))

lemma N_succ (L h : ℕ) : N (L + 1) h = K L h := by
  classical
  rcases h with _ | h
  all_goals simp [N, K, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0, W_D, hThenU, hu1]
  all_goals (congr 1; try (apply List.map_congr_left; intro p _; split_ifs <;> first | rfl | simp_all))

/-- The generating functions by length. -/
noncomputable def Φ (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (f s L h : ℚ)
noncomputable def Θ (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (T s L h : ℚ)
noncomputable def Ks (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (K L h : ℚ)
noncomputable def Ns (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (N L h : ℚ)

lemma ΦU_eq (h : ℕ) : Φ Step.U h = C (if h = 0 then 1 else 0) + X * (Φ Step.U (h + 1) + Φ Step.H h) := by
  ext n
  rcases n with _ | n
  · by_cases h0 : h = 0 <;> simp [Φ, f_zero, h0]
  · rw [map_add, coeff_succ_X_mul, coeff_C, if_neg (by omega)]
    simp only [Φ, coeff_mk, map_add, fU_succ]
    push_cast; ring

lemma ΦH_succ (h : ℕ) : Φ Step.H (h + 1) = X * (Φ Step.U (h + 2) + Φ Step.H (h + 1) + Φ Step.H h) := by
  ext n
  rcases n with _ | n
  · simp [Φ, f_zero]
  · rw [coeff_succ_X_mul]
    simp only [Φ, coeff_mk, map_add, fH_succ]
    push_cast; ring

lemma ΦH_zero : Φ Step.H 0 = 1 + X * (Φ Step.U 1 + Φ Step.H 0) := by
  ext n
  rcases n with _ | n
  · simp [Φ, f_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega)]
    simp only [Φ, coeff_mk, map_add, fH_succ0]
    push_cast; ring

lemma ΘU_eq (h : ℕ) : Θ Step.U h = X * (Θ Step.U (h + 1) + Θ Step.H h) := by
  ext n
  rcases n with _ | n
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, coeff_mk, map_add, TU_succ]
    push_cast; ring

lemma ΘH_succ (h : ℕ) :
    Θ Step.H (h + 1) = X * (Θ Step.U (h + 2) + Θ Step.H (h + 1) + (Θ Step.H h + Ns h)) := by
  ext n
  rcases n with _ | n
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, Ns, coeff_mk, map_add, TH_succ]
    push_cast; ring

lemma ΘH_zero : Θ Step.H 0 = X * (Θ Step.U 1 + Θ Step.H 0) := by
  ext n
  rcases n with _ | n
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, coeff_mk, map_add, TH_succ0]
    push_cast; ring

lemma Ks_eq (h : ℕ) : Ks h = X * (Φ Step.U (h + 1) + Ks h) := by
  ext n
  rcases n with _ | n
  · simp [Ks, K_zero]
  · rw [coeff_succ_X_mul]
    simp only [Ks, Φ, coeff_mk, map_add, K_succ]
    push_cast; ring

lemma Ns_eq (h : ℕ) : Ns h = X * Ks h := by
  ext n
  rcases n with _ | n
  · simp [Ns, N_zero]
  · rw [coeff_succ_X_mul]
    simp only [Ns, Ks, coeff_mk, N_succ]

lemma xz (E : ℚ⟦X⟧) (hE : ∀ n : ℕ, X ^ n ∣ E) : E = 0 := by
  ext n
  have := (X_pow_dvd_iff.1 (hE (n + 1))) n (by omega)
  simpa using this

lemma uniq2 (DU DH : ℕ → ℚ⟦X⟧) (hU : ∀ h, DU h = X * (DU (h + 1) + DH h))
    (hH0 : DH 0 = X * (DU 1 + DH 0)) (hHs : ∀ h, DH (h + 1) = X * (DU (h + 2) + DH (h + 1) + DH h)) :
    ∀ h, DU h = 0 ∧ DH h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ DU h ∧ X ^ n ∣ DH h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      refine ⟨by rw [hU h]; exact xs _ (dvd_add (ih _).1 (ih _).2), ?_⟩
      rcases h with _ | h
      · rw [hH0]; exact xs _ (dvd_add (ih _).1 (ih _).2)
      · rw [hHs h]; exact xs _ (dvd_add (dvd_add (ih _).1 (ih _).2) (ih _).2)
  intro h
  exact ⟨xz _ (fun n => (hd n h).1), xz _ (fun n => (hd n h).2)⟩

lemma canc (M E : ℚ⟦X⟧) (hM : constantCoeff M ≠ 0) (h : M * E = 0) : E = 0 :=
  (mul_eq_zero.1 h).resolve_left (fun e => hM (by rw [e, map_zero]))

noncomputable def Di : ℚ⟦X⟧ := ((X - 1) * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1))⁻¹
noncomputable def Ui : ℚ⟦X⟧ := (1 - X)⁻¹

lemma hDi : Di * ((X - 1) * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1)) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)
lemma hUi : Ui * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The candidate totals, for a root T of the equation of the peakless Motzkin paths. -/
noncomputable def pU (T : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  X * (2*T*X^4 + T*X^2 - 3*T*X + T - X^4 + X^2 + 2*X - 1) * Di
noncomputable def qU (T : ℚ⟦X⟧) : ℚ⟦X⟧ := -X^4 * (T*X^2 + T*X - T - X^2 + X + 1) * Di
noncomputable def pN (T : ℚ⟦X⟧) : ℚ⟦X⟧ := pU T
noncomputable def qN (T : ℚ⟦X⟧) : ℚ⟦X⟧ := X^4 * (T*X^2 - T*X + T - 2) * Di

lemma count_eq (T : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1)) :
    ∀ h, Φ Step.U h = (if h = 0 then T else (T - 1) * (X * T) ^ h) ∧ Φ Step.H h = T * (X * T) ^ h := by
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have hu := uniq2 (fun h => Φ Step.U h - (if h = 0 then T else (T - 1) * (X * T) ^ h))
    (fun h => Φ Step.H h - T * (X * T) ^ h)
    (fun h => by
      have e := ΦU_eq h
      rcases h with _ | h
      · simp only [if_true, zero_add, one_ne_zero, if_false, pow_one, map_one, pow_zero, mul_one] at e ⊢
        linear_combination e + hq
      · simp only [show h + 1 ≠ 0 by omega, show h + 1 + 1 ≠ 0 by omega, if_false, map_zero, zero_add] at e ⊢
        linear_combination e + (X * T) ^ (h + 1) * hq)
    (by
      have e := ΦH_zero
      simp only [if_true, one_ne_zero, if_false, pow_one, pow_zero, mul_one]
      linear_combination e + hq)
    (fun h => by
      have e := ΦH_succ h
      simp only [show h + 2 ≠ 0 by omega, if_false]
      linear_combination e + (X * T) ^ (h + 1) * hq)
  intro h
  exact ⟨sub_eq_zero.1 (hu h).1, sub_eq_zero.1 (hu h).2⟩

lemma tot_eq (T : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1)) :
    Θ Step.H 0 = pN T := by
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have I1 : (pU T) - X * ((pU T) + (qU T)) * (X * T) - X * (pN T) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN]; linear_combination (X*(X - 1)*(X^4 - X^2 - 2*X + 1)*(T^2*X^2 - T*X^2 + T*X - T + 1)) * hDi + (X*(X - 1)*(X^4 - X^2 - 2*X + 1)) * hq)
  have I2 : (qU T) - X * (qU T) * (X * T) - X * (qN T) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN]; linear_combination (X^4*(X^2 + X - 1)*(T^2*X^2 - T*X^2 + T*X - T + 1)) * hDi + (X^4*(X^2 + X - 1)) * hq)
  have I3 : ((pN T) + (qN T)) * (X * T) - X * (((pU T) + 2 * (qU T)) * (X * T) ^ 2 + ((pN T) + (qN T)) * (X * T) + (pN T) + X ^ 2 * (T - 1) * Ui * (X * T)) = 0 :=
    canc (-(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN]; linear_combination (-X^2*(X - 1)*(2*T^3*X^7 - 2*T^3*X^5 - T^3*X^4 + 3*T^3*X^3 - T^3*X^2 - 2*T^2*X^7 + 2*T^2*X^6 + 2*T^2*X^5 - T^2*X^4 - 2*T^2*X^3 + 5*T^2*X^2 - 4*T^2*X + T^2 + T*X^5 - T*X^4 - 3*T*X^3 - 2*T*X^2 + 6*T*X - 2*T + X^4 - X^2 - 2*X + 1)) * hDi + (-T*X^4*(T - 1)*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) * hUi + (-X^2*(X - 1)*(2*T*X^5 - 2*T*X^3 - T*X^2 + 3*T*X - T + X^4 - X^2 - 2*X + 1)) * hq)
  have I4 : (qN T) * (X * T) - X * ((qU T) * (X * T) ^ 2 + (qN T) * (X * T) + (qN T)) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN]; linear_combination (X^5*(T*X^2 + T*X - T + 2)*(T^2*X^2 - T*X^2 + T*X - T + 1)) * hDi + (X^5*(T*X^2 + T*X - T + 2)) * hq)
  have I5 : (pN T) - X * (((pU T) + (qU T)) * (X * T) + (pN T)) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN]; linear_combination (X*(X - 1)*(X^4 - X^2 - 2*X + 1)*(T^2*X^2 - T*X^2 + T*X - T + 1)) * hDi + (X*(X - 1)*(X^4 - X^2 - 2*X + 1)) * hq)
  have hK : ∀ h, Ks h = X * (T - 1) * (X * T) ^ (h + 1) * Ui := by
    intro h
    have hp := (count_eq T hT (h + 1)).1
    simp only [show h + 1 ≠ 0 by omega, if_false] at hp
    have hd : ∀ n : ℕ, X ^ n ∣ Ks h - X * (T - 1) * (X * T) ^ (h + 1) * Ui := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : Ks h - X * (T - 1) * (X * T) ^ (h + 1) * Ui
            = X * (Ks h - X * (T - 1) * (X * T) ^ (h + 1) * Ui) := by
          have e1 := Ks_eq h
          rw [hp] at e1
          linear_combination e1 - (X * (T - 1) * (X * T) ^ (h + 1)) * hUi
        rw [e, pow_succ, mul_comm (X ^ n) X]
        exact mul_dvd_mul_left _ ih
    exact sub_eq_zero.1 (xz _ hd)
  have hu := uniq2 (fun h => Θ Step.U h - (pU T + qU T * (h : ℚ⟦X⟧)) * (X * T) ^ h)
    (fun h => Θ Step.H h - (pN T + qN T * (h : ℚ⟦X⟧)) * (X * T) ^ h)
    (fun h => by
      have e := ΘU_eq h
      push_cast
      linear_combination e - (X * T) ^ h * I1 - (h : ℚ⟦X⟧) * (X * T) ^ h * I2)
    (by
      have e := ΘH_zero
      simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, Nat.cast_one, pow_one]
      linear_combination e - I5)
    (fun h => by
      have e := ΘH_succ h
      rw [Ns_eq, hK] at e
      push_cast
      linear_combination e - (X * T) ^ h * I3 - (h : ℚ⟦X⟧) * (X * T) ^ h * I4)
  have := (hu 0).2
  simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one] at this
  exact sub_eq_zero.1 this

lemma G_eq (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1))
    (hG : G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (T - 1) ^ 2) : G = pN T := by
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have I6 : (pN T) * ((1 - X) * (1 - X ^ 2 * T ^ 2)) - X ^ 5 * T ^ 2 * (T - 1) ^ 2 = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN]; linear_combination (X*(X - 1)*(T*X - 1)*(T*X + 1)*(2*T*X^4 + T*X^2 - 3*T*X + T - X^4 + X^2 + 2*X - 1)) * hDi + (-X*(X - 1)*(T^2*X^6 - 2*T^2*X^5 - T^2*X^4 - 2*T^2*X^3 + T^2*X^2 - T*X^6 + T*X^5 + 2*T*X^4 + T*X^3 - T*X^2 - X^4 + X^2 + 2*X - 1)) * hq)
  have k : ((1 - X) * (1 - X ^ 2 * T ^ 2)) * (G - pN T) = 0 := by linear_combination hG - I6
  exact sub_eq_zero.1 (canc _ _ (by simp) k)

lemma a_eq (n : ℕ) : OMA.S_oeis_a190163_c2.a n = T Step.H n 0 := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws n).toFinset ×ˢ Finset.range n).filter
      (fun q => (IsMotzkin 0 q.1 ∧ Peakless (Step.H :: q.1)) ∧ q.2 < dhu q.1)
  have hpl : ∀ p : List Step, Peakless (Step.H :: p) ↔ Peakless p := fun p => by simp [Peakless]
  have e : {q : List Step × ℕ // q.1.length = n ∧ IsMotzkin 0 q.1 ∧ Peakless q.1 ∧
      q.2 < dhu q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range, hpl]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, by have := dhu_le q.1; omega⟩, ⟨h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, h4⟩)
  rw [OMA.S_oeis_a190163_c2.a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_filter, Finset.sum_product, T, ← List.sum_toFinset _ (nodup_ws _)]
  simp only [W]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsMotzkin 0 p ∧ Peakless (Step.H :: p)
  · have hf := dhu_le p
    have hr : (Finset.range n).filter (fun i => i < dhu p) = Finset.range (dhu p) := by
      ext i; simp; omega
    simp only [hW, and_self, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1))
    (hG : G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (T - 1) ^ 2) (n : ℕ) :
    (OMA.S_oeis_a190163_c2.a n : ℚ) = coeff n G := by
  rw [G_eq T G hT hG, ← tot_eq T hT, a_eq]
  simp [Θ]

/-! A root of the equation, from the square root of its discriminant. -/

noncomputable def Rd : ℚ⟦X⟧ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4
noncomputable def Sd : ℚ⟦X⟧ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (Rd - 1)

lemma Sd_sq : Sd ^ 2 = Rd := by
  rw [Sd, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [Rd])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma Sd_const : constantCoeff Sd = 1 := by
  have hR : constantCoeff (Rd - 1) = 0 := by simp [Rd]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [Sd, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

lemma Sd_c0 : coeff 0 Sd = 1 := by rw [coeff_zero_eq_constantCoeff_apply, Sd_const]

lemma Sd_one : coeff 1 Sd = -1 := by
  have h := congrArg (coeff 1) Sd_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ] at h
  simp [Finset.Nat.antidiagonal_zero, Sd_c0, Rd, coeff_one, coeff_X, coeff_X_pow] at h
  have e1 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2
  have e2 : coeff 1 (2 * X ^ 3 : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C, coeff_C_mul, coeff_X_pow]; simp
  rw [e1, e2] at h
  linarith

noncomputable def T0 : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 2) (PowerSeries.C (1 / 2 : ℚ) * (1 - X + X ^ 2 - Sd))

lemma X2_T0 : X ^ 2 * T0 = PowerSeries.C (1 / 2 : ℚ) * (1 - X + X ^ 2 - Sd) := by
  ext n
  rcases n with _ | _ | n
  · rw [coeff_X_pow_mul', coeff_C_mul]
    simp [coeff_one, Sd_c0, Sd_const]
  · rw [coeff_X_pow_mul', coeff_C_mul]
    simp [coeff_one, coeff_X, coeff_X_pow, Sd_one]
  · rw [coeff_X_pow_mul', if_pos (by omega), show n + 1 + 1 - 2 = n by omega]
    simp [T0]

lemma hT0 : T0 = 1 + X * T0 + X ^ 2 * T0 * (T0 - 1) := by
  have h := Sd_sq
  have e : Sd = 1 - X + X ^ 2 - 2 * (X ^ 2 * T0) := by
    rw [X2_T0, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  rw [e, Rd] at h
  have h4 : X ^ 2 * (4 * (T0 - (1 + X * T0 + X ^ 2 * T0 * (T0 - 1)))) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' (pow_ne_zero 2 X_ne_zero)
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact sub_eq_zero.1 h''

lemma hG0 : pN T0 * ((1 - X) * (1 - X ^ 2 * T0 ^ 2)) = X ^ 5 * T0 ^ 2 * (T0 - 1) ^ 2 := by
  have hT := hT0
  set T := T0
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have I6 : (pN T) * ((1 - X) * (1 - X ^ 2 * T ^ 2)) - X ^ 5 * T ^ 2 * (T - 1) ^ 2 = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN]; linear_combination (X*(X - 1)*(T*X - 1)*(T*X + 1)*(2*T*X^4 + T*X^2 - 3*T*X + T - X^4 + X^2 + 2*X - 1)) * hDi + (-X*(X - 1)*(T^2*X^6 - 2*T^2*X^5 - T^2*X^4 - 2*T^2*X^3 + T^2*X^2 - T*X^6 + T*X^5 + 2*T*X^4 + T*X^3 - T*X^2 - X^4 + X^2 + 2*X - 1)) * hq)
  linear_combination I6

end OMA.P_oeis_a190163_c2

open OMA.P_oeis_a190163_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190163_c2.main := by
  refine ⟨fun T G hT hG n => a_eq_coeff T G hT hG n, fun n hn => ?_⟩
  simp only [a_eq_coeff T0 (pN T0) hT0 hG0]
  exact pa_rec T0 (pN T0) hT0 hG0 n hn
