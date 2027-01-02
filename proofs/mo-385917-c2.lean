import OMAStatements.S_mo_385917_c2

noncomputable section

namespace OMA.P_mo_385917_c2

open Polynomial OMA.S_mo_385917_c2

/-! ## Section 1: Explicit degree-4 discriminant, Q(x), and mod-3 squarefreeness -/

private def disc4 {R : Type*} [CommRing R] (c3 c2 c1 c0 : R) : R :=
  256 * c0 ^ 3 - 192 * c3 * c1 * c0 ^ 2 - 128 * c2 ^ 2 * c0 ^ 2 + 144 * c2 * c1 ^ 2 * c0
    - 27 * c1 ^ 4 + 144 * c3 ^ 2 * c2 * c0 ^ 2 - 6 * c3 ^ 2 * c1 ^ 2 * c0
    - 80 * c3 * c2 ^ 2 * c1 * c0 + 18 * c3 * c2 * c1 ^ 3 + 16 * c2 ^ 4 * c0
    - 4 * c2 ^ 3 * c1 ^ 2 - 27 * c3 ^ 4 * c0 ^ 2 + 18 * c3 ^ 3 * c2 * c1 * c0
    - 4 * c3 ^ 3 * c1 ^ 3 - 4 * c3 ^ 2 * c2 ^ 3 * c0 + c3 ^ 2 * c2 ^ 2 * c1 ^ 2

private def disc3 {R : Type*} [CommRing R] (b2 b1 b0 : R) : R :=
  b2 ^ 2 * b1 ^ 2 - 4 * b1 ^ 3 - 4 * b2 ^ 3 * b0 - 27 * b0 ^ 2 + 18 * b2 * b1 * b0

set_option maxHeartbeats 1200000 in
private lemma disc4_mul_1_3 {R : Type*} [CommRing R] (a0 b2 b1 b0 : R) :
    disc4 (a0 + b2) (a0 * b2 + b1) (a0 * b1 + b0) (a0 * b0) =
      disc3 b2 b1 b0 * (a0 ^ 3 - b2 * a0 ^ 2 + b1 * a0 - b0) ^ 2 := by
  unfold disc4 disc3; ring

set_option maxHeartbeats 1200000 in
private lemma disc4_mul_2_2 {R : Type*} [CommRing R] (a1 a0 b1 b0 : R) :
    disc4 (a1 + b1) (a0 + a1 * b1 + b0) (a0 * b1 + a1 * b0) (a0 * b0) =
      (a1 ^ 2 - 4 * a0) * (b1 ^ 2 - 4 * b0) *
        ((a0 - b0) ^ 2 + (a1 - b1) * (a1 * b0 - a0 * b1)) ^ 2 := by
  unfold disc4; ring

set_option maxHeartbeats 1200000 in
private lemma disc4_shift {R : Type*} [CommRing R] (c3 c2 c1 c0 r : R) :
    disc4 (c3 + 4 * r) (c2 + 3 * c3 * r + 6 * r ^ 2)
      (c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * r ^ 3)
      (c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + r ^ 4) =
    disc4 c3 c2 c1 c0 := by
  unfold disc4; ring

set_option maxHeartbeats 1200000 in
private lemma disc4_roots {R : Type*} [CommRing R] (r1 r2 r3 r4 : R) :
    disc4 (-(r1 + r2 + r3 + r4))
      (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
      (-(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
      (r1 * r2 * r3 * r4) =
    ((r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4)) ^ 2 := by
  unfold disc4; ring

set_option maxHeartbeats 1200000 in
private lemma disc4_singular_dvd_sq {R : Type*} [CommRing R] (t c3 c2 d1 d0 : R) :
    t ^ 2 ∣ disc4 c3 c2 (t * d1) (t ^ 2 * d0) := by
  refine ⟨256 * t ^ 4 * d0 ^ 3 - 192 * c3 * d1 * t ^ 3 * d0 ^ 2 - 128 * c2 ^ 2 * t ^ 2 * d0 ^ 2
    + 144 * c2 * d1 ^ 2 * t ^ 2 * d0 - 27 * t ^ 2 * d1 ^ 4 + 144 * c3 ^ 2 * c2 * t ^ 2 * d0 ^ 2
    - 6 * c3 ^ 2 * d1 ^ 2 * t ^ 2 * d0 - 80 * c3 * c2 ^ 2 * d1 * t * d0 + 18 * c3 * c2 * t * d1 ^ 3
    + 16 * c2 ^ 4 * d0 - 4 * c2 ^ 3 * d1 ^ 2 - 27 * c3 ^ 4 * t ^ 2 * d0 ^ 2
    + 18 * c3 ^ 3 * c2 * d1 * t * d0 - 4 * c3 ^ 3 * t * d1 ^ 3
    - 4 * c3 ^ 2 * c2 ^ 3 * d0 + c3 ^ 2 * c2 ^ 2 * d1 ^ 2, ?_⟩
  unfold disc4; ring

set_option maxHeartbeats 1200000 in
private lemma disc4_triple_root_dvd_sq {R : Type*} [CommRing R] (t c3 d2 d1 d0 : R) :
    t ^ 2 ∣ disc4 c3 (t * d2) (t * d1) (t * d0) := by
  refine ⟨256 * t * d0 ^ 3 - 192 * c3 * d1 * t * d0 ^ 2 - 128 * d2 ^ 2 * t ^ 2 * d0 ^ 2
    + 144 * d2 * d1 ^ 2 * t ^ 2 * d0 - 27 * t ^ 2 * d1 ^ 4 + 144 * c3 ^ 2 * d2 * t * d0 ^ 2
    - 6 * c3 ^ 2 * d1 ^ 2 * t * d0 - 80 * c3 * d2 ^ 2 * d1 * t ^ 2 * d0
    + 18 * c3 * d2 * t ^ 2 * d1 ^ 3 + 16 * d2 ^ 4 * t ^ 3 * d0 - 4 * d2 ^ 3 * t ^ 3 * d1 ^ 2
    - 27 * c3 ^ 4 * d0 ^ 2 + 18 * c3 ^ 3 * d2 * d1 * t * d0 - 4 * c3 ^ 3 * t * d1 ^ 3
    - 4 * c3 ^ 2 * d2 ^ 3 * t ^ 2 * d0 + c3 ^ 2 * d2 ^ 2 * t ^ 2 * d1 ^ 2, ?_⟩
  unfold disc4; ring

set_option maxHeartbeats 1200000 in
private lemma disc4_two_double_roots_dvd_sq {R : Type*} [CommRing R] (t s d3 d2 d1 d0 : R) :
    t ^ 2 ∣ disc4 (-2 * s + t * d3) (s ^ 2 + t * d2) (t * d1) (t * d0) := by
  refine ⟨16 * d0 ^ 2 * s ^ 4 + 16 * d0 * d1 * s ^ 5 + 16 * d0 * d2 * s ^ 6 + 16 * d0 * d3 * s ^ 7
    + t ^ 4 * (-27 * d0 ^ 2 * d3 ^ 4 + 18 * d0 * d1 * d2 * d3 ^ 3 - 4 * d0 * d2 ^ 3 * d3 ^ 2
        - 4 * d1 ^ 3 * d3 ^ 3 + d1 ^ 2 * d2 ^ 2 * d3 ^ 2)
    + t ^ 3 * (144 * d0 ^ 2 * d2 * d3 ^ 2 + 216 * d0 ^ 2 * d3 ^ 3 * s - 6 * d0 * d1 ^ 2 * d3 ^ 2
        - 80 * d0 * d1 * d2 ^ 2 * d3 - 108 * d0 * d1 * d2 * d3 ^ 2 * s + 18 * d0 * d1 * d3 ^ 3 * s ^ 2
        + 16 * d0 * d2 ^ 4 + 16 * d0 * d2 ^ 3 * d3 * s - 12 * d0 * d2 ^ 2 * d3 ^ 2 * s ^ 2
        + 18 * d1 ^ 3 * d2 * d3 + 24 * d1 ^ 3 * d3 ^ 2 * s - 4 * d1 ^ 2 * d2 ^ 3
        - 4 * d1 ^ 2 * d2 ^ 2 * d3 * s + 2 * d1 ^ 2 * d2 * d3 ^ 2 * s ^ 2)
    + t ^ 2 * (-192 * d0 ^ 2 * d1 * d3 - 128 * d0 ^ 2 * d2 ^ 2 - 576 * d0 ^ 2 * d2 * d3 * s
        - 504 * d0 ^ 2 * d3 ^ 2 * s ^ 2 + 144 * d0 * d1 ^ 2 * d2 + 24 * d0 * d1 ^ 2 * d3 * s
        + 160 * d0 * d1 * d2 ^ 2 * s + 56 * d0 * d1 * d2 * d3 * s ^ 2 - 108 * d0 * d1 * d3 ^ 2 * s ^ 3
        + 48 * d0 * d2 ^ 3 * s ^ 2 + 48 * d0 * d2 ^ 2 * d3 * s ^ 3 - 12 * d0 * d2 * d3 ^ 2 * s ^ 4
        - 27 * d1 ^ 4 - 36 * d1 ^ 3 * d2 * s - 30 * d1 ^ 3 * d3 * s ^ 2 - 8 * d1 ^ 2 * d2 ^ 2 * s ^ 2
        - 8 * d1 ^ 2 * d2 * d3 * s ^ 3 + d1 ^ 2 * d3 ^ 2 * s ^ 4)
    + t * (256 * d0 ^ 3 + 384 * d0 ^ 2 * d1 * s + 320 * d0 ^ 2 * d2 * s ^ 2 + 288 * d0 ^ 2 * d3 * s ^ 3
        + 120 * d0 * d1 ^ 2 * s ^ 2 + 176 * d0 * d1 * d2 * s ^ 3 + 136 * d0 * d1 * d3 * s ^ 4
        + 48 * d0 * d2 ^ 2 * s ^ 4 + 48 * d0 * d2 * d3 * s ^ 5 - 4 * d0 * d3 ^ 2 * s ^ 6
        - 4 * d1 ^ 3 * s ^ 3 - 4 * d1 ^ 2 * d2 * s ^ 4 - 4 * d1 ^ 2 * d3 * s ^ 5), ?_⟩
  unfold disc4; ring

set_option maxHeartbeats 1200000 in
private lemma vieta_of_prod_deg4 {R : Type*} [CommRing R] {c3 c2 c1 c0 y1 y2 y3 y4 : R}
    (h : X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 =
      (X - C y1) * (X - C y2) * (X - C y3) * (X - C y4)) :
    c3 = -(y1 + y2 + y3 + y4) ∧
    c2 = y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4 ∧
    c1 = -(y1 * y2 * y3 + y1 * y2 * y4 + y1 * y3 * y4 + y2 * y3 * y4) ∧
    c0 = y1 * y2 * y3 * y4 := by
  have hexp : (X - C y1) * (X - C y2) * (X - C y3) * (X - C y4) =
      X ^ 4 + C (-(y1 + y2 + y3 + y4)) * X ^ 3 +
      C (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4) * X ^ 2 +
      C (-(y1 * y2 * y3 + y1 * y2 * y4 + y1 * y3 * y4 + y2 * y3 * y4)) * X +
      C (y1 * y2 * y3 * y4) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hexp] at h
  have hcoeff : ∀ (a3 a2 a1 a0 : R) (k : ℕ),
      (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).coeff k =
        if k = 4 then 1 else if k = 3 then a3 else if k = 2 then a2 else if k = 1 then a1
        else if k = 0 then a0 else 0 := by
    intro a3 a2 a1 a0 k
    rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X, coeff_C]
    by_cases h4 : k = 4
    · subst h4; simp
    · by_cases h3 : k = 3
      · subst h3; simp
      · by_cases h2 : k = 2
        · subst h2; simp
        · by_cases h1 : k = 1
          · subst h1; simp
          · by_cases h0 : k = 0
            · subst h0; simp
            · simp [h4, h3, h2, h1, h0, Ne.symm h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congr_arg (fun p => p.coeff 3) h; rw [hcoeff, hcoeff] at this; simpa using this
  · have := congr_arg (fun p => p.coeff 2) h; rw [hcoeff, hcoeff] at this; simpa using this
  · have := congr_arg (fun p => p.coeff 1) h; rw [hcoeff, hcoeff] at this; simpa using this
  · have := congr_arg (fun p => p.coeff 0) h; rw [hcoeff, hcoeff] at this; simpa using this

private def cx3 : Polynomial ℤ := -(2 * X ^ 4 + X ^ 2 + 2)
private def cx2 : Polynomial ℤ := 2 * X ^ 8 + 4 * X ^ 7 + 3 * X ^ 6 + 4 * X + 2
private def cx1 : Polynomial ℤ := -4 * X * (X ^ 10 + X ^ 8 + 4)
private def cx0 : Polynomial ℤ := X ^ 2 * (4 * X ^ 12 - 3 * X ^ 10 + 4)

private def QInt : Polynomial ℤ :=
  256 * X ^ 44 + 5248 * X ^ 42 + 384 * X ^ 41 + 4672 * X ^ 40 + 11904 * X ^ 39
  - 33840 * X ^ 38 + 26880 * X ^ 37 - 24048 * X ^ 36 - 44224 * X ^ 35 + 28832 * X ^ 34
  + 107688 * X ^ 33 + 65620 * X ^ 32 - 181464 * X ^ 31 - 257523 * X ^ 30 + 121680 * X ^ 29
  + 164760 * X ^ 28 - 32800 * X ^ 27 - 12288 * X ^ 26 - 42192 * X ^ 25 - 63264 * X ^ 24
  - 212512 * X ^ 23 + 191488 * X ^ 22 + 644512 * X ^ 21 - 348744 * X ^ 20 - 281920 * X ^ 19
  - 308160 * X ^ 18 + 9920 * X ^ 17 + 765984 * X ^ 16 - 195712 * X ^ 15 + 389728 * X ^ 14
  - 419584 * X ^ 13 - 836992 * X ^ 12 + 640256 * X ^ 11 - 894064 * X ^ 10 + 278016 * X ^ 9
  + 524672 * X ^ 8 - 302848 * X ^ 7 + 518272 * X ^ 6 - 236800 * X ^ 5 + 266624 * X ^ 4
  + 266240 * X ^ 3 - 1092864 * X ^ 2 + 113664 * X - 3584

set_option maxHeartbeats 1200000 in
private lemma disc4_cx_eq : disc4 cx3 cx2 cx1 cx0 = X ^ 2 * QInt := by
  unfold disc4 cx3 cx2 cx1 cx0 QInt
  ring

private def Q3z : Polynomial ℤ :=
  X ^ 44 + X ^ 42 + X ^ 40 - X ^ 35 - X ^ 34 + X ^ 32 - X ^ 27 - X ^ 23 + X ^ 22 + X ^ 21
  - X ^ 19 - X ^ 17 - X ^ 15 + X ^ 14 - X ^ 13 - X ^ 12 - X ^ 11 - X ^ 10 - X ^ 8 - X ^ 7
  + X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + 1

private def Az : Polynomial ℤ :=
  -X ^ 42 + X ^ 41 + X ^ 39 + X ^ 38 + X ^ 37 + X ^ 36 - X ^ 35 - X ^ 33 - X ^ 32 + X ^ 30
  + X ^ 28 + X ^ 26 + X ^ 23 - X ^ 21 + X ^ 19 + X ^ 18 + X ^ 15 + X ^ 14 - X ^ 12 + X ^ 11
  - X ^ 10 + X ^ 8 - X ^ 7 - X ^ 5 - X ^ 4 + 1

private def Bz : Polynomial ℤ :=
  -X ^ 43 + X ^ 42 - X ^ 41 - X ^ 40 - X ^ 39 + X ^ 38 + X ^ 37 + X ^ 35 + X ^ 32 - X ^ 29
  + X ^ 28 + X ^ 27 - X ^ 23 - X ^ 22 + X ^ 21 + X ^ 19 + X ^ 18 - X ^ 17 - X ^ 13 + X ^ 10
  - X ^ 9 + X ^ 8 - X ^ 5 + X ^ 4 + X ^ 2 - 1

private def R1z : Polynomial ℤ :=
  85 * X ^ 44 + 1749 * X ^ 42 + 128 * X ^ 41 + 1557 * X ^ 40 + 3968 * X ^ 39 - 11280 * X ^ 38
  + 8960 * X ^ 37 - 8016 * X ^ 36 - 14741 * X ^ 35 + 9611 * X ^ 34 + 35896 * X ^ 33
  + 21873 * X ^ 32 - 60488 * X ^ 31 - 85841 * X ^ 30 + 40560 * X ^ 29 + 54920 * X ^ 28
  - 10933 * X ^ 27 - 4096 * X ^ 26 - 14064 * X ^ 25 - 21088 * X ^ 24 - 70837 * X ^ 23
  + 63829 * X ^ 22 + 214837 * X ^ 21 - 116248 * X ^ 20 - 93973 * X ^ 19 - 102720 * X ^ 18
  + 3307 * X ^ 17 + 255328 * X ^ 16 - 65237 * X ^ 15 + 129909 * X ^ 14 - 139861 * X ^ 13
  - 278997 * X ^ 12 + 213419 * X ^ 11 - 298021 * X ^ 10 + 92672 * X ^ 9 + 174891 * X ^ 8
  - 100949 * X ^ 7 + 172757 * X ^ 6 - 78933 * X ^ 5 + 88875 * X ^ 4 + 88747 * X ^ 3
  - 364288 * X ^ 2 + 37888 * X - 1195

set_option maxHeartbeats 1200000 in
private def R2z : Polynomial ℤ :=
  -15 * X ^ 86 + 15 * X ^ 85 - 29 * X ^ 84 - 42 * X ^ 82 + 15 * X ^ 81 - 12 * X ^ 80 + X ^ 79
  + 16 * X ^ 78 + 25 * X ^ 77 + 27 * X ^ 76 + 14 * X ^ 75 + 25 * X ^ 74 + 47 * X ^ 73
  - 26 * X ^ 72 - 6 * X ^ 71 - 20 * X ^ 70 + 23 * X ^ 69 - 8 * X ^ 68 + 23 * X ^ 67
  + 7 * X ^ 66 - 10 * X ^ 65 - 25 * X ^ 64 + 7 * X ^ 63 + 23 * X ^ 62 - 31 * X ^ 61
  - 37 * X ^ 60 + 31 * X ^ 59 + 17 * X ^ 58 + 41 * X ^ 57 - 9 * X ^ 56 + 30 * X ^ 55
  - 60 * X ^ 54 - 19 * X ^ 53 - 35 * X ^ 52 + 39 * X ^ 51 + X ^ 50 + 30 * X ^ 49
  - 23 * X ^ 48 + 41 * X ^ 47 - 20 * X ^ 46 + 26 * X ^ 45 - 62 * X ^ 44 - 2 * X ^ 43
  - 15 * X ^ 42 - X ^ 41 + X ^ 40 + 30 * X ^ 39 - 4 * X ^ 38 - 31 * X ^ 37 - 39 * X ^ 36
  + 8 * X ^ 35 - 7 * X ^ 34 + 19 * X ^ 33 - 3 * X ^ 32 + 21 * X ^ 31 - 34 * X ^ 30
  + 7 * X ^ 29 - 14 * X ^ 28 + 15 * X ^ 27 - 19 * X ^ 26 + 6 * X ^ 25 - 5 * X ^ 24
  + 28 * X ^ 23 - 7 * X ^ 22 + 2 * X ^ 21 - 19 * X ^ 20 + 4 * X ^ 19 - 12 * X ^ 18
  + 6 * X ^ 17 + 2 * X ^ 16 + 8 * X ^ 15 - 4 * X ^ 14 - 10 * X ^ 13 + 2 * X ^ 12
  - 2 * X ^ 10 + 5 * X ^ 9 - 2 * X ^ 8 + 4 * X ^ 7 - 4 * X ^ 5 + X ^ 3 + X ^ 2

set_option maxHeartbeats 1200000 in
private lemma QInt_eq_Q3z : QInt = Q3z + 3 * R1z := by
  unfold QInt Q3z R1z; ring

set_option maxHeartbeats 1200000 in
private lemma bezout_Q3z : Az * Q3z + Bz * derivative Q3z = 1 + 3 * R2z := by
  have hderiv : derivative Q3z =
      44 * X ^ 43 + 42 * X ^ 41 + 40 * X ^ 39 - 35 * X ^ 34 - 34 * X ^ 33 + 32 * X ^ 31
      - 27 * X ^ 26 - 23 * X ^ 22 + 22 * X ^ 21 + 21 * X ^ 20 - 19 * X ^ 18 - 17 * X ^ 16
      - 15 * X ^ 14 + 14 * X ^ 13 - 13 * X ^ 12 - 12 * X ^ 11 - 11 * X ^ 10 - 10 * X ^ 9
      - 8 * X ^ 7 - 7 * X ^ 6 + 6 * X ^ 5 - 5 * X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 := by
    unfold Q3z
    simp [derivative_add, derivative_sub, derivative_pow, derivative_X, derivative_one]
  rw [hderiv]
  unfold Az Q3z Bz R2z
  ring

set_option maxHeartbeats 1200000 in
private lemma QInt_mod3_coprime :
    IsCoprime (QInt.map (Int.castRingHom (ZMod 3)))
      (derivative (QInt.map (Int.castRingHom (ZMod 3)))) := by
  refine ⟨Az.map (Int.castRingHom (ZMod 3)), Bz.map (Int.castRingHom (ZMod 3)), ?_⟩
  have h3z : (Int.castRingHom (ZMod 3)) 3 = 0 := by decide
  have h3 : ((3 : Polynomial ℤ).map (Int.castRingHom (ZMod 3))) = 0 := by
    rw [show (3 : Polynomial ℤ) = C 3 from rfl, Polynomial.map_C, h3z, map_zero]
  have hQ : QInt.map (Int.castRingHom (ZMod 3)) = Q3z.map (Int.castRingHom (ZMod 3)) := by
    rw [QInt_eq_Q3z, Polynomial.map_add, Polynomial.map_mul, h3, zero_mul, add_zero]
  rw [hQ, Polynomial.derivative_map]
  have hB := congr_arg (Polynomial.map (Int.castRingHom (ZMod 3))) bezout_Q3z
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, h3, zero_mul,
    add_zero] at hB
  exact hB

set_option maxHeartbeats 1200000 in
private lemma QInt_natDegree : QInt.natDegree = 44 := by
  have hle : QInt.natDegree ≤ 44 := by
    unfold QInt; compute_degree!
  have hcoeff : QInt.coeff 44 = 256 := by
    unfold QInt; simp [coeff_X_pow, coeff_X]
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num))

set_option maxHeartbeats 1200000 in
private lemma QInt_leadingCoeff : QInt.leadingCoeff = 256 := by
  rw [leadingCoeff, QInt_natDegree]
  unfold QInt; simp [coeff_X_pow, coeff_X]

set_option maxHeartbeats 1200000 in
private lemma QInt_eval_zero : QInt.eval 0 = -3584 := by
  unfold QInt; simp

set_option maxHeartbeats 1200000 in
private lemma QInt_coprime_rat :
    IsCoprime (QInt.map (algebraMap ℤ ℚ)) (derivative (QInt.map (algebraMap ℤ ℚ))) := by
  set Qq := QInt.map (algebraMap ℤ ℚ)
  set g := EuclideanDomain.gcd Qq (derivative Qq)
  by_contra hnc
  have hg_nu : ¬ IsUnit g := by
    intro ⟨u, hu⟩
    have hab : g = Qq * EuclideanDomain.gcdA Qq (derivative Qq) +
        derivative Qq * EuclideanDomain.gcdB Qq (derivative Qq) :=
      EuclideanDomain.gcd_eq_gcd_ab Qq (derivative Qq)
    rw [← hu] at hab
    refine hnc ⟨((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * EuclideanDomain.gcdA Qq (derivative Qq),
      ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * EuclideanDomain.gcdB Qq (derivative Qq), ?_⟩
    have hmul : ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * (u : Polynomial ℚ) = 1 := u.inv_mul
    calc _ = ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * (Qq * EuclideanDomain.gcdA Qq (derivative Qq) +
            derivative Qq * EuclideanDomain.gcdB Qq (derivative Qq)) := by ring
      _ = ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * (u : Polynomial ℚ) := by rw [← hab]
      _ = 1 := hmul
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have hd : g ∣ Qq := EuclideanDomain.gcd_dvd_left _ _
    rw [h0, zero_dvd_iff] at hd
    have := congr_arg (Polynomial.eval 0) hd
    simp [Qq, QInt_eval_zero] at this
  have hg_deg : 0 < g.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hg_nu
    rw [Polynomial.isUnit_iff]
    exact ⟨g.coeff 0, by
      have := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [this] at hg_ne0
      exact IsUnit.mk0 _ (by intro hc; rw [hc, map_zero] at hg_ne0; exact hg_ne0 rfl),
      (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
  obtain ⟨d, hd_prim, hd_assoc⟩ : ∃ d : Polynomial ℤ, d.IsPrimitive ∧
      Associated (d.map (algebraMap ℤ ℚ)) g := by
    let den : ℕ := g.support.prod (fun i => (g.coeff i).den)
    have hden_pos : 0 < den := Finset.prod_pos (fun i _ => (g.coeff i).pos)
    have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
    let p : Polynomial ℤ := ∑ i ∈ g.support, C (((den : ℚ) * g.coeff i).num) * X ^ i
    have hp_map : p.map (algebraMap ℤ ℚ) = C (den : ℚ) * g := by
      ext k
      simp only [p, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, coeff_C_mul, finsetSum_coeff]
      by_cases hk : k ∈ g.support
      · rw [Finset.sum_eq_single k]
        · rw [coeff_X_pow_self, mul_one]
          have hdvd : (g.coeff k).den ∣ den := Finset.dvd_prod_of_mem _ hk
          rcases hdvd with ⟨m, hm⟩
          have hq : (den : ℚ) * g.coeff k = ((m : ℤ) * (g.coeff k).num : ℤ) := by
            rw [hm, Nat.cast_mul, mul_comm ((g.coeff k).den : ℚ) (m : ℚ), mul_assoc,
              mul_comm ((g.coeff k).den : ℚ) (g.coeff k), Rat.mul_den_eq_num]
            push_cast; ring
          rw [hq, Rat.num_intCast]
          simp [eq_intCast]
        · intro b _ hbk; rw [coeff_X_pow, if_neg hbk.symm, mul_zero]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.notMem_support_iff.mp hk]
        · intro b hb
          have hbk : k ≠ b := fun h => hk (h ▸ hb)
          rw [coeff_X_pow, if_neg hbk, mul_zero]
    have hp_ne : p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hp_map
      have : C (den : ℚ) * g ≠ 0 := mul_ne_zero (C_ne_zero.mpr hden_ne) hg_ne0
      exact this hp_map.symm
    refine ⟨p.primPart, p.isPrimitive_primPart, ?_⟩
    have hpp := p.eq_C_content_mul_primPart
    have hcont_ne : (p.content : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Polynomial.content_eq_zero_iff.not.mpr hp_ne)
    have hunit : IsUnit (C ((p.content : ℚ) / (den : ℚ))) :=
      isUnit_C.mpr (IsUnit.mk0 _ (div_ne_zero hcont_ne hden_ne))
    refine ⟨hunit.unit, ?_⟩
    rw [IsUnit.unit_spec]
    have h1 := congr_arg (Polynomial.map (algebraMap ℤ ℚ)) hpp
    rw [hp_map, Polynomial.map_mul, Polynomial.map_C] at h1
    have h2 : C ((den : ℚ)⁻¹) * (C (den : ℚ) * g) =
        C ((den : ℚ)⁻¹) * (C (algebraMap ℤ ℚ p.content) * p.primPart.map (algebraMap ℤ ℚ)) :=
      congr_arg (C ((den : ℚ)⁻¹) * ·) h1
    have h3 : C ((den : ℚ)⁻¹) * (C (den : ℚ) * g) = g := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hden_ne, map_one, one_mul]
    rw [h3] at h2
    rw [h2, ← mul_assoc, ← C_mul, mul_comm (p.primPart.map _)]
    congr 1; congr 1; simp [div_eq_mul_inv, mul_comm]
  have hd_dvd_Q : d ∣ QInt := by
    rw [hd_prim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)]
    exact hd_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hd_dvd_Q' : d ∣ derivative QInt := by
    rw [hd_prim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)]
    have hd' : derivative Qq = (derivative QInt).map (algebraMap ℤ ℚ) := by
      simp [Qq, Polynomial.derivative_map]
    rw [← hd']
    exact hd_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hd_deg : 0 < d.natDegree := by
    have h1 : (d.map (algebraMap ℤ ℚ)).natDegree = g.natDegree := by
      have hd_ne : d.map (algebraMap ℤ ℚ) ≠ 0 := by
        intro h0
        have := hd_assoc.dvd
        rw [h0, zero_dvd_iff] at this
        exact hg_ne0 this
      exact le_antisymm (Polynomial.natDegree_le_of_dvd hd_assoc.dvd hg_ne0)
        (Polynomial.natDegree_le_of_dvd hd_assoc.symm.dvd hd_ne)
    have h2 : (d.map (algebraMap ℤ ℚ)).natDegree = d.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    omega
  have hlc_dvd : d.leadingCoeff ∣ QInt.leadingCoeff := Polynomial.leadingCoeff_dvd_leadingCoeff hd_dvd_Q
  rw [QInt_leadingCoeff] at hlc_dvd
  have h3_ndvd : ¬ ((3 : ℤ) ∣ d.leadingCoeff) := by
    intro h3
    have : (3 : ℤ) ∣ 256 := h3.trans hlc_dvd
    omega
  have hlc_mod3 : (Int.castRingHom (ZMod 3)) d.leadingCoeff ≠ 0 := by
    intro h0
    rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact h3_ndvd h0
  have hd3_deg : (d.map (Int.castRingHom (ZMod 3))).natDegree = d.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_map]
    exact hlc_mod3
  have hd3_dvd1 : d.map (Int.castRingHom (ZMod 3)) ∣ QInt.map (Int.castRingHom (ZMod 3)) :=
    Polynomial.map_dvd _ hd_dvd_Q
  have hd3_dvd2 : d.map (Int.castRingHom (ZMod 3)) ∣ derivative (QInt.map (Int.castRingHom (ZMod 3))) := by
    rw [Polynomial.derivative_map]
    exact Polynomial.map_dvd _ hd_dvd_Q'
  have hd3_unit : IsUnit (d.map (Int.castRingHom (ZMod 3))) :=
    QInt_mod3_coprime.isUnit_of_dvd' hd3_dvd1 hd3_dvd2
  have hd3_deg0 : (d.map (Int.castRingHom (ZMod 3))).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hd3_unit
  omega

private def QC : Polynomial ℂ := QInt.map (Int.castRingHom ℂ)
private def Ql : Polynomial ℂ := QC.comp (X ^ 2)

set_option maxHeartbeats 1200000 in
private lemma QC_coprime : IsCoprime QC (derivative QC) := by
  have h := QInt_coprime_rat.map (Polynomial.mapRingHom (Rat.castHom ℂ))
  have hmap : ∀ p : Polynomial ℤ,
      (p.map (algebraMap ℤ ℚ)).map (Rat.castHom ℂ) = p.map (Int.castRingHom ℂ) := by
    intro p; rw [Polynomial.map_map]; congr 1
  simpa only [Polynomial.coe_mapRingHom, Polynomial.derivative_map, hmap, QC] using h

set_option maxHeartbeats 1200000 in
private lemma QC_eval_zero : QC.eval 0 = -3584 := by
  unfold QC
  rw [Polynomial.eval_map, Polynomial.eval₂_at_zero]
  have h0 : QInt.coeff 0 = -3584 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact QInt_eval_zero
  rw [h0]; simp

set_option maxHeartbeats 1200000 in
private lemma QC_natDegree : QC.natDegree = 44 := by
  unfold QC
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, QInt_natDegree]

set_option maxHeartbeats 1200000 in
private lemma Ql_eval_zero : Ql.eval 0 = -3584 := by
  simp [Ql, QC_eval_zero]

set_option maxHeartbeats 1200000 in
private lemma Ql_natDegree : Ql.natDegree = 88 := by
  unfold Ql
  rw [Polynomial.natDegree_comp, QC_natDegree, natDegree_X_pow]

set_option maxHeartbeats 1200000 in
private lemma Ql_simple_roots (a : ℂ) (ha : Ql.eval a = 0) : (derivative Ql).eval a ≠ 0 := by
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, Ql_eval_zero] at ha; norm_num at ha
  have hqa : QC.eval (a ^ 2) = 0 := by simpa [Ql, eval_comp] using ha
  have hq'a : (derivative QC).eval (a ^ 2) ≠ 0 := by
    intro h0
    rcases QC_coprime with ⟨u, v, huv⟩
    have := congr_arg (Polynomial.eval (a ^ 2)) huv
    simp [hqa, h0] at this
  have hd : derivative Ql = (derivative QC).comp (X ^ 2) * (2 * X) := by
    unfold Ql
    rw [Polynomial.derivative_comp, derivative_X_pow]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  rw [hd, eval_mul, eval_comp, eval_mul, eval_ofNat, eval_pow, eval_X]
  exact mul_ne_zero hq'a (mul_ne_zero (by norm_num) ha0)

set_option maxHeartbeats 1200000 in
private lemma Ql_not_sq_dvd (a : ℂ) : ¬ ((X - C a) ^ 2 ∣ Ql) := by
  intro ⟨R, hR⟩
  have ha : Ql.eval a = 0 := by
    rw [hR, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow two_ne_zero, zero_mul]
  have hd : (derivative Ql).eval a = 0 := by
    rw [hR, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one]
    simp
  exact Ql_simple_roots a ha hd

private def fc3 : Polynomial ℂ := -(2 * X ^ 8 + X ^ 4 + 2)
private def fc2 : Polynomial ℂ := 2 * X ^ 16 + 4 * X ^ 14 + 3 * X ^ 12 + 4 * X ^ 2 + 2
private def fc1 : Polynomial ℂ := -4 * X ^ 2 * (X ^ 20 + X ^ 16 + 4)
private def fc0 : Polynomial ℂ := X ^ 4 * (4 * X ^ 24 - 3 * X ^ 20 + 4)

set_option maxHeartbeats 1200000 in
private lemma F_eq_coeffs :
    F = X ^ 4 + C fc3 * X ^ 3 + C fc2 * X ^ 2 + C fc1 * X + C fc0 := by
  unfold F fc3 fc2 fc1 fc0
  simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 1200000 in
private lemma disc4_F_eq : disc4 fc3 fc2 fc1 fc0 = X ^ 4 * Ql := by
  have hcomp := congr_arg (fun p : Polynomial ℤ => (p.map (Int.castRingHom ℂ)).comp (X ^ 2)) disc4_cx_eq
  have h3 : (cx3.map (Int.castRingHom ℂ)).comp (X ^ 2) = fc3 := by
    unfold cx3 fc3
    simp only [Polynomial.map_neg, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.neg_comp, Polynomial.add_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
    ring
  have h2 : (cx2.map (Int.castRingHom ℂ)).comp (X ^ 2) = fc2 := by
    unfold cx2 fc2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.ofNat_comp]
    ring
  have h1 : (cx1.map (Int.castRingHom ℂ)).comp (X ^ 2) = fc1 := by
    unfold cx1 fc1
    simp only [Polynomial.map_neg, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.neg_comp, Polynomial.add_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
    ring
  have h0 : (cx0.map (Int.castRingHom ℂ)).comp (X ^ 2) = fc0 := by
    unfold cx0 fc0
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.sub_comp, Polynomial.add_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
    ring
  have hlhs : ((disc4 cx3 cx2 cx1 cx0).map (Int.castRingHom ℂ)).comp (X ^ 2) =
      disc4 fc3 fc2 fc1 fc0 := by
    unfold disc4
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.ofNat_comp, h3, h2, h1, h0, Nat.cast_ofNat]
  have hrhs : ((X ^ 2 * QInt).map (Int.castRingHom ℂ)).comp (X ^ 2) = X ^ 4 * Ql := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Ql, QC]
    ring
  rw [← hlhs, hcomp, hrhs]

set_option maxHeartbeats 1200000 in
private lemma disc4_F_natDegree : (disc4 fc3 fc2 fc1 fc0).natDegree = 92 := by
  rw [disc4_F_eq, Polynomial.natDegree_mul (pow_ne_zero 4 X_ne_zero) (by
    intro h0; have := congr_arg (Polynomial.eval 0) h0; simp [Ql_eval_zero] at this)]
  rw [natDegree_X_pow, Ql_natDegree]

set_option maxHeartbeats 1200000 in
private lemma poly_eq_C_mul_X_pow_of_only_zero_root :
    ∀ n (R : Polynomial ℂ), R.natDegree = n → (∀ a : ℂ, R.eval a = 0 → a = 0) →
      R = C R.leadingCoeff * X ^ n := by
  intro n
  induction n with
  | zero =>
    intro R hdeg _
    rw [pow_zero, mul_one, leadingCoeff, hdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  | succ n ih =>
    intro R hdeg hroots
    have hdeg_pos : R.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root R hdeg_pos
    have ha0 : a = 0 := hroots a ha
    subst ha0
    obtain ⟨S, hS⟩ : X ∣ R := by
      rw [← sub_zero X, ← map_zero C, Polynomial.dvd_iff_isRoot]; exact ha
    have hS_ne : S ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hS; rw [hS, natDegree_zero] at hdeg; omega
    have hS_deg : S.natDegree = n := by
      have := congr_arg Polynomial.natDegree hS
      rw [hdeg, Polynomial.natDegree_mul X_ne_zero hS_ne, natDegree_X] at this; omega
    have hS_roots : ∀ b : ℂ, S.eval b = 0 → b = 0 := by
      intro b hb; exact hroots b (by rw [hS, eval_mul, hb, mul_zero])
    have hS_eq := ih S hS_deg hS_roots
    have hlc : R.leadingCoeff = S.leadingCoeff := by
      rw [hS, Polynomial.leadingCoeff_mul, leadingCoeff_X, one_mul]
    rw [hlc, hS]; conv_lhs => rw [hS_eq]
    ring

set_option maxHeartbeats 1200000 in
private lemma disc4_F_not_sq_dvd_nonzero {a : ℂ} (ha : a ≠ 0) :
    ¬ ((X - C a) ^ 2 ∣ disc4 fc3 fc2 fc1 fc0) := by
  intro hR
  rw [disc4_F_eq] at hR
  have hcop1 : IsCoprime (X - C a) X := by
    refine ⟨C (-a⁻¹), C (a⁻¹), ?_⟩
    have : C (-a⁻¹) * (X - C a) + C (a⁻¹) * X = C (a⁻¹ * a) := by
      simp only [map_neg, map_mul]; ring
    rw [this, inv_mul_cancel₀ ha, map_one]
  exact Ql_not_sq_dvd a (hcop1.pow_left.pow_right.dvd_of_dvd_mul_left hR)

set_option maxHeartbeats 1200000 in
private lemma sq_dvd_disc4_F_deg_le_two {R : Polynomial ℂ} (hR : R ^ 2 ∣ disc4 fc3 fc2 fc1 fc0) :
    R.natDegree ≤ 2 := by
  have hdisc_ne : disc4 fc3 fc2 fc1 fc0 ≠ 0 := by
    intro h0; have := disc4_F_natDegree; rw [h0, natDegree_zero] at this; omega
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero, zero_dvd_iff] at hR; exact hdisc_ne hR
  have hroots : ∀ a : ℂ, R.eval a = 0 → a = 0 := by
    intro a ha
    by_contra ha0
    have hd1 : X - C a ∣ R := Polynomial.dvd_iff_isRoot.mpr ha
    exact disc4_F_not_sq_dvd_nonzero ha0 ((pow_dvd_pow_of_dvd hd1 2).trans hR)
  have hsplit : R = C R.leadingCoeff * X ^ R.natDegree :=
    poly_eq_C_mul_X_pow_of_only_zero_root R.natDegree R rfl hroots
  have hXdvd : X ^ (2 * R.natDegree) ∣ X ^ 4 * Ql := by
    rw [← disc4_F_eq]
    have hR2 : R ^ 2 = C (R.leadingCoeff ^ 2) * X ^ (2 * R.natDegree) := by
      conv_lhs => rw [hsplit]
      rw [mul_pow, ← C_pow, ← pow_mul, mul_comm R.natDegree 2]
    rw [hR2] at hR
    exact dvd_trans (dvd_mul_left _ _) hR
  have hcopQ : IsCoprime (X ^ (2 * R.natDegree)) Ql := by
    refine IsCoprime.pow_left ?_
    set q0 : ℂ := Ql.eval 0
    have hQ0 : q0 ≠ 0 := by simp [q0, Ql_eval_zero]
    obtain ⟨S, hS⟩ : ∃ S, Ql = C q0 + X * S := by
      have hd : X ∣ Ql - C q0 := by
        rw [← sub_zero X, ← map_zero C, Polynomial.dvd_iff_isRoot]; simp [q0]
      rcases hd with ⟨S, hS⟩
      exact ⟨S, by linear_combination hS⟩
    refine ⟨C (-q0⁻¹) * S, C (q0⁻¹), ?_⟩
    calc C (-q0⁻¹) * S * X + C q0⁻¹ * Ql
        = C (-q0⁻¹) * S * X + C q0⁻¹ * (C q0 + X * S) := by rw [hS]
      _ = C (q0⁻¹ * q0) := by simp only [map_neg, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hQ0, map_one]
  have hX4 : X ^ (2 * R.natDegree) ∣ X ^ 4 := hcopQ.dvd_of_dvd_mul_right hXdvd
  have hle := Polynomial.natDegree_le_of_dvd hX4 (pow_ne_zero 4 X_ne_zero)
  simp only [natDegree_X_pow] at hle
  omega

/-! ## Section 2: Weighted degree and absolute irreducibility of F -/

private def wEmbed : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom C) (C X * X ^ 8)

set_option maxHeartbeats 1200000 in
private lemma wEmbed_coeff_u_eq (P : Polynomial (Polynomial ℂ)) (m k : ℕ) :
    ((wEmbed P).coeff m).coeff k =
      if 8 * k ≤ m then (P.coeff k).coeff (m - 8 * k) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n a =>
    have hev : wEmbed (monomial n a) = (a.map C) * (C X * X ^ 8) ^ n := by
      simp [wEmbed, Polynomial.coe_eval₂RingHom, Polynomial.coe_mapRingHom, eval₂_monomial]
    rw [hev]
    have hmul : (a.map C) * (C X * X ^ 8) ^ n = (a.map C) * C (X ^ n) * X ^ (8 * n) := by
      rw [mul_pow, ← C_pow, ← pow_mul]; ring
    rw [hmul, coeff_mul_X_pow']
    by_cases h8 : 8 * n ≤ m
    · rw [if_pos h8, coeff_mul_C, coeff_map, coeff_monomial]
      by_cases hkn : n = k
      · subst hkn
        rw [if_pos rfl, if_pos h8, coeff_C_mul_X_pow, if_pos rfl]
      · rw [if_neg hkn, coeff_C_mul_X_pow, if_neg (Ne.symm hkn)]
        split_ifs <;> rfl
    · rw [if_neg h8, coeff_zero, coeff_monomial]
      by_cases hkn : n = k
      · subst hkn; rw [if_neg h8]
      · rw [if_neg hkn]; split_ifs <;> rfl

set_option maxHeartbeats 1200000 in
private lemma wEmbed_natDegree_le_iff (P : Polynomial (Polynomial ℂ)) (N : ℕ) :
    (wEmbed P).natDegree ≤ N ↔ ∀ k, P.coeff k ≠ 0 → 8 * k + (P.coeff k).natDegree ≤ N := by
  constructor
  · intro hN k hk
    have hne : ((wEmbed P).coeff (8 * k + (P.coeff k).natDegree)).coeff k ≠ 0 := by
      rw [wEmbed_coeff_u_eq, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact Polynomial.leadingCoeff_ne_zero.mpr hk
    have hcoeff_ne : (wEmbed P).coeff (8 * k + (P.coeff k).natDegree) ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hne; exact hne rfl
    exact le_trans (Polynomial.le_natDegree_of_ne_zero hcoeff_ne) hN
  · intro h
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    ext k
    rw [wEmbed_coeff_u_eq, coeff_zero]
    split_ifs with h8
    · by_cases hk : P.coeff k = 0
      · simp [hk]
      · have := h k hk
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

set_option maxHeartbeats 1200000 in
private lemma wEmbed_natDegree_ge_of_monic {P : Polynomial (Polynomial ℂ)} (hP : P.Monic) :
    8 * P.natDegree ≤ (wEmbed P).natDegree := by
  have hne : ((wEmbed P).coeff (8 * P.natDegree)).coeff P.natDegree ≠ 0 := by
    rw [wEmbed_coeff_u_eq, if_pos le_rfl, Nat.sub_self]
    rw [show P.coeff P.natDegree = 1 from hP]
    simp
  have hcoeff_ne : (wEmbed P).coeff (8 * P.natDegree) ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hne; exact hne rfl
  exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

set_option maxHeartbeats 1200000 in
private lemma F_monic : F.Monic := by
  rw [F_eq_coeffs]
  have hdeg : (X ^ 4 + C fc3 * X ^ 3 + C fc2 * X ^ 2 + C fc1 * X + C fc0).natDegree = 4 := by
    compute_degree!
  rw [Monic, leadingCoeff, hdeg]
  simp [coeff_X_pow, coeff_C_mul]

set_option maxHeartbeats 1200000 in
private lemma F_natDegree : F.natDegree = 4 := by
  rw [F_eq_coeffs]; compute_degree!

set_option maxHeartbeats 1200000 in
private lemma F_coeff_3 : F.coeff 3 = fc3 := by
  rw [F_eq_coeffs]; simp [coeff_X_pow, coeff_C_mul]
set_option maxHeartbeats 1200000 in
private lemma F_coeff_2 : F.coeff 2 = fc2 := by
  rw [F_eq_coeffs]; simp [coeff_X_pow, coeff_C_mul]
set_option maxHeartbeats 1200000 in
private lemma F_coeff_1 : F.coeff 1 = fc1 := by
  rw [F_eq_coeffs]; simp [coeff_X_pow, coeff_C_mul]
set_option maxHeartbeats 1200000 in
private lemma F_coeff_0 : F.coeff 0 = fc0 := by
  rw [F_eq_coeffs]; simp [coeff_X_pow]

set_option maxHeartbeats 1200000 in
private lemma wEmbed_F_natDegree : (wEmbed F).natDegree = 32 := by
  have hle : (wEmbed F).natDegree ≤ 32 := by
    rw [wEmbed_natDegree_le_iff]
    intro k hk
    have hk4 : k ≤ 4 := by
      by_contra h
      exact hk (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F_natDegree]; omega))
    interval_cases k
    · rw [F_coeff_0]; have : fc0.natDegree ≤ 28 := by unfold fc0; compute_degree!
      omega
    · rw [F_coeff_1]; have : fc1.natDegree ≤ 22 := by unfold fc1; compute_degree!
      omega
    · rw [F_coeff_2]; have : fc2.natDegree ≤ 16 := by unfold fc2; compute_degree!
      omega
    · rw [F_coeff_3]; have : fc3.natDegree ≤ 8 := by unfold fc3; compute_degree!
      omega
    · have : F.coeff 4 = 1 := by rw [← F_natDegree]; exact F_monic
      rw [this, natDegree_one]
  have hge : 32 ≤ (wEmbed F).natDegree := by
    have h := wEmbed_natDegree_ge_of_monic F_monic
    rw [F_natDegree] at h; exact h
  exact le_antisymm hle hge

set_option maxHeartbeats 1200000 in
private lemma poly_eq_monic_deg1 {R : Type*} [CommRing R] {A : Polynomial R}
    (hAm : A.Monic) (hAd : A.natDegree = 1) : A = X + C (A.coeff 0) := by
  ext k
  by_cases hk : k ≤ 1
  · interval_cases k
    · simp
    · have : A.coeff 1 = 1 := by rw [← hAd]; exact hAm
      simp [this]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k)]
    rw [coeff_add, coeff_X, coeff_C, if_neg (by omega), if_neg (by omega), add_zero]

set_option maxHeartbeats 1200000 in
private lemma poly_eq_monic_deg2 {R : Type*} [CommRing R] {A : Polynomial R}
    (hAm : A.Monic) (hAd : A.natDegree = 2) : A = X ^ 2 + C (A.coeff 1) * X + C (A.coeff 0) := by
  ext k
  by_cases hk : k ≤ 2
  · interval_cases k
    · simp
    · simp [coeff_X_pow]
    · have : A.coeff 2 = 1 := by rw [← hAd]; exact hAm
      simp [this, coeff_X_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k)]
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

set_option maxHeartbeats 1200000 in
private lemma poly_eq_monic_deg3 {R : Type*} [CommRing R] {B : Polynomial R}
    (hBm : B.Monic) (hBd : B.natDegree = 3) :
    B = X ^ 3 + C (B.coeff 2) * X ^ 2 + C (B.coeff 1) * X + C (B.coeff 0) := by
  ext k
  by_cases hk : k ≤ 3
  · interval_cases k
    · simp
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · have : B.coeff 3 = 1 := by rw [← hBd]; exact hBm
      simp [this, coeff_X_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k)]
    rw [coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

set_option maxHeartbeats 1200000 in
private lemma F_irreducible : Irreducible F := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [F_natDegree] at this; omega
  · intro G H hGH
    have hlc : G.leadingCoeff * H.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hGH, F_monic.leadingCoeff]
    have huG : IsUnit G.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
    have huH : IsUnit H.leadingCoeff := IsUnit.of_mul_eq_one_right _ hlc
    rcases huG with ⟨uG, huG_eq⟩
    rcases huH with ⟨uH, huH_eq⟩
    let G' := C ((uG⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * G
    let H' := C ((uH⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * H
    have hu_inv : ((uG⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) *
        ((uH⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) = 1 := by
      have hmul : (uG : Polynomial ℂ) * (uH : Polynomial ℂ) = 1 := by rw [huG_eq, huH_eq, hlc]
      calc ((uG⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * ((uH⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ)
          = ((uG⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * ((uH⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) *
              ((uG : Polynomial ℂ) * (uH : Polynomial ℂ)) := by rw [hmul, mul_one]
        _ = (((uG⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * (uG : Polynomial ℂ)) *
              (((uH⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * (uH : Polynomial ℂ)) := by ring
        _ = 1 := by simp [Units.inv_mul]
    have hG'H' : F = G' * H' := by
      simp only [G', H']
      calc F = G * H := hGH
        _ = C 1 * (G * H) := by simp
        _ = C (((uG⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) *
              ((uH⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ)) * (G * H) := by rw [hu_inv]
        _ = C ((uG⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * G *
              (C ((uH⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ) * H) := by rw [map_mul]; ring
    have hG'_monic : G'.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← huG_eq, Units.inv_mul]
    have hH'_monic : H'.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← huH_eq, Units.inv_mul]
    have hG'_deg : G'.natDegree = G.natDegree := natDegree_C_mul (Units.ne_zero _)
    have hH'_deg : H'.natDegree = H.natDegree := natDegree_C_mul (Units.ne_zero _)
    have hsum : G'.natDegree + H'.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hG'_monic.ne_zero hH'_monic.ne_zero, ← hG'H', F_natDegree]
    by_cases hG0 : G'.natDegree = 0
    · left
      rw [hG'_deg] at hG0
      have hGeq := Polynomial.eq_C_of_natDegree_eq_zero hG0
      have hG_lc : G.leadingCoeff = G.coeff 0 := by rw [leadingCoeff, hG0]
      rw [hGeq]
      exact isUnit_C.mpr ⟨uG, huG_eq.trans hG_lc⟩
    · by_cases hH0 : H'.natDegree = 0
      · right
        rw [hH'_deg] at hH0
        have hHeq := Polynomial.eq_C_of_natDegree_eq_zero hH0
        have hH_lc : H.leadingCoeff = H.coeff 0 := by rw [leadingCoeff, hH0]
        rw [hHeq]
        exact isUnit_C.mpr ⟨uH, huH_eq.trans hH_lc⟩
      · exfalso
        have hwG_ge : 8 * G'.natDegree ≤ (wEmbed G').natDegree := wEmbed_natDegree_ge_of_monic hG'_monic
        have hwH_ge : 8 * H'.natDegree ≤ (wEmbed H').natDegree := wEmbed_natDegree_ge_of_monic hH'_monic
        have hwG_ne : wEmbed G' ≠ 0 := by
          intro h0; have := wEmbed_natDegree_ge_of_monic hG'_monic; rw [h0, natDegree_zero] at this; omega
        have hwH_ne : wEmbed H' ≠ 0 := by
          intro h0; have := wEmbed_natDegree_ge_of_monic hH'_monic; rw [h0, natDegree_zero] at this; omega
        have hw_sum : (wEmbed G').natDegree + (wEmbed H').natDegree = 32 := by
          rw [← Polynomial.natDegree_mul hwG_ne hwH_ne, ← map_mul, ← hG'H', wEmbed_F_natDegree]
        have hwG_eq : (wEmbed G').natDegree = 8 * G'.natDegree := by omega
        have hwH_eq : (wEmbed H').natDegree = 8 * H'.natDegree := by omega
        have hdeg_coeff_G : ∀ k, (G'.coeff k).natDegree ≤ 8 * (G'.natDegree - k) := by
          intro k
          by_cases hk : G'.coeff k = 0
          · simp [hk]
          · have h1 := (wEmbed_natDegree_le_iff G' (8 * G'.natDegree)).mp (le_of_eq hwG_eq) k hk
            omega
        have hdeg_coeff_H : ∀ k, (H'.coeff k).natDegree ≤ 8 * (H'.natDegree - k) := by
          intro k
          by_cases hk : H'.coeff k = 0
          · simp [hk]
          · have h1 := (wEmbed_natDegree_le_iff H' (8 * H'.natDegree)).mp (le_of_eq hwH_eq) k hk
            omega
        have rule_out_1_3 : ∀ (A B : Polynomial (Polynomial ℂ)),
            F = A * B → A.Monic → B.Monic → A.natDegree = 1 → B.natDegree = 3 →
            (∀ k, (A.coeff k).natDegree ≤ 8 * (1 - k)) →
            (∀ k, (B.coeff k).natDegree ≤ 8 * (3 - k)) → False := by
          intro A B hAB hAm hBm hAd hBd hAc hBc
          let a0 := A.coeff 0
          let b2 := B.coeff 2; let b1 := B.coeff 1; let b0 := B.coeff 0
          have hAeq : A = X + C a0 := poly_eq_monic_deg1 hAm hAd
          have hBeq : B = X ^ 3 + C b2 * X ^ 2 + C b1 * X + C b0 := poly_eq_monic_deg3 hBm hBd
          have hmul : A * B = X ^ 4 + C (a0 + b2) * X ^ 3 + C (a0 * b2 + b1) * X ^ 2
              + C (a0 * b1 + b0) * X + C (a0 * b0) := by
            rw [hAeq, hBeq]; simp only [map_add, map_mul]; ring
          rw [F_eq_coeffs, hmul] at hAB
          have hc3 : fc3 = a0 + b2 := by
            have := congr_arg (fun p => p.coeff 3) hAB
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hc2 : fc2 = a0 * b2 + b1 := by
            have := congr_arg (fun p => p.coeff 2) hAB
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hc1 : fc1 = a0 * b1 + b0 := by
            have := congr_arg (fun p => p.coeff 1) hAB
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hc0 : fc0 = a0 * b0 := by
            have := congr_arg (fun p => p.coeff 0) hAB
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hdisc : disc4 fc3 fc2 fc1 fc0 =
              disc3 b2 b1 b0 * (a0 ^ 3 - b2 * a0 ^ 2 + b1 * a0 - b0) ^ 2 := by
            rw [hc3, hc2, hc1, hc0]; exact disc4_mul_1_3 a0 b2 b1 b0
          set R := a0 ^ 3 - b2 * a0 ^ 2 + b1 * a0 - b0
          have hRdeg : R.natDegree ≤ 2 :=
            sq_dvd_disc4_F_deg_le_two ⟨disc3 b2 b1 b0, by rw [hdisc, mul_comm]⟩
          have hb2d : b2.natDegree ≤ 8 := by simpa using hBc 2
          have hb1d : b1.natDegree ≤ 16 := by simpa using hBc 1
          have hb0d : b0.natDegree ≤ 24 := by simpa using hBc 0
          have hd3 : (disc3 b2 b1 b0).natDegree ≤ 48 := by
            unfold disc3
            refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
            · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
              · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
                · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
                  · refine le_trans natDegree_mul_le ?_
                    have h1 := natDegree_pow_le (p := b2) (n := 2)
                    have h2 := natDegree_pow_le (p := b1) (n := 2)
                    omega
                  · refine le_trans natDegree_mul_le ?_
                    have h1 := natDegree_pow_le (p := b1) (n := 3)
                    simp only [natDegree_ofNat]; omega
                · refine le_trans natDegree_mul_le ?_
                  refine le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_
                  have h1 := natDegree_pow_le (p := b2) (n := 3)
                  simp only [natDegree_ofNat]; omega
              · refine le_trans natDegree_mul_le ?_
                have h1 := natDegree_pow_le (p := b0) (n := 2)
                simp only [natDegree_ofNat]; omega
            · refine le_trans natDegree_mul_le ?_
              refine le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_
              refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right natDegree_mul_le _) _) ?_
              simp only [natDegree_ofNat]; omega
          have htot : (disc4 fc3 fc2 fc1 fc0).natDegree ≤ 52 := by
            rw [hdisc]
            refine le_trans natDegree_mul_le ?_
            have := natDegree_pow_le (p := R) (n := 2)
            omega
          rw [disc4_F_natDegree] at htot; omega
        have hcase : G'.natDegree = 1 ∨ G'.natDegree = 2 ∨ G'.natDegree = 3 := by omega
        rcases hcase with h1 | h2 | h3
        · exact rule_out_1_3 G' H' hG'H' hG'_monic hH'_monic h1 (by omega)
            (by simpa [h1] using hdeg_coeff_G) (by simpa [show H'.natDegree = 3 by omega] using hdeg_coeff_H)
        · have hH2 : H'.natDegree = 2 := by omega
          let a1 := G'.coeff 1; let a0 := G'.coeff 0
          let b1 := H'.coeff 1; let b0 := H'.coeff 0
          have hGeq : G' = X ^ 2 + C a1 * X + C a0 := poly_eq_monic_deg2 hG'_monic h2
          have hHeq : H' = X ^ 2 + C b1 * X + C b0 := poly_eq_monic_deg2 hH'_monic hH2
          have hmul : G' * H' = X ^ 4 + C (a1 + b1) * X ^ 3 + C (a0 + a1 * b1 + b0) * X ^ 2
              + C (a0 * b1 + a1 * b0) * X + C (a0 * b0) := by
            rw [hGeq, hHeq]; simp only [map_add, map_mul]; ring
          rw [F_eq_coeffs, hmul] at hG'H'
          have hc3 : fc3 = a1 + b1 := by
            have := congr_arg (fun p => p.coeff 3) hG'H'
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hc2 : fc2 = a0 + a1 * b1 + b0 := by
            have := congr_arg (fun p => p.coeff 2) hG'H'
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hc1 : fc1 = a0 * b1 + a1 * b0 := by
            have := congr_arg (fun p => p.coeff 1) hG'H'
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hc0 : fc0 = a0 * b0 := by
            have := congr_arg (fun p => p.coeff 0) hG'H'
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hdisc : disc4 fc3 fc2 fc1 fc0 =
              (a1 ^ 2 - 4 * a0) * (b1 ^ 2 - 4 * b0) *
                ((a0 - b0) ^ 2 + (a1 - b1) * (a1 * b0 - a0 * b1)) ^ 2 := by
            rw [hc3, hc2, hc1, hc0]; exact disc4_mul_2_2 a1 a0 b1 b0
          set R := (a0 - b0) ^ 2 + (a1 - b1) * (a1 * b0 - a0 * b1)
          have hRdeg : R.natDegree ≤ 2 :=
            sq_dvd_disc4_F_deg_le_two ⟨(a1 ^ 2 - 4 * a0) * (b1 ^ 2 - 4 * b0), by rw [hdisc, mul_comm]⟩
          have ha1d : a1.natDegree ≤ 8 := by simpa [h2] using hdeg_coeff_G 1
          have ha0d : a0.natDegree ≤ 16 := by simpa [h2] using hdeg_coeff_G 0
          have hb1d : b1.natDegree ≤ 8 := by simpa [hH2] using hdeg_coeff_H 1
          have hb0d : b0.natDegree ≤ 16 := by simpa [hH2] using hdeg_coeff_H 0
          have hda : (a1 ^ 2 - 4 * a0).natDegree ≤ 16 := by
            refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
            · have := natDegree_pow_le (p := a1) (n := 2); omega
            · refine le_trans natDegree_mul_le ?_; simp only [natDegree_ofNat]; omega
          have hdb : (b1 ^ 2 - 4 * b0).natDegree ≤ 16 := by
            refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
            · have := natDegree_pow_le (p := b1) (n := 2); omega
            · refine le_trans natDegree_mul_le ?_; simp only [natDegree_ofNat]; omega
          have htot : (disc4 fc3 fc2 fc1 fc0).natDegree ≤ 36 := by
            rw [hdisc]
            refine le_trans natDegree_mul_le ?_
            refine le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_
            have := natDegree_pow_le (p := R) (n := 2); omega
          rw [disc4_F_natDegree] at htot; omega
        · exact rule_out_1_3 H' G' (by rw [mul_comm]; exact hG'H') hH'_monic hG'_monic (by omega) h3
            (by simpa [show H'.natDegree = 1 by omega] using hdeg_coeff_H) (by simpa [h3] using hdeg_coeff_G)

/-! ## Section 3: Hensel's Lemma for PowerSeries ℂ and Part 3 (local branches at λ = 0) -/

set_option maxHeartbeats 1200000 in
private lemma coeToPowerSeries_injective :
    Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) := by
  intro p q h
  ext n
  have := congr_arg (PowerSeries.coeff n) h
  simpa [Polynomial.coeToPowerSeries.ringHom_apply] using this

set_option maxHeartbeats 1200000 in
private lemma ps_coeff_mul_eq_of_eq_le {f1 f2 g1 g2 : PowerSeries ℂ} {N : ℕ}
    (hf : ∀ k ≤ N, PowerSeries.coeff k f1 = PowerSeries.coeff k f2)
    (hg : ∀ k ≤ N, PowerSeries.coeff k g1 = PowerSeries.coeff k g2) :
    ∀ k ≤ N, PowerSeries.coeff k (f1 * g1) = PowerSeries.coeff k (f2 * g2) := by
  intro k hk
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hsum : p.1 + p.2 = k := by simpa using hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

set_option maxHeartbeats 1200000 in
private lemma ps_coeff_pow_eq_of_eq_le {f1 f2 : PowerSeries ℂ} {N : ℕ}
    (hf : ∀ k ≤ N, PowerSeries.coeff k f1 = PowerSeries.coeff k f2) (d : ℕ) :
    ∀ k ≤ N, PowerSeries.coeff k (f1 ^ d) = PowerSeries.coeff k (f2 ^ d) := by
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    intro k hk
    rw [pow_succ, pow_succ]
    exact ps_coeff_mul_eq_of_eq_le ih hf k hk

set_option maxHeartbeats 1200000 in
private lemma ps_coeff_eval_eq_of_eq_le (P : Polynomial (PowerSeries ℂ)) {f1 f2 : PowerSeries ℂ}
    {N : ℕ} (hf : ∀ k ≤ N, PowerSeries.coeff k f1 = PowerSeries.coeff k f2) :
    ∀ k ≤ N, PowerSeries.coeff k (P.eval f1) = PowerSeries.coeff k (P.eval f2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro k hk; simp only [eval_add, map_add, hp k hk, hq k hk]
  | monomial n a =>
    intro k hk
    simp only [eval_monomial]
    exact ps_coeff_mul_eq_of_eq_le (fun _ _ => rfl) (ps_coeff_pow_eq_of_eq_le hf n) k hk

set_option maxHeartbeats 1200000 in
private lemma ps_coeff_mul_X_pow_lt (f : PowerSeries ℂ) {m k : ℕ} (hk : k < m) :
    PowerSeries.coeff k (f * PowerSeries.X ^ m) = 0 := by
  rw [PowerSeries.coeff_mul_X_pow']
  exact if_neg (not_le.mpr hk)

set_option maxHeartbeats 1200000 in
private lemma ps_coeff_taylor_pow (f : PowerSeries ℂ) (c : ℂ) {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ∀ k ≤ m, PowerSeries.coeff k ((f + PowerSeries.C c * PowerSeries.X ^ m) ^ d) =
      PowerSeries.coeff k (f ^ d + (d : PowerSeries ℂ) * f ^ (d - 1) * (PowerSeries.C c * PowerSeries.X ^ m)) := by
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    intro k hk
    rw [pow_succ]
    set e := PowerSeries.C c * PowerSeries.X ^ m
    have he_sq : ∀ j ≤ m, PowerSeries.coeff j (e * e) = PowerSeries.coeff j 0 := by
      intro j hj
      rw [map_zero]
      have : e * e = PowerSeries.C (c * c) * PowerSeries.X ^ (2 * m) := by
        simp only [e, map_mul]; ring
      rw [this]
      exact ps_coeff_mul_X_pow_lt _ (by omega)
    have h1 : PowerSeries.coeff k ((f + e) ^ d * (f + e)) =
        PowerSeries.coeff k ((f ^ d + (d : PowerSeries ℂ) * f ^ (d - 1) * e) * (f + e)) :=
      ps_coeff_mul_eq_of_eq_le ih (fun _ _ => rfl) k hk
    rw [h1]
    have hexp : (f ^ d + (d : PowerSeries ℂ) * f ^ (d - 1) * e) * (f + e) =
        f ^ (d + 1) + ((d + 1 : ℕ) : PowerSeries ℂ) * f ^ d * e +
          ((d : PowerSeries ℂ) * f ^ (d - 1)) * (e * e) := by
      cases d with
      | zero => simp
      | succ d' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
    rw [hexp, map_add]
    have hzero : PowerSeries.coeff k (((d : PowerSeries ℂ) * f ^ (d - 1)) * (e * e)) = 0 := by
      rw [ps_coeff_mul_eq_of_eq_le (fun _ _ => rfl) he_sq k hk, mul_zero, map_zero]
    rw [hzero, add_zero, Nat.add_sub_cancel]

set_option maxHeartbeats 1200000 in
private lemma ps_coeff_taylor (P : Polynomial (PowerSeries ℂ)) (f : PowerSeries ℂ) (c : ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ k ≤ m, PowerSeries.coeff k (P.eval (f + PowerSeries.C c * PowerSeries.X ^ m)) =
      PowerSeries.coeff k (P.eval f + P.derivative.eval f * (PowerSeries.C c * PowerSeries.X ^ m)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro k hk
    simp only [eval_add, add_mul, map_add, hp k hk, hq k hk]
    ring
  | monomial n a =>
    intro k hk
    simp only [eval_monomial, derivative_monomial]
    have h1 := ps_coeff_mul_eq_of_eq_le (f1 := a) (f2 := a) (fun _ _ => rfl)
      (ps_coeff_taylor_pow f c hm n) k hk
    rw [h1]
    have heq : a * (f ^ n + (n : PowerSeries ℂ) * f ^ (n - 1) * (PowerSeries.C c * PowerSeries.X ^ m)) =
        a * f ^ n + a * (n : PowerSeries ℂ) * f ^ (n - 1) * (PowerSeries.C c * PowerSeries.X ^ m) := by
      ring
    rw [heq]

set_option maxHeartbeats 1200000 in
private lemma hensel_simple_root (P : Polynomial (PowerSeries ℂ)) (r0 : ℂ)
    (h0 : (P.map (PowerSeries.constantCoeff)).eval r0 = 0)
    (h1 : (P.map (PowerSeries.constantCoeff)).derivative.eval r0 ≠ 0) :
    ∃ y : PowerSeries ℂ, PowerSeries.constantCoeff y = r0 ∧ P.eval y = 0 := by
  let d0 : ℂ := (P.map (PowerSeries.constantCoeff)).derivative.eval r0
  let step : ℕ → PowerSeries ℂ :=
    Nat.rec (PowerSeries.C r0) (fun n cur =>
      cur + PowerSeries.C (-(PowerSeries.coeff (n + 1) (P.eval cur)) / d0) * PowerSeries.X ^ (n + 1))
  have hstep_const : ∀ n, PowerSeries.constantCoeff (step n) = r0 := by
    intro n
    induction n with
    | zero => simp [step]
    | succ n ih =>
      simp only [step, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
      exact ih
  have hstep_agree : ∀ n m, n ≤ m → ∀ k ≤ n, PowerSeries.coeff k (step m) = PowerSeries.coeff k (step n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro k _; rfl
    | succ m hnm ih =>
      intro k hk
      change PowerSeries.coeff k
        (step m + PowerSeries.C (-(PowerSeries.coeff (m + 1) (P.eval (step m))) / d0) * PowerSeries.X ^ (m + 1)) = _
      rw [map_add, ps_coeff_mul_X_pow_lt _ (by omega), add_zero]
      exact ih k hk
  have hstep_eval : ∀ n, ∀ k ≤ n, PowerSeries.coeff k (P.eval (step n)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      change PowerSeries.constantCoeff (P.eval (PowerSeries.C r0)) = 0
      rw [← Polynomial.eval_map_apply]
      simpa [PowerSeries.constantCoeff_C] using h0
    | succ n ih =>
      intro k hk
      change PowerSeries.coeff k (P.eval (step n +
        PowerSeries.C (-(PowerSeries.coeff (n + 1) (P.eval (step n))) / d0) * PowerSeries.X ^ (n + 1))) = 0
      rw [ps_coeff_taylor P (step n) _ (Nat.succ_pos n) k hk, map_add]
      by_cases hkn : k ≤ n
      · rw [ih k hkn, zero_add]
        have : P.derivative.eval (step n) *
            (PowerSeries.C (-(PowerSeries.coeff (n + 1) (P.eval (step n))) / d0) * PowerSeries.X ^ (n + 1)) =
            (P.derivative.eval (step n) * PowerSeries.C (-(PowerSeries.coeff (n + 1) (P.eval (step n))) / d0)) *
              PowerSeries.X ^ (n + 1) := by ring
        rw [this, ps_coeff_mul_X_pow_lt _ (by omega)]
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        have hmul : P.derivative.eval (step n) *
            (PowerSeries.C (-(PowerSeries.coeff (n + 1) (P.eval (step n))) / d0) * PowerSeries.X ^ (n + 1)) =
            (P.derivative.eval (step n) * PowerSeries.C (-(PowerSeries.coeff (n + 1) (P.eval (step n))) / d0)) *
              PowerSeries.X ^ (n + 1) := by ring
        rw [hmul, PowerSeries.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C]
        have hd_const : PowerSeries.constantCoeff (P.derivative.eval (step n)) = d0 := by
          rw [← Polynomial.eval_map_apply, hstep_const n, ← Polynomial.derivative_map]
        rw [hd_const]
        field_simp [show d0 ≠ 0 from h1]
        ring
  refine ⟨PowerSeries.mk (fun n => PowerSeries.coeff n (step n)), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hstep_const 0
  · ext n
    rw [map_zero]
    have hagree : ∀ k ≤ n, PowerSeries.coeff k (PowerSeries.mk (fun m => PowerSeries.coeff m (step m))) =
        PowerSeries.coeff k (step n) := by
      intro k hk
      rw [PowerSeries.coeff_mk]
      exact (hstep_agree k n hk k le_rfl).symm
    rw [ps_coeff_eval_eq_of_eq_le P hagree n le_rfl, hstep_eval n n le_rfl]

set_option maxHeartbeats 1200000 in
private lemma monic_deg4_eq_prod_of_roots {R : Type*} [CommRing R] [IsDomain R]
    {P : Polynomial R} (hPm : P.Monic) (hPd : P.natDegree = 4)
    {r1 r2 r3 r4 : R} (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0)
    (h3 : P.eval r3 = 0) (h4 : P.eval r4 = 0)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4) :
    P = (X - C r1) * (X - C r2) * (X - C r3) * (X - C r4) := by
  obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  have hQ1_2 : Q1.eval r2 = 0 := by
    have := congr_arg (Polynomial.eval r2) hQ1
    simp [h2, sub_eq_zero.not.mpr h12.symm] at this; exact this
  obtain ⟨Q2, hQ2⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1_2
  have hQ2_3 : Q2.eval r3 = 0 := by
    have := congr_arg (Polynomial.eval r3) (hQ1.trans (by rw [hQ2]))
    simp [h3, sub_eq_zero.not.mpr h13.symm, sub_eq_zero.not.mpr h23.symm] at this; exact this
  obtain ⟨Q3, hQ3⟩ := Polynomial.dvd_iff_isRoot.mpr hQ2_3
  have hQ3_4 : Q3.eval r4 = 0 := by
    have := congr_arg (Polynomial.eval r4) (hQ1.trans (by rw [hQ2, hQ3]))
    simp [h4, sub_eq_zero.not.mpr h14.symm, sub_eq_zero.not.mpr h24.symm,
      sub_eq_zero.not.mpr h34.symm] at this; exact this
  obtain ⟨Q4, hQ4⟩ := Polynomial.dvd_iff_isRoot.mpr hQ3_4
  have hPeq : P = (X - C r1) * (X - C r2) * (X - C r3) * (X - C r4) * Q4 := by
    rw [hQ1, hQ2, hQ3, hQ4]; ring
  have hprod_monic : ((X - C r1) * (X - C r2) * (X - C r3) * (X - C r4)).Monic :=
    (((monic_X_sub_C r1).mul (monic_X_sub_C r2)).mul (monic_X_sub_C r3)).mul (monic_X_sub_C r4)
  have hQ4_ne : Q4 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPeq; exact hPm.ne_zero hPeq
  have hprod_deg : ((X - C r1) * (X - C r2) * (X - C r3) * (X - C r4)).natDegree = 4 := by
    rw [Polynomial.natDegree_mul (((monic_X_sub_C r1).mul (monic_X_sub_C r2)).mul (monic_X_sub_C r3)).ne_zero (monic_X_sub_C r4).ne_zero,
      Polynomial.natDegree_mul ((monic_X_sub_C r1).mul (monic_X_sub_C r2)).ne_zero (monic_X_sub_C r3).ne_zero,
      Polynomial.natDegree_mul (monic_X_sub_C r1).ne_zero (monic_X_sub_C r2).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hQ4_deg : Q4.natDegree = 0 := by
    have := congr_arg Polynomial.natDegree hPeq
    rw [hPd, Polynomial.natDegree_mul hprod_monic.ne_zero hQ4_ne, hprod_deg] at this
    omega
  have hQ4_lc : Q4.leadingCoeff = 1 := by
    have := congr_arg Polynomial.leadingCoeff hPeq
    rw [hPm.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hQ4_one : Q4 = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ4_deg]
    rw [leadingCoeff, hQ4_deg] at hQ4_lc
    rw [hQ4_lc, map_one]
  rw [hPeq, hQ4_one, mul_one]

set_option maxHeartbeats 1200000 in
private lemma part3_local_branches :
    ∃ y₁ y₂ y₃ y₄ : PowerSeries ℂ,
      FPowerSeries = (X - C y₁) * (X - C y₂) * (X - C y₃) * (X - C y₄) ∧
      PowerSeries.constantCoeff y₁ = 0 ∧
      PowerSeries.coeff 1 y₁ = 0 ∧
      PowerSeries.coeff 2 y₁ = (4 + Real.sqrt 14 : ℂ) ∧
      PowerSeries.constantCoeff y₂ = 0 ∧
      PowerSeries.coeff 1 y₂ = 0 ∧
      PowerSeries.coeff 2 y₂ = (4 - Real.sqrt 14 : ℂ) ∧
      PowerSeries.constantCoeff y₃ = 1 + Complex.I ∧
      PowerSeries.constantCoeff y₄ = 1 - Complex.I := by
  let t : PowerSeries ℂ := PowerSeries.X
  let G0 : Polynomial (PowerSeries ℂ) :=
    C (t ^ 4) * X ^ 4
      - C ((2 * t ^ 8 + t ^ 4 + 2) * t ^ 2) * X ^ 3
      + C (2 * t ^ 16 + 4 * t ^ 14 + 3 * t ^ 12 + 4 * t ^ 2 + 2) * X ^ 2
      - C (4 * (t ^ 20 + t ^ 16 + 4)) * X
      + C (4 * t ^ 24 - 3 * t ^ 20 + 4)
  have hG0_map : G0.map (PowerSeries.constantCoeff) = 2 * X ^ 2 - 16 * X + 4 := by
    simp only [G0, t, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow,
      map_ofNat, PowerSeries.constantCoeff_X, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, sub_zero, map_zero]
    ring
  have hsqrt14 : ((Real.sqrt 14 : ℂ)) ^ 2 = 14 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsqrt14_ne : (Real.sqrt 14 : ℂ) ≠ 0 := by
    norm_cast; exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hdG0 : derivative (2 * X ^ 2 - 16 * X + 4 : Polynomial ℂ) = 4 * X - 16 := by
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  obtain ⟨u₁, hu₁0, hu₁e⟩ := hensel_simple_root G0 (4 + Real.sqrt 14 : ℂ)
    (by rw [hG0_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]; linear_combination 2 * hsqrt14)
    (by
      rw [hG0_map, hdG0]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
      have : 4 * (4 + (Real.sqrt 14 : ℂ)) - 16 = 4 * Real.sqrt 14 := by ring
      rw [this]; exact mul_ne_zero (by norm_num) hsqrt14_ne)
  obtain ⟨u₂, hu₂0, hu₂e⟩ := hensel_simple_root G0 (4 - Real.sqrt 14 : ℂ)
    (by rw [hG0_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]; linear_combination 2 * hsqrt14)
    (by
      rw [hG0_map, hdG0]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
      have : 4 * (4 - (Real.sqrt 14 : ℂ)) - 16 = -(4 * Real.sqrt 14) := by ring
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hsqrt14_ne))
  have hFP_eq : FPowerSeries =
      X ^ 4
        - C (2 * t ^ 8 + t ^ 4 + 2) * X ^ 3
        + C (2 * t ^ 16 + 4 * t ^ 14 + 3 * t ^ 12 + 4 * t ^ 2 + 2) * X ^ 2
        - C (4 * t ^ 2 * (t ^ 20 + t ^ 16 + 4)) * X
        + C (t ^ 4 * (4 * t ^ 24 - 3 * t ^ 20 + 4)) := by
    unfold FPowerSeries F
    simp only [t, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow,
      map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hFP_map : FPowerSeries.map (PowerSeries.constantCoeff) = X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 := by
    rw [hFP_eq]
    simp only [t, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow,
      map_ofNat, PowerSeries.constantCoeff_X, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, sub_zero, map_zero]
  have hdFP : derivative (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 : Polynomial ℂ) = 4 * X ^ 3 - 6 * X ^ 2 + 4 * X := by
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, zero_mul, zero_add, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  obtain ⟨y₃, hy₃0, hy₃e⟩ := hensel_simple_root FPowerSeries (1 + Complex.I)
    (by
      rw [hFP_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      linear_combination (Complex.I ^ 2 + 2 * Complex.I + 1) * Complex.I_sq)
    (by
      rw [hFP_map, hdFP]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      have : 4 * (1 + Complex.I) ^ 3 - 6 * (1 + Complex.I) ^ 2 + 4 * (1 + Complex.I) = -4 := by
        linear_combination (4 * Complex.I + 6) * Complex.I_sq
      rw [this]; norm_num)
  obtain ⟨y₄, hy₄0, hy₄e⟩ := hensel_simple_root FPowerSeries (1 - Complex.I)
    (by
      rw [hFP_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      linear_combination (Complex.I ^ 2 - 2 * Complex.I + 1) * Complex.I_sq)
    (by
      rw [hFP_map, hdFP]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      have : 4 * (1 - Complex.I) ^ 3 - 6 * (1 - Complex.I) ^ 2 + 4 * (1 - Complex.I) = -4 := by
        linear_combination (-4 * Complex.I + 6) * Complex.I_sq
      rw [this]; norm_num)
  let y₁ : PowerSeries ℂ := t ^ 2 * u₁
  let y₂ : PowerSeries ℂ := t ^ 2 * u₂
  have hrel : ∀ u : PowerSeries ℂ, FPowerSeries.eval (t ^ 2 * u) = t ^ 4 * G0.eval u := by
    intro u
    rw [hFP_eq]
    simp only [G0, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have hy₁e : FPowerSeries.eval y₁ = 0 := by rw [hrel, hu₁e, mul_zero]
  have hy₂e : FPowerSeries.eval y₂ = 0 := by rw [hrel, hu₂e, mul_zero]
  have hy₁_c0 : PowerSeries.constantCoeff y₁ = 0 := by simp [y₁, t]
  have hy₂_c0 : PowerSeries.constantCoeff y₂ = 0 := by simp [y₂, t]
  have hy₁_c1 : PowerSeries.coeff 1 y₁ = 0 := by
    rw [show y₁ = u₁ * PowerSeries.X ^ 2 by ring]; exact ps_coeff_mul_X_pow_lt _ (by norm_num)
  have hy₂_c1 : PowerSeries.coeff 1 y₂ = 0 := by
    rw [show y₂ = u₂ * PowerSeries.X ^ 2 by ring]; exact ps_coeff_mul_X_pow_lt _ (by norm_num)
  have hy₁_c2 : PowerSeries.coeff 2 y₁ = (4 + Real.sqrt 14 : ℂ) := by
    rw [show y₁ = u₁ * PowerSeries.X ^ 2 by ring, PowerSeries.coeff_mul_X_pow', if_pos le_rfl]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hu₁0
  have hy₂_c2 : PowerSeries.coeff 2 y₂ = (4 - Real.sqrt 14 : ℂ) := by
    rw [show y₂ = u₂ * PowerSeries.X ^ 2 by ring, PowerSeries.coeff_mul_X_pow', if_pos le_rfl]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hu₂0
  have hFP_monic : FPowerSeries.Monic := by
    unfold FPowerSeries; exact F_monic.map _
  have hFP_deg : FPowerSeries.natDegree = 4 := by
    unfold FPowerSeries
    rw [F_monic.natDegree_map, F_natDegree]
  have h12 : y₁ ≠ y₂ := by
    intro h; have := congr_arg (PowerSeries.coeff 2) h; rw [hy₁_c2, hy₂_c2] at this
    have : 2 * (Real.sqrt 14 : ℂ) = 0 := by linear_combination this
    exact mul_ne_zero (by norm_num) hsqrt14_ne this
  have h13 : y₁ ≠ y₃ := by
    intro h; have := congr_arg PowerSeries.constantCoeff h; rw [hy₁_c0, hy₃0] at this
    have := congr_arg Complex.re this; norm_num at this
  have h14 : y₁ ≠ y₄ := by
    intro h; have := congr_arg PowerSeries.constantCoeff h; rw [hy₁_c0, hy₄0] at this
    have := congr_arg Complex.re this; norm_num at this
  have h23 : y₂ ≠ y₃ := by
    intro h; have := congr_arg PowerSeries.constantCoeff h; rw [hy₂_c0, hy₃0] at this
    have := congr_arg Complex.re this; norm_num at this
  have h24 : y₂ ≠ y₄ := by
    intro h; have := congr_arg PowerSeries.constantCoeff h; rw [hy₂_c0, hy₄0] at this
    have := congr_arg Complex.re this; norm_num at this
  have h34 : y₃ ≠ y₄ := by
    intro h; have := congr_arg PowerSeries.constantCoeff h; rw [hy₃0, hy₄0] at this
    have := congr_arg Complex.im this; norm_num at this
  refine ⟨y₁, y₂, y₃, y₄,
    monic_deg4_eq_prod_of_roots hFP_monic hFP_deg hy₁e hy₂e hy₃e hy₄e h12 h13 h14 h23 h24 h34,
    hy₁_c0, hy₁_c1, hy₁_c2, hy₂_c0, hy₂_c1, hy₂_c2, hy₃0, hy₄0⟩

/-! ## Section 4: FractionRing (PowerSeries ℂ), quotient-rule derivation, and Kähler evaluation -/

private abbrev L := FractionRing (PowerSeries ℂ)

private def toL : PowerSeries ℂ →+* L := algebraMap (PowerSeries ℂ) L

set_option maxHeartbeats 1200000 in
private lemma toL_injective : Function.Injective toL :=
  IsFractionRing.injective (PowerSeries ℂ) L

set_option maxHeartbeats 1200000 in
private lemma toL_ne_zero {f : PowerSeries ℂ} (hf : f ≠ 0) : toL f ≠ 0 :=
  fun h => hf (toL_injective (by simpa using h))

set_option maxHeartbeats 1200000 in
private lemma toL_smul (c : ℂ) (f : PowerSeries ℂ) : toL (c • f) = c • toL f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1

set_option maxHeartbeats 1200000 in
private def fracDerivFun : L → L := fun x =>
  Localization.liftOn x
    (fun a b => (toL (b : PowerSeries ℂ) * toL (PowerSeries.derivative ℂ a) -
      toL a * toL (PowerSeries.derivative ℂ (b : PowerSeries ℂ))) / (toL (b : PowerSeries ℂ)) ^ 2)
    (by
      intro a₁ a₂ b₁ b₂ h
      rw [Localization.r_iff_exists] at h
      rcases h with ⟨c, hc⟩
      have hc0 : (c : PowerSeries ℂ) ≠ 0 := nonZeroDivisors.ne_zero c.2
      have hmul : (b₂ : PowerSeries ℂ) * a₁ = (b₁ : PowerSeries ℂ) * a₂ := by
        have h1 : (c : PowerSeries ℂ) * ((b₂ : PowerSeries ℂ) * a₁ - (b₁ : PowerSeries ℂ) * a₂) = 0 := by
          simpa [mul_sub, mul_comm, mul_left_comm, mul_assoc] using sub_eq_zero.mpr hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc0)
      have hder := congr_arg (PowerSeries.derivative ℂ) hmul
      simp only [Derivation.leibniz, smul_eq_mul] at hder
      have hmulL := congr_arg toL hmul
      have hderL := congr_arg toL hder
      simp only [map_add, map_mul] at hmulL hderL
      have hb₁ : toL (b₁ : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b₁.2)
      have hb₂ : toL (b₂ : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b₂.2)
      field_simp [hb₁, hb₂]
      linear_combination (toL (b₁ : PowerSeries ℂ) * toL (b₂ : PowerSeries ℂ)) * hderL
        - (toL (b₁ : PowerSeries ℂ) * toL (PowerSeries.derivative ℂ (b₂ : PowerSeries ℂ)) +
           toL (b₂ : PowerSeries ℂ) * toL (PowerSeries.derivative ℂ (b₁ : PowerSeries ℂ))) * hmulL)

set_option maxHeartbeats 1200000 in
private lemma fracDerivFun_mk (a : PowerSeries ℂ) (b : nonZeroDivisors (PowerSeries ℂ)) :
    fracDerivFun (Localization.mk a b) =
      (toL (b : PowerSeries ℂ) * toL (PowerSeries.derivative ℂ a) -
        toL a * toL (PowerSeries.derivative ℂ (b : PowerSeries ℂ))) / (toL (b : PowerSeries ℂ)) ^ 2 :=
  Localization.liftOn_mk _ _ a b

set_option maxHeartbeats 1200000 in
private lemma toL_eq_mk (a : PowerSeries ℂ) : toL a = Localization.mk a 1 := by
  change algebraMap (PowerSeries ℂ) (Localization (nonZeroDivisors (PowerSeries ℂ))) a = _
  rw [Localization.mk_one_eq_algebraMap]

set_option maxHeartbeats 1200000 in
private lemma fracDerivFun_toL (a : PowerSeries ℂ) :
    fracDerivFun (toL a) = toL (PowerSeries.derivative ℂ a) := by
  rw [toL_eq_mk, fracDerivFun_mk]
  simp [toL]

set_option maxHeartbeats 1200000 in
private lemma mk_eq_div_toL (a : PowerSeries ℂ) (b : nonZeroDivisors (PowerSeries ℂ)) :
    Localization.mk a b = toL a / toL (b : PowerSeries ℂ) := by
  have hb : toL (b : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b.2)
  rw [eq_div_iff hb, toL_eq_mk (b : PowerSeries ℂ), Localization.mk_mul, mul_one]
  rw [toL_eq_mk a, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

set_option maxHeartbeats 1200000 in
private lemma fracDerivFun_add (x y : L) : fracDerivFun (x + y) = fracDerivFun x + fracDerivFun y := by
  induction x, y using Localization.induction_on₂ with
  | H p q =>
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    rw [Localization.add_mk, fracDerivFun_mk, fracDerivFun_mk, fracDerivFun_mk]
    simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
    have hb₁ : toL (b₁ : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b₁.2)
    have hb₂ : toL (b₂ : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b₂.2)
    field_simp [hb₁, hb₂]
    ring

set_option maxHeartbeats 1200000 in
private lemma fracDerivFun_smul (c : ℂ) (x : L) : fracDerivFun (c • x) = c • fracDerivFun x := by
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, b⟩
    have hsm : c • Localization.mk a b = Localization.mk (c • a) b := by
      rw [Algebra.smul_def, Algebra.smul_def]
      have h1 : algebraMap ℂ L c = toL (PowerSeries.C c) :=
        IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L c
      rw [h1, toL_eq_mk, Localization.mk_mul, one_mul]; rfl
    rw [hsm, fracDerivFun_mk, fracDerivFun_mk]
    have hda : (PowerSeries.derivative ℂ) (c • a) = c • (PowerSeries.derivative ℂ) a :=
      LinearMap.map_smul _ c a
    rw [hda, toL_smul, toL_smul]
    simp only [Algebra.smul_def]
    have hb : toL (b : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b.2)
    field_simp [hb]

set_option maxHeartbeats 1200000 in
private lemma fracDerivFun_one : fracDerivFun 1 = 0 := by
  rw [show (1 : L) = toL 1 from (map_one toL).symm, fracDerivFun_toL]
  simp

set_option maxHeartbeats 1200000 in
private lemma fracDerivFun_leibniz (x y : L) :
    fracDerivFun (x * y) = x • fracDerivFun y + y • fracDerivFun x := by
  induction x, y using Localization.induction_on₂ with
  | H p q =>
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    rw [Localization.mk_mul, fracDerivFun_mk, fracDerivFun_mk, fracDerivFun_mk]
    simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
    rw [mk_eq_div_toL a₁ b₁, mk_eq_div_toL a₂ b₂]
    have hb₁ : toL (b₁ : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b₁.2)
    have hb₂ : toL (b₂ : PowerSeries ℂ) ≠ 0 := toL_ne_zero (nonZeroDivisors.ne_zero b₂.2)
    field_simp [hb₁, hb₂]
    ring

private def fracDeriv : Derivation ℂ L L where
  toFun := fracDerivFun
  map_add' := fracDerivFun_add
  map_smul' := fracDerivFun_smul
  map_one_eq_zero' := fracDerivFun_one
  leibniz' := fracDerivFun_leibniz

set_option maxHeartbeats 1200000 in
private lemma fracDeriv_toL (a : PowerSeries ℂ) :
    fracDeriv (toL a) = toL (PowerSeries.derivative ℂ a) :=
  fracDerivFun_toL a

set_option maxHeartbeats 1200000 in
private lemma fracDeriv_inv (x : L) (hx : x ≠ 0) :
    fracDeriv x⁻¹ = -fracDeriv x / x ^ 2 := by
  have h1 : fracDeriv (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : x * fracDeriv x⁻¹ = -(x⁻¹ * fracDeriv x) := by linear_combination h1
  calc fracDeriv x⁻¹ = x⁻¹ * (x * fracDeriv x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = x⁻¹ * -(x⁻¹ * fracDeriv x) := by rw [h2]
    _ = -fracDeriv x / x ^ 2 := by rw [div_eq_mul_inv, ← inv_pow]; ring

set_option maxHeartbeats 1200000 in
private lemma ps_eq_X_pow_mul_unit (f : PowerSeries ℂ) (hf : f ≠ 0) :
    ∃ k : ℕ, ∃ u : (PowerSeries ℂ)ˣ, f = PowerSeries.X ^ k * (u : PowerSeries ℂ) := by
  have hex : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra h
    apply hf; ext n; rw [map_zero]; by_contra hne; exact h ⟨n, hne⟩
  classical
  let k := Nat.find hex
  have hk_ne : PowerSeries.coeff k f ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ j < k, PowerSeries.coeff j f = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  let g : PowerSeries ℂ := PowerSeries.mk (fun n => PowerSeries.coeff (n + k) f)
  have hg_const : PowerSeries.constantCoeff g ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, zero_add]; exact hk_ne
  have hg_unit : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hg_const)
  rcases hg_unit with ⟨u, hu⟩
  refine ⟨k, u, ?_⟩
  ext n
  rw [hu, mul_comm, PowerSeries.coeff_mul_X_pow']
  by_cases hn : k ≤ n
  · rw [if_pos hn, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
  · rw [if_neg hn, hk_lt n (not_le.mp hn)]

set_option maxHeartbeats 1200000 in
private lemma toL_range_valuation (z : L) :
    (∃ f : PowerSeries ℂ, toL f = z) ∨ (∃ f : PowerSeries ℂ, toL f = z⁻¹) := by
  by_cases hz : z = 0
  · left; exact ⟨0, by simp [hz]⟩
  · induction z using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, b⟩
      have ha : a ≠ 0 := by
        intro h0; apply hz; rw [h0, Localization.mk_zero]
      have hb : (b : PowerSeries ℂ) ≠ 0 := nonZeroDivisors.ne_zero b.2
      obtain ⟨m, u, hu⟩ := ps_eq_X_pow_mul_unit a ha
      obtain ⟨n, v, hv⟩ := ps_eq_X_pow_mul_unit (b : PowerSeries ℂ) hb
      have hX_ne : toL (PowerSeries.X : PowerSeries ℂ) ≠ 0 := toL_ne_zero PowerSeries.X_ne_zero
      have hv_ne : toL (v : PowerSeries ℂ) ≠ 0 := toL_ne_zero (Units.ne_zero v)
      have hu_ne : toL (u : PowerSeries ℂ) ≠ 0 := toL_ne_zero (Units.ne_zero u)
      by_cases hmn : n ≤ m
      · left
        refine ⟨PowerSeries.X ^ (m - n) * (u : PowerSeries ℂ) * ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ), ?_⟩
        rw [mk_eq_div_toL, hu, hv]
        simp only [map_mul, map_pow]
        have hvv : toL ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (v : PowerSeries ℂ) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have hpow : toL PowerSeries.X ^ (m - n) * toL PowerSeries.X ^ n = toL PowerSeries.X ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmn]
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero n hX_ne) hv_ne)]
        calc toL PowerSeries.X ^ (m - n) * toL (u : PowerSeries ℂ) *
              toL ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * (toL PowerSeries.X ^ n * toL (v : PowerSeries ℂ))
            = (toL PowerSeries.X ^ (m - n) * toL PowerSeries.X ^ n) * toL (u : PowerSeries ℂ) *
              (toL ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (v : PowerSeries ℂ)) := by ring
          _ = toL PowerSeries.X ^ m * toL (u : PowerSeries ℂ) := by rw [hpow, hvv, mul_one]
      · right
        have hnm : m ≤ n := by omega
        refine ⟨PowerSeries.X ^ (n - m) * (v : PowerSeries ℂ) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ), ?_⟩
        rw [mk_eq_div_toL, inv_div, hu, hv]
        simp only [map_mul, map_pow]
        have huu : toL ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (u : PowerSeries ℂ) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have hpow : toL PowerSeries.X ^ (n - m) * toL PowerSeries.X ^ m = toL PowerSeries.X ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hnm]
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero m hX_ne) hu_ne)]
        calc toL PowerSeries.X ^ (n - m) * toL (v : PowerSeries ℂ) *
              toL ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * (toL PowerSeries.X ^ m * toL (u : PowerSeries ℂ))
            = (toL PowerSeries.X ^ (n - m) * toL PowerSeries.X ^ m) * toL (v : PowerSeries ℂ) *
              (toL ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (u : PowerSeries ℂ)) := by ring
          _ = toL PowerSeries.X ^ n * toL (v : PowerSeries ℂ) := by rw [hpow, huu, mul_one]

private def valSubringOfEmb {K : Type} [Field K] [Algebra ℂ K] (ι : K →ₐ[ℂ] L) :
    ValuationSubring K where
  carrier := {z : K | ∃ f : PowerSeries ℂ, toL f = ι z}
  mul_mem' := by rintro a b ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f * g, by rw [map_mul, map_mul, hf, hg]⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by rintro a b ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f + g, by rw [map_add, map_add, hf, hg]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by rintro a ⟨f, hf⟩; exact ⟨-f, by rw [map_neg, map_neg, hf]⟩
  mem_or_inv_mem' z := by
    rcases toL_range_valuation (ι z) with h | h
    · left; exact h
    · right; simpa [map_inv₀] using h

set_option maxHeartbeats 1200000 in
private lemma kaehlerEval_mem_ps {K : Type} [Field K] [Algebra ℂ K] (ι : K →ₐ[ℂ] L)
    (hnt : ∃ z : K, ¬ ∃ f : PowerSeries ℂ, toL f = ι z)
    {ω : KaehlerDifferential ℂ K} (hω : ω ∈ regularDifferentials K) :
    let _ : Algebra K L := ι.toRingHom.toAlgebra
    let _ : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
    let Φ : KaehlerDifferential ℂ K →ₗ[K] L :=
      (KaehlerDifferential.linearMapEquivDerivation ℂ K).symm (fracDeriv.compAlgebraMap K)
    ∃ f : PowerSeries ℂ, toL f = Φ ω := by
  let _ : Algebra K L := ι.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  let Φ : KaehlerDifferential ℂ K →ₗ[K] L :=
    (KaehlerDifferential.linearMapEquivDerivation ℂ K).symm (fracDeriv.compAlgebraMap K)
  set A := valSubringOfEmb ι
  have hAC : ∀ c : ℂ, algebraMap ℂ K c ∈ A := fun c =>
    ⟨PowerSeries.C c, by
      rw [AlgHom.commutes]
      exact (IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L c).symm⟩
  have hAtop : A ≠ ⊤ := by
    intro htop; rcases hnt with ⟨z, hz⟩
    have hmem : z ∈ A := by rw [htop]; trivial
    exact hz hmem
  have hmem := hω A hAC hAtop
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    rcases a.2 with ⟨f, hf⟩
    refine ⟨PowerSeries.derivative ℂ f, ?_⟩
    have hΦD : Φ (KaehlerDifferential.D ℂ K (a : K)) = fracDeriv (ι (a : K)) := by
      change ((KaehlerDifferential.linearMapEquivDerivation ℂ K) Φ) (a : K) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hΦD, ← hf, fracDeriv_toL]
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩
    exact ⟨fx + fy, by rw [map_add, map_add, hfx, hfy]⟩
  · rintro a x _ ⟨fx, hfx⟩
    rcases a.2 with ⟨fa, hfa⟩
    refine ⟨fa * fx, ?_⟩
    have hsm : Φ (a • x) = ι (a : K) * Φ x := by
      change Φ ((a : K) • x) = _
      rw [LinearMap.map_smul]
      exact Algebra.smul_def (a : K) (Φ x)
    rw [hsm, map_mul, hfa, hfx]

/-! ## Section 5: Function field K, Bezout lemma, Ω[K/ℂ], and basis41 ⊆ regularDifferentials -/

private def Fl_poly : Polynomial (Polynomial ℂ) :=
  C fc3.derivative * X ^ 3 + C fc2.derivative * X ^ 2 + C fc1.derivative * X + C fc0.derivative

private def Fy_poly : Polynomial (Polynomial ℂ) := F.derivative

set_option maxHeartbeats 1200000 in
private lemma Fy_poly_eq :
    Fy_poly = 4 * X ^ 3 + C (3 * fc3) * X ^ 2 + C (2 * fc2) * X + C fc1 := by
  unfold Fy_poly
  rw [F_eq_coeffs]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
    zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

set_option maxHeartbeats 1200000 in
private lemma Fy_poly_natDegree : Fy_poly.natDegree = 3 := by
  rw [Fy_poly_eq]; compute_degree!

set_option maxHeartbeats 1200000 in
private lemma bezout_with_F (B : Polynomial (Polynomial ℂ)) (hndvd : ¬ F ∣ B) :
    ∃ U V : Polynomial (Polynomial ℂ), ∃ d : Polynomial ℂ, d ≠ 0 ∧ U * F + V * B = C d := by
  set E := FractionRing (Polynomial ℂ)
  let emb : Polynomial ℂ →+* E := algebraMap (Polynomial ℂ) E
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (Polynomial ℂ) E
  have hF_irred_E : Irreducible (F.map emb) :=
    (F_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := E)).mp F_irreducible
  have hF_ndvd_E : ¬ (F.map emb ∣ B.map emb) := by
    intro hd
    exact hndvd ((F_monic.isPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := E)).mpr hd)
  set g := EuclideanDomain.gcd (F.map emb) (B.map emb)
  have hg_unit : IsUnit g := by
    rcases EuclideanDomain.gcd_dvd_left (F.map emb) (B.map emb) with ⟨q, hq⟩
    rcases hF_irred_E.isUnit_or_isUnit hq with hgu | hqu
    · exact hgu
    · exfalso
      have hFd : F.map emb ∣ g := by
        rcases hqu with ⟨u, hu⟩
        refine ⟨(u⁻¹ : (Polynomial E)ˣ), ?_⟩
        rw [hq, mul_assoc, ← hu, Units.mul_inv, mul_one]
      exact hF_ndvd_E (hFd.trans (EuclideanDomain.gcd_dvd_right _ _))
  rcases hg_unit with ⟨ug, hug⟩
  have hab : (ug : Polynomial E) = F.map emb * EuclideanDomain.gcdA (F.map emb) (B.map emb) +
      B.map emb * EuclideanDomain.gcdB (F.map emb) (B.map emb) := by
    rw [hug]; exact EuclideanDomain.gcd_eq_gcd_ab (F.map emb) (B.map emb)
  set U_E : Polynomial E := ((ug⁻¹ : (Polynomial E)ˣ) : Polynomial E) * EuclideanDomain.gcdA (F.map emb) (B.map emb)
  set V_E : Polynomial E := ((ug⁻¹ : (Polynomial E)ˣ) : Polynomial E) * EuclideanDomain.gcdB (F.map emb) (B.map emb)
  have hUV : U_E * F.map emb + V_E * B.map emb = 1 := by
    calc U_E * F.map emb + V_E * B.map emb
        = ((ug⁻¹ : (Polynomial E)ˣ) : Polynomial E) *
            (F.map emb * EuclideanDomain.gcdA (F.map emb) (B.map emb) +
             B.map emb * EuclideanDomain.gcdB (F.map emb) (B.map emb)) := by ring
      _ = ((ug⁻¹ : (Polynomial E)ˣ) : Polynomial E) * (ug : Polynomial E) := by rw [← hab]
      _ = 1 := ug.inv_mul
  let s : Finset E := U_E.support.image U_E.coeff ∪ V_E.support.image V_E.coeff
  obtain ⟨d, hd_mem⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial ℂ)) s
  have hd_ne : (d : Polynomial ℂ) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have liftPoly : ∀ P : Polynomial E, (∀ i ∈ P.support, P.coeff i ∈ s) →
      ∃ Q : Polynomial (Polynomial ℂ), Q.map emb = C (emb (d : Polynomial ℂ)) * P := by
    intro P hPs
    classical
    let cQ : ℕ → Polynomial ℂ := fun i =>
      if h : i ∈ P.support then (hd_mem (P.coeff i) (hPs i h)).choose else 0
    let Q : Polynomial (Polynomial ℂ) := ∑ i ∈ P.support, C (cQ i) * X ^ i
    refine ⟨Q, ?_⟩
    ext k
    simp only [Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, coeff_C_mul, finsetSum_coeff]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · rw [coeff_X_pow_self, mul_one]
        simp only [cQ, dif_pos hk]
        have hspec := (hd_mem (P.coeff k) (hPs k hk)).choose_spec
        simpa [Algebra.smul_def, emb] using hspec
      · intro b _ hbk; rw [coeff_X_pow, if_neg hbk.symm, mul_zero]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.notMem_support_iff.mp hk]
      · intro b hb
        have hkb : k ≠ b := fun h => hk (h ▸ hb)
        rw [coeff_X_pow, if_neg hkb, mul_zero]
  obtain ⟨U, hU⟩ := liftPoly U_E (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  obtain ⟨V, hV⟩ := liftPoly V_E (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  refine ⟨U, V, d, hd_ne, ?_⟩
  apply Polynomial.map_injective emb hemb_inj
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hU, hV]
  calc C (emb ↑d) * U_E * F.map emb + C (emb ↑d) * V_E * B.map emb
      = C (emb ↑d) * (U_E * F.map emb + V_E * B.map emb) := by ring
    _ = C (emb ↑d) := by rw [hUV, mul_one]

set_option maxHeartbeats 1200000 in
private lemma lagrange4 {E : Type*} [Field E] {y1 y2 y3 y4 c3 c2 c1 h0 h1 h2 h3 : E}
    (hc3 : c3 = -(y1 + y2 + y3 + y4))
    (hc2 : c2 = y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)
    (hc1 : c1 = -(y1 * y2 * y3 + y1 * y2 * y4 + y1 * y3 * y4 + y2 * y3 * y4))
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h14 : y1 ≠ y4)
    (h23 : y2 ≠ y3) (h24 : y2 ≠ y4) (h34 : y3 ≠ y4) :
    let fy : E → E := fun z => 4 * z ^ 3 + 3 * c3 * z ^ 2 + 2 * c2 * z + c1
    let q : E → E := fun z => (h0 + h1 * z + h2 * z ^ 2 + h3 * z ^ 3) / fy z
    h3 = q y1 + q y2 + q y3 + q y4 ∧
    h2 = q y1 * (y1 + c3) + q y2 * (y2 + c3) + q y3 * (y3 + c3) + q y4 * (y4 + c3) ∧
    h1 = q y1 * (y1 ^ 2 + c3 * y1 + c2) + q y2 * (y2 ^ 2 + c3 * y2 + c2) +
         q y3 * (y3 ^ 2 + c3 * y3 + c2) + q y4 * (y4 ^ 2 + c3 * y4 + c2) ∧
    h0 = q y1 * (y1 ^ 3 + c3 * y1 ^ 2 + c2 * y1 + c1) +
         q y2 * (y2 ^ 3 + c3 * y2 ^ 2 + c2 * y2 + c1) +
         q y3 * (y3 ^ 3 + c3 * y3 ^ 2 + c2 * y3 + c1) +
         q y4 * (y4 ^ 3 + c3 * y4 ^ 2 + c2 * y4 + c1) := by
  intro fy q
  have hfy1 : fy y1 = (y1 - y2) * (y1 - y3) * (y1 - y4) := by simp only [fy, hc3, hc2, hc1]; ring
  have hfy2 : fy y2 = (y2 - y1) * (y2 - y3) * (y2 - y4) := by simp only [fy, hc3, hc2, hc1]; ring
  have hfy3 : fy y3 = (y3 - y1) * (y3 - y2) * (y3 - y4) := by simp only [fy, hc3, hc2, hc1]; ring
  have hfy4 : fy y4 = (y4 - y1) * (y4 - y2) * (y4 - y3) := by simp only [fy, hc3, hc2, hc1]; ring
  have hd12 : y1 - y2 ≠ 0 := sub_ne_zero.mpr h12
  have hd13 : y1 - y3 ≠ 0 := sub_ne_zero.mpr h13
  have hd14 : y1 - y4 ≠ 0 := sub_ne_zero.mpr h14
  have hd21 : y2 - y1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd23 : y2 - y3 ≠ 0 := sub_ne_zero.mpr h23
  have hd24 : y2 - y4 ≠ 0 := sub_ne_zero.mpr h24
  have hd31 : y3 - y1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have hd32 : y3 - y2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have hd34 : y3 - y4 ≠ 0 := sub_ne_zero.mpr h34
  have hd41 : y4 - y1 ≠ 0 := sub_ne_zero.mpr h14.symm
  have hd42 : y4 - y2 ≠ 0 := sub_ne_zero.mpr h24.symm
  have hd43 : y4 - y3 ≠ 0 := sub_ne_zero.mpr h34.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [q, hfy1, hfy2, hfy3, hfy4]; field_simp; ring
  · simp only [q, hfy1, hfy2, hfy3, hfy4, hc3]; field_simp; ring
  · simp only [q, hfy1, hfy2, hfy3, hfy4, hc3, hc2]; field_simp; ring
  · simp only [q, hfy1, hfy2, hfy3, hfy4, hc3, hc2, hc1]; field_simp; ring

set_option maxHeartbeats 1200000 in
private lemma poly_splits_deg4 (P : Polynomial ℂ) (hPm : P.Monic) (hPd : P.natDegree = 4) :
    ∃ r1 r2 r3 r4 : ℂ, P = (X - C r1) * (X - C r2) * (X - C r3) * (X - C r4) := by
  have split_step : ∀ {n : ℕ} (Q : Polynomial ℂ), Q.Monic → Q.natDegree = n + 1 →
      ∃ (r : ℂ) (Q' : Polynomial ℂ), Q = (X - C r) * Q' ∧ Q'.Monic ∧ Q'.natDegree = n := by
    intro n Q hQm hQd
    have hdeg : Q.degree ≠ 0 := by
      intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hdeg
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hQ'ne : Q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ'; exact hQm.ne_zero hQ'
    have hQ'm : Q'.Monic := by
      have := congr_arg Polynomial.leadingCoeff hQ'
      rw [hQm.leadingCoeff, Polynomial.leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at this
      exact this.symm
    have hQ'd : Q'.natDegree = n := by
      have := congr_arg Polynomial.natDegree hQ'
      rw [hQd, Polynomial.natDegree_mul (X_sub_C_ne_zero r) hQ'ne, natDegree_X_sub_C] at this
      omega
    exact ⟨r, Q', hQ', hQ'm, hQ'd⟩
  obtain ⟨r1, Q1, hQ1, hQ1m, hQ1d⟩ := split_step P hPm hPd
  obtain ⟨r2, Q2, hQ2, hQ2m, hQ2d⟩ := split_step Q1 hQ1m hQ1d
  obtain ⟨r3, Q3, hQ3, hQ3m, hQ3d⟩ := split_step Q2 hQ2m hQ2d
  obtain ⟨r4, Q4, hQ4, hQ4m, hQ4d⟩ := split_step Q3 hQ3m hQ3d
  have hQ4_one : Q4 = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ4d]
    have hlc : Q4.coeff 0 = 1 := by rw [← hQ4d]; exact hQ4m
    rw [hlc, map_one]
  refine ⟨r1, r2, r3, r4, ?_⟩
  rw [hQ1, hQ2, hQ3, hQ4, hQ4_one, mul_one]; ring

set_option maxHeartbeats 1200000 in
private lemma aeval_toL_eq_comp_ps (g : PowerSeries ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (toL g) p = toL (Polynomial.aeval g p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

set_option maxHeartbeats 1200000 in
private lemma aeval_ps_add_X_injective (a : ℂ) (p : Polynomial ℂ)
    (hp : Polynomial.aeval (toL (PowerSeries.C a + PowerSeries.X)) p = 0) : p = 0 := by
  rw [aeval_toL_eq_comp_ps] at hp
  have hp0 : Polynomial.aeval (PowerSeries.C a + PowerSeries.X) p = 0 := toL_injective (by simpa using hp)
  have h1 : ∀ q : Polynomial ℂ,
      Polynomial.coeToPowerSeries.ringHom (q.comp (X + C a)) =
      Polynomial.aeval (PowerSeries.C a + PowerSeries.X) q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 hq1 hq2 => simp [Polynomial.add_comp, map_add, hq1, hq2]
    | monomial n c =>
      rw [Polynomial.monomial_comp, Polynomial.aeval_monomial, map_mul, map_pow, map_add]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
      have hc : (algebraMap ℂ (PowerSeries ℂ)) c = PowerSeries.C c := rfl
      rw [hc, add_comm]
  have hcomp : Polynomial.coeToPowerSeries.ringHom (p.comp (X + C a)) = 0 := by rw [h1, hp0]
  have hpc0 : p.comp (X + C a) = 0 := coeToPowerSeries_injective (by simpa using hcomp)
  have hback := congr_arg (fun q : Polynomial ℂ => q.comp (X - C a)) hpc0
  rw [Polynomial.zero_comp, Polynomial.comp_assoc] at hback
  have hid : (X + C a).comp (X - C a) = X := by simp
  rwa [hid, Polynomial.comp_X] at hback

set_option maxHeartbeats 1200000 in
private lemma aeval_ps_add_X_sq_injective (a : ℂ) (p : Polynomial ℂ)
    (hp : Polynomial.aeval (toL (PowerSeries.C a + PowerSeries.X ^ 2)) p = 0) : p = 0 := by
  rw [aeval_toL_eq_comp_ps] at hp
  have hp0 : Polynomial.aeval (PowerSeries.C a + PowerSeries.X ^ 2) p = 0 := toL_injective (by simpa using hp)
  have h1 : ∀ q : Polynomial ℂ,
      Polynomial.coeToPowerSeries.ringHom (q.comp (X ^ 2 + C a)) =
      Polynomial.aeval (PowerSeries.C a + PowerSeries.X ^ 2) q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 hq1 hq2 => simp [Polynomial.add_comp, map_add, hq1, hq2]
    | monomial n c =>
      rw [Polynomial.monomial_comp, Polynomial.aeval_monomial, map_mul, map_pow, map_add, map_pow]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
      have hc : (algebraMap ℂ (PowerSeries ℂ)) c = PowerSeries.C c := rfl
      rw [hc, add_comm]
  have hcomp : Polynomial.coeToPowerSeries.ringHom (p.comp (X ^ 2 + C a)) = 0 := by rw [h1, hp0]
  have hpc0 : p.comp (X ^ 2 + C a) = 0 := coeToPowerSeries_injective (by simpa using hcomp)
  by_contra hpne
  have hdeg := congr_arg Polynomial.natDegree hpc0
  rw [Polynomial.natDegree_comp, natDegree_zero] at hdeg
  have hd2 : (X ^ 2 + C a : Polynomial ℂ).natDegree = 2 := by compute_degree!
  rw [hd2] at hdeg
  have hp0_deg : p.natDegree = 0 := by omega
  have hpC := Polynomial.eq_C_of_natDegree_eq_zero hp0_deg
  rw [hpC, Polynomial.C_comp] at hpc0
  exact hpne (by rw [hpC, hpc0])

set_option maxHeartbeats 1200000 in
private lemma aeval_inv_X_injective (p : Polynomial ℂ)
    (hp : Polynomial.aeval ((toL PowerSeries.X)⁻¹) p = 0) : p = 0 := by
  by_contra hpne
  set tL : L := toL PowerSeries.X
  have htL_ne : tL ≠ 0 := toL_ne_zero PowerSeries.X_ne_zero
  set d := p.natDegree
  have hmul : tL ^ d * Polynomial.aeval tL⁻¹ p = 0 := by rw [hp, mul_zero]
  have hexp : tL ^ d * Polynomial.aeval tL⁻¹ p =
      toL (∑ k ∈ Finset.range (d + 1), PowerSeries.C (p.coeff k) * PowerSeries.X ^ (d - k)) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    have hc : algebraMap ℂ L (p.coeff k) = toL (PowerSeries.C (p.coeff k)) :=
      IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L (p.coeff k)
    have hpow : tL ^ d * (tL⁻¹) ^ k = tL ^ (d - k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkd]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ htL_ne, one_pow, mul_one]
    rw [hc]
    calc tL ^ d * (toL (PowerSeries.C (p.coeff k)) * (tL⁻¹) ^ k)
        = toL (PowerSeries.C (p.coeff k)) * (tL ^ d * (tL⁻¹) ^ k) := by ring
      _ = toL (PowerSeries.C (p.coeff k)) * tL ^ (d - k) := by rw [hpow]
  rw [hexp] at hmul
  have hps0 : ∑ k ∈ Finset.range (d + 1), PowerSeries.C (p.coeff k) * PowerSeries.X ^ (d - k) = 0 :=
    toL_injective (by simpa using hmul)
  have hc0 := congr_arg PowerSeries.constantCoeff hps0
  rw [map_zero, map_sum] at hc0
  rw [Finset.sum_eq_single d] at hc0
  · simp only [Nat.sub_self, pow_zero, mul_one, PowerSeries.constantCoeff_C] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hpne hc0
  · intro k hk hkd
    have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    simp [Nat.sub_ne_zero_of_lt hlt]
  · intro h; exact absurd (Finset.self_mem_range_succ d) h

set_option maxHeartbeats 1200000 in
private lemma inv_X_not_in_toL : ¬ ∃ f : PowerSeries ℂ, toL f = (toL PowerSeries.X)⁻¹ := by
  rintro ⟨f, hf⟩
  have h1 : toL (f * PowerSeries.X) = 1 := by
    rw [map_mul, hf, inv_mul_cancel₀ (toL_ne_zero PowerSeries.X_ne_zero)]
  have h2 : f * PowerSeries.X = 1 := toL_injective (by simpa using h1)
  have h3 := congr_arg PowerSeries.constantCoeff h2
  simp at h3

set_option maxHeartbeats 1200000 in
private lemma inv_X_sq_not_in_toL : ¬ ∃ f : PowerSeries ℂ, toL f = (toL (PowerSeries.X ^ 2))⁻¹ := by
  rintro ⟨f, hf⟩
  have h1 : toL (f * PowerSeries.X ^ 2) = 1 := by
    rw [map_mul, hf, inv_mul_cancel₀ (toL_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero))]
  have h2 : f * PowerSeries.X ^ 2 = 1 := toL_injective (by simpa using h1)
  have h3 := congr_arg PowerSeries.constantCoeff h2
  simp at h3

set_option maxHeartbeats 1200000 in
private lemma aeval_ps_const (p : Polynomial ℂ) (a : ℂ) (e : PowerSeries ℂ) (he : PowerSeries.constantCoeff e = 0) :
    PowerSeries.constantCoeff (Polynomial.aeval (PowerSeries.C a + e) p) = p.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial, he]

set_option maxHeartbeats 1200000 in
private lemma poly_deg_le_of_inv_ps (P : Polynomial ℂ) (N : ℕ)
    (h : ∃ g : PowerSeries ℂ, toL g = toL PowerSeries.X ^ N * Polynomial.aeval ((toL PowerSeries.X)⁻¹) P) :
    P.natDegree ≤ N := by
  by_contra hlt
  push Not at hlt
  have hPne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hlt; omega
  rcases h with ⟨g, hg⟩
  set d := P.natDegree
  set tL : L := toL PowerSeries.X
  have htL_ne : tL ≠ 0 := toL_ne_zero PowerSeries.X_ne_zero
  have hmul : toL (g * PowerSeries.X ^ (d - N)) =
      tL ^ d * Polynomial.aeval tL⁻¹ P := by
    rw [map_mul, map_pow, hg]
    calc tL ^ N * Polynomial.aeval tL⁻¹ P * tL ^ (d - N)
        = (tL ^ N * tL ^ (d - N)) * Polynomial.aeval tL⁻¹ P := by ring
      _ = tL ^ d * Polynomial.aeval tL⁻¹ P := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
  have hexp : tL ^ d * Polynomial.aeval tL⁻¹ P =
      toL (∑ k ∈ Finset.range (d + 1), PowerSeries.C (P.coeff k) * PowerSeries.X ^ (d - k)) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    have hc : algebraMap ℂ L (P.coeff k) = toL (PowerSeries.C (P.coeff k)) :=
      IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L (P.coeff k)
    have hpow : tL ^ d * (tL⁻¹) ^ k = tL ^ (d - k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkd]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ htL_ne, one_pow, mul_one]
    rw [hc]
    calc tL ^ d * (toL (PowerSeries.C (P.coeff k)) * (tL⁻¹) ^ k)
        = toL (PowerSeries.C (P.coeff k)) * (tL ^ d * (tL⁻¹) ^ k) := by ring
      _ = toL (PowerSeries.C (P.coeff k)) * tL ^ (d - k) := by rw [hpow]
  rw [hexp] at hmul
  have hps := toL_injective hmul
  have hc0 := congr_arg PowerSeries.constantCoeff hps
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, map_sum] at hc0
  rw [Finset.sum_eq_single d] at hc0
  · simp only [Nat.sub_self, pow_zero, mul_one, PowerSeries.constantCoeff_C] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne hc0.symm
  · intro k hk hkd
    have hlt' : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    simp [Nat.sub_ne_zero_of_lt hlt']
  · intro h; exact absurd (Finset.self_mem_range_succ d) h

set_option maxHeartbeats 1200000 in
private lemma poly_eq_zero_of_inv_ps_X_mul (P : Polynomial ℂ)
    (h : ∃ g : PowerSeries ℂ, toL g * toL PowerSeries.X = Polynomial.aeval ((toL PowerSeries.X)⁻¹) P) :
    P = 0 := by
  have hdeg0 : P.natDegree ≤ 0 := by
    apply poly_deg_le_of_inv_ps P 0
    rcases h with ⟨g, hg⟩
    refine ⟨g * PowerSeries.X, ?_⟩
    rw [pow_zero, one_mul, map_mul, hg]
  have hPC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg0)
  rcases h with ⟨g, hg⟩
  rw [hPC, aeval_C] at hg
  have hc : algebraMap ℂ L (P.coeff 0) = toL (PowerSeries.C (P.coeff 0)) :=
    IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L (P.coeff 0)
  rw [hc, ← map_mul] at hg
  have hps := toL_injective hg
  have h0 := congr_arg PowerSeries.constantCoeff hps
  simp at h0
  rw [hPC, ← h0, map_zero]

private def compQuot {R : Type*} [CommRing R] (I : Ideal R) : R →+* FractionRing (R ⧸ I) :=
  (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)

set_option maxHeartbeats 1200000 in
private lemma compQuot_apply {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    compQuot I x = algebraMap (R ⧸ I) (FractionRing (R ⧸ I)) (Ideal.Quotient.mk I x) := rfl

set_option maxHeartbeats 1200000 in
private lemma compQuot_eq_zero_iff {R : Type*} [CommRing R] (I : Ideal R) [IsDomain (R ⧸ I)] (x : R) :
    compQuot I x = 0 ↔ x ∈ I := by
  rw [compQuot_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ I) (FractionRing (R ⧸ I))),
    Ideal.Quotient.eq_zero_iff_mem]

set_option maxHeartbeats 1200000 in
private lemma compQuot_algebraMap {R : Type*} [CommRing R] [Algebra ℂ R] (I : Ideal R) (c : ℂ) :
    compQuot I (algebraMap ℂ R c) = algebraMap ℂ (FractionRing (R ⧸ I)) c := by
  rw [compQuot_apply]
  have h1 : Ideal.Quotient.mk I (algebraMap ℂ R c) = algebraMap ℂ (R ⧸ I) c :=
    ((Ideal.Quotient.mkₐ ℂ I).commutes c)
  rw [h1, ← IsScalarTower.algebraMap_apply ℂ (R ⧸ I) (FractionRing (R ⧸ I)) c]

private def liftQuot {R : Type*} [CommRing R] [Algebra ℂ R] (I : Ideal R) [IsDomain (R ⧸ I)]
    {L : Type*} [Field L] [Algebra ℂ L]
    (ψ' : (R ⧸ I) →ₐ[ℂ] L) (hψ'_inj : Function.Injective ψ') : FractionRing (R ⧸ I) →ₐ[ℂ] L :=
  IsFractionRing.liftAlgHom (K := FractionRing (R ⧸ I)) hψ'_inj

set_option maxHeartbeats 1200000 in
private lemma liftQuot_compQuot {R : Type*} [CommRing R] [Algebra ℂ R] (I : Ideal R) [IsDomain (R ⧸ I)]
    {L : Type*} [Field L] [Algebra ℂ L]
    (ψ' : (R ⧸ I) →ₐ[ℂ] L) (hψ'_inj : Function.Injective ψ') (x : R) :
    liftQuot I ψ' hψ'_inj (compQuot I x) = ψ' (Ideal.Quotient.mk I x) := by
  rw [liftQuot, compQuot_apply]
  exact IsLocalization.lift_eq (M := nonZeroDivisors (R ⧸ I)) (g := ψ'.toRingHom) _ _

section FunctionField

variable [hdom : IsDomain CoordRing]

private def mkK : Polynomial (Polynomial ℂ) →+* FractionRing CoordRing :=
  compQuot (Ideal.span ({F} : Set _))

private def lam : FractionRing CoordRing := mkK (C X)
private def yk : FractionRing CoordRing := mkK X

set_option maxHeartbeats 1200000 in
private lemma mkK_eq_zero_iff (P : Polynomial (Polynomial ℂ)) : mkK P = 0 ↔ F ∣ P := by
  rw [mkK, compQuot_eq_zero_iff, Ideal.mem_span_singleton]

set_option maxHeartbeats 1200000 in
private lemma mkK_C_C (c : ℂ) : mkK (C (C c)) = algebraMap ℂ (FractionRing CoordRing) c := by
  have h0 : (C (C c) : Polynomial (Polynomial ℂ)) = algebraMap ℂ (Polynomial (Polynomial ℂ)) c := by
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (Polynomial (Polynomial ℂ)) c]; rfl
  rw [mkK, h0, compQuot_algebraMap]

set_option maxHeartbeats 1200000 in
private lemma evalPoly_eq_mkK (p : Polynomial ℂ) : Polynomial.aeval lam p = mkK (C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← mkK_C_C c, lam, ← map_pow, ← map_mul,
      ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

set_option maxHeartbeats 1200000 in
private lemma evalPoly_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) : Polynomial.aeval lam p ≠ 0 := by
  rw [evalPoly_eq_mkK, ne_eq, mkK_eq_zero_iff]
  intro ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hp (C_eq_zero.mp hQ)
  have hdeg := congr_arg Polynomial.natDegree hQ
  rw [natDegree_C, Polynomial.natDegree_mul F_monic.ne_zero hQ0, F_natDegree] at hdeg
  omega

set_option maxHeartbeats 1200000 in
private lemma F_eval_K :
    yk ^ 4 + Polynomial.aeval lam fc3 * yk ^ 3 + Polynomial.aeval lam fc2 * yk ^ 2
      + Polynomial.aeval lam fc1 * yk + Polynomial.aeval lam fc0 = 0 := by
  have h1 : mkK F = 0 := (mkK_eq_zero_iff F).mpr dvd_rfl
  have h2 : mkK (X ^ 4 + C fc3 * X ^ 3 + C fc2 * X ^ 2 + C fc1 * X + C fc0) = 0 := by
    rw [← F_eq_coeffs]; exact h1
  simpa only [map_add, map_mul, map_pow, ← evalPoly_eq_mkK, yk] using h2

set_option maxHeartbeats 1200000 in
private lemma Fy_K_ne_zero : mkK Fy_poly ≠ 0 := by
  rw [ne_eq, mkK_eq_zero_iff]
  intro ⟨Q, hQ⟩
  have hFy0 : Fy_poly ≠ 0 := by
    intro h; have := Fy_poly_natDegree; rw [h, natDegree_zero] at this; omega
  have hQ0 : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hFy0 hQ
  have hdeg := congr_arg Polynomial.natDegree hQ
  rw [Fy_poly_natDegree, Polynomial.natDegree_mul F_monic.ne_zero hQ0, F_natDegree] at hdeg
  omega

set_option maxHeartbeats 1200000 in
private lemma Fy_K_eq :
    mkK Fy_poly = 4 * yk ^ 3 + 3 * Polynomial.aeval lam fc3 * yk ^ 2
      + 2 * Polynomial.aeval lam fc2 * yk + Polynomial.aeval lam fc1 := by
  rw [Fy_poly_eq]
  simp only [map_add, map_mul, map_pow, map_ofNat, ← evalPoly_eq_mkK, yk]

set_option maxHeartbeats 1200000 in
private lemma Fl_K_eq :
    mkK Fl_poly = Polynomial.aeval lam fc3.derivative * yk ^ 3
      + Polynomial.aeval lam fc2.derivative * yk ^ 2
      + Polynomial.aeval lam fc1.derivative * yk
      + Polynomial.aeval lam fc0.derivative := by
  unfold Fl_poly
  simp only [map_add, map_mul, map_pow, ← evalPoly_eq_mkK, yk]

set_option maxHeartbeats 1200000 in
private lemma K_eq_basis_rep (z : FractionRing CoordRing) :
    ∃ p0 p1 p2 p3 d : Polynomial ℂ, d ≠ 0 ∧
      z = (Polynomial.aeval lam p0 + Polynomial.aeval lam p1 * yk
        + Polynomial.aeval lam p2 * yk ^ 2 + Polynomial.aeval lam p3 * yk ^ 3) / Polynomial.aeval lam d := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := CoordRing) z
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hndvd : ¬ F ∣ B := by
    intro hd
    have h0 : Ideal.Quotient.mk (Ideal.span ({F} : Set _)) B = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hd
    exact nonZeroDivisors.ne_zero hb h0
  obtain ⟨U, V, d, hd0, hUV⟩ := bezout_with_F B hndvd
  let rem : Polynomial (Polynomial ℂ) := (A * V) %ₘ F
  have hrem_eq : mkK (A * V) = mkK rem := by
    have hdiv := Polynomial.modByMonic_add_div (A * V) F
    have := congr_arg mkK hdiv
    rw [map_add, map_mul, (mkK_eq_zero_iff F).mpr dvd_rfl, zero_mul, add_zero] at this
    exact this.symm
  have hrem_deg : rem.natDegree < 4 := by
    by_cases hr0 : rem = 0
    · simp [hr0]
    · have hlt := Polynomial.degree_modByMonic_lt (A * V) F_monic
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree F_monic.ne_zero,
        F_natDegree] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hrem_expand : rem = C (rem.coeff 0) + C (rem.coeff 1) * X +
      C (rem.coeff 2) * X ^ 2 + C (rem.coeff 3) * X ^ 3 := by
    apply Polynomial.ext
    intro k
    by_cases hk : k ≤ 3
    · interval_cases k <;> simp [coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : rem.natDegree < k)]
      rw [coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        coeff_C, coeff_X, coeff_X_pow, coeff_X_pow,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  refine ⟨rem.coeff 0, rem.coeff 1, rem.coeff 2, rem.coeff 3, d, hd0, ?_⟩
  rw [← compQuot_apply (Ideal.span ({F} : Set _)) A, ← compQuot_apply (Ideal.span ({F} : Set _)) B]
  change mkK A / mkK B = _
  have hB_ne : mkK B ≠ 0 := by rw [ne_eq, mkK_eq_zero_iff]; exact hndvd
  have hd_ne : Polynomial.aeval lam d ≠ 0 := evalPoly_ne_zero hd0
  have hVB : mkK V * mkK B = Polynomial.aeval lam d := by
    have := congr_arg mkK hUV
    simp only [map_add, map_mul, (mkK_eq_zero_iff F).mpr dvd_rfl, mul_zero, zero_add,
      ← evalPoly_eq_mkK] at this
    exact this
  field_simp [hB_ne, hd_ne]
  calc mkK A * Polynomial.aeval lam d = mkK A * (mkK V * mkK B) := by rw [hVB]
    _ = mkK (A * V) * mkK B := by rw [map_mul]; ring
    _ = mkK rem * mkK B := by rw [hrem_eq]
    _ = _ := by
      conv_lhs => rw [hrem_expand]
      simp only [map_add, map_mul, map_pow, ← evalPoly_eq_mkK, yk]
      ring

set_option maxHeartbeats 1200000 in
private lemma emb_of_root (lamL yL : L)
    (hinj : ∀ p : Polynomial ℂ, Polynomial.aeval lamL p = 0 → p = 0)
    (hF0 : F.eval₂ (Polynomial.aeval lamL).toRingHom yL = 0) :
    ∃ ι : FractionRing CoordRing →ₐ[ℂ] L, ι lam = lamL ∧ ι yk = yL := by
  let ψRing : Polynomial (Polynomial ℂ) →+* L :=
    Polynomial.eval₂RingHom (Polynomial.aeval lamL).toRingHom yL
  let ψ : Polynomial (Polynomial ℂ) →ₐ[ℂ] L :=
    { ψRing with
      commutes' := fun c => by
        change ψRing (C (C c)) = algebraMap ℂ L c
        simp [ψRing] }
  have hker : Ideal.span ({F} : Set _) ≤ RingHom.ker ψ.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hF0
  let ψ' : CoordRing →ₐ[ℂ] L := Ideal.Quotient.liftₐ _ ψ (fun a ha => hker ha)
  have hψ'_inj : Function.Injective ψ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_contra hB0
    have hndvd : ¬ F ∣ B := by
      intro hd; apply hB0; rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hd
    obtain ⟨U, V, d, hd0, hUV⟩ := bezout_with_F B hndvd
    have hψB : ψ B = 0 := hx
    have hψF : ψ F = 0 := hF0
    have hψd := congr_arg ψ hUV
    simp only [map_add, map_mul, hψF, hψB, mul_zero, add_zero] at hψd
    have hd_eval : Polynomial.aeval lamL d = 0 := by
      simpa [ψ, ψRing] using hψd.symm
    exact hd0 (hinj d hd_eval)
  let ι : FractionRing CoordRing →ₐ[ℂ] L :=
    liftQuot (Ideal.span ({F} : Set _)) ψ' hψ'_inj
  refine ⟨ι, ?_, ?_⟩
  · rw [lam, mkK, liftQuot_compQuot]
    simp [ψ', ψ, ψRing]
  · rw [yk, mkK, liftQuot_compQuot]
    simp [ψ', ψ, ψRing]

set_option maxHeartbeats 1200000 in
private lemma D_evalPoly (p : Polynomial ℂ) :
    KaehlerDifferential.D ℂ (FractionRing CoordRing) (Polynomial.aeval lam p) =
      Polynomial.aeval lam p.derivative • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_smul, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, derivative_monomial]
    have hc : KaehlerDifferential.D ℂ (FractionRing CoordRing) (algebraMap ℂ _ c) = 0 :=
      Derivation.map_algebraMap _ c
    rw [Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_pow]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul (FractionRing CoordRing), smul_smul, smul_smul]
      congr 1
      simp only [map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]

set_option maxHeartbeats 1200000 in
private lemma D_yk_pow2 :
    KaehlerDifferential.D ℂ (FractionRing CoordRing) (yk ^ 2) =
      (2 * yk) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (FractionRing CoordRing), smul_smul]
  simp [Nat.cast_ofNat]

set_option maxHeartbeats 1200000 in
private lemma D_yk_pow3 :
    KaehlerDifferential.D ℂ (FractionRing CoordRing) (yk ^ 3) =
      (3 * yk ^ 2) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (FractionRing CoordRing), smul_smul]
  simp [Nat.cast_ofNat]

set_option maxHeartbeats 1200000 in
private lemma D_yk_pow4 :
    KaehlerDifferential.D ℂ (FractionRing CoordRing) (yk ^ 4) =
      (4 * yk ^ 3) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (FractionRing CoordRing), smul_smul]
  simp [Nat.cast_ofNat]

set_option maxHeartbeats 1200000 in
private lemma F_deriv_rel :
    mkK Fl_poly • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam +
      mkK Fy_poly • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk = 0 := by
  have h0 := congr_arg (KaehlerDifferential.D ℂ (FractionRing CoordRing)) F_eval_K
  rw [map_zero] at h0
  simp only [map_add, Derivation.leibniz, D_yk_pow4, D_yk_pow3, D_yk_pow2, D_evalPoly, smul_smul] at h0
  rw [Fl_K_eq, Fy_K_eq]
  have hcollect : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : FractionRing CoordRing)
      (u v : KaehlerDifferential ℂ (FractionRing CoordRing)),
      (a1 + a2 + a3 + a4) • u + (b1 + b2 + b3 + b4) • v =
        b1 • v + (b2 • v + a1 • u) + (b3 • v + a2 • u) + (b4 • v + a3 • u) + a4 • u := by
    intro a1 a2 a3 a4 b1 b2 b3 b4 u v
    simp only [add_smul]; abel
  rw [hcollect]
  have h1 : 3 * Polynomial.aeval lam fc3 * yk ^ 2 = Polynomial.aeval lam fc3 * (3 * yk ^ 2) := by ring
  have h2 : Polynomial.aeval lam fc3.derivative * yk ^ 3 = yk ^ 3 * Polynomial.aeval lam fc3.derivative := by ring
  have h3 : 2 * Polynomial.aeval lam fc2 * yk = Polynomial.aeval lam fc2 * (2 * yk) := by ring
  have h4 : Polynomial.aeval lam fc2.derivative * yk ^ 2 = yk ^ 2 * Polynomial.aeval lam fc2.derivative := by ring
  have h5 : Polynomial.aeval lam fc1.derivative * yk = yk * Polynomial.aeval lam fc1.derivative := by ring
  rw [h1, h2, h3, h4, h5]
  exact h0

set_option maxHeartbeats 1200000 in
private lemma D_yk_eq :
    KaehlerDifferential.D ℂ (FractionRing CoordRing) yk =
      -(mkK Fl_poly / mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
  have h1 : mkK Fy_poly • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk =
      -(mkK Fl_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_right F_deriv_rel
  calc KaehlerDifferential.D ℂ (FractionRing CoordRing) yk
      = (mkK Fy_poly)⁻¹ • (mkK Fy_poly • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk) := by
          rw [smul_smul, inv_mul_cancel₀ Fy_K_ne_zero, one_smul]
    _ = (mkK Fy_poly)⁻¹ • (-(mkK Fl_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) := by rw [h1]
    _ = -(mkK Fl_poly / mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
          rw [smul_smul]; congr 1; ring

set_option maxHeartbeats 1200000 in
private lemma D_div (a b : FractionRing CoordRing) (hb : b ≠ 0) :
    KaehlerDifferential.D ℂ (FractionRing CoordRing) (a / b) =
      b⁻¹ • KaehlerDifferential.D ℂ (FractionRing CoordRing) a -
      (a / b ^ 2) • KaehlerDifferential.D ℂ (FractionRing CoordRing) b := by
  have h1 : KaehlerDifferential.D ℂ (FractionRing CoordRing) (b * (a / b)) =
      KaehlerDifferential.D ℂ (FractionRing CoordRing) a := by
    rw [mul_div_cancel₀ a hb]
  rw [Derivation.leibniz] at h1
  have h2 : b • KaehlerDifferential.D ℂ (FractionRing CoordRing) (a / b) =
      KaehlerDifferential.D ℂ (FractionRing CoordRing) a -
      (a / b) • KaehlerDifferential.D ℂ (FractionRing CoordRing) b :=
    eq_sub_of_add_eq h1
  calc KaehlerDifferential.D ℂ (FractionRing CoordRing) (a / b)
      = b⁻¹ • (b • KaehlerDifferential.D ℂ (FractionRing CoordRing) (a / b)) := by
          rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
    _ = b⁻¹ • (KaehlerDifferential.D ℂ (FractionRing CoordRing) a -
          (a / b) • KaehlerDifferential.D ℂ (FractionRing CoordRing) b) := by rw [h2]
    _ = b⁻¹ • KaehlerDifferential.D ℂ (FractionRing CoordRing) a -
          (a / b ^ 2) • KaehlerDifferential.D ℂ (FractionRing CoordRing) b := by
          rw [smul_sub, smul_smul]; congr 2; ring

set_option maxHeartbeats 1200000 in
private lemma kaehler_eq_span_Dlam (ω : KaehlerDifferential ℂ (FractionRing CoordRing)) :
    ∃ c : FractionRing CoordRing, ω = c • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
  have hD : ∀ z : FractionRing CoordRing, ∃ c : FractionRing CoordRing,
      KaehlerDifferential.D ℂ (FractionRing CoordRing) z = c • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
    intro z
    obtain ⟨p0, p1, p2, p3, d, hd0, rfl⟩ := K_eq_basis_rep z
    have hd_ne : Polynomial.aeval lam d ≠ 0 := evalPoly_ne_zero hd0
    rw [D_div _ _ hd_ne]
    simp only [map_add, Derivation.leibniz, D_yk_pow2, D_yk_pow3, D_evalPoly, D_yk_eq,
      smul_smul, ← add_smul, ← sub_smul]
    exact ⟨_, rfl⟩
  have hmem : ω ∈ Submodule.span (FractionRing CoordRing)
      (Set.range (KaehlerDifferential.D ℂ (FractionRing CoordRing))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨z, rfl⟩; exact hD z
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩; exact ⟨cx + cy, by rw [add_smul]⟩
  · rintro a x _ ⟨cx, rfl⟩; exact ⟨a * cx, by rw [smul_smul]⟩

set_option maxHeartbeats 1200000 in
private lemma D_lam_ne_zero : KaehlerDifferential.D ℂ (FractionRing CoordRing) lam ≠ 0 := by
  obtain ⟨y₁, _, _, _, hfac, _, _, _, _, _, _, _, _⟩ := part3_local_branches
  have hy₁ : FPowerSeries.eval y₁ = 0 := by rw [hfac]; simp
  have hF0 : F.eval₂ (Polynomial.aeval (toL PowerSeries.X)).toRingHom (toL y₁) = 0 := by
    have h1 : (Polynomial.aeval (toL PowerSeries.X)).toRingHom =
        toL.comp (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) := by
      apply Polynomial.ringHom_ext'
      · ext c; simp [toL, IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L]
      · simp
    rw [h1, ← Polynomial.hom_eval₂]
    have h2 : F.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) y₁ = FPowerSeries.eval y₁ := by
      unfold FPowerSeries; rw [Polynomial.eval_map]
    rw [h2, hy₁, map_zero]
  have hinj : ∀ p : Polynomial ℂ, Polynomial.aeval (toL PowerSeries.X) p = 0 → p = 0 := by
    intro p hp; exact aeval_ps_add_X_injective 0 p (by simpa using hp)
  obtain ⟨ι, hιl, _⟩ := emb_of_root (toL PowerSeries.X) (toL y₁) hinj hF0
  let _ : Algebra (FractionRing CoordRing) L := ι.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (FractionRing CoordRing) L := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  let Φ : KaehlerDifferential ℂ (FractionRing CoordRing) →ₗ[FractionRing CoordRing] L :=
    (KaehlerDifferential.linearMapEquivDerivation ℂ (FractionRing CoordRing)).symm
      (fracDeriv.compAlgebraMap (FractionRing CoordRing))
  intro h0
  have h1 := congr_arg Φ h0
  rw [map_zero] at h1
  have h2 : Φ (KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) = 1 := by
    change ((KaehlerDifferential.linearMapEquivDerivation ℂ (FractionRing CoordRing)) Φ) lam = 1
    rw [LinearEquiv.apply_symm_apply]
    change fracDeriv (ι lam) = 1
    rw [hιl, fracDeriv_toL, PowerSeries.derivative_X, map_one]
  rw [h2] at h1
  exact one_ne_zero h1

private def basis41Elem (i : Fin 41) : FractionRing CoordRing :=
  if i.1 < 19 then lam ^ (i.1 + 2)
  else if i.1 < 34 then lam ^ (i.1 - 19) * yk
  else lam ^ (i.1 - 34) * yk ^ 2

private def basis41 (i : Fin 41) : KaehlerDifferential ℂ (FractionRing CoordRing) :=
  (basis41Elem i / mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam

set_option maxHeartbeats 1200000 in
private lemma fin41_sum_split {M : Type*} [AddCommMonoid M] (f : Fin 41 → M) :
    (∑ i : Fin 41, f i) =
      (∑ j : Fin 19, f ⟨j.1, by omega⟩) +
      (∑ j : Fin 15, f ⟨j.1 + 19, by omega⟩) +
      (∑ j : Fin 7, f ⟨j.1 + 34, by omega⟩) := by
  have h41 : (∑ i : Fin 41, f i) =
      (∑ i : Fin 34, f ⟨i.1, by omega⟩) + (∑ j : Fin 7, f ⟨j.1 + 34, by omega⟩) := by
    have := Fin.sum_univ_add (a := 34) (b := 7) (fun i : Fin (34 + 7) => f ⟨i.1, i.2⟩)
    rw [this]; congr 1
  have h34 : (∑ i : Fin 34, f ⟨i.1, by omega⟩) =
      (∑ j : Fin 19, f ⟨j.1, by omega⟩) + (∑ j : Fin 15, f ⟨j.1 + 19, by omega⟩) := by
    have := Fin.sum_univ_add (a := 19) (b := 15) (fun i : Fin (19 + 15) => f ⟨i.1, by omega⟩)
    rw [this]; congr 1
  rw [h41, h34]

set_option maxHeartbeats 1200000 in
private lemma basis41_linearIndependent : LinearIndependent ℂ basis41 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (∑ i : Fin 41, algebraMap ℂ (FractionRing CoordRing) (c i) * basis41Elem i / mkK Fy_poly) •
      KaehlerDifferential.D ℂ (FractionRing CoordRing) lam = 0 := by
    rw [Finset.sum_smul]
    convert hc using 2 with i
    rw [basis41, ← algebraMap_smul (FractionRing CoordRing) (c i), smul_smul]; congr 1; ring
  have hcoeff0 : ∑ i : Fin 41, algebraMap ℂ (FractionRing CoordRing) (c i) * basis41Elem i / mkK Fy_poly = 0 :=
    (smul_eq_zero.mp hsum).resolve_right D_lam_ne_zero
  have hnum0 : ∑ i : Fin 41, algebraMap ℂ (FractionRing CoordRing) (c i) * basis41Elem i = 0 := by
    rw [← Finset.sum_div, div_eq_zero_iff] at hcoeff0
    exact hcoeff0.resolve_right Fy_K_ne_zero
  let h0 : Polynomial ℂ := ∑ j : Fin 19, C (c ⟨j.1, by omega⟩) * X ^ (j.1 + 2)
  let h1 : Polynomial ℂ := ∑ j : Fin 15, C (c ⟨j.1 + 19, by omega⟩) * X ^ j.1
  let h2 : Polynomial ℂ := ∑ j : Fin 7, C (c ⟨j.1 + 34, by omega⟩) * X ^ j.1
  let H : Polynomial (Polynomial ℂ) := C h0 + C h1 * X + C h2 * X ^ 2
  have hH_eval : mkK H = ∑ i : Fin 41, algebraMap ℂ (FractionRing CoordRing) (c i) * basis41Elem i := by
    rw [fin41_sum_split]
    have hH1 : mkK H = Polynomial.aeval lam h0 + Polynomial.aeval lam h1 * yk + Polynomial.aeval lam h2 * yk ^ 2 := by
      simp only [H, map_add, map_mul, map_pow, ← evalPoly_eq_mkK, yk]
    rw [hH1]
    simp only [h0, h1, h2, map_sum, map_mul, map_pow, aeval_C, aeval_X, basis41Elem]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl (fun j _ => by simp [j.2])
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h19 : ¬ (j.1 + 19 < 19) := by omega
      have h34 : j.1 + 19 < 34 := by omega
      simp [h19, h34, mul_assoc]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h19 : ¬ (j.1 + 34 < 19) := by omega
      have h34 : ¬ (j.1 + 34 < 34) := by omega
      simp [h19, h34, mul_assoc]
  rw [← hH_eval, mkK_eq_zero_iff] at hnum0
  have hH0 : H = 0 := by
    by_contra hne
    rcases hnum0 with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hne hQ
    have hdeg1 : H.natDegree ≤ 2 := by unfold H; compute_degree!
    have hdeg2 := congr_arg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul F_monic.ne_zero hQ0, F_natDegree] at hdeg2
    omega
  have hh0 : h0 = 0 := by
    have := congr_arg (fun p => p.coeff 0) hH0
    simpa [H, coeff_X_pow, coeff_X, coeff_C] using this
  have hh1 : h1 = 0 := by
    have := congr_arg (fun p => p.coeff 1) hH0
    simpa [H, coeff_X_pow, coeff_X, coeff_C] using this
  have hh2 : h2 = 0 := by
    have := congr_arg (fun p => p.coeff 2) hH0
    simpa [H, coeff_X_pow, coeff_X, coeff_C] using this
  intro i
  by_cases hi1 : i.1 < 19
  · have := congr_arg (fun p => p.coeff (i.1 + 2)) hh0
    simp only [h0, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single ⟨i.1, hi1⟩] at this
    · simpa using this
    · intro b _ hb; rw [if_neg]; intro heq; apply hb; apply Fin.ext; dsimp at heq ⊢; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hi2 : i.1 < 34
    · have := congr_arg (fun p => p.coeff (i.1 - 19)) hh1
      simp only [h1, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single ⟨i.1 - 19, by omega⟩] at this
      · rw [if_pos rfl] at this
        convert this using 2; apply Fin.ext; dsimp; omega
      · intro b _ hb; rw [if_neg]; intro heq; apply hb; apply Fin.ext; dsimp at heq ⊢; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · have := congr_arg (fun p => p.coeff (i.1 - 34)) hh2
      simp only [h2, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single ⟨i.1 - 34, by omega⟩] at this
      · rw [if_pos rfl] at this
        convert this using 2; apply Fin.ext; dsimp; omega
      · intro b _ hb; rw [if_neg]; intro heq; apply hb; apply Fin.ext; dsimp at heq ⊢; omega
      · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1200000 in
private lemma valSubring_mem_of_monic_deg4 (A : ValuationSubring (FractionRing CoordRing))
    {z a3 a2 a1 a0 : FractionRing CoordRing}
    (ha3 : a3 ∈ A) (ha2 : a2 ∈ A) (ha1 : a1 ∈ A) (ha0 : a0 ∈ A)
    (heq : z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0 = 0) : z ∈ A := by
  by_contra hz
  have hz_ne : z ≠ 0 := fun h => hz (h ▸ zero_mem A)
  have hinv : z⁻¹ ∈ A := (A.mem_or_inv_mem z).resolve_left hz
  have hinv_m : (⟨z⁻¹, hinv⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro ⟨u, hu⟩
    have hval : (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) * z⁻¹ = 1 := by
      have := congr_arg (fun x : A => (x : FractionRing CoordRing)) (Units.inv_mul u)
      simpa [hu] using this
    have hzeq : z = (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by
      calc z = (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) * z⁻¹ * z := by rw [hval, one_mul]
        _ = (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by rw [mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]
    exact hz (hzeq ▸ ((u⁻¹ : Aˣ) : A).2)
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    let zinv : A := ⟨z⁻¹, hinv⟩
    have hrel : (1 : A) = -(⟨a3, ha3⟩ * zinv + ⟨a2, ha2⟩ * zinv ^ 2 +
        ⟨a1, ha1⟩ * zinv ^ 3 + ⟨a0, ha0⟩ * zinv ^ 4) := by
      apply Subtype.ext
      change (1 : FractionRing CoordRing) = -(a3 * z⁻¹ + a2 * (z⁻¹) ^ 2 + a1 * (z⁻¹) ^ 3 + a0 * (z⁻¹) ^ 4)
      have := congr_arg (· * (z⁻¹) ^ 4) heq
      rw [zero_mul] at this
      have hmul : (z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0) * (z⁻¹) ^ 4 =
          1 + a3 * z⁻¹ + a2 * (z⁻¹) ^ 2 + a1 * (z⁻¹) ^ 3 + a0 * (z⁻¹) ^ 4 := by
        field_simp [hz_ne]
      rw [hmul] at this
      linear_combination this
    rw [hrel]
    refine Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_)
    · exact Ideal.mul_mem_left _ _ hinv_m
    · rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hinv_m)
    · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hinv_m)
    · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hinv_m)
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

set_option maxHeartbeats 1200000 in
private lemma valSubring_inv_mem_of_not_mem_maxIdeal (A : ValuationSubring (FractionRing CoordRing))
    {x : FractionRing CoordRing} (hx : x ∈ A) (hnm : (⟨x, hx⟩ : A) ∉ IsLocalRing.maximalIdeal A) :
    x⁻¹ ∈ A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnm
  rcases hnm with ⟨u, hu⟩
  have hx_ne : x ≠ 0 := by
    intro h0
    have h0' : (⟨x, hx⟩ : A) = 0 := Subtype.ext h0
    rw [← hu] at h0'
    exact Units.ne_zero u h0'
  have hval : (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) * x = 1 := by
    have := congr_arg (fun y : A => (y : FractionRing CoordRing)) (Units.inv_mul u)
    simpa [hu] using this
  have hinv_eq : x⁻¹ = (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by
    calc x⁻¹ = (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) * x * x⁻¹ := by rw [hval, one_mul]
      _ = (((u⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by rw [mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
  exact hinv_eq ▸ ((u⁻¹ : Aˣ) : A).2

set_option maxHeartbeats 1200000 in
private lemma valSubring_evalPoly_mem (A : ValuationSubring (FractionRing CoordRing))
    (hAC : ∀ c : ℂ, algebraMap ℂ (FractionRing CoordRing) c ∈ A)
    (hlam : lam ∈ A) (p : Polynomial ℂ) : Polynomial.aeval lam p ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hAC c) (pow_mem hlam n)

set_option maxHeartbeats 1200000 in
private lemma valSubring_evalPoly_inv_mem (A : ValuationSubring (FractionRing CoordRing))
    (hAC : ∀ c : ℂ, algebraMap ℂ (FractionRing CoordRing) c ∈ A)
    {t : FractionRing CoordRing} (ht : t ∈ A) (p : Polynomial ℂ) {N : ℕ} (hdeg : p.natDegree ≤ N) :
    t ^ N * Polynomial.aeval t⁻¹ p ∈ A := by
  by_cases ht0 : t = 0
  · subst ht0
    by_cases hN : N = 0
    · subst hN
      rw [pow_zero, one_mul, Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
      simpa using hAC (p.coeff 0)
    · rw [zero_pow hN, zero_mul]; exact zero_mem A
  · rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum, Finset.mul_sum]
    refine sum_mem (fun k hk => ?_)
    have hkN : k ≤ N := by rw [Finset.mem_range] at hk; omega
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    have heq : t ^ N * (algebraMap ℂ (FractionRing CoordRing) (p.coeff k) * (t⁻¹) ^ k) =
        algebraMap ℂ (FractionRing CoordRing) (p.coeff k) * t ^ (N - k) := by
      have hpow : t ^ N * (t⁻¹) ^ k = t ^ (N - k) := by
        conv_lhs => rw [← Nat.sub_add_cancel hkN]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, mul_one]
      calc t ^ N * (algebraMap ℂ (FractionRing CoordRing) (p.coeff k) * (t⁻¹) ^ k)
          = algebraMap ℂ (FractionRing CoordRing) (p.coeff k) * (t ^ N * (t⁻¹) ^ k) := by ring
        _ = algebraMap ℂ (FractionRing CoordRing) (p.coeff k) * t ^ (N - k) := by rw [hpow]
    rw [heq]
    exact mul_mem (hAC _) (pow_mem ht _)

set_option maxHeartbeats 1200000 in
private lemma valSubring_C_not_mem_maxIdeal (A : ValuationSubring (FractionRing CoordRing))
    (hAC : ∀ c : ℂ, algebraMap ℂ (FractionRing CoordRing) c ∈ A) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ (FractionRing CoordRing) c, hAC c⟩ : A) ∉ IsLocalRing.maximalIdeal A := by
  intro hm
  have hu : IsUnit (⟨algebraMap ℂ (FractionRing CoordRing) c, hAC c⟩ : A) := by
    refine ⟨⟨⟨algebraMap ℂ _ c, hAC c⟩, ⟨algebraMap ℂ _ c⁻¹, hAC c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; change algebraMap ℂ (FractionRing CoordRing) c * algebraMap ℂ _ c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext; change algebraMap ℂ (FractionRing CoordRing) c⁻¹ * algebraMap ℂ _ c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)

set_option maxHeartbeats 1200000 in
private lemma valSubring_evalPoly_sub_mem_maxIdeal (A : ValuationSubring (FractionRing CoordRing))
    (hAC : ∀ c : ℂ, algebraMap ℂ (FractionRing CoordRing) c ∈ A) (hlam : lam ∈ A) {a : ℂ}
    (hma : (⟨lam - algebraMap ℂ _ a, sub_mem hlam (hAC a)⟩ : A) ∈ IsLocalRing.maximalIdeal A)
    (p : Polynomial ℂ) :
    (⟨Polynomial.aeval lam p - algebraMap ℂ _ (p.eval a),
      sub_mem (valSubring_evalPoly_mem A hAC hlam p) (hAC _)⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
  have hdvd : X - C a ∣ p - C (p.eval a) := by
    rw [Polynomial.dvd_iff_isRoot]; simp
  rcases hdvd with ⟨q, hq⟩
  have h1 : Polynomial.aeval lam p - algebraMap ℂ _ (p.eval a) =
      (lam - algebraMap ℂ _ a) * Polynomial.aeval lam q := by
    have := congr_arg (Polynomial.aeval lam) hq
    simpa [map_sub, map_mul, aeval_C, aeval_X] using this
  have hsub : (⟨Polynomial.aeval lam p - algebraMap ℂ _ (p.eval a),
      sub_mem (valSubring_evalPoly_mem A hAC hlam p) (hAC _)⟩ : A) =
      ⟨lam - algebraMap ℂ _ a, sub_mem hlam (hAC a)⟩ *
      ⟨Polynomial.aeval lam q, valSubring_evalPoly_mem A hAC hlam q⟩ := Subtype.ext h1
  rw [hsub]
  exact Ideal.mul_mem_right _ _ hma

set_option maxHeartbeats 4000000 in
private lemma omega_mem_reg (h0 h1 h2 : Polynomial ℂ)
    (hh0_0 : h0.coeff 0 = 0) (hh0_1 : h0.coeff 1 = 0)
    (hh0_deg : h0.natDegree ≤ 20) (hh1_deg : h1.natDegree ≤ 14) (hh2_deg : h2.natDegree ≤ 6) :
    ((Polynomial.aeval lam h0 + Polynomial.aeval lam h1 * yk + Polynomial.aeval lam h2 * yk ^ 2) /
      mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam ∈
      regularDifferentials (FractionRing CoordRing) := by
  intro A hAC hAtop
  set hK : FractionRing CoordRing :=
    Polynomial.aeval lam h0 + Polynomial.aeval lam h1 * yk + Polynomial.aeval lam h2 * yk ^ 2
  set S := Submodule.span A (Set.range (fun a : A => KaehlerDifferential.D ℂ (FractionRing CoordRing) (a : FractionRing CoordRing)))
  have hD_mem : ∀ {x : FractionRing CoordRing} (hx : x ∈ A), KaehlerDifferential.D ℂ (FractionRing CoordRing) x ∈ S :=
    fun {x} hx => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hsmul_mem : ∀ {c x : FractionRing CoordRing} (hc : c ∈ A) (hx : x ∈ A),
      c • KaehlerDifferential.D ℂ (FractionRing CoordRing) x ∈ S := by
    intro c x hc hx
    exact Submodule.smul_mem S ⟨c, hc⟩ (hD_mem hx)
  have hA_val : ∀ x : A, (x : FractionRing CoordRing) = A.subtype x := fun _ => rfl
  have hA_sub : ∀ (x : FractionRing CoordRing) (hx : x ∈ A), A.subtype ⟨x, hx⟩ = x := fun _ _ => rfl
  by_cases hlam : lam ∈ A
  · -- Finite place: lam ∈ A
    have hc3A := valSubring_evalPoly_mem A hAC hlam fc3
    have hc2A := valSubring_evalPoly_mem A hAC hlam fc2
    have hc1A := valSubring_evalPoly_mem A hAC hlam fc1
    have hc0A := valSubring_evalPoly_mem A hAC hlam fc0
    have hyA : yk ∈ A := valSubring_mem_of_monic_deg4 A hc3A hc2A hc1A hc0A F_eval_K
    have hhA : hK ∈ A := add_mem (add_mem (valSubring_evalPoly_mem A hAC hlam h0)
      (mul_mem (valSubring_evalPoly_mem A hAC hlam h1) hyA))
      (mul_mem (valSubring_evalPoly_mem A hAC hlam h2) (pow_mem hyA 2))
    have hFyA : mkK Fy_poly ∈ A := by
      rw [Fy_K_eq]
      exact add_mem (add_mem (add_mem (mul_mem (natCast_mem A 4) (pow_mem hyA 3))
        (mul_mem (mul_mem (natCast_mem A 3) hc3A) (pow_mem hyA 2)))
        (mul_mem (mul_mem (natCast_mem A 2) hc2A) hyA)) hc1A
    by_cases hFy_m : (⟨mkK Fy_poly, hFyA⟩ : A) ∈ IsLocalRing.maximalIdeal A
    · let φ : Polynomial ℂ →+* A :=
        Polynomial.eval₂RingHom (RingHom.codRestrict (algebraMap ℂ (FractionRing CoordRing)) A.toSubring hAC) ⟨lam, hlam⟩
      have hφ_val : ∀ p : Polynomial ℂ, (φ p : FractionRing CoordRing) = Polynomial.aeval lam p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c =>
          simp only [φ, Polynomial.coe_eval₂RingHom, eval₂_monomial, Polynomial.aeval_monomial]
          rw [hA_val]; simp only [map_mul, map_pow]; rfl
      let I : Ideal (Polynomial ℂ) := Ideal.comap φ (IsLocalRing.maximalIdeal A)
      have hI_prime : I.IsPrime := Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal A)
      have hI_ne_bot : I ≠ ⊥ := by
        intro hbot
        apply hAtop
        rw [eq_top_iff]
        intro z _
        obtain ⟨p0, p1, p2, p3, d, hd0, rfl⟩ := K_eq_basis_rep z
        have hd_nm : φ d ∉ IsLocalRing.maximalIdeal A := by
          intro hmem
          have : d ∈ I := hmem
          rw [hbot, Ideal.mem_bot] at this
          exact hd0 this
        have hd_inv : (Polynomial.aeval lam d)⁻¹ ∈ A := by
          have hEq : (⟨Polynomial.aeval lam d, valSubring_evalPoly_mem A hAC hlam d⟩ : A) = φ d :=
            Subtype.ext (hφ_val d).symm
          exact valSubring_inv_mem_of_not_mem_maxIdeal A (valSubring_evalPoly_mem A hAC hlam d)
            (hEq ▸ hd_nm)
        rw [div_eq_mul_inv]
        exact mul_mem (add_mem (add_mem (add_mem (valSubring_evalPoly_mem A hAC hlam p0)
          (mul_mem (valSubring_evalPoly_mem A hAC hlam p1) hyA))
          (mul_mem (valSubring_evalPoly_mem A hAC hlam p2) (pow_mem hyA 2)))
          (mul_mem (valSubring_evalPoly_mem A hAC hlam p3) (pow_mem hyA 3))) hd_inv
      obtain ⟨p, hpI, hp0⟩ : ∃ p ∈ I, p ≠ 0 := by
        by_contra h; apply hI_ne_bot; rw [eq_bot_iff]; intro p hp; by_contra hp0; exact h ⟨p, hp, hp0⟩
      have hex_a : ∃ a : ℂ, X - C a ∈ I := by
        suffices ∀ n (q : Polynomial ℂ), q.natDegree = n → q ∈ I → q ≠ 0 → ∃ a : ℂ, X - C a ∈ I by
          exact this p.natDegree p rfl hpI hp0
        intro n
        induction n with
        | zero =>
          intro q hqdeg hqI hq0; exfalso
          have hqC := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
          have hc0 : q.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hqC; exact hq0 hqC
          have hm : φ q ∈ IsLocalRing.maximalIdeal A := hqI
          have hqeq : φ q = ⟨algebraMap ℂ _ (q.coeff 0), hAC (q.coeff 0)⟩ := by
            apply Subtype.ext; conv_lhs => rw [hφ_val, hqC, aeval_C]
          rw [hqeq] at hm
          exact valSubring_C_not_mem_maxIdeal A hAC hc0 hm
        | succ n ih =>
          intro q hqdeg hqI hq0
          have hqd : q.degree ≠ 0 := by
            intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
          obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q hqd
          obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr ha
          rw [hq'] at hqI
          rcases hI_prime.mem_or_mem hqI with hlin | hq'I
          · exact ⟨a, hlin⟩
          · have hq'0 : q' ≠ 0 := by intro h; rw [h, mul_zero] at hq'; exact hq0 hq'
            have hq'deg : q'.natDegree = n := by
              have := congr_arg Polynomial.natDegree hq'
              rw [hqdeg, Polynomial.natDegree_mul (X_sub_C_ne_zero a) hq'0, natDegree_X_sub_C] at this
              omega
            exact ih q' hq'deg hq'I hq'0
      obtain ⟨a, haI⟩ := hex_a
      have hma : (⟨lam - algebraMap ℂ _ a, sub_mem hlam (hAC a)⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
        have hm : φ (X - C a) ∈ IsLocalRing.maximalIdeal A := haI
        convert hm using 1
        apply Subtype.ext; rw [hφ_val]; simp
      by_cases ha0 : a = 0
      · -- Subcase 1c: a = 0
        subst ha0
        have hlam_m : (⟨lam, hlam⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          convert hma using 1; apply Subtype.ext; simp
        have hF0m : (⟨yk ^ 4 - 2 * yk ^ 3 + 2 * yk ^ 2,
            add_mem (sub_mem (pow_mem hyA 4) (mul_mem (natCast_mem A 2) (pow_mem hyA 3)))
              (mul_mem (natCast_mem A 2) (pow_mem hyA 2))⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          have h3m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc3
          have h2m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc2
          have h1m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc1
          have h0m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc0
          have he3 : fc3.eval 0 = -2 := by unfold fc3; simp
          have he2 : fc2.eval 0 = 2 := by unfold fc2; simp
          have he1 : fc1.eval 0 = 0 := by unfold fc1; simp
          have he0 : fc0.eval 0 = 0 := by unfold fc0; simp
          have hcomb : (⟨yk ^ 4 - 2 * yk ^ 3 + 2 * yk ^ 2,
              add_mem (sub_mem (pow_mem hyA 4) (mul_mem (natCast_mem A 2) (pow_mem hyA 3)))
                (mul_mem (natCast_mem A 2) (pow_mem hyA 2))⟩ : A) =
              -(⟨Polynomial.aeval lam fc3 - algebraMap ℂ _ (fc3.eval 0),
                  sub_mem (valSubring_evalPoly_mem A hAC hlam fc3) (hAC _)⟩ * ⟨yk, hyA⟩ ^ 3 +
                ⟨Polynomial.aeval lam fc2 - algebraMap ℂ _ (fc2.eval 0),
                  sub_mem (valSubring_evalPoly_mem A hAC hlam fc2) (hAC _)⟩ * ⟨yk, hyA⟩ ^ 2 +
                ⟨Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval 0),
                  sub_mem (valSubring_evalPoly_mem A hAC hlam fc1) (hAC _)⟩ * ⟨yk, hyA⟩ +
                ⟨Polynomial.aeval lam fc0 - algebraMap ℂ _ (fc0.eval 0),
                  sub_mem (valSubring_evalPoly_mem A hAC hlam fc0) (hAC _)⟩) := by
            apply Subtype.ext
            change yk ^ 4 - 2 * yk ^ 3 + 2 * yk ^ 2 =
              -((Polynomial.aeval lam fc3 - algebraMap ℂ _ (fc3.eval 0)) * yk ^ 3 +
                (Polynomial.aeval lam fc2 - algebraMap ℂ _ (fc2.eval 0)) * yk ^ 2 +
                (Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval 0)) * yk +
                (Polynomial.aeval lam fc0 - algebraMap ℂ _ (fc0.eval 0)))
            rw [he3, he2, he1, he0]
            simp only [map_neg, map_ofNat, map_zero, sub_zero]
            linear_combination F_eval_K
          rw [hcomb]
          exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
            (Ideal.mul_mem_right _ _ h3m) (Ideal.mul_mem_right _ _ h2m))
            (Ideal.mul_mem_right _ _ h1m)) h0m)
        have hFy0m : (⟨4 * yk ^ 3 - 6 * yk ^ 2 + 4 * yk,
            add_mem (sub_mem (mul_mem (natCast_mem A 4) (pow_mem hyA 3))
              (mul_mem (natCast_mem A 6) (pow_mem hyA 2)))
              (mul_mem (natCast_mem A 4) hyA)⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          have h3m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc3
          have h2m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc2
          have h1m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc1
          have he3 : fc3.eval 0 = -2 := by unfold fc3; simp
          have he2 : fc2.eval 0 = 2 := by unfold fc2; simp
          have he1 : fc1.eval 0 = 0 := by unfold fc1; simp
          have hcomb : (⟨4 * yk ^ 3 - 6 * yk ^ 2 + 4 * yk,
              add_mem (sub_mem (mul_mem (natCast_mem A 4) (pow_mem hyA 3))
                (mul_mem (natCast_mem A 6) (pow_mem hyA 2))) (mul_mem (natCast_mem A 4) hyA)⟩ : A) =
              ⟨mkK Fy_poly, hFyA⟩ - (3 * ⟨Polynomial.aeval lam fc3 - algebraMap ℂ _ (fc3.eval 0), sub_mem (valSubring_evalPoly_mem A hAC hlam fc3) (hAC _)⟩ * ⟨yk, hyA⟩ ^ 2 +
                2 * ⟨Polynomial.aeval lam fc2 - algebraMap ℂ _ (fc2.eval 0), sub_mem (valSubring_evalPoly_mem A hAC hlam fc2) (hAC _)⟩ * ⟨yk, hyA⟩ +
                ⟨Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval 0), sub_mem (valSubring_evalPoly_mem A hAC hlam fc1) (hAC _)⟩) := by
            apply Subtype.ext
            change 4 * yk ^ 3 - 6 * yk ^ 2 + 4 * yk = mkK Fy_poly - (3 * (Polynomial.aeval lam fc3 - algebraMap ℂ _ (fc3.eval 0)) * yk ^ 2 +
              2 * (Polynomial.aeval lam fc2 - algebraMap ℂ _ (fc2.eval 0)) * yk +
              (Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval 0)))
            rw [Fy_K_eq, he3, he2, he1]
            simp only [map_neg, map_ofNat, map_zero, sub_zero]
            ring
          rw [hcomb]
          exact Ideal.sub_mem _ hFy_m (Ideal.add_mem _ (Ideal.add_mem _
            (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h3m))
            (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h2m))) h1m)
        have hy_m : (⟨yk, hyA⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          by_contra hynm
          have hfact : (⟨yk, hyA⟩ : A) ^ 2 * ⟨yk ^ 2 - 2 * yk + 2,
              add_mem (sub_mem (pow_mem hyA 2) (mul_mem (natCast_mem A 2) hyA)) (natCast_mem A 2)⟩ ∈
              IsLocalRing.maximalIdeal A := by
            convert hF0m using 1; apply Subtype.ext; change yk ^ 2 * (yk ^ 2 - 2 * yk + 2) = yk ^ 4 - 2 * yk ^ 3 + 2 * yk ^ 2; ring
          have hq : (⟨yk ^ 2 - 2 * yk + 2, add_mem (sub_mem (pow_mem hyA 2) (mul_mem (natCast_mem A 2) hyA)) (natCast_mem A 2)⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            rcases (IsLocalRing.maximalIdeal.isMaximal A).isPrime.mem_or_mem hfact with hsq | hq
            · exact absurd ((IsLocalRing.maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem 2 hsq) hynm
            · exact hq
          have h4m : (⟨algebraMap ℂ _ 4, hAC 4⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            have heq : (⟨algebraMap ℂ _ 4, hAC 4⟩ : A) =
                (4 * ⟨yk, hyA⟩ + 2) * ⟨yk ^ 2 - 2 * yk + 2, add_mem (sub_mem (pow_mem hyA 2) (mul_mem (natCast_mem A 2) hyA)) (natCast_mem A 2)⟩ - ⟨4 * yk ^ 3 - 6 * yk ^ 2 + 4 * yk,
              add_mem (sub_mem (mul_mem (natCast_mem A 4) (pow_mem hyA 3))
                (mul_mem (natCast_mem A 6) (pow_mem hyA 2))) (mul_mem (natCast_mem A 4) hyA)⟩ := by
              apply Subtype.ext; change algebraMap ℂ (FractionRing CoordRing) 4 = (4 * yk + 2) * (yk ^ 2 - 2 * yk + 2) - (4 * yk ^ 3 - 6 * yk ^ 2 + 4 * yk)
              rw [map_ofNat]; ring
            rw [heq]
            exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hq) hFy0m
          exact valSubring_C_not_mem_maxIdeal A hAC (by norm_num) h4m
        have hlam_ne : lam ≠ 0 := by
          have := evalPoly_ne_zero (X_ne_zero (R := ℂ)); simpa using this
        set u : FractionRing CoordRing := yk / lam ^ 2
        have huA : u ∈ A := by
          by_contra hun
          have hu_ne : u ≠ 0 := fun h => hun (h ▸ zero_mem A)
          have huinv : u⁻¹ ∈ A := (A.mem_or_inv_mem u).resolve_left hun
          have huinv_m : (⟨u⁻¹, huinv⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
            intro ⟨w, hw⟩
            have hval : (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) * u⁻¹ = 1 := by
              have := congr_arg (fun x : A => (x : FractionRing CoordRing)) (Units.inv_mul w); simpa [hw] using this
            have hueq : u = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by
              calc u = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) * u⁻¹ * u := by rw [hval, one_mul]
                _ = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by rw [mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]
            exact hun (hueq ▸ ((w⁻¹ : Aˣ) : A).2)
          have heq2 : (2 : FractionRing CoordRing) = -(yk ^ 2 - (2 * lam ^ 8 + lam ^ 4 + 2) * yk
              + (2 * lam ^ 16 + 4 * lam ^ 14 + 3 * lam ^ 12 + 4 * lam ^ 2)
              - 4 * (lam ^ 20 + lam ^ 16 + 4) * u⁻¹ + (4 * lam ^ 24 - 3 * lam ^ 20 + 4) * u⁻¹ ^ 2) := by
            have hy_eq : yk = u * lam ^ 2 := by simp [u, div_mul_cancel₀ _ (pow_ne_zero 2 hlam_ne)]
            have hF := F_eval_K
            unfold fc3 fc2 fc1 fc0 at hF
            simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X] at hF
            have h1 := congr_arg (· * (u⁻¹ ^ 2 * (lam⁻¹) ^ 4)) hF
            rw [zero_mul] at h1
            have h2 : (yk ^ 4 + -(2 * lam ^ 8 + lam ^ 4 + 2) * yk ^ 3 +
                (2 * lam ^ 16 + 4 * lam ^ 14 + 3 * lam ^ 12 + 4 * lam ^ 2 + 2) * yk ^ 2 +
                -4 * lam ^ 2 * (lam ^ 20 + lam ^ 16 + 4) * yk +
                lam ^ 4 * (4 * lam ^ 24 - 3 * lam ^ 20 + 4)) * (u⁻¹ ^ 2 * (lam⁻¹) ^ 4) =
                yk ^ 2 - (2 * lam ^ 8 + lam ^ 4 + 2) * yk +
                (2 * lam ^ 16 + 4 * lam ^ 14 + 3 * lam ^ 12 + 4 * lam ^ 2 + 2) -
                4 * (lam ^ 20 + lam ^ 16 + 4) * u⁻¹ + (4 * lam ^ 24 - 3 * lam ^ 20 + 4) * u⁻¹ ^ 2 := by
              rw [hy_eq]; field_simp [hu_ne, hlam_ne]; ring
            rw [h2] at h1
            linear_combination h1
          have h2m : (⟨algebraMap ℂ _ 2, hAC 2⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            let lA : A := ⟨lam, hlam⟩; let yA : A := ⟨yk, hyA⟩; let uiA : A := ⟨u⁻¹, huinv⟩
            have hsub : (⟨algebraMap ℂ _ 2, hAC 2⟩ : A) = -(yA ^ 2 - (2 * lA ^ 8 + lA ^ 4 + 2) * yA
                + (2 * lA ^ 16 + 4 * lA ^ 14 + 3 * lA ^ 12 + 4 * lA ^ 2)
                - 4 * (lA ^ 20 + lA ^ 16 + 4) * uiA + (4 * lA ^ 24 - 3 * lA ^ 20 + 4) * uiA ^ 2) := by
              apply Subtype.ext
              rw [hA_val, hA_val]
              simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
              dsimp only [lA, yA, uiA]
              simp only [hA_sub]
              exact heq2
            rw [hsub]
            refine Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_) ?_) ?_)
            · rw [pow_two]; exact Ideal.mul_mem_left _ _ hy_m
            · exact Ideal.mul_mem_left _ _ hy_m
            · refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
              · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hlam_m)
              · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hlam_m)
              · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hlam_m)
              · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hlam_m)
            · exact Ideal.mul_mem_left _ _ huinv_m
            · rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ huinv_m)
          exact valSubring_C_not_mem_maxIdeal A hAC (by norm_num) h2m
        have hy_eq : yk = lam ^ 2 * u := by simp [u, mul_div_cancel₀ _ (pow_ne_zero 2 hlam_ne)]
        have hFy_div : mkK Fy_poly / lam ^ 2 =
            4 * lam ^ 4 * u ^ 3 - 3 * (2 * lam ^ 8 + lam ^ 4 + 2) * lam ^ 2 * u ^ 2
            + 2 * (2 * lam ^ 16 + 4 * lam ^ 14 + 3 * lam ^ 12 + 4 * lam ^ 2 + 2) * u
            - 4 * (lam ^ 20 + lam ^ 16 + 4) := by
          rw [Fy_K_eq, hy_eq]; unfold fc3 fc2 fc1
          simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, aeval_X]
          field_simp [hlam_ne]; ring
        have hFy_div_A : mkK Fy_poly / lam ^ 2 ∈ A := by
          rw [hFy_div]
          exact sub_mem (add_mem (sub_mem
            (mul_mem (mul_mem (natCast_mem A 4) (pow_mem hlam 4)) (pow_mem huA 3))
            (mul_mem (mul_mem (mul_mem (natCast_mem A 3) (add_mem (add_mem (mul_mem (natCast_mem A 2) (pow_mem hlam 8)) (pow_mem hlam 4)) (natCast_mem A 2))) (pow_mem hlam 2)) (pow_mem huA 2)))
            (mul_mem (mul_mem (natCast_mem A 2) (add_mem (add_mem (add_mem (add_mem (mul_mem (natCast_mem A 2) (pow_mem hlam 16)) (mul_mem (natCast_mem A 4) (pow_mem hlam 14))) (mul_mem (natCast_mem A 3) (pow_mem hlam 12))) (mul_mem (natCast_mem A 4) (pow_mem hlam 2))) (natCast_mem A 2))) huA))
            (mul_mem (natCast_mem A 4) (add_mem (add_mem (pow_mem hlam 20) (pow_mem hlam 16)) (natCast_mem A 4)))
        have hG0_K : lam ^ 4 * u ^ 4 - (2 * lam ^ 8 + lam ^ 4 + 2) * lam ^ 2 * u ^ 3
            + (2 * lam ^ 16 + 4 * lam ^ 14 + 3 * lam ^ 12 + 4 * lam ^ 2 + 2) * u ^ 2
            - 4 * (lam ^ 20 + lam ^ 16 + 4) * u + (4 * lam ^ 24 - 3 * lam ^ 20 + 4) = 0 := by
          have hF := F_eval_K
          rw [hy_eq] at hF; unfold fc3 fc2 fc1 fc0 at hF
          simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X] at hF
          have h1 := congr_arg (· / lam ^ 4) hF
          rw [zero_div] at h1
          have h2 : ((lam ^ 2 * u) ^ 4 + -(2 * lam ^ 8 + lam ^ 4 + 2) * (lam ^ 2 * u) ^ 3 +
              (2 * lam ^ 16 + 4 * lam ^ 14 + 3 * lam ^ 12 + 4 * lam ^ 2 + 2) * (lam ^ 2 * u) ^ 2 +
              -4 * lam ^ 2 * (lam ^ 20 + lam ^ 16 + 4) * (lam ^ 2 * u) +
              lam ^ 4 * (4 * lam ^ 24 - 3 * lam ^ 20 + 4)) / lam ^ 4 =
              lam ^ 4 * u ^ 4 - (2 * lam ^ 8 + lam ^ 4 + 2) * lam ^ 2 * u ^ 3
              + (2 * lam ^ 16 + 4 * lam ^ 14 + 3 * lam ^ 12 + 4 * lam ^ 2 + 2) * u ^ 2
              - 4 * (lam ^ 20 + lam ^ 16 + 4) * u + (4 * lam ^ 24 - 3 * lam ^ 20 + 4) := by
            field_simp [hlam_ne]; ring
          rwa [h2] at h1
        have hFy_div_nm : (⟨mkK Fy_poly / lam ^ 2, hFy_div_A⟩ : A) ∉ IsLocalRing.maximalIdeal A := by
          intro hfm
          let lA : A := ⟨lam, hlam⟩; let uA : A := ⟨u, huA⟩
          have hquad_m : (2 * uA ^ 2 - 16 * uA + 4 : A) ∈ IsLocalRing.maximalIdeal A := by
            have heq : (2 * uA ^ 2 - 16 * uA + 4 : A) = lA ^ 2 * (-(lA ^ 2 * uA ^ 4) +
                (2 * lA ^ 8 + lA ^ 4 + 2) * uA ^ 3 - (2 * lA ^ 14 + 4 * lA ^ 12 + 3 * lA ^ 10 + 4) * uA ^ 2
                + 4 * (lA ^ 18 + lA ^ 14) * uA - (4 * lA ^ 22 - 3 * lA ^ 18)) := by
              apply Subtype.ext
              rw [hA_val, hA_val]
              simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
              dsimp only [lA, uA]
              simp only [hA_sub]
              linear_combination hG0_K
            rw [heq, pow_two]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hlam_m)
          have hlin_m : (4 * uA - 16 : A) ∈ IsLocalRing.maximalIdeal A := by
            have heq : (4 * uA - 16 : A) = ⟨mkK Fy_poly / lam ^ 2, hFy_div_A⟩ -
                lA ^ 2 * (4 * lA ^ 2 * uA ^ 3 - 3 * (2 * lA ^ 8 + lA ^ 4 + 2) * uA ^ 2
                  + 2 * (2 * lA ^ 14 + 4 * lA ^ 12 + 3 * lA ^ 10 + 4) * uA
                  - 4 * (lA ^ 18 + lA ^ 14)) := by
              apply Subtype.ext
              rw [hA_val, hA_val]
              simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
              dsimp only [lA, uA]
              simp only [hA_sub]
              rw [hFy_div]; ring
            rw [heq]
            exact Ideal.sub_mem _ hfm (Ideal.mul_mem_right _ _ (by rw [pow_two]; exact Ideal.mul_mem_left _ _ hlam_m))
          have h224_m : (⟨algebraMap ℂ _ 224, hAC 224⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            have heq : (⟨algebraMap ℂ _ 224, hAC 224⟩ : A) =
                (4 * uA - 16) ^ 2 - 8 * (2 * uA ^ 2 - 16 * uA + 4) := by
              apply Subtype.ext
              rw [hA_val, hA_val]
              simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
              dsimp only [uA]
              simp only [hA_sub]
              ring
            rw [heq]
            exact Ideal.sub_mem _ (by rw [pow_two]; exact Ideal.mul_mem_left _ _ hlin_m) (Ideal.mul_mem_left _ _ hquad_m)
          exact valSubring_C_not_mem_maxIdeal A hAC (by norm_num) h224_m
        have hFy_div_inv : (mkK Fy_poly / lam ^ 2)⁻¹ ∈ A :=
          valSubring_inv_mem_of_not_mem_maxIdeal A hFy_div_A hFy_div_nm
        obtain ⟨h0q, hh0q⟩ : X ^ 2 ∣ h0 := by
          rw [Polynomial.X_pow_dvd_iff]; intro d hd; interval_cases d <;> assumption
        have hhK_div_A : hK / lam ^ 2 ∈ A := by
          have heq : hK / lam ^ 2 = Polynomial.aeval lam h0q + Polynomial.aeval lam h1 * u +
              Polynomial.aeval lam h2 * lam ^ 2 * u ^ 2 := by
            simp only [hK, hh0q, map_mul, map_pow, aeval_X, hy_eq]
            field_simp [hlam_ne]
          rw [heq]
          exact add_mem (add_mem (valSubring_evalPoly_mem A hAC hlam h0q)
            (mul_mem (valSubring_evalPoly_mem A hAC hlam h1) huA))
            (mul_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam h2) (pow_mem hlam 2)) (pow_mem huA 2))
        have hrat : hK / mkK Fy_poly = (hK / lam ^ 2) * (mkK Fy_poly / lam ^ 2)⁻¹ := by
          field_simp [hlam_ne, Fy_K_ne_zero]
        rw [hrat]
        exact hsmul_mem (mul_mem hhK_div_A hFy_div_inv) hlam
      · -- Subcase 1b: a ≠ 0!
        have hFlA : mkK Fl_poly ∈ A := by
          rw [Fl_K_eq]
          exact add_mem (add_mem (add_mem
            (mul_mem (valSubring_evalPoly_mem A hAC hlam fc3.derivative) (pow_mem hyA 3))
            (mul_mem (valSubring_evalPoly_mem A hAC hlam fc2.derivative) (pow_mem hyA 2)))
            (mul_mem (valSubring_evalPoly_mem A hAC hlam fc1.derivative) hyA))
            (valSubring_evalPoly_mem A hAC hlam fc0.derivative)
        have hFl_nm : (⟨mkK Fl_poly, hFlA⟩ : A) ∉ IsLocalRing.maximalIdeal A := by
          intro hFl_m
          let Fa : Polynomial ℂ := X ^ 4 + C (fc3.eval a) * X ^ 3 + C (fc2.eval a) * X ^ 2 +
            C (fc1.eval a) * X + C (fc0.eval a)
          have hFa_m : (⟨Polynomial.aeval yk Fa, by
              simp only [Fa, map_add, map_mul, map_pow, aeval_C, aeval_X]
              exact add_mem (add_mem (add_mem (add_mem (pow_mem hyA 4)
                (mul_mem (hAC _) (pow_mem hyA 3))) (mul_mem (hAC _) (pow_mem hyA 2)))
                (mul_mem (hAC _) hyA)) (hAC _)⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            have h3m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc3
            have h2m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc2
            have h1m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc1
            have h0m := valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc0
            have hcomb : (⟨Polynomial.aeval yk Fa, by
                simp only [Fa, map_add, map_mul, map_pow, aeval_C, aeval_X]
                exact add_mem (add_mem (add_mem (add_mem (pow_mem hyA 4)
                  (mul_mem (hAC _) (pow_mem hyA 3))) (mul_mem (hAC _) (pow_mem hyA 2)))
                  (mul_mem (hAC _) hyA)) (hAC _)⟩ : A) =
                -(⟨Polynomial.aeval lam fc3 - algebraMap ℂ _ (fc3.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam fc3) (hAC _)⟩ * ⟨yk, hyA⟩ ^ 3 +
                  ⟨Polynomial.aeval lam fc2 - algebraMap ℂ _ (fc2.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam fc2) (hAC _)⟩ * ⟨yk, hyA⟩ ^ 2 +
                  ⟨Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam fc1) (hAC _)⟩ * ⟨yk, hyA⟩ +
                  ⟨Polynomial.aeval lam fc0 - algebraMap ℂ _ (fc0.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam fc0) (hAC _)⟩) := by
              apply Subtype.ext
              change Polynomial.aeval yk Fa = -((Polynomial.aeval lam fc3 - algebraMap ℂ _ (fc3.eval a)) * yk ^ 3 +
                (Polynomial.aeval lam fc2 - algebraMap ℂ _ (fc2.eval a)) * yk ^ 2 +
                (Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval a)) * yk +
                (Polynomial.aeval lam fc0 - algebraMap ℂ _ (fc0.eval a)))
              simp only [Fa, map_add, map_mul, map_pow, aeval_C, aeval_X]
              linear_combination F_eval_K
            rw [hcomb]
            exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
              (Ideal.mul_mem_right _ _ h3m) (Ideal.mul_mem_right _ _ h2m))
              (Ideal.mul_mem_right _ _ h1m)) h0m)
          have hex_r0 : ∃ r0 : ℂ, (⟨yk - algebraMap ℂ _ r0, sub_mem hyA (hAC r0)⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            let ψy : Polynomial ℂ →+* A :=
              Polynomial.eval₂RingHom (RingHom.codRestrict (algebraMap ℂ (FractionRing CoordRing)) A.toSubring hAC) ⟨yk, hyA⟩
            have hψy_val : ∀ p : Polynomial ℂ, (ψy p : FractionRing CoordRing) = Polynomial.aeval yk p := by
              intro p; induction p using Polynomial.induction_on' with
              | add p q hp hq => simp [map_add, hp, hq]
              | monomial n c =>
                simp only [ψy, Polynomial.coe_eval₂RingHom, eval₂_monomial, Polynomial.aeval_monomial]
                rw [hA_val]; simp only [map_mul, map_pow]; rfl
            let Iy : Ideal (Polynomial ℂ) := Ideal.comap ψy (IsLocalRing.maximalIdeal A)
            have hIy_prime : Iy.IsPrime := Ideal.comap_isPrime ψy (IsLocalRing.maximalIdeal A)
            have hFa_in : Fa ∈ Iy := by
              change ψy Fa ∈ IsLocalRing.maximalIdeal A
              convert hFa_m using 1; exact Subtype.ext (hψy_val Fa)
            have hFa_ne : Fa ≠ 0 := by
              intro h0; have : Fa.natDegree = 4 := by unfold Fa; compute_degree!
              rw [h0, natDegree_zero] at this; omega
            suffices ∀ n (q : Polynomial ℂ), q.natDegree = n → q ∈ Iy → q ≠ 0 →
                ∃ r0 : ℂ, X - C r0 ∈ Iy by
              obtain ⟨r0, hr0⟩ := this Fa.natDegree Fa rfl hFa_in hFa_ne
              refine ⟨r0, ?_⟩
              have hm : ψy (X - C r0) ∈ IsLocalRing.maximalIdeal A := hr0
              convert hm using 1; apply Subtype.ext; rw [hψy_val]; simp
            intro n; induction n with
            | zero =>
              intro q hqdeg hqI hq0; exfalso
              have hqC := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
              have hc0 : q.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hqC; exact hq0 hqC
              have hm : ψy q ∈ IsLocalRing.maximalIdeal A := hqI
              have hqeq : ψy q = ⟨algebraMap ℂ _ (q.coeff 0), hAC (q.coeff 0)⟩ := by
                apply Subtype.ext; conv_lhs => rw [hψy_val, hqC, aeval_C]
              rw [hqeq] at hm
              exact valSubring_C_not_mem_maxIdeal A hAC hc0 hm
            | succ n ih =>
              intro q hqdeg hqI hq0
              have hqd : q.degree ≠ 0 := by
                intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
              obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root q hqd
              obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
              rw [hq'] at hqI
              rcases hIy_prime.mem_or_mem hqI with hlin | hq'I
              · exact ⟨r0, hlin⟩
              · have hq'0 : q' ≠ 0 := by intro h; rw [h, mul_zero] at hq'; exact hq0 hq'
                have hq'deg : q'.natDegree = n := by
                  have := congr_arg Polynomial.natDegree hq'
                  rw [hqdeg, Polynomial.natDegree_mul (X_sub_C_ne_zero r0) hq'0, natDegree_X_sub_C] at this
                  omega
                exact ih q' hq'deg hq'I hq'0
          obtain ⟨r0, hmr0⟩ := hex_r0
          have hpow_m : ∀ k : ℕ, (⟨yk ^ k - algebraMap ℂ _ (r0 ^ k),
              sub_mem (pow_mem hyA k) (hAC _)⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
            intro k
            induction k with
            | zero =>
              have : (⟨yk ^ 0 - algebraMap ℂ _ (r0 ^ 0), sub_mem (pow_mem hyA 0) (hAC _)⟩ : A) = 0 := by apply Subtype.ext; simp
              rw [this]; exact Ideal.zero_mem _
            | succ k ih =>
              have heq : (⟨yk ^ (k + 1) - algebraMap ℂ _ (r0 ^ (k + 1)), sub_mem (pow_mem hyA (k + 1)) (hAC _)⟩ : A) =
                  ⟨yk - algebraMap ℂ _ r0, sub_mem hyA (hAC r0)⟩ * ⟨yk ^ k, pow_mem hyA k⟩ +
                  ⟨algebraMap ℂ _ r0, hAC r0⟩ * ⟨yk ^ k - algebraMap ℂ _ (r0 ^ k), sub_mem (pow_mem hyA k) (hAC _)⟩ := by
                apply Subtype.ext
                change yk ^ (k + 1) - algebraMap ℂ _ (r0 ^ (k + 1)) =
                  (yk - algebraMap ℂ _ r0) * yk ^ k + algebraMap ℂ _ r0 * (yk ^ k - algebraMap ℂ _ (r0 ^ k))
                simp only [pow_succ, map_mul]; ring
              rw [heq]
              exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hmr0) (Ideal.mul_mem_left _ _ ih)
          have hterm_m : ∀ (p : Polynomial ℂ) (k : ℕ),
              (⟨Polynomial.aeval lam p * yk ^ k - algebraMap ℂ _ (p.eval a * r0 ^ k),
                sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam p) (pow_mem hyA k)) (hAC _)⟩ : A) ∈
                IsLocalRing.maximalIdeal A := by
            intro p k
            have heq : (⟨Polynomial.aeval lam p * yk ^ k - algebraMap ℂ _ (p.eval a * r0 ^ k), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam p) (pow_mem hyA k)) (hAC _)⟩ : A) =
                ⟨Polynomial.aeval lam p - algebraMap ℂ _ (p.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam p) (hAC _)⟩ * ⟨yk ^ k, pow_mem hyA k⟩ +
                ⟨algebraMap ℂ _ (p.eval a), hAC _⟩ * ⟨yk ^ k - algebraMap ℂ _ (r0 ^ k), sub_mem (pow_mem hyA k) (hAC _)⟩ := by
              apply Subtype.ext
              change Polynomial.aeval lam p * yk ^ k - algebraMap ℂ _ (p.eval a * r0 ^ k) =
                (Polynomial.aeval lam p - algebraMap ℂ _ (p.eval a)) * yk ^ k +
                algebraMap ℂ _ (p.eval a) * (yk ^ k - algebraMap ℂ _ (r0 ^ k))
              rw [map_mul]; ring
            rw [heq]
            exact Ideal.add_mem _
              (Ideal.mul_mem_right _ _ (valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma p))
              (Ideal.mul_mem_left _ _ (hpow_m k))
          have heval_zero_of_m : ∀ c : ℂ, (⟨algebraMap ℂ _ c, hAC c⟩ : A) ∈ IsLocalRing.maximalIdeal A → c = 0 := by
            intro c hc; by_contra hne; exact valSubring_C_not_mem_maxIdeal A hAC hne hc
          have hFar0 : r0 ^ 4 + fc3.eval a * r0 ^ 3 + fc2.eval a * r0 ^ 2 + fc1.eval a * r0 + fc0.eval a = 0 := by
            apply heval_zero_of_m
            have hsub : (⟨algebraMap ℂ _ (r0 ^ 4 + fc3.eval a * r0 ^ 3 + fc2.eval a * r0 ^ 2 + fc1.eval a * r0 + fc0.eval a), hAC _⟩ : A) =
                -(⟨yk ^ 4 - algebraMap ℂ _ (r0 ^ 4), sub_mem (pow_mem hyA 4) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc3 * yk ^ 3 - algebraMap ℂ _ (fc3.eval a * r0 ^ 3), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc3) (pow_mem hyA 3)) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc2 * yk ^ 2 - algebraMap ℂ _ (fc2.eval a * r0 ^ 2), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc2) (pow_mem hyA 2)) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc1 * yk ^ 1 - algebraMap ℂ _ (fc1.eval a * r0 ^ 1), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc1) (pow_mem hyA 1)) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc0 - algebraMap ℂ _ (fc0.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam fc0) (hAC _)⟩) := by
              apply Subtype.ext
              change algebraMap ℂ (FractionRing CoordRing)
                  (r0 ^ 4 + fc3.eval a * r0 ^ 3 + fc2.eval a * r0 ^ 2 + fc1.eval a * r0 + fc0.eval a) =
                -((yk ^ 4 - algebraMap ℂ _ (r0 ^ 4)) +
                  (Polynomial.aeval lam fc3 * yk ^ 3 - algebraMap ℂ _ (fc3.eval a * r0 ^ 3)) +
                  (Polynomial.aeval lam fc2 * yk ^ 2 - algebraMap ℂ _ (fc2.eval a * r0 ^ 2)) +
                  (Polynomial.aeval lam fc1 * yk ^ 1 - algebraMap ℂ _ (fc1.eval a * r0 ^ 1)) +
                  (Polynomial.aeval lam fc0 - algebraMap ℂ _ (fc0.eval a)))
              simp only [map_add, pow_one]
              linear_combination F_eval_K
            rw [hsub]
            exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
              (hpow_m 4) (hterm_m fc3 3)) (hterm_m fc2 2)) (hterm_m fc1 1))
              (valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc0))
          have hFyar0 : 4 * r0 ^ 3 + 3 * fc3.eval a * r0 ^ 2 + 2 * fc2.eval a * r0 + fc1.eval a = 0 := by
            apply heval_zero_of_m
            have hsub : (⟨algebraMap ℂ _ (4 * r0 ^ 3 + 3 * fc3.eval a * r0 ^ 2 + 2 * fc2.eval a * r0 + fc1.eval a), hAC _⟩ : A) =
                ⟨mkK Fy_poly, hFyA⟩ - (4 * ⟨yk ^ 3 - algebraMap ℂ _ (r0 ^ 3), sub_mem (pow_mem hyA 3) (hAC _)⟩ +
                  3 * ⟨Polynomial.aeval lam fc3 * yk ^ 2 - algebraMap ℂ _ (fc3.eval a * r0 ^ 2), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc3) (pow_mem hyA 2)) (hAC _)⟩ +
                  2 * ⟨Polynomial.aeval lam fc2 * yk ^ 1 - algebraMap ℂ _ (fc2.eval a * r0 ^ 1), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc2) (pow_mem hyA 1)) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam fc1) (hAC _)⟩) := by
              apply Subtype.ext
              change algebraMap ℂ (FractionRing CoordRing)
                  (4 * r0 ^ 3 + 3 * fc3.eval a * r0 ^ 2 + 2 * fc2.eval a * r0 + fc1.eval a) =
                mkK Fy_poly - (4 * (yk ^ 3 - algebraMap ℂ _ (r0 ^ 3)) +
                  3 * (Polynomial.aeval lam fc3 * yk ^ 2 - algebraMap ℂ _ (fc3.eval a * r0 ^ 2)) +
                  2 * (Polynomial.aeval lam fc2 * yk ^ 1 - algebraMap ℂ _ (fc2.eval a * r0 ^ 1)) +
                  (Polynomial.aeval lam fc1 - algebraMap ℂ _ (fc1.eval a)))
              simp only [map_add, map_mul, map_ofNat, pow_one, Fy_K_eq]
              ring
            rw [hsub]
            exact Ideal.sub_mem _ hFy_m (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
              (Ideal.mul_mem_left _ _ (hpow_m 3)) (Ideal.mul_mem_left _ _ (hterm_m fc3 2)))
              (Ideal.mul_mem_left _ _ (hterm_m fc2 1)))
              (valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc1))
          have hFlar0 : fc3.derivative.eval a * r0 ^ 3 + fc2.derivative.eval a * r0 ^ 2 +
              fc1.derivative.eval a * r0 + fc0.derivative.eval a = 0 := by
            apply heval_zero_of_m
            have hsub : (⟨algebraMap ℂ _ (fc3.derivative.eval a * r0 ^ 3 + fc2.derivative.eval a * r0 ^ 2 +
                fc1.derivative.eval a * r0 + fc0.derivative.eval a), hAC _⟩ : A) =
                ⟨mkK Fl_poly, hFlA⟩ - (⟨Polynomial.aeval lam fc3.derivative * yk ^ 3 - algebraMap ℂ _ (fc3.derivative.eval a * r0 ^ 3), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc3.derivative) (pow_mem hyA 3)) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc2.derivative * yk ^ 2 - algebraMap ℂ _ (fc2.derivative.eval a * r0 ^ 2), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc2.derivative) (pow_mem hyA 2)) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc1.derivative * yk ^ 1 - algebraMap ℂ _ (fc1.derivative.eval a * r0 ^ 1), sub_mem (mul_mem (valSubring_evalPoly_mem A hAC hlam fc1.derivative) (pow_mem hyA 1)) (hAC _)⟩ +
                  ⟨Polynomial.aeval lam fc0.derivative - algebraMap ℂ _ (fc0.derivative.eval a), sub_mem (valSubring_evalPoly_mem A hAC hlam fc0.derivative) (hAC _)⟩) := by
              apply Subtype.ext
              change algebraMap ℂ (FractionRing CoordRing)
                  (fc3.derivative.eval a * r0 ^ 3 + fc2.derivative.eval a * r0 ^ 2 +
                    fc1.derivative.eval a * r0 + fc0.derivative.eval a) =
                mkK Fl_poly -
                  ((Polynomial.aeval lam fc3.derivative * yk ^ 3 -
                    algebraMap ℂ _ (fc3.derivative.eval a * r0 ^ 3)) +
                  (Polynomial.aeval lam fc2.derivative * yk ^ 2 -
                    algebraMap ℂ _ (fc2.derivative.eval a * r0 ^ 2)) +
                  (Polynomial.aeval lam fc1.derivative * yk ^ 1 -
                    algebraMap ℂ _ (fc1.derivative.eval a * r0 ^ 1)) +
                  (Polynomial.aeval lam fc0.derivative - algebraMap ℂ _ (fc0.derivative.eval a)))
              simp only [map_add, pow_one, Fl_K_eq]
              ring
            rw [hsub]
            exact Ideal.sub_mem _ hFl_m (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
              (hterm_m fc3.derivative 3) (hterm_m fc2.derivative 2)) (hterm_m fc1.derivative 1))
              (valSubring_evalPoly_sub_mem_maxIdeal A hAC hlam hma fc0.derivative))
          let s3 : Polynomial ℂ := fc3 + 4 * C r0
          let s2 : Polynomial ℂ := fc2 + 3 * fc3 * C r0 + 6 * C r0 ^ 2
          let s1 : Polynomial ℂ := fc1 + 2 * fc2 * C r0 + 3 * fc3 * C r0 ^ 2 + 4 * C r0 ^ 3
          let s0 : Polynomial ℂ := fc0 + fc1 * C r0 + fc2 * C r0 ^ 2 + fc3 * C r0 ^ 3 + C r0 ^ 4
          have hs_disc : disc4 s3 s2 s1 s0 = disc4 fc3 fc2 fc1 fc0 := disc4_shift fc3 fc2 fc1 fc0 (C r0)
          have hs1_dvd : X - C a ∣ s1 := by
            rw [Polynomial.dvd_iff_isRoot]
            simp only [s1, IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat]
            linear_combination hFyar0
          have hs0_dvd : (X - C a) ^ 2 ∣ s0 := by
            have h00 : s0.eval a = 0 := by
              simp only [s0, eval_add, eval_mul, eval_pow, eval_C]; linear_combination hFar0
            have h01 : s0.derivative.eval a = 0 := by
              have hd : s0.derivative = fc0.derivative + fc1.derivative * C r0 +
                  fc2.derivative * C r0 ^ 2 + fc3.derivative * C r0 ^ 3 := by
                unfold s0
                simp only [derivative_add, derivative_mul, derivative_pow, derivative_C,
                  mul_zero, add_zero]
              rw [hd]; simp only [eval_add, eval_mul, eval_pow, eval_C]; linear_combination hFlar0
            obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr h00
            have hq1a : q1.eval a = 0 := by
              have := congr_arg (fun p => p.derivative.eval a) hq1
              rw [h01] at this
              simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
                one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
                add_zero] at this
              exact this.symm
            obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq1a
            exact ⟨q2, by rw [hq1, hq2]; ring⟩
          rcases hs1_dvd with ⟨d1, hd1⟩
          rcases hs0_dvd with ⟨d0, hd0⟩
          have hdvd_sq : (X - C a) ^ 2 ∣ disc4 fc3 fc2 fc1 fc0 := by
            rw [← hs_disc, hd1, hd0]; exact disc4_singular_dvd_sq (X - C a) s3 s2 d1 d0
          exact disc4_F_not_sq_dvd_nonzero ha0 hdvd_sq
        have hFl_inv : (mkK Fl_poly)⁻¹ ∈ A := valSubring_inv_mem_of_not_mem_maxIdeal A hFlA hFl_nm
        have hFl_ne : mkK Fl_poly ≠ 0 := by
          intro h0
          have hm : (⟨mkK Fl_poly, hFlA⟩ : A) = 0 := Subtype.ext h0
          exact hFl_nm (hm ▸ Ideal.zero_mem _)
        have hrel_omega : (hK / mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam =
            -(hK * (mkK Fl_poly)⁻¹) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk := by
          have h1 : mkK Fl_poly • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam =
              -(mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_left F_deriv_rel
          have h2 : KaehlerDifferential.D ℂ (FractionRing CoordRing) lam =
              -(mkK Fy_poly / mkK Fl_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk := by
            calc KaehlerDifferential.D ℂ (FractionRing CoordRing) lam
                = (mkK Fl_poly)⁻¹ • (mkK Fl_poly • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) := by
                    rw [smul_smul, inv_mul_cancel₀ hFl_ne, one_smul]
              _ = (mkK Fl_poly)⁻¹ • (-(mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk) := by rw [h1]
              _ = -(mkK Fy_poly / mkK Fl_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) yk := by
                    rw [smul_smul]; congr 1; ring
          rw [h2, smul_smul]
          congr 1; field_simp [Fy_K_ne_zero, hFl_ne]
        rw [hrel_omega]
        exact hsmul_mem (neg_mem (mul_mem hhA hFl_inv)) hyA
    · -- Subcase 1a: Fy ∉ maximalIdeal A
      have hFy_inv : (mkK Fy_poly)⁻¹ ∈ A := valSubring_inv_mem_of_not_mem_maxIdeal A hFyA hFy_m
      rw [div_eq_mul_inv]
      exact hsmul_mem (mul_mem hhA hFy_inv) hlam
  · -- Case 2: Place at infinity!
    have hlam_ne : lam ≠ 0 := fun h => hlam (h ▸ zero_mem A)
    set t : FractionRing CoordRing := lam⁻¹
    have htA : t ∈ A := (A.mem_or_inv_mem lam).resolve_left hlam
    have ht_ne : t ≠ 0 := inv_ne_zero hlam_ne
    have ht_m : (⟨t, htA⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro ⟨w, hw⟩
      have hval : (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) * t = 1 := by
        have := congr_arg (fun x : A => (x : FractionRing CoordRing)) (Units.inv_mul w); simpa [hw] using this
      have hlameq : lam = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by
        calc lam = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) * t * lam := by rw [hval, one_mul]
          _ = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by rw [mul_assoc, inv_mul_cancel₀ hlam_ne, mul_one]
      exact hlam (hlameq ▸ ((w⁻¹ : Aˣ) : A).2)
    have hDlam_dt : KaehlerDifferential.D ℂ (FractionRing CoordRing) lam =
        -(t⁻¹ ^ 2) • KaehlerDifferential.D ℂ (FractionRing CoordRing) t := by
      have h1 : KaehlerDifferential.D ℂ (FractionRing CoordRing) (t * lam) = 0 := by
        rw [inv_mul_cancel₀ hlam_ne, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz] at h1
      have h2 : t • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam =
          -lam • KaehlerDifferential.D ℂ (FractionRing CoordRing) t := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
      calc KaehlerDifferential.D ℂ (FractionRing CoordRing) lam
          = t⁻¹ • (t • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) := by
              rw [smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
        _ = t⁻¹ • (-lam • KaehlerDifferential.D ℂ (FractionRing CoordRing) t) := by rw [h2]
        _ = -(t⁻¹ ^ 2) • KaehlerDifferential.D ℂ (FractionRing CoordRing) t := by
            rw [smul_smul]; congr 1; simp [t]; ring
    set u : FractionRing CoordRing := t ^ 8 * yk
    have hu_eq : yk = t⁻¹ ^ 8 * u := by simp [u]; field_simp [ht_ne]
    have hFinf1 : u ^ 4 + (-(2 + t ^ 4 + 2 * t ^ 8)) * u ^ 3
        + (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * u ^ 2
        + (-4 * t ^ 2 * (1 + t ^ 4 + 4 * t ^ 20)) * u
        + t ^ 4 * (4 - 3 * t ^ 4 + 4 * t ^ 24) = 0 := by
      have hF := F_eval_K
      unfold fc3 fc2 fc1 fc0 at hF
      simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X] at hF
      have h1 := congr_arg (· * t ^ 32) hF
      rw [zero_mul] at h1
      have hlam_t : lam = t⁻¹ := (inv_inv lam).symm
      rw [hlam_t, hu_eq] at h1
      have h2 : ((t⁻¹ ^ 8 * u) ^ 4 + -(2 * t⁻¹ ^ 8 + t⁻¹ ^ 4 + 2) * (t⁻¹ ^ 8 * u) ^ 3 +
          (2 * t⁻¹ ^ 16 + 4 * t⁻¹ ^ 14 + 3 * t⁻¹ ^ 12 + 4 * t⁻¹ ^ 2 + 2) * (t⁻¹ ^ 8 * u) ^ 2 +
          -4 * t⁻¹ ^ 2 * (t⁻¹ ^ 20 + t⁻¹ ^ 16 + 4) * (t⁻¹ ^ 8 * u) +
          t⁻¹ ^ 4 * (4 * t⁻¹ ^ 24 - 3 * t⁻¹ ^ 20 + 4)) * t ^ 32 =
          u ^ 4 + (-(2 + t ^ 4 + 2 * t ^ 8)) * u ^ 3
          + (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * u ^ 2
          + (-4 * t ^ 2 * (1 + t ^ 4 + 4 * t ^ 20)) * u
          + t ^ 4 * (4 - 3 * t ^ 4 + 4 * t ^ 24) := by
        field_simp [ht_ne]
      rwa [h2] at h1
    have huA : u ∈ A := by
      refine valSubring_mem_of_monic_deg4 A ?_ ?_ ?_ ?_ hFinf1
      · exact neg_mem (add_mem (add_mem (natCast_mem A 2) (pow_mem htA 4)) (mul_mem (natCast_mem A 2) (pow_mem htA 8)))
      · exact add_mem (add_mem (add_mem (add_mem (natCast_mem A 2) (mul_mem (natCast_mem A 4) (pow_mem htA 2)))
          (mul_mem (natCast_mem A 3) (pow_mem htA 4))) (mul_mem (natCast_mem A 4) (pow_mem htA 14)))
          (mul_mem (natCast_mem A 2) (pow_mem htA 16))
      · exact mul_mem (mul_mem (neg_mem (natCast_mem A 4)) (pow_mem htA 2))
          (add_mem (add_mem (one_mem A) (pow_mem htA 4)) (mul_mem (natCast_mem A 4) (pow_mem htA 20)))
      · exact mul_mem (pow_mem htA 4) (add_mem (sub_mem (natCast_mem A 4)
          (mul_mem (natCast_mem A 3) (pow_mem htA 4))) (mul_mem (natCast_mem A 4) (pow_mem htA 24)))
    by_cases hu_m : (⟨u, huA⟩ : A) ∈ IsLocalRing.maximalIdeal A
    · -- Subcase 2b: u ∈ maximalIdeal A!
      set v : FractionRing CoordRing := t ^ 6 * yk
      have hv_eq : yk = t⁻¹ ^ 6 * v := by simp [v]; field_simp [ht_ne]
      have hu_v : u = t ^ 2 * v := by simp [u, v]; ring
      have hvA : v ∈ A := by
        by_contra hvn
        have hv_ne : v ≠ 0 := fun h => hvn (h ▸ zero_mem A)
        have hvinv : v⁻¹ ∈ A := (A.mem_or_inv_mem v).resolve_left hvn
        have hvinv_m : (⟨v⁻¹, hvinv⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro ⟨w, hw⟩
          have hval : (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) * v⁻¹ = 1 := by
            have := congr_arg (fun x : A => (x : FractionRing CoordRing)) (Units.inv_mul w); simpa [hw] using this
          have hveq : v = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by
            calc v = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) * v⁻¹ * v := by rw [hval, one_mul]
              _ = (((w⁻¹ : Aˣ) : A) : FractionRing CoordRing) := by rw [mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
          exact hvn (hveq ▸ ((w⁻¹ : Aˣ) : A).2)
        have heq2 : (2 : FractionRing CoordRing) = -(u ^ 2 - (2 + t ^ 4 + 2 * t ^ 8) * u
            + (4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16)
            - 4 * (1 + t ^ 4 + 4 * t ^ 20) * v⁻¹ + (4 - 3 * t ^ 4 + 4 * t ^ 24) * v⁻¹ ^ 2) := by
          have h1 := congr_arg (· * (v⁻¹ ^ 2 * (t⁻¹) ^ 4)) hFinf1
          rw [zero_mul] at h1
          have h2 : (u ^ 4 + -(2 + t ^ 4 + 2 * t ^ 8) * u ^ 3 +
              (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * u ^ 2 +
              -4 * t ^ 2 * (1 + t ^ 4 + 4 * t ^ 20) * u +
              t ^ 4 * (4 - 3 * t ^ 4 + 4 * t ^ 24)) * (v⁻¹ ^ 2 * t⁻¹ ^ 4) =
              u ^ 2 - (2 + t ^ 4 + 2 * t ^ 8) * u +
              (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) -
              4 * (1 + t ^ 4 + 4 * t ^ 20) * v⁻¹ + (4 - 3 * t ^ 4 + 4 * t ^ 24) * v⁻¹ ^ 2 := by
            rw [hu_v]; field_simp [hv_ne, ht_ne]; ring
          rw [h2] at h1; linear_combination h1
        have h2m : (⟨algebraMap ℂ _ 2, hAC 2⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          let tA : A := ⟨t, htA⟩; let uA : A := ⟨u, huA⟩; let viA : A := ⟨v⁻¹, hvinv⟩
          have hsub : (⟨algebraMap ℂ _ 2, hAC 2⟩ : A) = -(uA ^ 2 - (2 + tA ^ 4 + 2 * tA ^ 8) * uA
              + (4 * tA ^ 2 + 3 * tA ^ 4 + 4 * tA ^ 14 + 2 * tA ^ 16)
              - 4 * (1 + tA ^ 4 + 4 * tA ^ 20) * viA + (4 - 3 * tA ^ 4 + 4 * tA ^ 24) * viA ^ 2) := by
            apply Subtype.ext
            rw [hA_val, hA_val]
            simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
            dsimp only [tA, uA, viA]
            simp only [hA_sub]
            exact heq2
          rw [hsub]
          refine Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_) ?_) ?_)
          · rw [pow_two]; exact Ideal.mul_mem_left _ _ hu_m
          · exact Ideal.mul_mem_left _ _ hu_m
          · refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
            · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ht_m)
            · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ht_m)
            · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ht_m)
            · rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ht_m)
          · exact Ideal.mul_mem_left _ _ hvinv_m
          · rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hvinv_m)
        exact valSubring_C_not_mem_maxIdeal A hAC (by norm_num) h2m
      have hFinf2 : t ^ 4 * v ^ 4 - (2 + t ^ 4 + 2 * t ^ 8) * t ^ 2 * v ^ 3
          + (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * v ^ 2
          - 4 * (1 + t ^ 4 + 4 * t ^ 20) * v + (4 - 3 * t ^ 4 + 4 * t ^ 24) = 0 := by
        have h1 := congr_arg (· * t⁻¹ ^ 4) hFinf1
        rw [zero_mul, hu_v] at h1
        have h2 : ((t ^ 2 * v) ^ 4 + -(2 + t ^ 4 + 2 * t ^ 8) * (t ^ 2 * v) ^ 3 +
            (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * (t ^ 2 * v) ^ 2 +
            -4 * t ^ 2 * (1 + t ^ 4 + 4 * t ^ 20) * (t ^ 2 * v) +
            t ^ 4 * (4 - 3 * t ^ 4 + 4 * t ^ 24)) * t⁻¹ ^ 4 =
            t ^ 4 * v ^ 4 - (2 + t ^ 4 + 2 * t ^ 8) * t ^ 2 * v ^ 3
            + (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * v ^ 2
            - 4 * (1 + t ^ 4 + 4 * t ^ 20) * v + (4 - 3 * t ^ 4 + 4 * t ^ 24) := by
          field_simp [ht_ne]; ring
        rwa [h2] at h1
      have hFy_inf2 : t ^ 22 * mkK Fy_poly =
          4 * t ^ 4 * v ^ 3 - 3 * (2 + t ^ 4 + 2 * t ^ 8) * t ^ 2 * v ^ 2
          + 2 * (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * v
          - 4 * (1 + t ^ 4 + 4 * t ^ 20) := by
        rw [Fy_K_eq, hv_eq, show lam = t⁻¹ from (inv_inv lam).symm]
        unfold fc3 fc2 fc1
        simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, aeval_X]
        field_simp [ht_ne]; ring
      have hFy2_A : t ^ 22 * mkK Fy_poly ∈ A := by
        rw [hFy_inf2]
        exact sub_mem (add_mem (sub_mem
          (mul_mem (mul_mem (natCast_mem A 4) (pow_mem htA 4)) (pow_mem hvA 3))
          (mul_mem (mul_mem (mul_mem (natCast_mem A 3) (add_mem (add_mem (natCast_mem A 2) (pow_mem htA 4)) (mul_mem (natCast_mem A 2) (pow_mem htA 8)))) (pow_mem htA 2)) (pow_mem hvA 2)))
          (mul_mem (mul_mem (natCast_mem A 2) (add_mem (add_mem (add_mem (add_mem (natCast_mem A 2) (mul_mem (natCast_mem A 4) (pow_mem htA 2))) (mul_mem (natCast_mem A 3) (pow_mem htA 4))) (mul_mem (natCast_mem A 4) (pow_mem htA 14))) (mul_mem (natCast_mem A 2) (pow_mem htA 16)))) hvA))
          (mul_mem (natCast_mem A 4) (add_mem (add_mem (one_mem A) (pow_mem htA 4)) (mul_mem (natCast_mem A 4) (pow_mem htA 20))))
      have hFy2_nm : (⟨t ^ 22 * mkK Fy_poly, hFy2_A⟩ : A) ∉ IsLocalRing.maximalIdeal A := by
        intro hfm
        let tA : A := ⟨t, htA⟩; let vA : A := ⟨v, hvA⟩
        have hquad_m : (2 * vA ^ 2 - 4 * vA + 4 : A) ∈ IsLocalRing.maximalIdeal A := by
          have heq : (2 * vA ^ 2 - 4 * vA + 4 : A) = tA ^ 2 * (-(tA ^ 2 * vA ^ 4)
              + (2 + tA ^ 4 + 2 * tA ^ 8) * vA ^ 3 - (4 + 3 * tA ^ 2 + 4 * tA ^ 12 + 2 * tA ^ 14) * vA ^ 2
              + 4 * (tA ^ 2 + 4 * tA ^ 18) * vA - (-3 * tA ^ 2 + 4 * tA ^ 22)) := by
            apply Subtype.ext
            rw [hA_val, hA_val]
            simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
            dsimp only [tA, vA]
            simp only [hA_sub]
            linear_combination hFinf2
          rw [heq, pow_two]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ht_m)
        have hlin_m : (4 * vA - 4 : A) ∈ IsLocalRing.maximalIdeal A := by
          have heq : (4 * vA - 4 : A) = ⟨t ^ 22 * mkK Fy_poly, hFy2_A⟩ -
              tA ^ 2 * (4 * tA ^ 2 * vA ^ 3 - 3 * (2 + tA ^ 4 + 2 * tA ^ 8) * vA ^ 2
                + 2 * (4 + 3 * tA ^ 2 + 4 * tA ^ 12 + 2 * tA ^ 14) * vA
                - 4 * (tA ^ 2 + 4 * tA ^ 18)) := by
            apply Subtype.ext
            rw [hA_val, hA_val]
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
            dsimp only [tA, vA]
            simp only [hA_sub]
            rw [hFy_inf2]; ring
          rw [heq]
          exact Ideal.sub_mem _ hfm (Ideal.mul_mem_right _ _ (by rw [pow_two]; exact Ideal.mul_mem_left _ _ ht_m))
        have h16_m : (⟨algebraMap ℂ _ 16, hAC 16⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          have heq : (⟨algebraMap ℂ _ 16, hAC 16⟩ : A) =
              8 * (2 * vA ^ 2 - 4 * vA + 4) - (4 * vA - 4) ^ 2 := by
            apply Subtype.ext
            rw [hA_val, hA_val]
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
            dsimp only [vA]
            simp only [hA_sub]
            ring
          rw [heq]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hquad_m) (by rw [pow_two]; exact Ideal.mul_mem_left _ _ hlin_m)
        exact valSubring_C_not_mem_maxIdeal A hAC (by norm_num) h16_m
      have hFy2_inv : (t ^ 22 * mkK Fy_poly)⁻¹ ∈ A :=
        valSubring_inv_mem_of_not_mem_maxIdeal A hFy2_A hFy2_nm
      have hhK20_A : t ^ 20 * hK ∈ A := by
        have hlam_t : lam = t⁻¹ := (inv_inv lam).symm
        have heq : t ^ 20 * hK = t ^ 20 * Polynomial.aeval t⁻¹ h0 +
            (t ^ 14 * Polynomial.aeval t⁻¹ h1) * v +
            (t ^ 8 * Polynomial.aeval t⁻¹ h2) * v ^ 2 := by
          simp only [hK, hlam_t, hv_eq]; field_simp [ht_ne]
        rw [heq]
        exact add_mem (add_mem
          (valSubring_evalPoly_inv_mem A hAC htA h0 hh0_deg)
          (mul_mem (valSubring_evalPoly_inv_mem A hAC htA h1 hh1_deg) hvA))
          (mul_mem (valSubring_evalPoly_inv_mem A hAC htA h2 (by omega)) (pow_mem hvA 2))
      rw [hDlam_dt, smul_smul]
      have hcoef : (hK / mkK Fy_poly) * -(t⁻¹ ^ 2) = -(t ^ 20 * hK) * (t ^ 22 * mkK Fy_poly)⁻¹ := by
        field_simp [ht_ne, Fy_K_ne_zero]
      rw [hcoef]
      exact hsmul_mem (mul_mem (neg_mem hhK20_A) hFy2_inv) htA
    · -- Subcase 2a: u ∉ maximalIdeal A!
      have hFy_inf1 : t ^ 24 * mkK Fy_poly =
          4 * u ^ 3 - 3 * (2 + t ^ 4 + 2 * t ^ 8) * u ^ 2
          + 2 * (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * u
          - 4 * t ^ 2 * (1 + t ^ 4 + 4 * t ^ 20) := by
        rw [Fy_K_eq, hu_eq, show lam = t⁻¹ from (inv_inv lam).symm]
        unfold fc3 fc2 fc1
        simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, aeval_X]
        field_simp [ht_ne]; ring
      have hFy1_A : t ^ 24 * mkK Fy_poly ∈ A := by
        rw [hFy_inf1]
        exact sub_mem (add_mem (sub_mem
          (mul_mem (natCast_mem A 4) (pow_mem huA 3))
          (mul_mem (mul_mem (natCast_mem A 3) (add_mem (add_mem (natCast_mem A 2) (pow_mem htA 4)) (mul_mem (natCast_mem A 2) (pow_mem htA 8)))) (pow_mem huA 2)))
          (mul_mem (mul_mem (natCast_mem A 2) (add_mem (add_mem (add_mem (add_mem (natCast_mem A 2) (mul_mem (natCast_mem A 4) (pow_mem htA 2))) (mul_mem (natCast_mem A 3) (pow_mem htA 4))) (mul_mem (natCast_mem A 4) (pow_mem htA 14))) (mul_mem (natCast_mem A 2) (pow_mem htA 16)))) huA))
          (mul_mem (mul_mem (natCast_mem A 4) (pow_mem htA 2)) (add_mem (add_mem (one_mem A) (pow_mem htA 4)) (mul_mem (natCast_mem A 4) (pow_mem htA 20))))
      have hFy1_nm : (⟨t ^ 24 * mkK Fy_poly, hFy1_A⟩ : A) ∉ IsLocalRing.maximalIdeal A := by
        intro hfm
        let tA : A := ⟨t, htA⟩; let uA : A := ⟨u, huA⟩
        have hF0_m : (uA ^ 2 * (uA ^ 2 - 2 * uA + 2) : A) ∈ IsLocalRing.maximalIdeal A := by
          have heq : (uA ^ 2 * (uA ^ 2 - 2 * uA + 2) : A) = tA ^ 2 * (
              (tA ^ 2 + 2 * tA ^ 6) * uA ^ 3 - (4 + 3 * tA ^ 2 + 4 * tA ^ 12 + 2 * tA ^ 14) * uA ^ 2
              + 4 * (1 + tA ^ 4 + 4 * tA ^ 20) * uA - tA ^ 2 * (4 - 3 * tA ^ 4 + 4 * tA ^ 24)) := by
            apply Subtype.ext
            rw [hA_val, hA_val]
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
            dsimp only [tA, uA]
            simp only [hA_sub]
            linear_combination hFinf1
          rw [heq, pow_two]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ht_m)
        have hq_m : (uA ^ 2 - 2 * uA + 2 : A) ∈ IsLocalRing.maximalIdeal A := by
          rcases (IsLocalRing.maximalIdeal.isMaximal A).isPrime.mem_or_mem hF0_m with hsq | hq
          · exact absurd ((IsLocalRing.maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem 2 hsq) hu_m
          · exact hq
        have hFy0_m : (4 * uA ^ 3 - 6 * uA ^ 2 + 4 * uA : A) ∈ IsLocalRing.maximalIdeal A := by
          have heq : (4 * uA ^ 3 - 6 * uA ^ 2 + 4 * uA : A) = ⟨t ^ 24 * mkK Fy_poly, hFy1_A⟩ -
              tA ^ 2 * (-3 * (tA ^ 2 + 2 * tA ^ 6) * uA ^ 2
                + 2 * (4 + 3 * tA ^ 2 + 4 * tA ^ 12 + 2 * tA ^ 14) * uA
                - 4 * (1 + tA ^ 4 + 4 * tA ^ 20)) := by
            apply Subtype.ext
            rw [hA_val, hA_val]
            simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one]
            dsimp only [tA, uA]
            simp only [hA_sub]
            rw [hFy_inf1]; ring
          rw [heq]
          exact Ideal.sub_mem _ hfm (Ideal.mul_mem_right _ _ (by rw [pow_two]; exact Ideal.mul_mem_left _ _ ht_m))
        have h4_m : (⟨algebraMap ℂ _ 4, hAC 4⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
          have heq : (⟨algebraMap ℂ _ 4, hAC 4⟩ : A) =
              (4 * uA + 2) * (uA ^ 2 - 2 * uA + 2) - (4 * uA ^ 3 - 6 * uA ^ 2 + 4 * uA) := by
            apply Subtype.ext
            rw [hA_val, hA_val]
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
            dsimp only [uA]
            simp only [hA_sub]
            ring
          rw [heq]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hq_m) hFy0_m
        exact valSubring_C_not_mem_maxIdeal A hAC (by norm_num) h4_m
      have hFy1_inv : (t ^ 24 * mkK Fy_poly)⁻¹ ∈ A :=
        valSubring_inv_mem_of_not_mem_maxIdeal A hFy1_A hFy1_nm
      have hhK22_A : t ^ 22 * hK ∈ A := by
        have hlam_t : lam = t⁻¹ := (inv_inv lam).symm
        have heq : t ^ 22 * hK = t ^ 22 * Polynomial.aeval t⁻¹ h0 +
            (t ^ 14 * Polynomial.aeval t⁻¹ h1) * u +
            (t ^ 6 * Polynomial.aeval t⁻¹ h2) * u ^ 2 := by
          simp only [hK, hlam_t, hu_eq]; field_simp [ht_ne]
        rw [heq]
        exact add_mem (add_mem
          (valSubring_evalPoly_inv_mem A hAC htA h0 (by omega))
          (mul_mem (valSubring_evalPoly_inv_mem A hAC htA h1 hh1_deg) huA))
          (mul_mem (valSubring_evalPoly_inv_mem A hAC htA h2 hh2_deg) (pow_mem huA 2))
      rw [hDlam_dt, smul_smul]
      have hcoef : (hK / mkK Fy_poly) * -(t⁻¹ ^ 2) = -(t ^ 22 * hK) * (t ^ 24 * mkK Fy_poly)⁻¹ := by
        field_simp [ht_ne, Fy_K_ne_zero]
      rw [hcoef]
      exact hsmul_mem (mul_mem (neg_mem hhK22_A) hFy1_inv) htA

set_option maxHeartbeats 1200000 in
private lemma basis41_mem_reg (i : Fin 41) : basis41 i ∈ regularDifferentials (FractionRing CoordRing) := by
  unfold basis41 basis41Elem
  split_ifs with h1 h2
  · convert omega_mem_reg (X ^ (i.1 + 2)) 0 0
      (by simp [coeff_X_pow]) (by simp [coeff_X_pow])
      (by rw [natDegree_X_pow]; omega) (by simp) (by simp) using 2
    simp
  · convert omega_mem_reg 0 (X ^ (i.1 - 19)) 0
      (by simp) (by simp) (by simp) (by rw [natDegree_X_pow]; omega) (by simp) using 2
    simp
  · convert omega_mem_reg 0 0 (X ^ (i.1 - 34))
      (by simp) (by simp) (by simp) (by simp) (by rw [natDegree_X_pow]; omega) using 2
    simp

/-! ## Section 6: Modular reverse inclusion regularDifferentials ⊆ span ℂ (range basis41) -/

set_option maxHeartbeats 1200000 in
private lemma kaehlerEval_of_Dlam (ι : FractionRing CoordRing →ₐ[ℂ] L)
    (hnt : ∃ z : FractionRing CoordRing, ¬ ∃ f : PowerSeries ℂ, toL f = ι z)
    {ω : KaehlerDifferential ℂ (FractionRing CoordRing)}
    (hω : ω ∈ regularDifferentials (FractionRing CoordRing))
    {c : FractionRing CoordRing} (hc : ω = c • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) :
    ∃ f : PowerSeries ℂ, toL f = ι c * fracDeriv (ι lam) := by
  obtain ⟨f, hf⟩ := kaehlerEval_mem_ps ι hnt hω
  refine ⟨f, ?_⟩
  rw [hf, hc]
  let _ : Algebra (FractionRing CoordRing) L := ι.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (FractionRing CoordRing) L := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  let Φ : KaehlerDifferential ℂ (FractionRing CoordRing) →ₗ[FractionRing CoordRing] L :=
    (KaehlerDifferential.linearMapEquivDerivation ℂ (FractionRing CoordRing)).symm
      (fracDeriv.compAlgebraMap (FractionRing CoordRing))
  change Φ (c • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) = ι c * fracDeriv (ι lam)
  rw [LinearMap.map_smul, Algebra.smul_def]
  have hΦD : Φ (KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) = fracDeriv (ι lam) := by
    change ((KaehlerDifferential.linearMapEquivDerivation ℂ (FractionRing CoordRing)) Φ) lam = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  rw [hΦD]; rfl

set_option maxHeartbeats 1200000 in
private lemma eval_q_mem_ps {ω : KaehlerDifferential ℂ (FractionRing CoordRing)}
    (hω : ω ∈ regularDifferentials (FractionRing CoordRing))
    {a0 b0 a1 b1 a2 b2 a3 b3 : Polynomial ℂ}
    (hω_eq : ω = (((Polynomial.aeval lam a0 / Polynomial.aeval lam b0) +
      (Polynomial.aeval lam a1 / Polynomial.aeval lam b1) * yk +
      (Polynomial.aeval lam a2 / Polynomial.aeval lam b2) * yk ^ 2 +
      (Polynomial.aeval lam a3 / Polynomial.aeval lam b3) * yk ^ 3) / mkK Fy_poly) •
      KaehlerDifferential.D ℂ (FractionRing CoordRing) lam)
    (lamL z : L)
    (hinj : ∀ p : Polynomial ℂ, Polynomial.aeval lamL p = 0 → p = 0)
    (hnt_z : ∀ (ι : FractionRing CoordRing →ₐ[ℂ] L), ι lam = lamL →
      ∃ x : FractionRing CoordRing, ¬ ∃ f : PowerSeries ℂ, toL f = ι x)
    (hz0 : z ^ 4 + Polynomial.aeval lamL fc3 * z ^ 3 + Polynomial.aeval lamL fc2 * z ^ 2 +
      Polynomial.aeval lamL fc1 * z + Polynomial.aeval lamL fc0 = 0) :
    ∃ f : PowerSeries ℂ, toL f =
      ((Polynomial.aeval lamL a0 / Polynomial.aeval lamL b0 +
        Polynomial.aeval lamL a1 / Polynomial.aeval lamL b1 * z +
        Polynomial.aeval lamL a2 / Polynomial.aeval lamL b2 * z ^ 2 +
        Polynomial.aeval lamL a3 / Polynomial.aeval lamL b3 * z ^ 3) /
       (4 * z ^ 3 + 3 * Polynomial.aeval lamL fc3 * z ^ 2 +
        2 * Polynomial.aeval lamL fc2 * z + Polynomial.aeval lamL fc1)) * fracDeriv lamL := by
  have hF0 : F.eval₂ (Polynomial.aeval lamL).toRingHom z = 0 := by
    rw [F_eq_coeffs]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact hz0
  obtain ⟨ι, hιl, hιy⟩ := emb_of_root lamL z hinj hF0
  obtain ⟨f, hf⟩ := kaehlerEval_of_Dlam ι (hnt_z ι hιl) hω hω_eq
  refine ⟨f, ?_⟩
  rw [hf, hιl]
  have hι_poly : ∀ p : Polynomial ℂ, ι (Polynomial.aeval lam p) = Polynomial.aeval lamL p := by
    intro p; rw [← hιl]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c => simp [Polynomial.aeval_monomial]
  have hι_Fy : ι (mkK Fy_poly) = 4 * z ^ 3 + 3 * Polynomial.aeval lamL fc3 * z ^ 2 +
      2 * Polynomial.aeval lamL fc2 * z + Polynomial.aeval lamL fc1 := by
    rw [Fy_K_eq]
    simp only [map_add, map_mul, map_pow, map_ofNat, hι_poly, hιy]
  simp only [map_div₀, map_add, map_mul, map_pow, hι_poly, hιy, hι_Fy]

set_option maxHeartbeats 1200000 in
private lemma no_pole_at_zero_and_vanish {ω : KaehlerDifferential ℂ (FractionRing CoordRing)}
    (hω : ω ∈ regularDifferentials (FractionRing CoordRing))
    {a0 b0 a1 b1 a2 b2 a3 b3 : Polynomial ℂ}
    (hb0 : b0 ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (hcop0 : IsCoprime a0 b0) (hcop1 : IsCoprime a1 b1)
    (hcop2 : IsCoprime a2 b2) (hcop3 : IsCoprime a3 b3)
    (hω_eq : ω = (((Polynomial.aeval lam a0 / Polynomial.aeval lam b0) +
      (Polynomial.aeval lam a1 / Polynomial.aeval lam b1) * yk +
      (Polynomial.aeval lam a2 / Polynomial.aeval lam b2) * yk ^ 2 +
      (Polynomial.aeval lam a3 / Polynomial.aeval lam b3) * yk ^ 3) / mkK Fy_poly) •
      KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) :
    b0.eval 0 ≠ 0 ∧ b1.eval 0 ≠ 0 ∧ b2.eval 0 ≠ 0 ∧ b3.eval 0 ≠ 0 ∧
      a0.coeff 0 = 0 ∧ a0.coeff 1 = 0 := by
  obtain ⟨y1, y2, y3, y4, hfac, hy10, hy11, hy12, hy20, hy21, hy22, hy30, hy40⟩ := part3_local_branches
  have hsqrt14_ne : (Real.sqrt 14 : ℂ) ≠ 0 := by
    norm_cast; exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h12 : toL y1 ≠ toL y2 := by
    intro h; have := congr_arg (PowerSeries.coeff 2) (toL_injective h); rw [hy12, hy22] at this
    have : 2 * (Real.sqrt 14 : ℂ) = 0 := by linear_combination this
    exact mul_ne_zero (by norm_num) hsqrt14_ne this
  have h13 : toL y1 ≠ toL y3 := fun h => by
    have := congr_arg PowerSeries.constantCoeff (toL_injective h); rw [hy10, hy30] at this
    have := congr_arg Complex.re this; norm_num at this
  have h14 : toL y1 ≠ toL y4 := fun h => by
    have := congr_arg PowerSeries.constantCoeff (toL_injective h); rw [hy10, hy40] at this
    have := congr_arg Complex.re this; norm_num at this
  have h23 : toL y2 ≠ toL y3 := fun h => by
    have := congr_arg PowerSeries.constantCoeff (toL_injective h); rw [hy20, hy30] at this
    have := congr_arg Complex.re this; norm_num at this
  have h24 : toL y2 ≠ toL y4 := fun h => by
    have := congr_arg PowerSeries.constantCoeff (toL_injective h); rw [hy20, hy40] at this
    have := congr_arg Complex.re this; norm_num at this
  have h34 : toL y3 ≠ toL y4 := fun h => by
    have := congr_arg PowerSeries.constantCoeff (toL_injective h); rw [hy30, hy40] at this
    have := congr_arg Complex.im this; norm_num at this
  have hps_coe : ∀ p : Polynomial ℂ,
      Polynomial.coeToPowerSeries.ringHom p = Polynomial.aeval PowerSeries.X p := by
    intro p; induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.coeToPowerSeries.ringHom_apply,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]; rfl
  have hFP_c : FPowerSeries = X ^ 4 + C (Polynomial.aeval PowerSeries.X fc3) * X ^ 3 +
      C (Polynomial.aeval PowerSeries.X fc2) * X ^ 2 + C (Polynomial.aeval PowerSeries.X fc1) * X +
      C (Polynomial.aeval PowerSeries.X fc0) := by
    unfold FPowerSeries; rw [F_eq_coeffs]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, hps_coe]
  obtain ⟨hc3_ps, hc2_ps, hc1_ps, hc0_ps⟩ := vieta_of_prod_deg4 (hFP_c.symm.trans hfac)
  have hc3L : Polynomial.aeval (toL PowerSeries.X) fc3 = -(toL y1 + toL y2 + toL y3 + toL y4) := by
    rw [aeval_toL_eq_comp_ps, hc3_ps]; simp
  have hc2L : Polynomial.aeval (toL PowerSeries.X) fc2 =
      toL y1 * toL y2 + toL y1 * toL y3 + toL y1 * toL y4 + toL y2 * toL y3 + toL y2 * toL y4 + toL y3 * toL y4 := by
    rw [aeval_toL_eq_comp_ps, hc2_ps]; simp
  have hc1L : Polynomial.aeval (toL PowerSeries.X) fc1 =
      -(toL y1 * toL y2 * toL y3 + toL y1 * toL y2 * toL y4 + toL y1 * toL y3 * toL y4 + toL y2 * toL y3 * toL y4) := by
    rw [aeval_toL_eq_comp_ps, hc1_ps]; simp
  have hc0L : Polynomial.aeval (toL PowerSeries.X) fc0 = toL y1 * toL y2 * toL y3 * toL y4 := by
    rw [aeval_toL_eq_comp_ps, hc0_ps]; simp
  have hinj0 : ∀ p : Polynomial ℂ, Polynomial.aeval (toL PowerSeries.X) p = 0 → p = 0 := by
    intro p hp; exact aeval_ps_add_X_injective 0 p (by simpa using hp)
  have hnt0 : ∀ (ι : FractionRing CoordRing →ₐ[ℂ] L), ι lam = toL PowerSeries.X →
      ∃ z : FractionRing CoordRing, ¬ ∃ f : PowerSeries ℂ, toL f = ι z := by
    intro ι hιl; refine ⟨lam⁻¹, ?_⟩; rw [map_inv₀, hιl]; exact inv_X_not_in_toL
  have hderX : fracDeriv (toL PowerSeries.X) = 1 := by
    rw [fracDeriv_toL, PowerSeries.derivative_X, map_one]
  obtain ⟨g1, hg1⟩ := eval_q_mem_ps hω hω_eq (toL PowerSeries.X) (toL y1) hinj0 hnt0 (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g2, hg2⟩ := eval_q_mem_ps hω hω_eq (toL PowerSeries.X) (toL y2) hinj0 hnt0 (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g3, hg3⟩ := eval_q_mem_ps hω hω_eq (toL PowerSeries.X) (toL y3) hinj0 hnt0 (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g4, hg4⟩ := eval_q_mem_ps hω hω_eq (toL PowerSeries.X) (toL y4) hinj0 hnt0 (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  rw [hderX, mul_one] at hg1 hg2 hg3 hg4
  obtain ⟨hl3, hl2, hl1, hl0⟩ := lagrange4
    (h0 := Polynomial.aeval (toL PowerSeries.X) a0 / Polynomial.aeval (toL PowerSeries.X) b0)
    (h1 := Polynomial.aeval (toL PowerSeries.X) a1 / Polynomial.aeval (toL PowerSeries.X) b1)
    (h2 := Polynomial.aeval (toL PowerSeries.X) a2 / Polynomial.aeval (toL PowerSeries.X) b2)
    (h3 := Polynomial.aeval (toL PowerSeries.X) a3 / Polynomial.aeval (toL PowerSeries.X) b3)
    hc3L hc2L hc1L h12 h13 h14 h23 h24 h34
  dsimp only at hl3 hl2 hl1 hl0
  rw [← hg1, ← hg2, ← hg3, ← hg4] at hl3 hl2 hl1 hl0
  have hno_pole0 : ∀ (a b : Polynomial ℂ), b ≠ 0 → IsCoprime a b →
      (∃ g : PowerSeries ℂ, toL g = Polynomial.aeval (toL PowerSeries.X) a / Polynomial.aeval (toL PowerSeries.X) b) →
      b.eval 0 ≠ 0 := by
    rintro a b hb0' hcop ⟨g, hg⟩ hbe0
    have hb_ne : Polynomial.aeval (toL PowerSeries.X) b ≠ 0 := fun h0 => hb0' (hinj0 b h0)
    have hmul : toL (Polynomial.aeval PowerSeries.X a) = toL (g * Polynomial.aeval PowerSeries.X b) := by
      rw [map_mul, ← aeval_toL_eq_comp_ps, ← aeval_toL_eq_comp_ps, hg, div_mul_cancel₀ _ hb_ne]
    have hc := congr_arg PowerSeries.constantCoeff (toL_injective hmul)
    rw [map_mul] at hc
    have hae : PowerSeries.constantCoeff (Polynomial.aeval PowerSeries.X a) = a.eval 0 := by
      simpa using aeval_ps_const a 0 PowerSeries.X PowerSeries.constantCoeff_X
    have hbe : PowerSeries.constantCoeff (Polynomial.aeval PowerSeries.X b) = b.eval 0 := by
      simpa using aeval_ps_const b 0 PowerSeries.X PowerSeries.constantCoeff_X
    rw [hae, hbe, hbe0, mul_zero] at hc
    rcases hcop with ⟨u, v, huv⟩
    have := congr_arg (Polynomial.eval 0) huv
    simp [hc, hbe0] at this
  have hb3_0 : b3.eval 0 ≠ 0 := hno_pole0 a3 b3 hb3 hcop3 ⟨g1 + g2 + g3 + g4, by rw [hl3]; simp⟩
  have hb2_0 : b2.eval 0 ≠ 0 := hno_pole0 a2 b2 hb2 hcop2
    ⟨g1 * (y1 + Polynomial.aeval PowerSeries.X fc3) + g2 * (y2 + Polynomial.aeval PowerSeries.X fc3) +
     g3 * (y3 + Polynomial.aeval PowerSeries.X fc3) + g4 * (y4 + Polynomial.aeval PowerSeries.X fc3), by
      rw [hl2]; simp [aeval_toL_eq_comp_ps]⟩
  have hb1_0 : b1.eval 0 ≠ 0 := hno_pole0 a1 b1 hb1 hcop1
    ⟨g1 * (y1 ^ 2 + Polynomial.aeval PowerSeries.X fc3 * y1 + Polynomial.aeval PowerSeries.X fc2) +
     g2 * (y2 ^ 2 + Polynomial.aeval PowerSeries.X fc3 * y2 + Polynomial.aeval PowerSeries.X fc2) +
     g3 * (y3 ^ 2 + Polynomial.aeval PowerSeries.X fc3 * y3 + Polynomial.aeval PowerSeries.X fc2) +
     g4 * (y4 ^ 2 + Polynomial.aeval PowerSeries.X fc3 * y4 + Polynomial.aeval PowerSeries.X fc2), by
      rw [hl1]; simp [aeval_toL_eq_comp_ps]⟩
  have hX2_div_y : ∀ (y : PowerSeries ℂ) (c2 : ℂ), c2 ≠ 0 →
      PowerSeries.constantCoeff y = 0 → PowerSeries.coeff 1 y = 0 → PowerSeries.coeff 2 y = c2 →
      ∃ w : PowerSeries ℂ, y = PowerSeries.X ^ 2 * w ∧ IsUnit w := by
    intro y c2 hc2 h0 h1 h2
    let w : PowerSeries ℂ := PowerSeries.mk (fun n => PowerSeries.coeff (n + 2) y)
    refine ⟨w, ?_, PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, zero_add, h2]; exact hc2))⟩
    ext n; rw [mul_comm, PowerSeries.coeff_mul_X_pow']
    by_cases hn : 2 ≤ n
    · rw [if_pos hn, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
    · rw [if_neg hn]; interval_cases n
      · rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h0
      · exact h1
  have h4p14_ne : (4 + Real.sqrt 14 : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this
    have hpos : (0 : ℝ) < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num); linarith
  have h4m14_ne : (4 - Real.sqrt 14 : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this
    have hsq : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    have h4 : (Real.sqrt 14 : ℝ) = 4 := by linarith
    rw [h4] at hsq; norm_num at hsq
  obtain ⟨w1, hw1_eq, ⟨uw1, huw1⟩⟩ := hX2_div_y y1 (4 + Real.sqrt 14) h4p14_ne hy10 hy11 hy12
  obtain ⟨w2, hw2_eq, ⟨uw2, huw2⟩⟩ := hX2_div_y y2 (4 - Real.sqrt 14) h4m14_ne hy20 hy21 hy22
  obtain ⟨uy3, huy3⟩ : IsUnit y3 := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ (by
    rw [hy30]; intro h; have := congr_arg Complex.re h; norm_num at this))
  obtain ⟨uy4, huy4⟩ : IsUnit y4 := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ (by
    rw [hy40]; intro h; have := congr_arg Complex.re h; norm_num at this))
  have hc0_X4 : Polynomial.aeval (PowerSeries.X : PowerSeries ℂ) fc0 =
      PowerSeries.X ^ 4 * (4 * PowerSeries.X ^ 24 - 3 * PowerSeries.X ^ 20 + 4) := by
    unfold fc0; simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, aeval_X]
  set P0 : PowerSeries ℂ := 4 * PowerSeries.X ^ 24 - 3 * PowerSeries.X ^ 20 + 4
  have hcoeff_y1 : y1 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y1 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y1 +
      Polynomial.aeval PowerSeries.X fc1 = PowerSeries.X ^ 2 * (-(P0 * ((uw1⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
    have hroot : y1 * (y1 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y1 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y1 +
        Polynomial.aeval PowerSeries.X fc1) = -Polynomial.aeval PowerSeries.X fc0 := by
      rw [hc3_ps, hc2_ps, hc1_ps, hc0_ps]; ring
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) (Units.ne_zero uw1))
    rw [show PowerSeries.X ^ 2 * (uw1 : PowerSeries ℂ) = y1 by rw [huw1, hw1_eq], hroot, hc0_X4]
    calc -(PowerSeries.X ^ 4 * P0)
        = -(PowerSeries.X ^ 4 * P0 * ((uw1 : PowerSeries ℂ) * ((uw1⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
            rw [Units.mul_inv, mul_one]
      _ = PowerSeries.X ^ 2 * (uw1 : PowerSeries ℂ) * (PowerSeries.X ^ 2 * -(P0 * ((uw1⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by ring
      _ = y1 * (PowerSeries.X ^ 2 * -(P0 * ((uw1⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by rw [huw1, hw1_eq]
  have hcoeff_y2 : y2 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y2 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y2 +
      Polynomial.aeval PowerSeries.X fc1 = PowerSeries.X ^ 2 * (-(P0 * ((uw2⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
    have hroot : y2 * (y2 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y2 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y2 +
        Polynomial.aeval PowerSeries.X fc1) = -Polynomial.aeval PowerSeries.X fc0 := by
      rw [hc3_ps, hc2_ps, hc1_ps, hc0_ps]; ring
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) (Units.ne_zero uw2))
    rw [show PowerSeries.X ^ 2 * (uw2 : PowerSeries ℂ) = y2 by rw [huw2, hw2_eq], hroot, hc0_X4]
    calc -(PowerSeries.X ^ 4 * P0)
        = -(PowerSeries.X ^ 4 * P0 * ((uw2 : PowerSeries ℂ) * ((uw2⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
            rw [Units.mul_inv, mul_one]
      _ = PowerSeries.X ^ 2 * (uw2 : PowerSeries ℂ) * (PowerSeries.X ^ 2 * -(P0 * ((uw2⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by ring
      _ = y2 * (PowerSeries.X ^ 2 * -(P0 * ((uw2⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by rw [huw2, hw2_eq]
  have hcoeff_y3 : y3 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y3 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y3 +
      Polynomial.aeval PowerSeries.X fc1 = PowerSeries.X ^ 2 * (-(PowerSeries.X ^ 2 * P0 * ((uy3⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
    have hroot : y3 * (y3 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y3 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y3 +
        Polynomial.aeval PowerSeries.X fc1) = -Polynomial.aeval PowerSeries.X fc0 := by
      rw [hc3_ps, hc2_ps, hc1_ps, hc0_ps]; ring
    apply mul_left_cancel₀ (Units.ne_zero uy3)
    rw [huy3, hroot, hc0_X4]
    calc -(PowerSeries.X ^ 4 * P0)
        = -(PowerSeries.X ^ 4 * P0 * ((uy3 : PowerSeries ℂ) * ((uy3⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
            rw [Units.mul_inv, mul_one]
      _ = (uy3 : PowerSeries ℂ) * (PowerSeries.X ^ 2 * -(PowerSeries.X ^ 2 * P0 * ((uy3⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by ring
      _ = y3 * (PowerSeries.X ^ 2 * -(PowerSeries.X ^ 2 * P0 * ((uy3⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by rw [huy3]
  have hcoeff_y4 : y4 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y4 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y4 +
      Polynomial.aeval PowerSeries.X fc1 = PowerSeries.X ^ 2 * (-(PowerSeries.X ^ 2 * P0 * ((uy4⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
    have hroot : y4 * (y4 ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y4 ^ 2 + Polynomial.aeval PowerSeries.X fc2 * y4 +
        Polynomial.aeval PowerSeries.X fc1) = -Polynomial.aeval PowerSeries.X fc0 := by
      rw [hc3_ps, hc2_ps, hc1_ps, hc0_ps]; ring
    apply mul_left_cancel₀ (Units.ne_zero uy4)
    rw [huy4, hroot, hc0_X4]
    calc -(PowerSeries.X ^ 4 * P0)
        = -(PowerSeries.X ^ 4 * P0 * ((uy4 : PowerSeries ℂ) * ((uy4⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
            rw [Units.mul_inv, mul_one]
      _ = (uy4 : PowerSeries ℂ) * (PowerSeries.X ^ 2 * -(PowerSeries.X ^ 2 * P0 * ((uy4⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by ring
      _ = y4 * (PowerSeries.X ^ 2 * -(PowerSeries.X ^ 2 * P0 * ((uy4⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by rw [huy4]
  set G0_res : PowerSeries ℂ :=
    g1 * -(P0 * ((uw1⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) +
    g2 * -(P0 * ((uw2⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) +
    g3 * -(PowerSeries.X ^ 2 * P0 * ((uy3⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) +
    g4 * -(PowerSeries.X ^ 2 * P0 * ((uy4⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))
  have ha0_div : toL (PowerSeries.X ^ 2 * G0_res) =
      Polynomial.aeval (toL PowerSeries.X) a0 / Polynomial.aeval (toL PowerSeries.X) b0 := by
    rw [hl0]
    have hl_y : ∀ y : PowerSeries ℂ,
        toL y ^ 3 + Polynomial.aeval (toL PowerSeries.X) fc3 * toL y ^ 2 +
          Polynomial.aeval (toL PowerSeries.X) fc2 * toL y + Polynomial.aeval (toL PowerSeries.X) fc1 =
        toL (y ^ 3 + Polynomial.aeval PowerSeries.X fc3 * y ^ 2 +
          Polynomial.aeval PowerSeries.X fc2 * y + Polynomial.aeval PowerSeries.X fc1) := by
      intro y; simp [aeval_toL_eq_comp_ps]
    rw [hl_y y1, hl_y y2, hl_y y3, hl_y y4, hcoeff_y1, hcoeff_y2, hcoeff_y3, hcoeff_y4]
    simp only [G0_res, map_add, map_mul, map_neg, map_pow]; ring
  have hb0_0 : b0.eval 0 ≠ 0 := hno_pole0 a0 b0 hb0 hcop0 ⟨PowerSeries.X ^ 2 * G0_res, ha0_div⟩
  have ha0_ps : Polynomial.aeval PowerSeries.X a0 =
      (G0_res * Polynomial.aeval PowerSeries.X b0) * PowerSeries.X ^ 2 := by
    apply toL_injective
    have hb0_ne : Polynomial.aeval (toL PowerSeries.X) b0 ≠ 0 := fun h => hb0 (hinj0 b0 h)
    rw [← aeval_toL_eq_comp_ps, map_mul, map_mul, ← aeval_toL_eq_comp_ps]
    calc Polynomial.aeval (toL PowerSeries.X) a0
        = (Polynomial.aeval (toL PowerSeries.X) a0 / Polynomial.aeval (toL PowerSeries.X) b0) *
            Polynomial.aeval (toL PowerSeries.X) b0 := (div_mul_cancel₀ _ hb0_ne).symm
      _ = toL (PowerSeries.X ^ 2 * G0_res) * Polynomial.aeval (toL PowerSeries.X) b0 := by rw [← ha0_div]
      _ = toL G0_res * Polynomial.aeval (toL PowerSeries.X) b0 * toL (PowerSeries.X ^ 2) := by
          rw [map_mul]; ring
  have hcoeff_a0 : ∀ k, PowerSeries.coeff k (Polynomial.aeval PowerSeries.X a0) = a0.coeff k := by
    intro k; rw [← hps_coe]; simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have ha0_c0 : a0.coeff 0 = 0 := by
    rw [← hcoeff_a0 0, ha0_ps]; exact ps_coeff_mul_X_pow_lt _ (by norm_num)
  have ha0_c1 : a0.coeff 1 = 0 := by
    rw [← hcoeff_a0 1, ha0_ps]; exact ps_coeff_mul_X_pow_lt _ (by norm_num)
  exact ⟨hb0_0, hb1_0, hb2_0, hb3_0, ha0_c0, ha0_c1⟩

set_option maxHeartbeats 1200000 in
private lemma no_pole_at_nonzero_branch {ω : KaehlerDifferential ℂ (FractionRing CoordRing)}
    (hω : ω ∈ regularDifferentials (FractionRing CoordRing))
    {a0 b0 a1 b1 a2 b2 a3 b3 : Polynomial ℂ}
    (hb0 : b0 ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (hcop0 : IsCoprime a0 b0) (hcop1 : IsCoprime a1 b1)
    (hcop2 : IsCoprime a2 b2) (hcop3 : IsCoprime a3 b3)
    (hω_eq : ω = (((Polynomial.aeval lam a0 / Polynomial.aeval lam b0) +
      (Polynomial.aeval lam a1 / Polynomial.aeval lam b1) * yk +
      (Polynomial.aeval lam a2 / Polynomial.aeval lam b2) * yk ^ 2 +
      (Polynomial.aeval lam a3 / Polynomial.aeval lam b3) * yk ^ 3) / mkK Fy_poly) •
      KaehlerDifferential.D ℂ (FractionRing CoordRing) lam)
    {a r0 r3 r4 : ℂ} (ha0 : a ≠ 0)
    (hfac' : X ^ 4 + C (fc3.eval a) * X ^ 3 + C (fc2.eval a) * X ^ 2 +
      C (fc1.eval a) * X + C (fc0.eval a) =
      (X - C r0) * (X - C r0) * (X - C r3) * (X - C r4)) :
    b0.eval a ≠ 0 ∧ b1.eval a ≠ 0 ∧ b2.eval a ≠ 0 ∧ b3.eval a ≠ 0 := by
  let Fa : Polynomial ℂ := X ^ 4 + C (fc3.eval a) * X ^ 3 + C (fc2.eval a) * X ^ 2 +
    C (fc1.eval a) * X + C (fc0.eval a)
  obtain ⟨hc3', hc2', hc1', hc0'⟩ := vieta_of_prod_deg4 hfac'
  let s3 : Polynomial ℂ := fc3 + 4 * C r0
  let s2 : Polynomial ℂ := fc2 + 3 * fc3 * C r0 + 6 * C r0 ^ 2
  let s1 : Polynomial ℂ := fc1 + 2 * fc2 * C r0 + 3 * fc3 * C r0 ^ 2 + 4 * C r0 ^ 3
  let s0 : Polynomial ℂ := fc0 + fc1 * C r0 + fc2 * C r0 ^ 2 + fc3 * C r0 ^ 3 + C r0 ^ 4
  have hs_disc : disc4 s3 s2 s1 s0 = disc4 fc3 fc2 fc1 fc0 := disc4_shift fc3 fc2 fc1 fc0 (C r0)
  have hs3a : s3.eval a = 2 * r0 - r3 - r4 := by
    simp only [s3, eval_add, eval_mul, eval_C, eval_ofNat, hc3']; ring
  have hs2a : s2.eval a = (r0 - r3) * (r0 - r4) := by
    simp only [s2, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat, hc3', hc2']; ring
  have hs1a : s1.eval a = 0 := by
    simp only [s1, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat, hc3', hc2', hc1']; ring
  have hs0a : s0.eval a = 0 := by
    simp only [s0, eval_add, eval_mul, eval_pow, eval_C, hc3', hc2', hc1', hc0']; ring
  obtain ⟨d1, hd1⟩ : X - C a ∣ s1 := Polynomial.dvd_iff_isRoot.mpr hs1a
  obtain ⟨d0, hd0_s⟩ : X - C a ∣ s0 := Polynomial.dvd_iff_isRoot.mpr hs0a
  have hr03 : r0 ≠ r3 := by
    intro h; subst h
    have hs2a0 : s2.eval a = 0 := by rw [hs2a]; ring
    obtain ⟨d2, hd2⟩ : X - C a ∣ s2 := Polynomial.dvd_iff_isRoot.mpr hs2a0
    have : (X - C a) ^ 2 ∣ disc4 fc3 fc2 fc1 fc0 := by
      rw [← hs_disc, hd2, hd1, hd0_s]; exact disc4_triple_root_dvd_sq (X - C a) s3 d2 d1 d0
    exact disc4_F_not_sq_dvd_nonzero ha0 this
  have hr04 : r0 ≠ r4 := by
    intro h; subst h
    have hs2a0 : s2.eval a = 0 := by rw [hs2a]; ring
    obtain ⟨d2, hd2⟩ : X - C a ∣ s2 := Polynomial.dvd_iff_isRoot.mpr hs2a0
    have : (X - C a) ^ 2 ∣ disc4 fc3 fc2 fc1 fc0 := by
      rw [← hs_disc, hd2, hd1, hd0_s]; exact disc4_triple_root_dvd_sq (X - C a) s3 d2 d1 d0
    exact disc4_F_not_sq_dvd_nonzero ha0 this
  have hr34 : r3 ≠ r4 := by
    intro h; subst h
    obtain ⟨d3, hd3⟩ : X - C a ∣ s3 - C (-2 * (r3 - r0)) := by
      rw [Polynomial.dvd_iff_isRoot]; simp [hs3a]; ring
    obtain ⟨d2, hd2⟩ : X - C a ∣ s2 - C ((r3 - r0) ^ 2) := by
      rw [Polynomial.dvd_iff_isRoot]; simp [hs2a]; ring
    have hs3_eq : s3 = -2 * C (r3 - r0) + (X - C a) * d3 := by
      simp only [map_neg, map_mul, map_ofNat] at hd3; linear_combination hd3
    have hs2_eq : s2 = C (r3 - r0) ^ 2 + (X - C a) * d2 := by
      simp only [map_pow] at hd2; linear_combination hd2
    have : (X - C a) ^ 2 ∣ disc4 fc3 fc2 fc1 fc0 := by
      rw [← hs_disc, hs3_eq, hs2_eq, hd1, hd0_s]
      exact disc4_two_double_roots_dvd_sq (X - C a) (C (r3 - r0)) d3 d2 d1 d0
    exact disc4_F_not_sq_dvd_nonzero ha0 this
  have hd0a : d0.eval a ≠ 0 := by
    intro h0
    obtain ⟨d0', hd0'⟩ : X - C a ∣ d0 := Polynomial.dvd_iff_isRoot.mpr h0
    have hs0_sq : s0 = (X - C a) ^ 2 * d0' := by rw [hd0_s, hd0']; ring
    have : (X - C a) ^ 2 ∣ disc4 fc3 fc2 fc1 fc0 := by
      rw [← hs_disc, hd1, hs0_sq]; exact disc4_singular_dvd_sq (X - C a) s3 s2 d1 d0'
    exact disc4_F_not_sq_dvd_nonzero ha0 this
  set lamPS : PowerSeries ℂ := PowerSeries.C a + PowerSeries.X ^ 2
  have hps_const : ∀ p : Polynomial ℂ, PowerSeries.constantCoeff (Polynomial.aeval lamPS p) = p.eval a :=
    fun p => aeval_ps_const p a (PowerSeries.X ^ 2) (by simp)
  let F2 : Polynomial (PowerSeries ℂ) := F.map (Polynomial.aeval lamPS).toRingHom
  have hF2_eq : F2 = X ^ 4 + C (Polynomial.aeval lamPS fc3) * X ^ 3 +
      C (Polynomial.aeval lamPS fc2) * X ^ 2 + C (Polynomial.aeval lamPS fc1) * X +
      C (Polynomial.aeval lamPS fc0) := by
    unfold F2; rw [F_eq_coeffs]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hF2_map : F2.map PowerSeries.constantCoeff = Fa := by
    rw [hF2_eq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, hps_const, Fa]
  have hFa_deriv_r3 : Fa.derivative.eval r3 ≠ 0 := by
    rw [show Fa = (X - C r0) * (X - C r0) * (X - C r3) * (X - C r4) from hfac']
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      add_zero, zero_add, mul_one, one_mul]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr03.symm) (sub_ne_zero.mpr hr03.symm))
      (sub_ne_zero.mpr hr34)
  have hFa_deriv_r4 : Fa.derivative.eval r4 ≠ 0 := by
    rw [show Fa = (X - C r0) * (X - C r0) * (X - C r3) * (X - C r4) from hfac']
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      zero_add, mul_one, one_mul]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr04.symm) (sub_ne_zero.mpr hr04.symm))
      (sub_ne_zero.mpr hr34.symm)
  obtain ⟨y3, hy30, hy3e⟩ := hensel_simple_root F2 r3
    (by rw [hF2_map, show Fa = _ from hfac']; simp) (by rw [hF2_map]; exact hFa_deriv_r3)
  obtain ⟨y4, hy40, hy4e⟩ := hensel_simple_root F2 r4
    (by rw [hF2_map, show Fa = _ from hfac']; simp) (by rw [hF2_map]; exact hFa_deriv_r4)
  let Gb : Polynomial (PowerSeries ℂ) :=
    C (PowerSeries.X ^ 2) * X ^ 4 + C (Polynomial.aeval lamPS s3 * PowerSeries.X) * X ^ 3 +
    C (Polynomial.aeval lamPS s2) * X ^ 2 + C (Polynomial.aeval lamPS d1 * PowerSeries.X) * X +
    C (Polynomial.aeval lamPS d0)
  have hGb_map : Gb.map PowerSeries.constantCoeff =
      C ((r0 - r3) * (r0 - r4)) * X ^ 2 + C (d0.eval a) := by
    simp only [Gb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow two_ne_zero, mul_zero, map_zero, zero_mul, zero_add, add_zero, hps_const, hs2a]
  have hc_lead_ne : (r0 - r3) * (r0 - r4) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hr03) (sub_ne_zero.mpr hr04)
  have hdeg_q : (C ((r0 - r3) * (r0 - r4)) * X ^ 2 + C (d0.eval a) : Polynomial ℂ).degree ≠ 0 := by
    intro h0
    have hnd : (C ((r0 - r3) * (r0 - r4)) * X ^ 2 + C (d0.eval a) : Polynomial ℂ).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have h2 : (C ((r0 - r3) * (r0 - r4)) * X ^ 2 + C (d0.eval a) : Polynomial ℂ).coeff 2 ≠ 0 := by
      rw [coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one, coeff_C, if_neg two_ne_zero, add_zero]
      exact hc_lead_ne
    have := Polynomial.le_natDegree_of_ne_zero h2; omega
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_root _ hdeg_q
  have hw0_eq : (r0 - r3) * (r0 - r4) * w0 ^ 2 + d0.eval a = 0 := by
    simpa [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hw0
  have hw0_ne : w0 ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero, mul_zero, zero_add] at hw0_eq; exact hd0a hw0_eq
  have hdGb : (C ((r0 - r3) * (r0 - r4)) * X ^ 2 + C (d0.eval a) : Polynomial ℂ).derivative =
      C (2 * ((r0 - r3) * (r0 - r4))) * X := by
    simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  obtain ⟨w1, hw10, hw1e⟩ := hensel_simple_root Gb w0
    (by rw [hGb_map]; exact hw0)
    (by rw [hGb_map, hdGb]; simp only [eval_mul, eval_C, eval_X]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hc_lead_ne) hw0_ne)
  obtain ⟨w2, hw20, hw2e⟩ := hensel_simple_root Gb (-w0)
    (by rw [hGb_map]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, neg_sq]; exact hw0_eq)
    (by rw [hGb_map, hdGb]; simp only [eval_mul, eval_C, eval_X]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hc_lead_ne) (neg_ne_zero.mpr hw0_ne))
  let y1 : PowerSeries ℂ := PowerSeries.C r0 + PowerSeries.X * w1
  let y2 : PowerSeries ℂ := PowerSeries.C r0 + PowerSeries.X * w2
  have hrel_b : ∀ w : PowerSeries ℂ,
      F2.eval (PowerSeries.C r0 + PowerSeries.X * w) = PowerSeries.X ^ 2 * Gb.eval w := by
    intro w
    have hs1_eval : Polynomial.aeval lamPS s1 = PowerSeries.X ^ 2 * Polynomial.aeval lamPS d1 := by
      rw [hd1, map_mul, map_sub, aeval_X, aeval_C]; simp [lamPS]
    have hs0_eval : Polynomial.aeval lamPS s0 = PowerSeries.X ^ 2 * Polynomial.aeval lamPS d0 := by
      rw [hd0_s, map_mul, map_sub, aeval_X, aeval_C]; simp [lamPS]
    have hshift : ∀ z : PowerSeries ℂ,
        F2.eval (PowerSeries.C r0 + z) =
        z ^ 4 + Polynomial.aeval lamPS s3 * z ^ 3 + Polynomial.aeval lamPS s2 * z ^ 2 +
        Polynomial.aeval lamPS s1 * z + Polynomial.aeval lamPS s0 := by
      intro z
      rw [hF2_eq]
      simp only [s3, s2, s1, s0, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        map_add, map_mul, map_pow, map_ofNat, aeval_C]
      have hcr : (algebraMap ℂ (PowerSeries ℂ)) r0 = PowerSeries.C r0 := rfl
      rw [hcr]; ring
    rw [hshift (PowerSeries.X * w), hs1_eval, hs0_eval]
    simp only [Gb, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have hy1e : F2.eval y1 = 0 := by rw [hrel_b, hw1e, mul_zero]
  have hy2e : F2.eval y2 = 0 := by rw [hrel_b, hw2e, mul_zero]
  have hy10 : PowerSeries.constantCoeff y1 = r0 := by simp [y1]
  have hy20 : PowerSeries.constantCoeff y2 = r0 := by simp [y2]
  have hy1_c1 : PowerSeries.coeff 1 y1 = w0 := by
    rw [show y1 = PowerSeries.C r0 + w1 * PowerSeries.X ^ 1 by simp [y1, mul_comm]]
    rw [map_add, PowerSeries.coeff_C, if_neg one_ne_zero, zero_add, PowerSeries.coeff_mul_X_pow',
      if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hw10]
  have hy2_c1 : PowerSeries.coeff 1 y2 = -w0 := by
    rw [show y2 = PowerSeries.C r0 + w2 * PowerSeries.X ^ 1 by simp [y2, mul_comm]]
    rw [map_add, PowerSeries.coeff_C, if_neg one_ne_zero, zero_add, PowerSeries.coeff_mul_X_pow',
      if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hw20]
  have h12 : y1 ≠ y2 := by
    intro h; have := congr_arg (PowerSeries.coeff 1) h; rw [hy1_c1, hy2_c1] at this
    have : 2 * w0 = 0 := by linear_combination this
    exact mul_ne_zero (by norm_num) hw0_ne this
  have h13 : y1 ≠ y3 := fun h => hr03 (by rw [← hy10, ← hy30, h])
  have h14 : y1 ≠ y4 := fun h => hr04 (by rw [← hy10, ← hy40, h])
  have h23 : y2 ≠ y3 := fun h => hr03 (by rw [← hy20, ← hy30, h])
  have h24 : y2 ≠ y4 := fun h => hr04 (by rw [← hy20, ← hy40, h])
  have h34 : y3 ≠ y4 := fun h => hr34 (by rw [← hy30, ← hy40, h])
  have hF2_m : F2.Monic := F_monic.map _
  have hF2_d : F2.natDegree = 4 := by unfold F2; rw [F_monic.natDegree_map, F_natDegree]
  have hF2_fac := monic_deg4_eq_prod_of_roots hF2_m hF2_d hy1e hy2e hy3e hy4e h12 h13 h14 h23 h24 h34
  obtain ⟨hc3_ps, hc2_ps, hc1_ps, hc0_ps⟩ := vieta_of_prod_deg4 (hF2_eq.symm.trans hF2_fac)
  have hc3L : Polynomial.aeval (toL lamPS) fc3 = -(toL y1 + toL y2 + toL y3 + toL y4) := by
    rw [aeval_toL_eq_comp_ps, hc3_ps]; simp
  have hc2L : Polynomial.aeval (toL lamPS) fc2 =
      toL y1 * toL y2 + toL y1 * toL y3 + toL y1 * toL y4 + toL y2 * toL y3 + toL y2 * toL y4 + toL y3 * toL y4 := by
    rw [aeval_toL_eq_comp_ps, hc2_ps]; simp
  have hc1L : Polynomial.aeval (toL lamPS) fc1 =
      -(toL y1 * toL y2 * toL y3 + toL y1 * toL y2 * toL y4 + toL y1 * toL y3 * toL y4 + toL y2 * toL y3 * toL y4) := by
    rw [aeval_toL_eq_comp_ps, hc1_ps]; simp
  have hc0L : Polynomial.aeval (toL lamPS) fc0 = toL y1 * toL y2 * toL y3 * toL y4 := by
    rw [aeval_toL_eq_comp_ps, hc0_ps]; simp
  have hnt_b : ∀ (ι : FractionRing CoordRing →ₐ[ℂ] L), ι lam = toL lamPS →
      ∃ z : FractionRing CoordRing, ¬ ∃ f : PowerSeries ℂ, toL f = ι z := by
    intro ι hιl
    refine ⟨(lam - algebraMap ℂ _ a)⁻¹, ?_⟩
    rw [map_inv₀, map_sub, hιl, AlgHom.commutes]
    have hsub : toL lamPS - algebraMap ℂ L a = toL (PowerSeries.X ^ 2) := by
      have ha_eq : algebraMap ℂ L a = toL (PowerSeries.C a) :=
        IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L a
      rw [ha_eq]; simp [lamPS]
    rw [hsub]; exact inv_X_sq_not_in_toL
  have hder2 : fracDeriv (toL lamPS) = toL (2 * PowerSeries.X) := by
    rw [fracDeriv_toL]
    have h2 : (PowerSeries.derivative ℂ) (PowerSeries.X ^ 2) = 2 * PowerSeries.X := by
      rw [Derivation.leibniz_pow, PowerSeries.derivative_X]; simp [smul_eq_mul]
    simp [lamPS, h2]
  obtain ⟨g1, hg1⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y1) (aeval_ps_add_X_sq_injective a) hnt_b (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g2, hg2⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y2) (aeval_ps_add_X_sq_injective a) hnt_b (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g3, hg3⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y3) (aeval_ps_add_X_sq_injective a) hnt_b (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g4, hg4⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y4) (aeval_ps_add_X_sq_injective a) hnt_b (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  rw [hder2] at hg1 hg2 hg3 hg4
  obtain ⟨hl3, hl2, hl1, hl0⟩ := lagrange4
    (h0 := Polynomial.aeval (toL lamPS) a0 / Polynomial.aeval (toL lamPS) b0)
    (h1 := Polynomial.aeval (toL lamPS) a1 / Polynomial.aeval (toL lamPS) b1)
    (h2 := Polynomial.aeval (toL lamPS) a2 / Polynomial.aeval (toL lamPS) b2)
    (h3 := Polynomial.aeval (toL lamPS) a3 / Polynomial.aeval (toL lamPS) b3)
    hc3L hc2L hc1L
    (fun h => h12 (toL_injective h)) (fun h => h13 (toL_injective h)) (fun h => h14 (toL_injective h))
    (fun h => h23 (toL_injective h)) (fun h => h24 (toL_injective h)) (fun h => h34 (toL_injective h))
  dsimp only at hl3 hl2 hl1 hl0
  have hno_pole_b : ∀ (ak bk : Polynomial ℂ), bk ≠ 0 → IsCoprime ak bk →
      (∃ g : PowerSeries ℂ, toL g =
        (Polynomial.aeval (toL lamPS) ak / Polynomial.aeval (toL lamPS) bk) * toL (2 * PowerSeries.X)) →
      bk.eval a ≠ 0 := by
    rintro ak bk hbk0 hcop ⟨g, hg⟩ hbea
    obtain ⟨q, hq⟩ : X - C a ∣ bk := Polynomial.dvd_iff_isRoot.mpr hbea
    have hbk_ne : Polynomial.aeval (toL lamPS) bk ≠ 0 := fun h0 => hbk0 (aeval_ps_add_X_sq_injective a bk h0)
    have hmul : toL (Polynomial.aeval lamPS ak * (2 * PowerSeries.X)) =
        toL (g * Polynomial.aeval lamPS bk) := by
      conv_lhs => rw [map_mul, ← aeval_toL_eq_comp_ps]
      conv_rhs => rw [map_mul, ← aeval_toL_eq_comp_ps]
      rw [hg]
      field_simp [hbk_ne]
    have hps := toL_injective hmul
    have hbk_ps : Polynomial.aeval lamPS bk = PowerSeries.X ^ 2 * Polynomial.aeval lamPS q := by
      rw [hq, map_mul, map_sub, aeval_X, aeval_C]; simp [lamPS]
    rw [hbk_ps] at hps
    have hcancel : PowerSeries.X * (2 * Polynomial.aeval lamPS ak) =
        PowerSeries.X * (g * Polynomial.aeval lamPS q * PowerSeries.X) := by
      linear_combination hps
    have hps2 : 2 * Polynomial.aeval lamPS ak = g * Polynomial.aeval lamPS q * PowerSeries.X :=
      mul_left_cancel₀ PowerSeries.X_ne_zero hcancel
    have hc0 := congr_arg PowerSeries.constantCoeff hps2
    rw [map_mul, map_mul, map_ofNat, PowerSeries.constantCoeff_X, mul_zero, hps_const] at hc0
    have haea : ak.eval a = 0 := (mul_eq_zero.mp hc0).resolve_left (by norm_num)
    rcases hcop with ⟨u, v, huv⟩
    have := congr_arg (Polynomial.eval a) huv
    simp [haea, hbea] at this
  have hmul_sum : ∀ (x1 x2 x3 x4 t1 t2 t3 t4 : L),
      (x1 * t1 + x2 * t2 + x3 * t3 + x4 * t4) * toL (2 * PowerSeries.X) =
      (x1 * toL (2 * PowerSeries.X)) * t1 + (x2 * toL (2 * PowerSeries.X)) * t2 +
      (x3 * toL (2 * PowerSeries.X)) * t3 + (x4 * toL (2 * PowerSeries.X)) * t4 :=
    fun _ _ _ _ _ _ _ _ => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hno_pole_b a0 b0 hb0 hcop0
    refine ⟨g1 * (y1 ^ 3 + Polynomial.aeval lamPS fc3 * y1 ^ 2 + Polynomial.aeval lamPS fc2 * y1 + Polynomial.aeval lamPS fc1) +
      g2 * (y2 ^ 3 + Polynomial.aeval lamPS fc3 * y2 ^ 2 + Polynomial.aeval lamPS fc2 * y2 + Polynomial.aeval lamPS fc1) +
      g3 * (y3 ^ 3 + Polynomial.aeval lamPS fc3 * y3 ^ 2 + Polynomial.aeval lamPS fc2 * y3 + Polynomial.aeval lamPS fc1) +
      g4 * (y4 ^ 3 + Polynomial.aeval lamPS fc3 * y4 ^ 2 + Polynomial.aeval lamPS fc2 * y4 + Polynomial.aeval lamPS fc1), ?_⟩
    rw [hl0, hmul_sum, ← hg1, ← hg2, ← hg3, ← hg4]; simp [aeval_toL_eq_comp_ps]
  · apply hno_pole_b a1 b1 hb1 hcop1
    refine ⟨g1 * (y1 ^ 2 + Polynomial.aeval lamPS fc3 * y1 + Polynomial.aeval lamPS fc2) +
      g2 * (y2 ^ 2 + Polynomial.aeval lamPS fc3 * y2 + Polynomial.aeval lamPS fc2) +
      g3 * (y3 ^ 2 + Polynomial.aeval lamPS fc3 * y3 + Polynomial.aeval lamPS fc2) +
      g4 * (y4 ^ 2 + Polynomial.aeval lamPS fc3 * y4 + Polynomial.aeval lamPS fc2), ?_⟩
    rw [hl1, hmul_sum, ← hg1, ← hg2, ← hg3, ← hg4]; simp [aeval_toL_eq_comp_ps]
  · apply hno_pole_b a2 b2 hb2 hcop2
    refine ⟨g1 * (y1 + Polynomial.aeval lamPS fc3) + g2 * (y2 + Polynomial.aeval lamPS fc3) +
      g3 * (y3 + Polynomial.aeval lamPS fc3) + g4 * (y4 + Polynomial.aeval lamPS fc3), ?_⟩
    rw [hl2, hmul_sum, ← hg1, ← hg2, ← hg3, ← hg4]; simp [aeval_toL_eq_comp_ps]
  · apply hno_pole_b a3 b3 hb3 hcop3
    refine ⟨g1 + g2 + g3 + g4, ?_⟩
    rw [hl3, add_mul, add_mul, add_mul, ← hg1, ← hg2, ← hg3, ← hg4]; simp

set_option maxHeartbeats 1200000 in
private lemma no_pole_at_nonzero_unram {ω : KaehlerDifferential ℂ (FractionRing CoordRing)}
    (hω : ω ∈ regularDifferentials (FractionRing CoordRing))
    {a0 b0 a1 b1 a2 b2 a3 b3 : Polynomial ℂ}
    (hb0 : b0 ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (hcop0 : IsCoprime a0 b0) (hcop1 : IsCoprime a1 b1)
    (hcop2 : IsCoprime a2 b2) (hcop3 : IsCoprime a3 b3)
    (hω_eq : ω = (((Polynomial.aeval lam a0 / Polynomial.aeval lam b0) +
      (Polynomial.aeval lam a1 / Polynomial.aeval lam b1) * yk +
      (Polynomial.aeval lam a2 / Polynomial.aeval lam b2) * yk ^ 2 +
      (Polynomial.aeval lam a3 / Polynomial.aeval lam b3) * yk ^ 3) / mkK Fy_poly) •
      KaehlerDifferential.D ℂ (FractionRing CoordRing) lam)
    {a r1 r2 r3 r4 : ℂ}
    (hFa_fac : X ^ 4 + C (fc3.eval a) * X ^ 3 + C (fc2.eval a) * X ^ 2 +
      C (fc1.eval a) * X + C (fc0.eval a) =
      (X - C r1) * (X - C r2) * (X - C r3) * (X - C r4))
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4) :
    b0.eval a ≠ 0 ∧ b1.eval a ≠ 0 ∧ b2.eval a ≠ 0 ∧ b3.eval a ≠ 0 := by
  let Fa : Polynomial ℂ := X ^ 4 + C (fc3.eval a) * X ^ 3 + C (fc2.eval a) * X ^ 2 +
    C (fc1.eval a) * X + C (fc0.eval a)
  set lamPS : PowerSeries ℂ := PowerSeries.C a + PowerSeries.X
  have hps_const : ∀ p : Polynomial ℂ, PowerSeries.constantCoeff (Polynomial.aeval lamPS p) = p.eval a :=
    fun p => aeval_ps_const p a PowerSeries.X PowerSeries.constantCoeff_X
  let F1 : Polynomial (PowerSeries ℂ) := F.map (Polynomial.aeval lamPS).toRingHom
  have hF1_eq : F1 = X ^ 4 + C (Polynomial.aeval lamPS fc3) * X ^ 3 +
      C (Polynomial.aeval lamPS fc2) * X ^ 2 + C (Polynomial.aeval lamPS fc1) * X +
      C (Polynomial.aeval lamPS fc0) := by
    unfold F1; rw [F_eq_coeffs]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hF1_map : F1.map PowerSeries.constantCoeff = Fa := by
    rw [hF1_eq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, hps_const, Fa]
  have hderiv_ne : ∀ s1 s2 s3 s4 : ℂ, Fa = (X - C s1) * (X - C s2) * (X - C s3) * (X - C s4) →
      s1 ≠ s2 → s1 ≠ s3 → s1 ≠ s4 → Fa.derivative.eval s1 ≠ 0 := by
    intro s1 s2 s3 s4 hfac' hs12 hs13 hs14
    rw [hfac']
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, mul_one, one_mul]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs12) (sub_ne_zero.mpr hs13)) (sub_ne_zero.mpr hs14)
  obtain ⟨y1, hy10, hy1e⟩ := hensel_simple_root F1 r1
    (by rw [hF1_map, show Fa = _ from hFa_fac]; simp) (by rw [hF1_map]; exact hderiv_ne r1 r2 r3 r4 hFa_fac h12 h13 h14)
  obtain ⟨y2, hy20, hy2e⟩ := hensel_simple_root F1 r2
    (by rw [hF1_map, show Fa = _ from hFa_fac]; simp) (by rw [hF1_map]; exact hderiv_ne r2 r1 r3 r4 (by rw [show Fa = _ from hFa_fac]; ring) h12.symm h23 h24)
  obtain ⟨y3, hy30, hy3e⟩ := hensel_simple_root F1 r3
    (by rw [hF1_map, show Fa = _ from hFa_fac]; simp) (by rw [hF1_map]; exact hderiv_ne r3 r1 r2 r4 (by rw [show Fa = _ from hFa_fac]; ring) h13.symm h23.symm h34)
  obtain ⟨y4, hy40, hy4e⟩ := hensel_simple_root F1 r4
    (by rw [hF1_map, show Fa = _ from hFa_fac]; simp) (by rw [hF1_map]; exact hderiv_ne r4 r1 r2 r3 (by rw [show Fa = _ from hFa_fac]; ring) h14.symm h24.symm h34.symm)
  have hy12 : y1 ≠ y2 := fun h => h12 (by rw [← hy10, ← hy20, h])
  have hy13 : y1 ≠ y3 := fun h => h13 (by rw [← hy10, ← hy30, h])
  have hy14 : y1 ≠ y4 := fun h => h14 (by rw [← hy10, ← hy40, h])
  have hy23 : y2 ≠ y3 := fun h => h23 (by rw [← hy20, ← hy30, h])
  have hy24 : y2 ≠ y4 := fun h => h24 (by rw [← hy20, ← hy40, h])
  have hy34 : y3 ≠ y4 := fun h => h34 (by rw [← hy30, ← hy40, h])
  have hF1_m : F1.Monic := F_monic.map _
  have hF1_d : F1.natDegree = 4 := by unfold F1; rw [F_monic.natDegree_map, F_natDegree]
  have hF1_fac := monic_deg4_eq_prod_of_roots hF1_m hF1_d hy1e hy2e hy3e hy4e hy12 hy13 hy14 hy23 hy24 hy34
  obtain ⟨hc3_ps, hc2_ps, hc1_ps, hc0_ps⟩ := vieta_of_prod_deg4 (hF1_eq.symm.trans hF1_fac)
  have hc3L : Polynomial.aeval (toL lamPS) fc3 = -(toL y1 + toL y2 + toL y3 + toL y4) := by
    rw [aeval_toL_eq_comp_ps, hc3_ps]; simp
  have hc2L : Polynomial.aeval (toL lamPS) fc2 =
      toL y1 * toL y2 + toL y1 * toL y3 + toL y1 * toL y4 + toL y2 * toL y3 + toL y2 * toL y4 + toL y3 * toL y4 := by
    rw [aeval_toL_eq_comp_ps, hc2_ps]; simp
  have hc1L : Polynomial.aeval (toL lamPS) fc1 =
      -(toL y1 * toL y2 * toL y3 + toL y1 * toL y2 * toL y4 + toL y1 * toL y3 * toL y4 + toL y2 * toL y3 * toL y4) := by
    rw [aeval_toL_eq_comp_ps, hc1_ps]; simp
  have hc0L : Polynomial.aeval (toL lamPS) fc0 = toL y1 * toL y2 * toL y3 * toL y4 := by
    rw [aeval_toL_eq_comp_ps, hc0_ps]; simp
  have hnt_u : ∀ (ι : FractionRing CoordRing →ₐ[ℂ] L), ι lam = toL lamPS →
      ∃ z : FractionRing CoordRing, ¬ ∃ f : PowerSeries ℂ, toL f = ι z := by
    intro ι hιl
    refine ⟨(lam - algebraMap ℂ _ a)⁻¹, ?_⟩
    rw [map_inv₀, map_sub, hιl, AlgHom.commutes]
    have hsub : toL lamPS - algebraMap ℂ L a = toL PowerSeries.X := by
      have ha_eq : algebraMap ℂ L a = toL (PowerSeries.C a) :=
        IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) L a
      rw [ha_eq]; simp [lamPS]
    rw [hsub]; exact inv_X_not_in_toL
  have hder1 : fracDeriv (toL lamPS) = 1 := by rw [fracDeriv_toL]; simp [lamPS]
  obtain ⟨g1, hg1⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y1) (aeval_ps_add_X_injective a) hnt_u (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g2, hg2⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y2) (aeval_ps_add_X_injective a) hnt_u (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g3, hg3⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y3) (aeval_ps_add_X_injective a) hnt_u (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  obtain ⟨g4, hg4⟩ := eval_q_mem_ps hω hω_eq (toL lamPS) (toL y4) (aeval_ps_add_X_injective a) hnt_u (by rw [hc3L, hc2L, hc1L, hc0L]; ring)
  rw [hder1, mul_one] at hg1 hg2 hg3 hg4
  obtain ⟨hl3, hl2, hl1, hl0⟩ := lagrange4
    (h0 := Polynomial.aeval (toL lamPS) a0 / Polynomial.aeval (toL lamPS) b0)
    (h1 := Polynomial.aeval (toL lamPS) a1 / Polynomial.aeval (toL lamPS) b1)
    (h2 := Polynomial.aeval (toL lamPS) a2 / Polynomial.aeval (toL lamPS) b2)
    (h3 := Polynomial.aeval (toL lamPS) a3 / Polynomial.aeval (toL lamPS) b3)
    hc3L hc2L hc1L
    (fun h => hy12 (toL_injective h)) (fun h => hy13 (toL_injective h)) (fun h => hy14 (toL_injective h))
    (fun h => hy23 (toL_injective h)) (fun h => hy24 (toL_injective h)) (fun h => hy34 (toL_injective h))
  dsimp only at hl3 hl2 hl1 hl0
  rw [← hg1, ← hg2, ← hg3, ← hg4] at hl3 hl2 hl1 hl0
  have hno_pole_u : ∀ (ak bk : Polynomial ℂ), bk ≠ 0 → IsCoprime ak bk →
      (∃ g : PowerSeries ℂ, toL g = Polynomial.aeval (toL lamPS) ak / Polynomial.aeval (toL lamPS) bk) →
      bk.eval a ≠ 0 := by
    rintro ak bk hbk0 hcop ⟨g, hg⟩ hbea
    have hbk_ne : Polynomial.aeval (toL lamPS) bk ≠ 0 := fun h0 => hbk0 (aeval_ps_add_X_injective a bk h0)
    have hmul : toL (Polynomial.aeval lamPS ak) = toL (g * Polynomial.aeval lamPS bk) := by
      rw [map_mul, ← aeval_toL_eq_comp_ps, ← aeval_toL_eq_comp_ps, hg, div_mul_cancel₀ _ hbk_ne]
    have hc0 := congr_arg PowerSeries.constantCoeff (toL_injective hmul)
    rw [map_mul, hps_const, hps_const, hbea, mul_zero] at hc0
    rcases hcop with ⟨u, v, huv⟩
    have := congr_arg (Polynomial.eval a) huv
    simp [hc0, hbea] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hno_pole_u a0 b0 hb0 hcop0
    refine ⟨g1 * (y1 ^ 3 + Polynomial.aeval lamPS fc3 * y1 ^ 2 + Polynomial.aeval lamPS fc2 * y1 + Polynomial.aeval lamPS fc1) +
      g2 * (y2 ^ 3 + Polynomial.aeval lamPS fc3 * y2 ^ 2 + Polynomial.aeval lamPS fc2 * y2 + Polynomial.aeval lamPS fc1) +
      g3 * (y3 ^ 3 + Polynomial.aeval lamPS fc3 * y3 ^ 2 + Polynomial.aeval lamPS fc2 * y3 + Polynomial.aeval lamPS fc1) +
      g4 * (y4 ^ 3 + Polynomial.aeval lamPS fc3 * y4 ^ 2 + Polynomial.aeval lamPS fc2 * y4 + Polynomial.aeval lamPS fc1), ?_⟩
    rw [hl0]; simp [aeval_toL_eq_comp_ps]
  · apply hno_pole_u a1 b1 hb1 hcop1
    refine ⟨g1 * (y1 ^ 2 + Polynomial.aeval lamPS fc3 * y1 + Polynomial.aeval lamPS fc2) +
      g2 * (y2 ^ 2 + Polynomial.aeval lamPS fc3 * y2 + Polynomial.aeval lamPS fc2) +
      g3 * (y3 ^ 2 + Polynomial.aeval lamPS fc3 * y3 + Polynomial.aeval lamPS fc2) +
      g4 * (y4 ^ 2 + Polynomial.aeval lamPS fc3 * y4 + Polynomial.aeval lamPS fc2), ?_⟩
    rw [hl1]; simp [aeval_toL_eq_comp_ps]
  · apply hno_pole_u a2 b2 hb2 hcop2
    refine ⟨g1 * (y1 + Polynomial.aeval lamPS fc3) + g2 * (y2 + Polynomial.aeval lamPS fc3) +
      g3 * (y3 + Polynomial.aeval lamPS fc3) + g4 * (y4 + Polynomial.aeval lamPS fc3), ?_⟩
    rw [hl2]; simp [aeval_toL_eq_comp_ps]
  · apply hno_pole_u a3 b3 hb3 hcop3
    refine ⟨g1 + g2 + g3 + g4, ?_⟩
    rw [hl3]; simp

set_option maxHeartbeats 1200000 in
private lemma inf_deg_bounds {ω : KaehlerDifferential ℂ (FractionRing CoordRing)}
    (hω : ω ∈ regularDifferentials (FractionRing CoordRing))
    {P0 P1 P2 P3 : Polynomial ℂ}
    (hω_eq : ω = ((Polynomial.aeval lam P0 + Polynomial.aeval lam P1 * yk +
      Polynomial.aeval lam P2 * yk ^ 2 + Polynomial.aeval lam P3 * yk ^ 3) / mkK Fy_poly) •
      KaehlerDifferential.D ℂ (FractionRing CoordRing) lam) :
    P3 = 0 ∧ P2.natDegree ≤ 6 ∧ P1.natDegree ≤ 14 ∧ P0.natDegree ≤ 20 := by
  let t : PowerSeries ℂ := PowerSeries.X
  let Finf1 : Polynomial (PowerSeries ℂ) :=
    X ^ 4 - C (2 + t ^ 4 + 2 * t ^ 8) * X ^ 3
    + C (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * X ^ 2
    - C (4 * t ^ 2 * (1 + t ^ 4 + 4 * t ^ 20)) * X
    + C (t ^ 4 * (4 - 3 * t ^ 4 + 4 * t ^ 24))
  let Finf2 : Polynomial (PowerSeries ℂ) :=
    C (t ^ 4) * X ^ 4 - C ((2 + t ^ 4 + 2 * t ^ 8) * t ^ 2) * X ^ 3
    + C (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) * X ^ 2
    - C (4 * (1 + t ^ 4 + 4 * t ^ 20)) * X
    + C (4 - 3 * t ^ 4 + 4 * t ^ 24)
  have hFinf1_map : Finf1.map PowerSeries.constantCoeff = X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 := by
    simp only [Finf1, t, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_one, PowerSeries.constantCoeff_X, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_mul, add_zero, sub_zero, map_zero]
  have hFinf2_map : Finf2.map PowerSeries.constantCoeff = 2 * X ^ 2 - 4 * X + 4 := by
    simp only [Finf2, t, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, map_add, map_sub,
      map_mul, map_pow, map_ofNat, map_one, PowerSeries.constantCoeff_X, zero_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      map_zero]
    ring
  have hdFinf1 : derivative (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 : Polynomial ℂ) = 4 * X ^ 3 - 6 * X ^ 2 + 4 * X := by
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, zero_mul, zero_add, mul_one, Nat.cast_ofNat, map_ofNat]; ring
  have hdFinf2 : derivative (2 * X ^ 2 - 4 * X + 4 : Polynomial ℂ) = 4 * X - 4 := by
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]; ring
  obtain ⟨u1, hu10, hu1e⟩ := hensel_simple_root Finf1 (1 + Complex.I)
    (by rw [hFinf1_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
        linear_combination (Complex.I ^ 2 + 2 * Complex.I + 1) * Complex.I_sq)
    (by rw [hFinf1_map, hdFinf1]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
        have : 4 * (1 + Complex.I) ^ 3 - 6 * (1 + Complex.I) ^ 2 + 4 * (1 + Complex.I) = -4 := by
          linear_combination (4 * Complex.I + 6) * Complex.I_sq
        rw [this]; norm_num)
  obtain ⟨u2, hu20, hu2e⟩ := hensel_simple_root Finf1 (1 - Complex.I)
    (by rw [hFinf1_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
        linear_combination (Complex.I ^ 2 - 2 * Complex.I + 1) * Complex.I_sq)
    (by rw [hFinf1_map, hdFinf1]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
        have : 4 * (1 - Complex.I) ^ 3 - 6 * (1 - Complex.I) ^ 2 + 4 * (1 - Complex.I) = -4 := by
          linear_combination (-4 * Complex.I + 6) * Complex.I_sq
        rw [this]; norm_num)
  obtain ⟨v3, hv30, hv3e⟩ := hensel_simple_root Finf2 (1 + Complex.I)
    (by rw [hFinf2_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
        linear_combination 2 * Complex.I_sq)
    (by rw [hFinf2_map, hdFinf2]; simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
        have : 4 * (1 + Complex.I) - 4 = 4 * Complex.I := by ring
        rw [this]; exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
  obtain ⟨v4, hv40, hv4e⟩ := hensel_simple_root Finf2 (1 - Complex.I)
    (by rw [hFinf2_map]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
        linear_combination 2 * Complex.I_sq)
    (by rw [hFinf2_map, hdFinf2]; simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
        have : 4 * (1 - Complex.I) - 4 = -(4 * Complex.I) := by ring
        rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero))
  set tL : L := toL PowerSeries.X
  have htL_ne : tL ≠ 0 := toL_ne_zero PowerSeries.X_ne_zero
  set lamInf : L := tL⁻¹
  let y1Inf : L := tL⁻¹ ^ 8 * toL u1
  let y2Inf : L := tL⁻¹ ^ 8 * toL u2
  let y3Inf : L := tL⁻¹ ^ 6 * toL v3
  let y4Inf : L := tL⁻¹ ^ 6 * toL v4
  have h1pI_ne : (1 + Complex.I : ℂ) ≠ 0 := fun h => by have := congr_arg Complex.re h; norm_num at this
  have h1mI_ne : (1 - Complex.I : ℂ) ≠ 0 := fun h => by have := congr_arg Complex.re h; norm_num at this
  have h1pI_ne_1mI : (1 + Complex.I : ℂ) ≠ 1 - Complex.I := fun h => by
    have := congr_arg Complex.im h; norm_num at this
  have hyi12 : y1Inf ≠ y2Inf := fun h => by
    have hu : u1 = u2 := toL_injective (mul_left_cancel₀ (pow_ne_zero 8 (inv_ne_zero htL_ne)) h)
    exact h1pI_ne_1mI (by rw [← hu10, ← hu20, hu])
  have hyi34 : y3Inf ≠ y4Inf := fun h => by
    have hv : v3 = v4 := toL_injective (mul_left_cancel₀ (pow_ne_zero 6 (inv_ne_zero htL_ne)) h)
    exact h1pI_ne_1mI (by rw [← hv30, ← hv40, hv])
  have hyi_diff_8_6 : ∀ u v : PowerSeries ℂ, PowerSeries.constantCoeff u ≠ 0 →
      tL⁻¹ ^ 8 * toL u ≠ tL⁻¹ ^ 6 * toL v := by
    intro u v hu0 heq
    have hmul : toL u = toL (PowerSeries.X ^ 2 * v) := by
      rw [map_mul, map_pow]
      have := congr_arg (tL ^ 8 * ·) heq
      have h1 : tL ^ 8 * (tL⁻¹ ^ 8 * toL u) = toL u := by field_simp [htL_ne]
      have h2 : tL ^ 8 * (tL⁻¹ ^ 6 * toL v) = tL ^ 2 * toL v := by field_simp [htL_ne]
      rwa [h1, h2] at this
    have hc := congr_arg PowerSeries.constantCoeff (toL_injective hmul)
    simp at hc; exact hu0 hc
  have hyi13 : y1Inf ≠ y3Inf := hyi_diff_8_6 u1 v3 (hu10.symm ▸ h1pI_ne)
  have hyi14 : y1Inf ≠ y4Inf := hyi_diff_8_6 u1 v4 (hu10.symm ▸ h1pI_ne)
  have hyi23 : y2Inf ≠ y3Inf := hyi_diff_8_6 u2 v3 (hu20.symm ▸ h1mI_ne)
  have hyi24 : y2Inf ≠ y4Inf := hyi_diff_8_6 u2 v4 (hu20.symm ▸ h1mI_ne)
  let FInfL : Polynomial L := X ^ 4 + C (Polynomial.aeval lamInf fc3) * X ^ 3 +
    C (Polynomial.aeval lamInf fc2) * X ^ 2 + C (Polynomial.aeval lamInf fc1) * X +
    C (Polynomial.aeval lamInf fc0)
  have hFInfL_m : FInfL.Monic := by
    have hd : FInfL.natDegree = 4 := by unfold FInfL; compute_degree!
    rw [Monic, leadingCoeff, hd]; unfold FInfL; simp [coeff_X_pow, coeff_C_mul]
  have hFInfL_d : FInfL.natDegree = 4 := by unfold FInfL; compute_degree!
  have hfc3I : Polynomial.aeval lamInf fc3 = -(2 * tL⁻¹ ^ 8 + tL⁻¹ ^ 4 + 2) := by
    unfold fc3; simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, aeval_X, lamInf]
  have hfc2I : Polynomial.aeval lamInf fc2 = 2 * tL⁻¹ ^ 16 + 4 * tL⁻¹ ^ 14 + 3 * tL⁻¹ ^ 12 + 4 * tL⁻¹ ^ 2 + 2 := by
    unfold fc2; simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, lamInf]
  have hfc1I : Polynomial.aeval lamInf fc1 = -(4 * tL⁻¹ ^ 2 * (tL⁻¹ ^ 20 + tL⁻¹ ^ 16 + 4)) := by
    unfold fc1; simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, aeval_X, lamInf]; ring
  have hfc0I : Polynomial.aeval lamInf fc0 = tL⁻¹ ^ 4 * (4 * tL⁻¹ ^ 24 - 3 * tL⁻¹ ^ 20 + 4) := by
    unfold fc0; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X, lamInf]
  have hroot_u : ∀ u : PowerSeries ℂ, Finf1.eval u = 0 → FInfL.eval (tL⁻¹ ^ 8 * toL u) = 0 := by
    intro u hu
    have huL := congr_arg toL hu
    simp only [Finf1, t, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
      eval_one, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] at huL
    simp only [FInfL, eval_add, eval_mul, eval_pow, eval_C, eval_X, hfc3I, hfc2I, hfc1I, hfc0I]
    have hmul : (tL⁻¹ ^ 8 * toL u) ^ 4 + -(2 * tL⁻¹ ^ 8 + tL⁻¹ ^ 4 + 2) * (tL⁻¹ ^ 8 * toL u) ^ 3 +
        (2 * tL⁻¹ ^ 16 + 4 * tL⁻¹ ^ 14 + 3 * tL⁻¹ ^ 12 + 4 * tL⁻¹ ^ 2 + 2) * (tL⁻¹ ^ 8 * toL u) ^ 2 +
        -(4 * tL⁻¹ ^ 2 * (tL⁻¹ ^ 20 + tL⁻¹ ^ 16 + 4)) * (tL⁻¹ ^ 8 * toL u) +
        tL⁻¹ ^ 4 * (4 * tL⁻¹ ^ 24 - 3 * tL⁻¹ ^ 20 + 4) =
        tL⁻¹ ^ 32 * (toL u ^ 4 - (2 + tL ^ 4 + 2 * tL ^ 8) * toL u ^ 3 +
          (2 + 4 * tL ^ 2 + 3 * tL ^ 4 + 4 * tL ^ 14 + 2 * tL ^ 16) * toL u ^ 2 -
          4 * tL ^ 2 * (1 + tL ^ 4 + 4 * tL ^ 20) * toL u +
          tL ^ 4 * (4 - 3 * tL ^ 4 + 4 * tL ^ 24)) := by
      field_simp [htL_ne]; ring
    rw [hmul, huL, mul_zero]
  have hroot_v : ∀ v : PowerSeries ℂ, Finf2.eval v = 0 → FInfL.eval (tL⁻¹ ^ 6 * toL v) = 0 := by
    intro v hv
    have hvL := congr_arg toL hv
    simp only [Finf2, t, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
      eval_one, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] at hvL
    simp only [FInfL, eval_add, eval_mul, eval_pow, eval_C, eval_X, hfc3I, hfc2I, hfc1I, hfc0I]
    have hmul : (tL⁻¹ ^ 6 * toL v) ^ 4 + -(2 * tL⁻¹ ^ 8 + tL⁻¹ ^ 4 + 2) * (tL⁻¹ ^ 6 * toL v) ^ 3 +
        (2 * tL⁻¹ ^ 16 + 4 * tL⁻¹ ^ 14 + 3 * tL⁻¹ ^ 12 + 4 * tL⁻¹ ^ 2 + 2) * (tL⁻¹ ^ 6 * toL v) ^ 2 +
        -(4 * tL⁻¹ ^ 2 * (tL⁻¹ ^ 20 + tL⁻¹ ^ 16 + 4)) * (tL⁻¹ ^ 6 * toL v) +
        tL⁻¹ ^ 4 * (4 * tL⁻¹ ^ 24 - 3 * tL⁻¹ ^ 20 + 4) =
        tL⁻¹ ^ 28 * (tL ^ 4 * toL v ^ 4 - (2 + tL ^ 4 + 2 * tL ^ 8) * tL ^ 2 * toL v ^ 3 +
          (2 + 4 * tL ^ 2 + 3 * tL ^ 4 + 4 * tL ^ 14 + 2 * tL ^ 16) * toL v ^ 2 -
          4 * (1 + tL ^ 4 + 4 * tL ^ 20) * toL v + (4 - 3 * tL ^ 4 + 4 * tL ^ 24)) := by
      field_simp [htL_ne]; ring
    rw [hmul, hvL, mul_zero]
  have hFInfL_fac := monic_deg4_eq_prod_of_roots hFInfL_m hFInfL_d
    (hroot_u u1 hu1e) (hroot_u u2 hu2e) (hroot_v v3 hv3e) (hroot_v v4 hv4e)
    hyi12 hyi13 hyi14 hyi23 hyi24 hyi34
  obtain ⟨hc3I, hc2I, hc1I, hc0I⟩ := vieta_of_prod_deg4 hFInfL_fac
  have one_inf_root : ∀ z : L,
      z ^ 4 + Polynomial.aeval lamInf fc3 * z ^ 3 + Polynomial.aeval lamInf fc2 * z ^ 2 +
        Polynomial.aeval lamInf fc1 * z + Polynomial.aeval lamInf fc0 = 0 →
      ∃ g : PowerSeries ℂ,
        (Polynomial.aeval lamInf P0 + Polynomial.aeval lamInf P1 * z +
         Polynomial.aeval lamInf P2 * z ^ 2 + Polynomial.aeval lamInf P3 * z ^ 3) /
        (4 * z ^ 3 + 3 * Polynomial.aeval lamInf fc3 * z ^ 2 +
         2 * Polynomial.aeval lamInf fc2 * z + Polynomial.aeval lamInf fc1) =
        toL g * tL ^ 2 := by
    intro z hz0
    have hF0 : F.eval₂ (Polynomial.aeval lamInf).toRingHom z = 0 := by
      rw [F_eq_coeffs]
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      exact hz0
    obtain ⟨ι, hιl, hιy⟩ := emb_of_root lamInf z aeval_inv_X_injective hF0
    have hntI : ∃ x : FractionRing CoordRing, ¬ ∃ f : PowerSeries ℂ, toL f = ι x :=
      ⟨lam, by rw [hιl]; exact inv_X_not_in_toL⟩
    obtain ⟨f, hf⟩ := kaehlerEval_of_Dlam ι hntI hω hω_eq
    have hderI : fracDeriv lamInf = -tL⁻¹ ^ 2 := by
      rw [fracDeriv_inv tL htL_ne, fracDeriv_toL, PowerSeries.derivative_X, map_one, div_eq_mul_inv, ← inv_pow]; ring
    have hι_poly : ∀ p : Polynomial ℂ, ι (Polynomial.aeval lam p) = Polynomial.aeval lamInf p := by
      intro p; rw [← hιl]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n c => simp [Polynomial.aeval_monomial]
    have hι_Fy : ι (mkK Fy_poly) = 4 * z ^ 3 + 3 * Polynomial.aeval lamInf fc3 * z ^ 2 +
        2 * Polynomial.aeval lamInf fc2 * z + Polynomial.aeval lamInf fc1 := by
      rw [Fy_K_eq]; simp only [map_add, map_mul, map_pow, map_ofNat, hι_poly, hιy]
    simp only [map_div₀, map_add, map_mul, map_pow, hι_poly, hιy, hι_Fy, hιl, hderI] at hf
    refine ⟨-f, ?_⟩
    rw [map_neg]
    have hcancel : -tL⁻¹ ^ 2 * -tL ^ 2 = 1 := by field_simp [htL_ne]
    set Qz : L := (Polynomial.aeval lamInf P0 + Polynomial.aeval lamInf P1 * z +
        Polynomial.aeval lamInf P2 * z ^ 2 + Polynomial.aeval lamInf P3 * z ^ 3) /
        (4 * z ^ 3 + 3 * Polynomial.aeval lamInf fc3 * z ^ 2 +
         2 * Polynomial.aeval lamInf fc2 * z + Polynomial.aeval lamInf fc1)
    calc Qz = Qz * (-tL⁻¹ ^ 2 * -tL ^ 2) := by rw [hcancel, mul_one]
      _ = (Qz * -tL⁻¹ ^ 2) * -tL ^ 2 := by ring
      _ = toL f * -tL ^ 2 := by rw [← hf]
      _ = -toL f * tL ^ 2 := by ring
  obtain ⟨g1, hg1⟩ := one_inf_root y1Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring)
  obtain ⟨g2, hg2⟩ := one_inf_root y2Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring)
  obtain ⟨g3, hg3⟩ := one_inf_root y3Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring)
  obtain ⟨g4, hg4⟩ := one_inf_root y4Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring)
  obtain ⟨hl3, hl2, hl1, hl0⟩ := lagrange4
    (h0 := Polynomial.aeval lamInf P0) (h1 := Polynomial.aeval lamInf P1)
    (h2 := Polynomial.aeval lamInf P2) (h3 := Polynomial.aeval lamInf P3)
    hc3I hc2I hc1I hyi12 hyi13 hyi14 hyi23 hyi24 hyi34
  dsimp only at hl3 hl2 hl1 hl0
  rw [hg1, hg2, hg3, hg4] at hl3 hl2 hl1 hl0
  have hP3_zero : P3 = 0 := by
    apply poly_eq_zero_of_inv_ps_X_mul P3
    refine ⟨(g1 + g2 + g3 + g4) * PowerSeries.X, ?_⟩
    rw [hl3]; simp only [map_mul, map_add]; ring
  have hc3_t8 : tL ^ 8 * Polynomial.aeval lamInf fc3 = toL (-(2 + t ^ 4 + 2 * t ^ 8)) := by
    rw [hfc3I]; simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, t]
    field_simp [htL_ne]; ring
  have hy1_t8 : tL ^ 8 * y1Inf = toL u1 := by simp [y1Inf]; field_simp [htL_ne]
  have hy2_t8 : tL ^ 8 * y2Inf = toL u2 := by simp [y2Inf]; field_simp [htL_ne]
  have hy3_t8 : tL ^ 8 * y3Inf = toL (t ^ 2 * v3) := by simp [y3Inf, t, tL]; field_simp [htL_ne]
  have hy4_t8 : tL ^ 8 * y4Inf = toL (t ^ 2 * v4) := by simp [y4Inf, t, tL]; field_simp [htL_ne]
  set C3 : PowerSeries ℂ := -(2 + t ^ 4 + 2 * t ^ 8)
  have hP2_deg : P2.natDegree ≤ 6 := by
    apply poly_deg_le_of_inv_ps P2 6
    refine ⟨g1 * (u1 + C3) + g2 * (u2 + C3) + g3 * (t ^ 2 * v3 + C3) + g4 * (t ^ 2 * v4 + C3), ?_⟩
    change toL _ = tL ^ 6 * Polynomial.aeval lamInf P2
    rw [hl2]
    have hmul : ∀ g y : L, tL ^ 6 * (g * tL ^ 2 * (y + Polynomial.aeval lamInf fc3)) =
        g * (tL ^ 8 * y + tL ^ 8 * Polynomial.aeval lamInf fc3) := fun _ _ => by ring
    conv_rhs => rw [mul_add, mul_add, mul_add, hmul, hmul, hmul, hmul]
    rw [hy1_t8, hy2_t8, hy3_t8, hy4_t8, hc3_t8]
    simp only [C3, map_add, map_mul, map_neg, map_pow]
  have hP1_deg : P1.natDegree ≤ 14 := by
    apply poly_deg_le_of_inv_ps P1 14
    have hc2_t16 : tL ^ 16 * Polynomial.aeval lamInf fc2 =
        toL (2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16) := by
      rw [hfc2I]; simp only [map_add, map_mul, map_pow, map_ofNat, t]
      field_simp [htL_ne]; ring
    set C2 : PowerSeries ℂ := 2 + 4 * t ^ 2 + 3 * t ^ 4 + 4 * t ^ 14 + 2 * t ^ 16
    refine ⟨g1 * (u1 ^ 2 + C3 * u1 + C2) + g2 * (u2 ^ 2 + C3 * u2 + C2) +
            g3 * ((t ^ 2 * v3) ^ 2 + C3 * (t ^ 2 * v3) + C2) +
            g4 * ((t ^ 2 * v4) ^ 2 + C3 * (t ^ 2 * v4) + C2), ?_⟩
    change toL _ = tL ^ 14 * Polynomial.aeval lamInf P1
    rw [hl1]
    have hmul : ∀ g y : L, tL ^ 14 * (g * tL ^ 2 * (y ^ 2 + Polynomial.aeval lamInf fc3 * y + Polynomial.aeval lamInf fc2)) =
        g * ((tL ^ 8 * y) ^ 2 + (tL ^ 8 * Polynomial.aeval lamInf fc3) * (tL ^ 8 * y) +
          tL ^ 16 * Polynomial.aeval lamInf fc2) := fun _ _ => by ring
    conv_rhs => rw [mul_add, mul_add, mul_add, hmul, hmul, hmul, hmul]
    rw [hy1_t8, hy2_t8, hy3_t8, hy4_t8, hc3_t8, hc2_t16]
    simp only [C3, C2, map_add, map_mul, map_neg, map_pow]
  have hP0_deg : P0.natDegree ≤ 20 := by
    apply poly_deg_le_of_inv_ps P0 20
    have hc0_t28 : tL ^ 28 * Polynomial.aeval lamInf fc0 = toL (4 - 3 * t ^ 4 + 4 * t ^ 24) := by
      rw [hfc0I]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, t]
      field_simp [htL_ne]; ring
    set C0 : PowerSeries ℂ := 4 - 3 * t ^ 4 + 4 * t ^ 24
    obtain ⟨uu1, huu1⟩ : IsUnit u1 := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ (hu10.symm ▸ h1pI_ne))
    obtain ⟨uu2, huu2⟩ : IsUnit u2 := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ (hu20.symm ▸ h1mI_ne))
    obtain ⟨uv3, huv3⟩ : IsUnit v3 := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ (hv30.symm ▸ h1pI_ne))
    obtain ⟨uv4, huv4⟩ : IsUnit v4 := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ (hv40.symm ▸ h1mI_ne))
    have hinv_term : ∀ (y : L),
        y ^ 4 + Polynomial.aeval lamInf fc3 * y ^ 3 + Polynomial.aeval lamInf fc2 * y ^ 2 +
          Polynomial.aeval lamInf fc1 * y + Polynomial.aeval lamInf fc0 = 0 → y ≠ 0 →
        y ^ 3 + Polynomial.aeval lamInf fc3 * y ^ 2 + Polynomial.aeval lamInf fc2 * y +
          Polynomial.aeval lamInf fc1 = -Polynomial.aeval lamInf fc0 / y := by
      intro y hy0 hyne; field_simp [hyne]; linear_combination hy0
    have hy1_ne : y1Inf ≠ 0 := mul_ne_zero (pow_ne_zero 8 (inv_ne_zero htL_ne)) (toL_ne_zero (huu1 ▸ Units.ne_zero uu1))
    have hy2_ne : y2Inf ≠ 0 := mul_ne_zero (pow_ne_zero 8 (inv_ne_zero htL_ne)) (toL_ne_zero (huu2 ▸ Units.ne_zero uu2))
    have hy3_ne : y3Inf ≠ 0 := mul_ne_zero (pow_ne_zero 6 (inv_ne_zero htL_ne)) (toL_ne_zero (huv3 ▸ Units.ne_zero uv3))
    have hy4_ne : y4Inf ≠ 0 := mul_ne_zero (pow_ne_zero 6 (inv_ne_zero htL_ne)) (toL_ne_zero (huv4 ▸ Units.ne_zero uv4))
    have ht_div_u : ∀ (u : (PowerSeries ℂ)ˣ),
        tL ^ 22 * (-Polynomial.aeval lamInf fc0 / (tL⁻¹ ^ 8 * toL (u : PowerSeries ℂ))) =
        toL (-(t ^ 2 * C0 * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
      intro u
      have hu_ne : toL (u : PowerSeries ℂ) ≠ 0 := toL_ne_zero (Units.ne_zero u)
      have huu : toL ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (u : PowerSeries ℂ) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have h1 : tL ^ 22 * (-Polynomial.aeval lamInf fc0 / (tL⁻¹ ^ 8 * toL (u : PowerSeries ℂ))) =
          -(tL ^ 2 * (tL ^ 28 * Polynomial.aeval lamInf fc0)) / toL (u : PowerSeries ℂ) := by
        field_simp [htL_ne, hu_ne]
      rw [h1, hc0_t28]
      simp only [map_neg, map_mul, map_pow, t]
      rw [div_eq_iff hu_ne]
      calc -(tL ^ 2 * toL C0) = -(tL ^ 2 * toL C0 * (toL ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (u : PowerSeries ℂ))) := by
            rw [huu, mul_one]
        _ = -(tL ^ 2 * toL C0 * toL ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) * toL (u : PowerSeries ℂ) := by ring
    have ht_div_v : ∀ (v : (PowerSeries ℂ)ˣ),
        tL ^ 22 * (-Polynomial.aeval lamInf fc0 / (tL⁻¹ ^ 6 * toL (v : PowerSeries ℂ))) =
        toL (-(C0 * ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) := by
      intro v
      have hv_ne : toL (v : PowerSeries ℂ) ≠ 0 := toL_ne_zero (Units.ne_zero v)
      have hvv : toL ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (v : PowerSeries ℂ) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have h1 : tL ^ 22 * (-Polynomial.aeval lamInf fc0 / (tL⁻¹ ^ 6 * toL (v : PowerSeries ℂ))) =
          -(tL ^ 28 * Polynomial.aeval lamInf fc0) / toL (v : PowerSeries ℂ) := by
        field_simp [htL_ne, hv_ne]
      rw [h1, hc0_t28]
      simp only [map_neg, map_mul]
      rw [div_eq_iff hv_ne]
      calc -toL C0 = -(toL C0 * (toL ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * toL (v : PowerSeries ℂ))) := by
            rw [hvv, mul_one]
        _ = -(toL C0 * toL ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) * toL (v : PowerSeries ℂ) := by ring
    refine ⟨g1 * -(t ^ 2 * C0 * ((uu1⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) +
            g2 * -(t ^ 2 * C0 * ((uu2⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) +
            g3 * -(C0 * ((uv3⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) +
            g4 * -(C0 * ((uv4⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)), ?_⟩
    change toL _ = tL ^ 20 * Polynomial.aeval lamInf P0
    rw [hl0,
      hinv_term y1Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring) hy1_ne,
      hinv_term y2Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring) hy2_ne,
      hinv_term y3Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring) hy3_ne,
      hinv_term y4Inf (by rw [hc3I, hc2I, hc1I, hc0I]; ring) hy4_ne]
    have hmul : ∀ g x : L, tL ^ 20 * (g * tL ^ 2 * x) = g * (tL ^ 22 * x) := fun _ _ => by ring
    conv_rhs => rw [mul_add, mul_add, mul_add, hmul, hmul, hmul, hmul]
    simp only [y1Inf, y2Inf, y3Inf, y4Inf, ← huu1, ← huu2, ← huv3, ← huv4,
      ht_div_u, ht_div_v, map_add, map_mul]
  exact ⟨hP3_zero, hP2_deg, hP1_deg, hP0_deg⟩

set_option maxHeartbeats 1200000 in
private lemma regularDifferentials_le_span_basis41 :
    regularDifferentials (FractionRing CoordRing) ≤ Submodule.span ℂ (Set.range basis41) := by
  intro ω hω
  obtain ⟨c, hc⟩ := kaehler_eq_span_Dlam ω
  obtain ⟨p0, p1, p2, p3, d, hd0, hz⟩ := K_eq_basis_rep (c * mkK Fy_poly)
  have hω_eq : ω = (((Polynomial.aeval lam p0 / Polynomial.aeval lam d) +
      (Polynomial.aeval lam p1 / Polynomial.aeval lam d) * yk +
      (Polynomial.aeval lam p2 / Polynomial.aeval lam d) * yk ^ 2 +
      (Polynomial.aeval lam p3 / Polynomial.aeval lam d) * yk ^ 3) / mkK Fy_poly) •
      KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
    rw [hc]; congr 1
    have h1 : c = (c * mkK Fy_poly) / mkK Fy_poly := by field_simp [Fy_K_ne_zero]
    rw [h1, hz]; ring
  have reduce_frac : ∀ p : Polynomial ℂ, ∃ a b : Polynomial ℂ, b ≠ 0 ∧ IsCoprime a b ∧
      Polynomial.aeval lam p / Polynomial.aeval lam d = Polynomial.aeval lam a / Polynomial.aeval lam b := by
    intro p
    set g := EuclideanDomain.gcd p d
    have hg_ne : g ≠ 0 := by
      intro h0; have hd : g ∣ d := EuclideanDomain.gcd_dvd_right p d
      rw [h0, zero_dvd_iff] at hd; exact hd0 hd
    obtain ⟨a, ha⟩ : g ∣ p := EuclideanDomain.gcd_dvd_left p d
    obtain ⟨b, hb⟩ : g ∣ d := EuclideanDomain.gcd_dvd_right p d
    have hb_ne : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hb; exact hd0 hb
    have hcop : IsCoprime a b := by
      have hab : g = p * EuclideanDomain.gcdA p d + d * EuclideanDomain.gcdB p d :=
        EuclideanDomain.gcd_eq_gcd_ab p d
      refine ⟨EuclideanDomain.gcdA p d, EuclideanDomain.gcdB p d, ?_⟩
      have hmul : g * (EuclideanDomain.gcdA p d * a + EuclideanDomain.gcdB p d * b) = g * 1 := by
        rw [mul_one]
        calc g * (EuclideanDomain.gcdA p d * a + EuclideanDomain.gcdB p d * b)
            = (g * a) * EuclideanDomain.gcdA p d + (g * b) * EuclideanDomain.gcdB p d := by ring
          _ = p * EuclideanDomain.gcdA p d + d * EuclideanDomain.gcdB p d := by rw [← ha, ← hb]
          _ = g := hab.symm
      exact mul_left_cancel₀ hg_ne hmul
    refine ⟨a, b, hb_ne, hcop, ?_⟩
    rw [ha, hb, map_mul, map_mul]
    have hgK : Polynomial.aeval lam g ≠ 0 := evalPoly_ne_zero hg_ne
    have hbK : Polynomial.aeval lam b ≠ 0 := evalPoly_ne_zero hb_ne
    field_simp [hgK, hbK]
  obtain ⟨a0, b0, hb0, hcop0, hfrac0⟩ := reduce_frac p0
  obtain ⟨a1, b1, hb1, hcop1, hfrac1⟩ := reduce_frac p1
  obtain ⟨a2, b2, hb2, hcop2, hfrac2⟩ := reduce_frac p2
  obtain ⟨a3, b3, hb3, hcop3, hfrac3⟩ := reduce_frac p3
  rw [hfrac0, hfrac1, hfrac2, hfrac3] at hω_eq
  have hzero := no_pole_at_zero_and_vanish hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq
  have hnonzero : ∀ a : ℂ, a ≠ 0 →
      b0.eval a ≠ 0 ∧ b1.eval a ≠ 0 ∧ b2.eval a ≠ 0 ∧ b3.eval a ≠ 0 := by
    intro a ha0
    let Fa : Polynomial ℂ := X ^ 4 + C (fc3.eval a) * X ^ 3 + C (fc2.eval a) * X ^ 2 +
      C (fc1.eval a) * X + C (fc0.eval a)
    have hFa_m : Fa.Monic := by
      have hd : Fa.natDegree = 4 := by unfold Fa; compute_degree!
      rw [Monic, leadingCoeff, hd]; unfold Fa; simp [coeff_X_pow, coeff_C_mul]
    have hFa_d : Fa.natDegree = 4 := by unfold Fa; compute_degree!
    obtain ⟨r1, r2, r3, r4, hFa_fac⟩ := poly_splits_deg4 Fa hFa_m hFa_d
    obtain ⟨hfc3a, hfc2a, hfc1a, hfc0a⟩ := vieta_of_prod_deg4 hFa_fac
    have hdisca : (disc4 fc3 fc2 fc1 fc0).eval a =
        ((r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4)) ^ 2 := by
      rw [← disc4_roots r1 r2 r3 r4, ← hfc3a, ← hfc2a, ← hfc1a, ← hfc0a]
      unfold disc4; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat]
    by_cases hdisc0 : (disc4 fc3 fc2 fc1 fc0).eval a = 0
    · rw [hdisca, sq_eq_zero_iff] at hdisc0
      simp only [mul_eq_zero, sub_eq_zero] at hdisc0
      rcases hdisc0 with (((((h | h) | h) | h) | h) | h)
      · exact no_pole_at_nonzero_branch hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq
          (r0 := r1) (r3 := r3) (r4 := r4) ha0 (by change Fa = _; rw [hFa_fac, h])
      · exact no_pole_at_nonzero_branch hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq
          (r0 := r1) (r3 := r2) (r4 := r4) ha0 (by change Fa = _; rw [hFa_fac, h]; ring)
      · exact no_pole_at_nonzero_branch hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq
          (r0 := r1) (r3 := r2) (r4 := r3) ha0 (by change Fa = _; rw [hFa_fac, h]; ring)
      · exact no_pole_at_nonzero_branch hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq
          (r0 := r2) (r3 := r1) (r4 := r4) ha0 (by change Fa = _; rw [hFa_fac, h]; ring)
      · exact no_pole_at_nonzero_branch hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq
          (r0 := r2) (r3 := r1) (r4 := r3) ha0 (by change Fa = _; rw [hFa_fac, h]; ring)
      · exact no_pole_at_nonzero_branch hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq
          (r0 := r3) (r3 := r1) (r4 := r2) ha0 (by change Fa = _; rw [hFa_fac, h]; ring)
    · rw [hdisca] at hdisc0
      have hne : (r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4) ≠ 0 :=
        fun h => hdisc0 (by rw [h, zero_pow two_ne_zero])
      exact no_pole_at_nonzero_unram hω hb0 hb1 hb2 hb3 hcop0 hcop1 hcop2 hcop3 hω_eq hFa_fac
        (fun h => hne (by simp [h])) (fun h => hne (by simp [h])) (fun h => hne (by simp [h]))
        (fun h => hne (by simp [h])) (fun h => hne (by simp [h])) (fun h => hne (by simp [h]))
  have to_poly : ∀ (ak bk : Polynomial ℂ), bk ≠ 0 → (∀ a : ℂ, bk.eval a ≠ 0) →
      ∃ P : Polynomial ℂ, (∀ k, ak.coeff k = 0 → P.coeff k = 0) ∧
        Polynomial.aeval lam ak / Polynomial.aeval lam bk = Polynomial.aeval lam P := by
    intro ak bk hbk0 hnr
    have hdeg0 : bk.natDegree = 0 := by
      by_contra hne
      have hd : bk.degree ≠ 0 := by
        intro h0; exact hne (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root bk hd
      exact hnr r hr
    have hbkC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : bk.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hbkC; exact hbk0 hbkC
    refine ⟨C (bk.coeff 0)⁻¹ * ak, fun k hk => by simp [hk], ?_⟩
    conv_lhs => rw [hbkC, aeval_C]
    rw [map_mul, aeval_C]
    have hinv : (algebraMap ℂ (FractionRing CoordRing) (bk.coeff 0))⁻¹ =
        algebraMap ℂ (FractionRing CoordRing) (bk.coeff 0)⁻¹ := (map_inv₀ _ _).symm
    rw [div_eq_mul_inv, hinv, mul_comm]
  obtain ⟨P0, hP0_c, hP0_eq⟩ := to_poly a0 b0 hb0 (fun a => if ha : a = 0 then ha ▸ hzero.1 else (hnonzero a ha).1)
  obtain ⟨P1, _, hP1_eq⟩ := to_poly a1 b1 hb1 (fun a => if ha : a = 0 then ha ▸ hzero.2.1 else (hnonzero a ha).2.1)
  obtain ⟨P2, _, hP2_eq⟩ := to_poly a2 b2 hb2 (fun a => if ha : a = 0 then ha ▸ hzero.2.2.1 else (hnonzero a ha).2.2.1)
  obtain ⟨P3, _, hP3_eq⟩ := to_poly a3 b3 hb3 (fun a => if ha : a = 0 then ha ▸ hzero.2.2.2.1 else (hnonzero a ha).2.2.2)
  have hP0_0 : P0.coeff 0 = 0 := hP0_c 0 hzero.2.2.2.2.1
  have hP0_1 : P0.coeff 1 = 0 := hP0_c 1 hzero.2.2.2.2.2
  rw [hP0_eq, hP1_eq, hP2_eq, hP3_eq] at hω_eq
  obtain ⟨hP3_zero, hP2_deg, hP1_deg, hP0_deg⟩ := inf_deg_bounds hω hω_eq
  rw [hω_eq, hP3_zero, map_zero, zero_mul, add_zero]
  have hsum_eq :
      ((Polynomial.aeval lam P0 + Polynomial.aeval lam P1 * yk + Polynomial.aeval lam P2 * yk ^ 2) /
        mkK Fy_poly) • KaehlerDifferential.D ℂ (FractionRing CoordRing) lam =
      (∑ j : Fin 19, P0.coeff (j.1 + 2) • basis41 ⟨j.1, by omega⟩) +
      (∑ j : Fin 15, P1.coeff j.1 • basis41 ⟨j.1 + 19, by omega⟩) +
      (∑ j : Fin 7, P2.coeff j.1 • basis41 ⟨j.1 + 34, by omega⟩) := by
    have hP0_sum : Polynomial.aeval lam P0 =
        ∑ j : Fin 19, algebraMap ℂ (FractionRing CoordRing) (P0.coeff (j.1 + 2)) * lam ^ (j.1 + 2) := by
      rw [Polynomial.as_sum_range_C_mul_X_pow P0]
      have h21 : ∑ i ∈ Finset.range (P0.natDegree + 1), C (P0.coeff i) * X ^ i =
          ∑ i ∈ Finset.range 21, C (P0.coeff i) * X ^ i := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi => ?_)
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
      rw [h21, map_sum, show (21 : ℕ) = 2 + 19 by rfl, Finset.sum_range_add]
      have h01 : ∑ x ∈ Finset.range 2, (Polynomial.aeval lam) (C (P0.coeff x) * X ^ x) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hP0_0, hP0_1]; simp
      rw [h01, zero_add, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => by simp [add_comm])
    have hP1_sum : Polynomial.aeval lam P1 =
        ∑ j : Fin 15, algebraMap ℂ (FractionRing CoordRing) (P1.coeff j.1) * lam ^ j.1 := by
      rw [Polynomial.as_sum_range_C_mul_X_pow P1]
      have h15 : ∑ i ∈ Finset.range (P1.natDegree + 1), C (P1.coeff i) * X ^ i =
          ∑ i ∈ Finset.range 15, C (P1.coeff i) * X ^ i := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi => ?_)
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
      rw [h15, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => by simp)
    have hP2_sum : Polynomial.aeval lam P2 =
        ∑ j : Fin 7, algebraMap ℂ (FractionRing CoordRing) (P2.coeff j.1) * lam ^ j.1 := by
      rw [Polynomial.as_sum_range_C_mul_X_pow P2]
      have h7 : ∑ i ∈ Finset.range (P2.natDegree + 1), C (P2.coeff i) * X ^ i =
          ∑ i ∈ Finset.range 7, C (P2.coeff i) * X ^ i := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi => ?_)
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
      rw [h7, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => by simp)
    rw [hP0_sum, hP1_sum, hP2_sum]
    have hstep : ∀ (c : ℂ) (i : Fin 41), c • basis41 i =
        ((algebraMap ℂ (FractionRing CoordRing) c * basis41Elem i) / mkK Fy_poly) •
          KaehlerDifferential.D ℂ (FractionRing CoordRing) lam := by
      intro c i
      rw [basis41, ← algebraMap_smul (FractionRing CoordRing) c, smul_smul]; congr 1; ring
    simp only [hstep, ← Finset.sum_smul, ← add_smul, ← Finset.sum_div, ← add_div]
    congr 2
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl (fun j _ => by simp [basis41Elem, j.2])
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h19 : ¬ (j.1 + 19 < 19) := by omega
      have h34 : j.1 + 19 < 34 := by omega
      simp [basis41Elem, h19, h34, mul_assoc]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h19 : ¬ (j.1 + 34 < 19) := by omega
      have h34 : ¬ (j.1 + 34 < 34) := by omega
      simp [basis41Elem, h19, h34, mul_assoc]
  rw [hsum_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

set_option maxHeartbeats 1200000 in
private lemma part2_genus : Module.finrank ℂ (regularDifferentials (FractionRing CoordRing)) = 41 := by
  have heq : regularDifferentials (FractionRing CoordRing) = Submodule.span ℂ (Set.range basis41) := by
    refine le_antisymm regularDifferentials_le_span_basis41 ?_
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact basis41_mem_reg i
  rw [heq, finrank_span_eq_card basis41_linearIndependent, Fintype.card_fin]

set_option maxHeartbeats 1200000 in
private lemma one_variable :
    ∃ t : FractionRing CoordRing, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ {t}) (FractionRing CoordRing) := by
  refine ⟨lam, ?_, ?_⟩
  · rintro ⟨p, hp, he⟩
    exact evalPoly_ne_zero hp he
  let E := IntermediateField.adjoin ℂ {lam}
  let B : Set (FractionRing CoordRing) := {1, yk, yk ^ 2, yk ^ 3}
  let V := Submodule.span E B
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨B, by simp [B], ?_⟩)
  apply top_unique
  intro z _
  obtain ⟨p0, p1, p2, p3, d, _, hz⟩ := K_eq_basis_rep z
  have hv (p : Polynomial ℂ) {b : FractionRing CoordRing} (hb : b ∈ B) :
      (Polynomial.aeval lam p / Polynomial.aeval lam d) * b ∈ V := by
    have hq : Polynomial.aeval lam p / Polynomial.aeval lam d ∈ E :=
      (IntermediateField.mem_adjoin_simple_iff ℂ _).mpr ⟨p, d, rfl⟩
    exact V.smul_mem (⟨_, hq⟩ : E) (Submodule.subset_span hb)
  have hs := V.add_mem (V.add_mem (V.add_mem
    (hv p0 (b := 1) (by simp [B])) (hv p1 (b := yk) (by simp [B])))
    (hv p2 (b := yk ^ 2) (by simp [B]))) (hv p3 (b := yk ^ 3) (by simp [B]))
  rw [hz]
  convert hs using 1
  ring

end FunctionField

end OMA.P_mo_385917_c2

end

open OMA.S_mo_385917_c2 OMA.P_mo_385917_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_385917_c2.main := by
  have hd : IsDomain CoordRing :=
    (Ideal.Quotient.isDomain_iff_prime (Ideal.span ({F} : Set _))).mpr
      ((Ideal.span_singleton_prime F_irreducible.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp F_irreducible))
  let _ := hd
  exact ⟨F_irreducible, ⟨hd, one_variable, part2_genus⟩, part3_local_branches⟩
