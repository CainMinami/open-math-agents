import OMAReductions.R_arxiv_2512_24832_R1_H4_R1

namespace OMA.P_arxiv_2512_24832_R1_H4_R1_H1

open OMA.S_arxiv_2512_24832 OMA.R_arxiv_2512_24832_R1_H4_R1

-- Part 1: Fundamental constants of the {3, 7} tiling
noncomputable def c7 : ℝ := Real.cos (Real.pi / 7)
noncomputable def s7 : ℝ := Real.sin (Real.pi / 7)
noncomputable def a7 : ℝ := Real.cos (2 * Real.pi / 7)
noncomputable def b7 : ℝ := Real.sin (2 * Real.pi / 7)
noncomputable def C7 : ℝ := a7 / (1 - a7)
noncomputable def S7 : ℝ := Real.sqrt (C7 ^ 2 - 1)

lemma s7_sq : s7 ^ 2 = 1 - c7 ^ 2 := by
  dsimp [s7, c7]
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 7)]

lemma c7_bounds : (89 / 100 : ℝ) < c7 ∧ c7 < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : Real.pi < 3.15 := Real.pi_lt_d2
  have h1 : 1 - (Real.pi / 7) ^ 2 / 2 ≤ c7 := Real.one_sub_sq_div_two_le_cos
  have hlo : (89 / 100 : ℝ) < c7 := by
    have hsq : (Real.pi / 7) ^ 2 < (45 / 100 : ℝ) ^ 2 := by nlinarith
    linarith
  have hhi : c7 < 1 := by
    dsimp [c7]
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨by positivity, by linarith⟩ (by positivity)
  exact ⟨hlo, hhi⟩

lemma s7_pos : 0 < s7 := by
  dsimp [s7]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma a7_eq : a7 = 2 * c7 ^ 2 - 1 := by
  dsimp [a7, c7]
  rw [show 2 * Real.pi / 7 = 2 * (Real.pi / 7) by ring, Real.cos_two_mul]

lemma b7_eq : b7 = 2 * s7 * c7 := by
  dsimp [b7, s7, c7]
  rw [show 2 * Real.pi / 7 = 2 * (Real.pi / 7) by ring, Real.sin_two_mul]

lemma c7_cubic : 8 * c7 ^ 3 - 4 * c7 ^ 2 - 4 * c7 + 1 = 0 := by
  have h43 : Real.cos (4 * (Real.pi / 7)) = -Real.cos (3 * (Real.pi / 7)) := by
    rw [show 4 * (Real.pi / 7) = Real.pi - 3 * (Real.pi / 7) by ring, Real.cos_pi_sub]
  have h4 : Real.cos (4 * (Real.pi / 7)) = 8 * c7 ^ 4 - 8 * c7 ^ 2 + 1 := by
    dsimp [c7]
    rw [show 4 * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have h3 : Real.cos (3 * (Real.pi / 7)) = 4 * c7 ^ 3 - 3 * c7 := by
    dsimp [c7]
    rw [Real.cos_three_mul]
  have hfac : (c7 + 1) * (8 * c7 ^ 3 - 4 * c7 ^ 2 - 4 * c7 + 1) = 0 := by
    linarith [h43, h4, h3]
  have hc1 : c7 + 1 ≠ 0 := by linarith [c7_bounds.1]
  exact (mul_eq_zero.mp hfac).resolve_left hc1

lemma c7_lt_91 : c7 < 91 / 100 := by
  have hlo := c7_bounds.1
  have hpos : 0 < 8 * (91 / 100 : ℝ) ^ 2 + (8 * c7 - 4) * (91 / 100) + (8 * c7 ^ 2 - 4 * c7 - 4) := by
    nlinarith
  have hprod : ((91 / 100 : ℝ) - c7) * (8 * (91 / 100 : ℝ) ^ 2 + (8 * c7 - 4) * (91 / 100) +
      (8 * c7 ^ 2 - 4 * c7 - 4)) =
      8 * (91 / 100 : ℝ) ^ 3 - 4 * (91 / 100) ^ 2 - 4 * (91 / 100) + 1 := by
    linear_combination -c7_cubic
  have hrhs : 0 < 8 * (91 / 100 : ℝ) ^ 3 - 4 * (91 / 100) ^ 2 - 4 * (91 / 100) + 1 := by norm_num
  nlinarith

lemma c7_p3 : c7 ^ 3 = (-1 + 4 * c7 + 4 * c7 ^ 2) / 8 := by
  linear_combination (1 / 8 : ℝ) * c7_cubic

lemma c7_p4 : c7 ^ 4 = (-1 + 2 * c7 + 12 * c7 ^ 2) / 16 := by
  linear_combination ((2 * c7 + 1) / 16 : ℝ) * c7_cubic

lemma c7_p5 : c7 ^ 5 = (-3 + 10 * c7 + 16 * c7 ^ 2) / 32 := by
  linear_combination ((4 * c7 ^ 2 + 2 * c7 + 3) / 32 : ℝ) * c7_cubic

lemma c7_p6 : c7 ^ 6 = (-2 + 5 * c7 + 18 * c7 ^ 2) / 32 := by
  linear_combination ((4 * c7 ^ 3 + 2 * c7 ^ 2 + 3 * c7 + 2) / 32 : ℝ) * c7_cubic

lemma c7_p7 : c7 ^ 7 = (-9 + 28 * c7 + 56 * c7 ^ 2) / 128 := by
  linear_combination ((16 * c7 ^ 4 + 8 * c7 ^ 3 + 12 * c7 ^ 2 + 8 * c7 + 9) / 128 : ℝ) * c7_cubic

lemma c7_p8 : c7 ^ 8 = (-7 + 19 * c7 + 56 * c7 ^ 2) / 128 := by
  linear_combination ((16 * c7 ^ 5 + 8 * c7 ^ 4 + 12 * c7 ^ 3 + 8 * c7 ^ 2 + 9 * c7 + 7) / 128 : ℝ) * c7_cubic

lemma C7_eq_poly : C7 = (-5 + 4 * c7 + 16 * c7 ^ 2) / 7 := by
  dsimp [C7]
  rw [a7_eq]
  have hden : (1 - (2 * c7 ^ 2 - 1) : ℝ) ≠ 0 := by
    nlinarith [c7_bounds.1, c7_bounds.2]
  rw [div_eq_div_iff hden (by norm_num : (7 : ℝ) ≠ 0)]
  linear_combination (4 * c7 + 3) * c7_cubic

lemma C7_gt_one : 1 < C7 := by
  rw [C7_eq_poly]
  nlinarith [c7_bounds.1, c7_bounds.2]

lemma S7_sq : S7 ^ 2 = C7 ^ 2 - 1 := by
  dsimp [S7]
  exact Real.sq_sqrt (by nlinarith [C7_gt_one])

lemma S7_sq_poly : S7 ^ 2 = (-8 + 8 * c7 + 16 * c7 ^ 2) / 7 := by
  rw [S7_sq, C7_eq_poly]
  linear_combination (32 * c7 / 49 + 32 / 49) * c7_cubic

lemma S7_pos : 0 < S7 := by
  dsimp [S7]
  exact Real.sqrt_pos.mpr (by nlinarith [C7_gt_one])

lemma cosh_orderSeven : Real.cosh orderSevenDiameter = C7 := by
  exact order_seven_cosh.1

lemma orderSeven_pos : 0 < orderSevenDiameter := by
  exact order_seven_cosh.2

-- Part 2: Hyperboloid model H^2 subset R^(2,1) and Poincare disk correspondence
structure Vec3 where
  x : ℝ
  y : ℝ
  t : ℝ

lemma Vec3.ext {u v : Vec3} (hx : u.x = v.x) (hy : u.y = v.y) (ht : u.t = v.t) : u = v := by
  cases u; cases v; simp_all

def Vec3.add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.t + v.t⟩
def Vec3.sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.t - v.t⟩
def Vec3.neg (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.t⟩
def Vec3.smul (r : ℝ) (u : Vec3) : Vec3 := ⟨r * u.x, r * u.y, r * u.t⟩

def mink (u v : Vec3) : ℝ := u.t * v.t - u.x * v.x - u.y * v.y

lemma mink_self (u : Vec3) : mink u u = u.t ^ 2 - u.x ^ 2 - u.y ^ 2 := by
  dsimp [mink]; ring

lemma mink_comm (u v : Vec3) : mink u v = mink v u := by
  dsimp [mink]; ring

lemma mink_add_right (u v w : Vec3) : mink u (v.add w) = mink u v + mink u w := by
  dsimp [mink, Vec3.add]; ring

lemma mink_sub_right (u v w : Vec3) : mink u (v.sub w) = mink u v - mink u w := by
  dsimp [mink, Vec3.sub]; ring

lemma mink_neg_right (u v : Vec3) : mink u v.neg = -mink u v := by
  dsimp [mink, Vec3.neg]; ring

lemma mink_smul_right (r : ℝ) (u v : Vec3) : mink u (v.smul r) = r * mink u v := by
  dsimp [mink, Vec3.smul]; ring

def isHPoint (p : Vec3) : Prop := 0 < p.t ∧ p.t ^ 2 - p.x ^ 2 - p.y ^ 2 = 1

lemma isHPoint_t_ge_one {p : Vec3} (hp : isHPoint p) : 1 ≤ p.t := by
  nlinarith [hp.1, hp.2, sq_nonneg p.x, sq_nonneg p.y]

lemma mink_ge_one {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) : 1 ≤ mink u v := by
  have h1 : (u.t * v.t) ^ 2 = (1 + u.x ^ 2 + u.y ^ 2) * (1 + v.x ^ 2 + v.y ^ 2) := by
    have hu2 : u.t ^ 2 = 1 + u.x ^ 2 + u.y ^ 2 := by linarith [hu.2]
    have hv2 : v.t ^ 2 = 1 + v.x ^ 2 + v.y ^ 2 := by linarith [hv.2]
    calc (u.t * v.t) ^ 2 = u.t ^ 2 * v.t ^ 2 := by ring
      _ = _ := by rw [hu2, hv2]
  have h2 : (1 + u.x * v.x + u.y * v.y) ^ 2 ≤ (u.t * v.t) ^ 2 := by
    rw [h1]
    nlinarith [sq_nonneg (u.x - v.x), sq_nonneg (u.y - v.y), sq_nonneg (u.x * v.y - u.y * v.x)]
  have h3 : 1 + u.x * v.x + u.y * v.y ≤ u.t * v.t := by
    nlinarith [mul_pos hu.1 hv.1]
  dsimp [mink]; linarith

noncomputable def toDisk (p : Vec3) (hp : isHPoint p) : Disk :=
  ⟨(p.x / (p.t + 1), p.y / (p.t + 1)), by
    have ht : 0 < p.t + 1 := by linarith [hp.1]
    have hsq : p.x ^ 2 + p.y ^ 2 = p.t ^ 2 - 1 := by linarith [hp.2]
    rw [div_pow, div_pow, ← add_div, hsq, div_lt_one (sq_pos_of_pos ht)]
    nlinarith [hp.1]⟩

lemma hyperbolicDistance_toDisk {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    hyperbolicDistance (toDisk u hu) (toDisk v hv) = Real.arcosh (mink u v) := by
  dsimp [hyperbolicDistance, toDisk]
  congr 1
  have hut : u.t + 1 ≠ 0 := by linarith [hu.1]
  have hvt : v.t + 1 ≠ 0 := by linarith [hv.1]
  have h1u : 1 - (u.x / (u.t + 1)) ^ 2 - (u.y / (u.t + 1)) ^ 2 = 2 / (u.t + 1) := by
    field_simp
    nlinarith [hu.2]
  have h1v : 1 - (v.x / (v.t + 1)) ^ 2 - (v.y / (v.t + 1)) ^ 2 = 2 / (v.t + 1) := by
    field_simp
    nlinarith [hv.2]
  rw [h1u, h1v]
  dsimp [mink]
  field_simp
  linear_combination -(v.t + 1) ^ 2 * hu.2 - (u.t + 1) ^ 2 * hv.2

lemma orderSeven_le_dist_iff {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    orderSevenDiameter ≤ hyperbolicDistance (toDisk u hu) (toDisk v hv) ↔ C7 ≤ mink u v := by
  rw [hyperbolicDistance_toDisk hu hv]
  have hmv : 1 ≤ mink u v := mink_ge_one hu hv
  have h0 : 0 ≤ orderSevenDiameter := orderSeven_pos.le
  have ha0 : 0 ≤ Real.arcosh (mink u v) := Real.arcosh_nonneg hmv
  constructor
  · intro h
    have hc : Real.cosh orderSevenDiameter ≤ Real.cosh (Real.arcosh (mink u v)) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg ha0]; exact h)
    rwa [cosh_orderSeven, Real.cosh_arcosh hmv] at hc
  · intro h
    have hc : Real.cosh orderSevenDiameter ≤ Real.cosh (Real.arcosh (mink u v)) := by
      rw [cosh_orderSeven, Real.cosh_arcosh hmv]; exact h
    have ha := Real.cosh_le_cosh.mp hc
    rwa [abs_of_nonneg h0, abs_of_nonneg ha0] at ha

lemma dist_eq_orderSeven_iff {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    hyperbolicDistance (toDisk u hu) (toDisk v hv) = orderSevenDiameter ↔ mink u v = C7 := by
  rw [hyperbolicDistance_toDisk hu hv]
  have hmv : 1 ≤ mink u v := mink_ge_one hu hv
  constructor
  · intro h
    have := congrArg Real.cosh h
    rwa [Real.cosh_arcosh hmv, cosh_orderSeven] at this
  · intro h
    rw [h, ← cosh_orderSeven, Real.arcosh_cosh orderSeven_pos.le]

-- Part 3: 3x3 Lorentz matrices and the (2,3,7) generators R, F
structure Mat3 where
  a00 : ℝ
  a01 : ℝ
  a02 : ℝ
  a10 : ℝ
  a11 : ℝ
  a12 : ℝ
  a20 : ℝ
  a21 : ℝ
  a22 : ℝ

lemma Mat3.ext {A B : Mat3}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01) (h02 : A.a02 = B.a02)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h20 : A.a20 = B.a20) (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp_all

def Mat3.one : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def Mat3.mul (A B : Mat3) : Mat3 :=
  ⟨A.a00*B.a00 + A.a01*B.a10 + A.a02*B.a20,
   A.a00*B.a01 + A.a01*B.a11 + A.a02*B.a21,
   A.a00*B.a02 + A.a01*B.a12 + A.a02*B.a22,
   A.a10*B.a00 + A.a11*B.a10 + A.a12*B.a20,
   A.a10*B.a01 + A.a11*B.a11 + A.a12*B.a21,
   A.a10*B.a02 + A.a11*B.a12 + A.a12*B.a22,
   A.a20*B.a00 + A.a21*B.a10 + A.a22*B.a20,
   A.a20*B.a01 + A.a21*B.a11 + A.a22*B.a21,
   A.a20*B.a02 + A.a21*B.a12 + A.a22*B.a22⟩

def Mat3.apply (A : Mat3) (v : Vec3) : Vec3 :=
  ⟨A.a00*v.x + A.a01*v.y + A.a02*v.t,
   A.a10*v.x + A.a11*v.y + A.a12*v.t,
   A.a20*v.x + A.a21*v.y + A.a22*v.t⟩

def Mat3.invSO (A : Mat3) : Mat3 :=
  ⟨ A.a00,  A.a10, -A.a20,
    A.a01,  A.a11, -A.a21,
   -A.a02, -A.a12,  A.a22⟩

lemma Mat3.mul_assoc (A B C : Mat3) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply Mat3.ext <;> dsimp [Mat3.mul] <;> ring

lemma Mat3.one_mul (A : Mat3) : Mat3.one.mul A = A := by
  apply Mat3.ext <;> dsimp [Mat3.one, Mat3.mul] <;> ring

lemma Mat3.mul_one (A : Mat3) : A.mul Mat3.one = A := by
  apply Mat3.ext <;> dsimp [Mat3.one, Mat3.mul] <;> ring

lemma Mat3.apply_one (v : Vec3) : Mat3.one.apply v = v := by
  apply Vec3.ext <;> dsimp [Mat3.one, Mat3.apply] <;> ring

lemma Mat3.apply_mul (A B : Mat3) (v : Vec3) : (A.mul B).apply v = A.apply (B.apply v) := by
  apply Vec3.ext <;> dsimp [Mat3.mul, Mat3.apply] <;> ring

lemma Mat3.apply_add (A : Mat3) (u v : Vec3) : A.apply (u.add v) = (A.apply u).add (A.apply v) := by
  apply Vec3.ext <;> dsimp [Mat3.apply, Vec3.add] <;> ring

lemma Mat3.apply_neg (A : Mat3) (u : Vec3) : A.apply u.neg = (A.apply u).neg := by
  apply Vec3.ext <;> dsimp [Mat3.apply, Vec3.neg] <;> ring

lemma Mat3.apply_smul (A : Mat3) (r : ℝ) (u : Vec3) : A.apply (u.smul r) = (A.apply u).smul r := by
  apply Vec3.ext <;> dsimp [Mat3.apply, Vec3.smul] <;> ring

lemma Mat3.mink_apply_adj (A : Mat3) (u v : Vec3) : mink (A.apply u) v = mink u (A.invSO.apply v) := by
  dsimp [mink, Mat3.apply, Mat3.invSO]; ring

structure Iso where
  mat : Mat3
  mul_inv : mat.mul mat.invSO = Mat3.one
  inv_mul : mat.invSO.mul mat = Mat3.one
  a22_pos : 0 < mat.a22

lemma Iso.ext {g h : Iso} (hm : g.mat = h.mat) : g = h := by
  cases g; cases h; simp_all

def Iso.one : Iso := ⟨Mat3.one,
  by apply Mat3.ext <;> dsimp [Mat3.one, Mat3.mul, Mat3.invSO] <;> ring,
  by apply Mat3.ext <;> dsimp [Mat3.one, Mat3.mul, Mat3.invSO] <;> ring,
  by dsimp [Mat3.one]; norm_num⟩

def Iso.inv (g : Iso) : Iso :=
  ⟨g.mat.invSO,
   by
     have h : g.mat.invSO.invSO = g.mat := by apply Mat3.ext <;> dsimp [Mat3.invSO] <;> ring
     rw [h]; exact g.inv_mul,
   by
     have h : g.mat.invSO.invSO = g.mat := by apply Mat3.ext <;> dsimp [Mat3.invSO] <;> ring
     rw [h]; exact g.mul_inv,
   g.a22_pos⟩

lemma Iso.mink_apply (g : Iso) (u v : Vec3) :
    mink (g.mat.apply u) (g.mat.apply v) = mink u v := by
  rw [Mat3.mink_apply_adj, ← Mat3.apply_mul, g.inv_mul, Mat3.apply_one]

def O3 : Vec3 := ⟨0, 0, 1⟩

lemma isHPoint_O3 : isHPoint O3 := by
  dsimp [isHPoint, O3]; norm_num

lemma Iso.isHPoint_apply (g : Iso) {p : Vec3} (hp : isHPoint p) : isHPoint (g.mat.apply p) := by
  have hq : (g.mat.apply p).t ^ 2 - (g.mat.apply p).x ^ 2 - (g.mat.apply p).y ^ 2 = 1 := by
    rw [← mink_self, g.mink_apply, mink_self]; exact hp.2
  have hinvO : isHPoint (g.inv.mat.apply O3) := by
    refine ⟨?_, ?_⟩
    · dsimp [Iso.inv, Mat3.apply, Mat3.invSO, O3]
      linarith [g.a22_pos]
    · rw [← mink_self, g.inv.mink_apply, mink_self]
      dsimp [O3]; norm_num
  have ht : 1 ≤ (g.mat.apply p).t := by
    have h1 : mink O3 (g.mat.apply p) = (g.mat.apply p).t := by dsimp [mink, O3]; ring
    rw [← h1, mink_comm, Mat3.mink_apply_adj, mink_comm]
    exact mink_ge_one hinvO hp
  exact ⟨by linarith, hq⟩

def Iso.mul (g h : Iso) : Iso :=
  ⟨g.mat.mul h.mat,
   by
     have hinv : (g.mat.mul h.mat).invSO = h.mat.invSO.mul g.mat.invSO := by
       apply Mat3.ext <;> dsimp [Mat3.mul, Mat3.invSO] <;> ring
     rw [hinv, Mat3.mul_assoc, ← Mat3.mul_assoc h.mat, h.mul_inv, Mat3.one_mul, g.mul_inv],
   by
     have hinv : (g.mat.mul h.mat).invSO = h.mat.invSO.mul g.mat.invSO := by
       apply Mat3.ext <;> dsimp [Mat3.mul, Mat3.invSO] <;> ring
     rw [hinv, Mat3.mul_assoc, ← Mat3.mul_assoc g.mat.invSO, g.inv_mul, Mat3.one_mul, h.inv_mul],
   by
     have hp := g.isHPoint_apply (h.isHPoint_apply isHPoint_O3)
     have ht : (g.mat.apply (h.mat.apply O3)).t = (g.mat.mul h.mat).a22 := by
       rw [← Mat3.apply_mul]; dsimp [Mat3.apply, O3]; ring
     linarith [hp.1]⟩

lemma Iso.mul_assoc (a b c : Iso) : (a.mul b).mul c = a.mul (b.mul c) :=
  Iso.ext (Mat3.mul_assoc _ _ _)
lemma Iso.one_mul (a : Iso) : Iso.one.mul a = a :=
  Iso.ext (Mat3.one_mul _)
lemma Iso.mul_one (a : Iso) : a.mul Iso.one = a :=
  Iso.ext (Mat3.mul_one _)
lemma Iso.mul_inv_self (a : Iso) : a.mul a.inv = Iso.one :=
  Iso.ext a.mul_inv
lemma Iso.inv_mul_self (a : Iso) : a.inv.mul a = Iso.one :=
  Iso.ext a.inv_mul
lemma Iso.inv_mul_eq (a b : Iso) : (a.mul b).inv = b.inv.mul a.inv := by
  apply Iso.ext; apply Mat3.ext <;> dsimp [Iso.inv, Iso.mul, Mat3.mul, Mat3.invSO] <;> ring
lemma Iso.inv_inv (a : Iso) : a.inv.inv = a := by
  apply Iso.ext; apply Mat3.ext <;> dsimp [Iso.inv, Mat3.invSO] <;> ring

lemma Iso.apply_mul (g h : Iso) (v : Vec3) : (g.mul h).mat.apply v = g.mat.apply (h.mat.apply v) :=
  Mat3.apply_mul g.mat h.mat v

lemma Iso.apply_inv_apply (g : Iso) (v : Vec3) : g.mat.apply (g.inv.mat.apply v) = v := by
  rw [← Iso.apply_mul, Iso.mul_inv_self]; exact Mat3.apply_one v

-- Rotation by angle theta
noncomputable def rotMat (θ : ℝ) : Mat3 :=
  ⟨Real.cos θ, -Real.sin θ, 0,
   Real.sin θ,  Real.cos θ, 0,
   0,           0,          1⟩

noncomputable def rotIso (θ : ℝ) : Iso :=
  ⟨rotMat θ,
   by apply Mat3.ext <;> dsimp [rotMat, Mat3.mul, Mat3.invSO, Mat3.one] <;>
      ring_nf <;> linarith [Real.sin_sq_add_cos_sq θ],
   by apply Mat3.ext <;> dsimp [rotMat, Mat3.mul, Mat3.invSO, Mat3.one] <;>
      ring_nf <;> linarith [Real.sin_sq_add_cos_sq θ],
   by dsimp [rotMat]; norm_num⟩

lemma rotIso_zero : rotIso 0 = Iso.one := by
  apply Iso.ext; apply Mat3.ext <;> dsimp [rotIso, rotMat, Iso.one, Mat3.one] <;> simp

lemma rotIso_add (θ φ : ℝ) : (rotIso θ).mul (rotIso φ) = rotIso (θ + φ) := by
  apply Iso.ext; apply Mat3.ext <;> dsimp [Iso.mul, rotIso, rotMat, Mat3.mul] <;>
  (try simp only [Real.cos_add, Real.sin_add]) <;> ring

noncomputable def R7 : Iso := rotIso (2 * Real.pi / 7)

noncomputable def Rpow (k : ℕ) : Iso := rotIso (k * (2 * Real.pi / 7))

lemma Rpow_zero : Rpow 0 = Iso.one := by
  dsimp [Rpow]; simp [rotIso_zero]

lemma Rpow_one : Rpow 1 = R7 := by
  dsimp [Rpow, R7]; simp

lemma Rpow_add (m n : ℕ) : (Rpow m).mul (Rpow n) = Rpow (m + n) := by
  dsimp [Rpow]
  rw [rotIso_add]
  congr 1; push_cast; ring

lemma Rpow_seven : Rpow 7 = Iso.one := by
  apply Iso.ext; apply Mat3.ext <;> dsimp [Rpow, rotIso, rotMat, Iso.one, Mat3.one] <;>
  (try rw [show (7 : ℝ) * (2 * Real.pi / 7) = 2 * Real.pi by ring]) <;>
  simp [Real.cos_two_pi, Real.sin_two_pi]

lemma Rpow_mod (k : ℕ) : Rpow (k % 7) = Rpow k := by
  conv_rhs => rw [← Nat.div_add_mod k 7]
  rw [← Rpow_add]
  have h7 : ∀ q : ℕ, Rpow (7 * q) = Iso.one := by
    intro q
    induction q with
    | zero => exact Rpow_zero
    | succ q ih =>
      rw [show 7 * (q + 1) = 7 * q + 7 by ring, ← Rpow_add, ih, Rpow_seven, Iso.one_mul]
  rw [h7, Iso.one_mul]

lemma Rpow_inv_eq (k : ℕ) (hk : k ≤ 7) : (Rpow k).inv = Rpow (7 - k) := by
  have h : (Rpow k).mul (Rpow (7 - k)) = Iso.one := by
    rw [Rpow_add, Nat.add_sub_cancel' hk, Rpow_seven]
  calc (Rpow k).inv = (Rpow k).inv.mul Iso.one := (Iso.mul_one _).symm
    _ = (Rpow k).inv.mul ((Rpow k).mul (Rpow (7 - k))) := by rw [h]
    _ = ((Rpow k).inv.mul (Rpow k)).mul (Rpow (7 - k)) := (Iso.mul_assoc _ _ _).symm
    _ = Iso.one.mul (Rpow (7 - k)) := by rw [Iso.inv_mul_self]
    _ = Rpow (7 - k) := Iso.one_mul _

lemma Rpow_apply_O3 (k : ℕ) : (Rpow k).mat.apply O3 = O3 := by
  apply Vec3.ext <;> dsimp [Rpow, rotIso, rotMat, Mat3.apply, O3] <;> ring

noncomputable def F7 : Iso :=
  ⟨⟨-C7, 0, S7, 0, -1, 0, -S7, 0, C7⟩,
   by apply Mat3.ext <;> dsimp [Mat3.mul, Mat3.invSO, Mat3.one] <;>
      ring_nf <;> linarith [S7_sq],
   by apply Mat3.ext <;> dsimp [Mat3.mul, Mat3.invSO, Mat3.one] <;>
      ring_nf <;> linarith [S7_sq],
   by linarith [C7_gt_one]⟩

lemma F7_sq : F7.mul F7 = Iso.one := by
  apply Iso.ext; apply Mat3.ext <;> dsimp [Iso.mul, F7, Iso.one, Mat3.mul, Mat3.one] <;>
  ring_nf <;> linarith [S7_sq]

lemma F7_inv : F7.inv = F7 := by
  apply Iso.ext; apply Mat3.ext <;> dsimp [Iso.inv, F7, Mat3.invSO] <;> ring

lemma cos_12pi7 : Real.cos (6 * (2 * Real.pi / 7)) = 2 * c7 ^ 2 - 1 := by
  rw [show 6 * (2 * Real.pi / 7) = 2 * Real.pi - 2 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  exact a7_eq

lemma sin_12pi7 : Real.sin (6 * (2 * Real.pi / 7)) = -(2 * s7 * c7) := by
  rw [show 6 * (2 * Real.pi / 7) = 2 * Real.pi - 2 * Real.pi / 7 by ring, Real.sin_two_pi_sub]
  rw [show Real.sin (2 * Real.pi / 7) = 2 * s7 * c7 from b7_eq]

lemma R7_F7_rel : (R7.mul F7).mul (R7.mul F7) = F7.mul (Rpow 6) := by
  apply Iso.ext; apply Mat3.ext <;>
  dsimp [Iso.mul, R7, Rpow, rotIso, rotMat, F7, Mat3.mul] <;>
  (try simp only [cos_12pi7, sin_12pi7]) <;>
  (try rw [show Real.cos (2 * Real.pi / 7) = 2 * c7 ^ 2 - 1 from a7_eq]) <;>
  (try rw [show Real.sin (2 * Real.pi / 7) = 2 * s7 * c7 from b7_eq]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5, c7_p6, c7_p7, c7_p8]) <;>
  ring_nf <;> (try simp only [c7_p3, c7_p4]) <;> ring

-- Derived group relations
lemma F7_Rpow1_F7 : (F7.mul (Rpow 1)).mul F7 = (Rpow 6).mul (F7.mul (Rpow 6)) := by
  have h1 := congrArg (fun x => (Rpow 6).mul x) R7_F7_rel
  rw [← Rpow_one] at h1
  have h61 : (Rpow 6).mul (Rpow 1) = Iso.one := by rw [Rpow_add]; exact Rpow_seven
  rw [← Iso.mul_assoc, ← Iso.mul_assoc, ← Iso.mul_assoc, h61, Iso.one_mul] at h1
  exact h1

lemma F7_Rpow6_F7 : (F7.mul (Rpow 6)).mul F7 = (Rpow 1).mul (F7.mul (Rpow 1)) := by
  have h := congrArg Iso.inv F7_Rpow1_F7
  simp only [Iso.inv_mul_eq, F7_inv, Rpow_inv_eq 1 (by omega), Rpow_inv_eq 6 (by omega)] at h
  simpa [Iso.mul_assoc] using h

lemma F7_Rpow5_F7 :
    (F7.mul (Rpow 5)).mul F7 = (Rpow 1).mul ((F7.mul (Rpow 2)).mul (F7.mul (Rpow 1))) := by
  have h5 : Rpow 5 = (Rpow 6).mul (Rpow 6) := by
    rw [Rpow_add, ← Rpow_mod 12]
  calc (F7.mul (Rpow 5)).mul F7
      = (F7.mul ((Rpow 6).mul (Rpow 6))).mul F7 := by rw [h5]
    _ = ((F7.mul (Rpow 6)).mul Iso.one).mul ((Rpow 6).mul F7) := by
        simp only [Iso.mul_one, Iso.mul_assoc]
    _ = ((F7.mul (Rpow 6)).mul (F7.mul F7)).mul ((Rpow 6).mul F7) := by rw [F7_sq]
    _ = ((F7.mul (Rpow 6)).mul F7).mul ((F7.mul (Rpow 6)).mul F7) := by
        simp only [Iso.mul_assoc]
    _ = ((Rpow 1).mul (F7.mul (Rpow 1))).mul ((Rpow 1).mul (F7.mul (Rpow 1))) := by
        rw [F7_Rpow6_F7]
    _ = (Rpow 1).mul ((F7.mul ((Rpow 1).mul (Rpow 1))).mul (F7.mul (Rpow 1))) := by
        simp only [Iso.mul_assoc]
    _ = (Rpow 1).mul ((F7.mul (Rpow 2)).mul (F7.mul (Rpow 1))) := by
        rw [Rpow_add]

-- Explicit reduced forms for Rpow 2..5
lemma cos_4pi7 : Real.cos (2 * (2 * Real.pi / 7)) = 1 / 2 + c7 - 2 * c7 ^ 2 := by
  have h43 : Real.cos (4 * (Real.pi / 7)) = -Real.cos (3 * (Real.pi / 7)) := by
    rw [show 4 * (Real.pi / 7) = Real.pi - 3 * (Real.pi / 7) by ring, Real.cos_pi_sub]
  rw [show 2 * (2 * Real.pi / 7) = 4 * (Real.pi / 7) by ring, h43, Real.cos_three_mul]
  change -(4 * c7 ^ 3 - 3 * c7) = _
  linear_combination -(1 / 2 : ℝ) * c7_cubic

lemma sin_4pi7 : Real.sin (2 * (2 * Real.pi / 7)) = s7 * (4 * c7 ^ 2 - 1) := by
  have h43 : Real.sin (4 * (Real.pi / 7)) = Real.sin (3 * (Real.pi / 7)) := by
    rw [show 4 * (Real.pi / 7) = Real.pi - 3 * (Real.pi / 7) by ring, Real.sin_pi_sub]
  rw [show 2 * (2 * Real.pi / 7) = 4 * (Real.pi / 7) by ring, h43, Real.sin_three_mul]
  change 3 * s7 - 4 * s7 ^ 3 = _
  linear_combination -4 * s7 * s7_sq

lemma cos_6pi7 : Real.cos (3 * (2 * Real.pi / 7)) = -c7 := by
  rw [show 3 * (2 * Real.pi / 7) = Real.pi - Real.pi / 7 by ring, Real.cos_pi_sub]; rfl

lemma sin_6pi7 : Real.sin (3 * (2 * Real.pi / 7)) = s7 := by
  rw [show 3 * (2 * Real.pi / 7) = Real.pi - Real.pi / 7 by ring, Real.sin_pi_sub]; rfl

lemma cos_8pi7 : Real.cos (4 * (2 * Real.pi / 7)) = -c7 := by
  rw [show 4 * (2 * Real.pi / 7) = Real.pi / 7 + Real.pi by ring, Real.cos_add_pi]; rfl

lemma sin_8pi7 : Real.sin (4 * (2 * Real.pi / 7)) = -s7 := by
  rw [show 4 * (2 * Real.pi / 7) = Real.pi / 7 + Real.pi by ring, Real.sin_add_pi]; rfl

lemma cos_10pi7 : Real.cos (5 * (2 * Real.pi / 7)) = 1 / 2 + c7 - 2 * c7 ^ 2 := by
  rw [show 5 * (2 * Real.pi / 7) = 2 * Real.pi - 2 * (2 * Real.pi / 7) by ring, Real.cos_two_pi_sub]
  exact cos_4pi7

lemma sin_10pi7 : Real.sin (5 * (2 * Real.pi / 7)) = -(s7 * (4 * c7 ^ 2 - 1)) := by
  rw [show 5 * (2 * Real.pi / 7) = 2 * Real.pi - 2 * (2 * Real.pi / 7) by ring, Real.sin_two_pi_sub]
  rw [sin_4pi7]

-- Children step matrices M3, M4, M5
noncomputable def M3 : Iso := (Rpow 3).mul F7
noncomputable def M4 : Iso := (Rpow 4).mul F7
noncomputable def M5 : Iso := (Rpow 5).mul F7

-- Cones KB and KA
noncomputable def v0 : Vec3 := ⟨S7, 0, C7⟩
noncomputable def bis0 : Vec3 := ⟨S7, 0, C7 - 1⟩
noncomputable def w3 : Vec3 := ⟨C7 - 1, 4 * C7 * s7, S7⟩
noncomputable def w4 : Vec3 := ⟨C7 - 1, -(4 * C7 * s7), S7⟩
noncomputable def w54 : Vec3 := ⟨C7 + 1, (C7 - 1 - 4 * c7) * s7, S7⟩

def KB (p : Vec3) : Prop :=
  isHPoint p ∧ C7 - 1 ≤ mink p bis0 ∧ S7 ≤ mink p w3 ∧ S7 ≤ mink p w54

def KA (p : Vec3) : Prop :=
  isHPoint p ∧ C7 - 1 ≤ mink p bis0 ∧ S7 ≤ mink p w3 ∧ S7 ≤ mink p w4

lemma KB_O3 : KB O3 := by
  refine ⟨isHPoint_O3, ?_, ?_, ?_⟩ <;> dsimp [mink, O3, bis0, w3, w54] <;> linarith

lemma KA_O3 : KA O3 := by
  refine ⟨isHPoint_O3, ?_, ?_, ?_⟩ <;> dsimp [mink, O3, bis0, w3, w4] <;> linarith

lemma mink_v0_of_bis0 {p : Vec3} (hp : isHPoint p) (hb : C7 - 1 ≤ mink p bis0) :
    C7 ≤ mink p v0 := by
  have ht : 1 ≤ p.t := isHPoint_t_ge_one hp
  dsimp [mink, v0, bis0] at hb ⊢
  linarith

lemma F7_apply_O3 : F7.mat.apply O3 = v0 := by
  apply Vec3.ext <;> dsimp [F7, Mat3.apply, O3, v0] <;> ring

lemma mink_O3_Rpow_F7 (k : ℕ) : mink O3 (((Rpow k).mul F7).mat.apply O3) = C7 := by
  have hinv := Rpow_inv_eq (k % 7) (by omega)
  rw [Iso.apply_mul, F7_apply_O3, mink_comm, Mat3.mink_apply_adj,
      show (Rpow k).mat.invSO = (Rpow k).inv.mat from rfl,
      ← Rpow_mod k, hinv, Rpow_apply_O3]
  dsimp [mink, v0, O3]; ring

-- Part 4: Exact vector identities for cone inclusions and disjointness
lemma M3_apply_w3 : M3.mat.apply w3 = w3 := by
  apply Vec3.ext <;>
  dsimp [M3, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, w3] <;>
  (try simp only [cos_6pi7, sin_6pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M4_apply_w4 : M4.mat.apply w4 = w4 := by
  apply Vec3.ext <;>
  dsimp [M4, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, w4] <;>
  (try simp only [cos_8pi7, sin_8pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M5_apply_w4 : M5.mat.apply w4 = w54 := by
  apply Vec3.ext <;>
  dsimp [M5, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, w4, w54] <;>
  (try simp only [cos_10pi7, sin_10pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5, c7_p6]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M3_w54_eq_neg_M4_w3 : M3.mat.apply w54 = (M4.mat.apply w3).neg := by
  apply Vec3.ext <;>
  dsimp [M3, M4, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, Vec3.neg, w54, w3] <;>
  (try simp only [cos_6pi7, sin_6pi7, cos_8pi7, sin_8pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M4_w54_eq_neg_M5_w3 : M4.mat.apply w54 = (M5.mat.apply w3).neg := by
  apply Vec3.ext <;>
  dsimp [M4, M5, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, Vec3.neg, w54, w3] <;>
  (try simp only [cos_8pi7, sin_8pi7, cos_10pi7, sin_10pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5, c7_p6]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma F7_w54_eq_neg_R7F7_w3 : F7.mat.apply w54 = ((R7.mul F7).mat.apply w3).neg := by
  apply Vec3.ext <;>
  dsimp [R7, Iso.mul, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, Vec3.neg, w54, w3] <;>
  (try rw [show Real.cos (2 * Real.pi / 7) = 2 * c7 ^ 2 - 1 from a7_eq]) <;>
  (try rw [show Real.sin (2 * Real.pi / 7) = 2 * s7 * c7 from b7_eq]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5, c7_p6]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M3i_bis0_eq : M3.inv.mat.apply bis0 =
    (O3.smul (1 - 4 * c7 + 4 * c7 ^ 2)).add
      ((w3.smul ((1 - 3 / 2 * c7 + c7 ^ 2) * S7)).add
        (w54.smul ((-3 / 4 - 2 * c7 + 4 * c7 ^ 2) * S7))) := by
  apply Vec3.ext <;>
  dsimp [M3, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, O3, bis0, w3, w54] <;>
  (try simp only [cos_6pi7, sin_6pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, c7_p3, c7_p4]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M3i_w54_eq : M3.inv.mat.apply w54 =
    (O3.smul ((1 + 4 * c7 - 4 * c7 ^ 2) * S7)).add
      (w3.add (w54.smul (-1 + 4 * c7 ^ 2))) := by
  apply Vec3.ext <;>
  dsimp [M3, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, O3, w3, w54] <;>
  (try simp only [cos_6pi7, sin_6pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M4i_bis0_eq : M4.inv.mat.apply bis0 =
    O3.add ((w3.smul ((1 - c7 ^ 2) * S7)).add
      (w54.smul ((-1 / 2 + 1 / 2 * c7 + c7 ^ 2) * S7))) := by
  apply Vec3.ext <;>
  dsimp [M4, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, O3, bis0, w3, w54] <;>
  (try simp only [cos_8pi7, sin_8pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, c7_p3, c7_p4]) <;>
  (ring_nf; try simp only [c7_p3]; ring)

lemma M4i_w3_eq : M4.inv.mat.apply w3 =
    (O3.smul ((-3 + 4 * c7) * S7)).add
      ((w3.smul (-2 * c7 + 4 * c7 ^ 2)).add
        (w54.smul (-2 * c7 + 4 * c7 ^ 2))) := by
  apply Vec3.ext <;>
  dsimp [M4, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, O3, w3, w54] <;>
  (try simp only [cos_8pi7, sin_8pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M4i_w54_eq : M4.inv.mat.apply w54 =
    (O3.smul ((-3 - 2 * c7 + 8 * c7 ^ 2) * S7)).add (w54.smul (2 * c7)) := by
  apply Vec3.ext <;>
  dsimp [M4, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, O3, w54] <;>
  (try simp only [cos_8pi7, sin_8pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M3i_w4_eq : M3.inv.mat.apply w4 =
    (O3.smul ((-3 - 2 * c7 + 8 * c7 ^ 2) * S7)).add (w54.smul (2 * c7)) := by
  apply Vec3.ext <;>
  dsimp [M3, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, O3, w4, w54] <;>
  (try simp only [cos_6pi7, sin_6pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M5i_bis0_eq : M5.inv.mat.apply bis0 =
    (bis0.smul (-1 + 2 * c7 ^ 2)).add
      ((w3.smul ((-3 / 4 * c7 + c7 ^ 2) * S7)).add
        (w4.smul ((1 / 4 + 1 / 4 * c7) * S7))) := by
  apply Vec3.ext <;>
  dsimp [M5, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, bis0, w3, w4] <;>
  (try simp only [cos_10pi7, sin_10pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, c7_p3, c7_p4]) <;>
  (ring_nf; try simp only [c7_p4]; ring)

lemma M5i_w3_eq : M5.inv.mat.apply w3 =
    (bis0.smul ((-1 / 2 + 4 * c7 ^ 2) * S7)).add
      ((w3.smul (1 / 2 + c7)).add (w4.smul (1 / 2 + c7))) := by
  apply Vec3.ext <;>
  dsimp [M5, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, bis0, w3, w4] <;>
  (try simp only [cos_10pi7, sin_10pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5, c7_p6]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma M4i_bis0_A_eq : M4.inv.mat.apply bis0 =
    (bis0.smul (-1 + c7 + 2 * c7 ^ 2)).add
      ((w3.smul ((5 / 8 - 1 / 4 * c7) * S7)).add
        (w4.smul ((-1 / 8 + 3 / 4 * c7) * S7))) := by
  apply Vec3.ext <;>
  dsimp [M4, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, bis0, w3, w4] <;>
  (try simp only [cos_8pi7, sin_8pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, c7_p3, c7_p4]) <;>
  (ring_nf; try simp only [c7_p3]; ring)

lemma M4i_w3_A_eq : M4.inv.mat.apply w3 =
    (bis0.smul ((1 + c7) * S7)).add
      ((w3.smul (-1 + c7 + 2 * c7 ^ 2)).add
        (w4.smul (-c7 + 2 * c7 ^ 2))) := by
  apply Vec3.ext <;>
  dsimp [M4, Iso.inv, Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.invSO, Mat3.apply,
         Vec3.add, Vec3.smul, bis0, w3, w4] <;>
  (try simp only [cos_8pi7, sin_8pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma root_sep_2 : (F7.mat.apply w54).neg =
    (O3.smul ((4 - 4 * c7 ^ 2) * S7)).add
      ((((Rpow 2).mul F7).mat.apply w3).smul (-2 + 4 * c7 ^ 2) |>.add
        (((Rpow 2).mul F7).mat.apply w54)) := by
  apply Vec3.ext <;>
  dsimp [Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, Vec3.add, Vec3.neg, Vec3.smul,
         O3, w3, w54] <;>
  (try simp only [cos_4pi7, sin_4pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5, c7_p6, c7_p7, c7_p8]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

lemma root_sep_3 : (F7.mat.apply w54).neg =
    (O3.smul ((-3 - 2 * c7 + 8 * c7 ^ 2) * S7)).add
      ((((Rpow 3).mul F7).mat.apply w3).smul (2 + 2 * c7 - 4 * c7 ^ 2) |>.add
        ((((Rpow 3).mul F7).mat.apply w54).smul (-2 + 4 * c7 ^ 2))) := by
  apply Vec3.ext <;>
  dsimp [Iso.mul, Rpow, rotIso, rotMat, F7, Mat3.mul, Mat3.apply, Vec3.add, Vec3.neg, Vec3.smul,
         O3, w3, w54] <;>
  (try simp only [cos_6pi7, sin_6pi7]) <;>
  (try rw [C7_eq_poly]) <;> ring_nf <;>
  (try simp only [S7_sq_poly, s7_sq, c7_p3, c7_p4, c7_p5, c7_p6]) <;>
  (ring_nf; try simp only [c7_p3, c7_p4]; ring)

-- Cone inclusions
lemma KB_M3 {p : Vec3} (hp : KB p) : KB (M3.mat.apply p) := by
  rcases hp with ⟨hH, _, hw3, hw54⟩
  have ht : 1 ≤ p.t := isHPoint_t_ge_one hH
  have hO : mink p O3 = p.t := by dsimp [mink, O3]; ring
  have hc := c7_bounds
  have hS := S7_pos
  refine ⟨M3.isHPoint_apply hH, ?_, ?_, ?_⟩
  · rw [Mat3.mink_apply_adj, show M3.mat.invSO = M3.inv.mat from rfl, M3i_bis0_eq]
    simp only [mink_add_right, mink_smul_right, hO]
    have h1 : 0 ≤ 1 - 4 * c7 + 4 * c7 ^ 2 := by nlinarith
    have h2 : 0 ≤ (1 - 3 / 2 * c7 + c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    have h3 : 0 ≤ (-3 / 4 - 2 * c7 + 4 * c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    have hstep : (1 - 4 * c7 + 4 * c7 ^ 2) * 1 + (((1 - 3 / 2 * c7 + c7 ^ 2) * S7) * S7 +
        ((-3 / 4 - 2 * c7 + 4 * c7 ^ 2) * S7) * S7) ≤
        (1 - 4 * c7 + 4 * c7 ^ 2) * p.t + (((1 - 3 / 2 * c7 + c7 ^ 2) * S7) * mink p w3 +
        ((-3 / 4 - 2 * c7 + 4 * c7 ^ 2) * S7) * mink p w54) := by nlinarith
    have hsq : ((1 - 3 / 2 * c7 + c7 ^ 2) * S7) * S7 + ((-3 / 4 - 2 * c7 + 4 * c7 ^ 2) * S7) * S7 =
        (1 / 4 - 7 / 2 * c7 + 5 * c7 ^ 2) * S7 ^ 2 := by ring
    have hC1 : C7 - 1 ≤ 1 := by rw [C7_eq_poly]; nlinarith [c7_lt_91]
    have hS2 : 3 / 2 ≤ S7 ^ 2 := by rw [S7_sq_poly]; nlinarith
    have hq : 1 ≤ 1 / 4 - 7 / 2 * c7 + 5 * c7 ^ 2 := by nlinarith
    have hprod : 3 / 2 ≤ (1 / 4 - 7 / 2 * c7 + 5 * c7 ^ 2) * S7 ^ 2 := by nlinarith
    linarith
  · rw [Mat3.mink_apply_adj, show M3.mat.invSO = M3.inv.mat from rfl,
        show M3.inv.mat.apply w3 = w3 from by
          have := congrArg M3.inv.mat.apply M3_apply_w3
          rw [← Mat3.apply_mul, show M3.inv.mat.mul M3.mat = Mat3.one from M3.inv_mul,
              Mat3.apply_one] at this
          exact this.symm]
    exact hw3
  · rw [Mat3.mink_apply_adj, show M3.mat.invSO = M3.inv.mat from rfl, M3i_w54_eq]
    simp only [mink_add_right, mink_smul_right, hO]
    have h1 : 0 ≤ (1 + 4 * c7 - 4 * c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    have h2 : 0 ≤ -1 + 4 * c7 ^ 2 := by nlinarith
    nlinarith

lemma KB_M4 {p : Vec3} (hp : KB p) : KB (M4.mat.apply p) := by
  rcases hp with ⟨hH, _, hw3, hw54⟩
  have ht : 1 ≤ p.t := isHPoint_t_ge_one hH
  have hO : mink p O3 = p.t := by dsimp [mink, O3]; ring
  have hc := c7_bounds
  have hS := S7_pos
  refine ⟨M4.isHPoint_apply hH, ?_, ?_, ?_⟩
  · rw [Mat3.mink_apply_adj, show M4.mat.invSO = M4.inv.mat from rfl, M4i_bis0_eq]
    simp only [mink_add_right, mink_smul_right, hO]
    have h1 : 0 ≤ (1 - c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    have h2 : 0 ≤ (-1 / 2 + 1 / 2 * c7 + c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    have hC1 : C7 - 1 ≤ 1 := by rw [C7_eq_poly]; nlinarith [c7_lt_91]
    nlinarith
  · rw [Mat3.mink_apply_adj, show M4.mat.invSO = M4.inv.mat from rfl, M4i_w3_eq]
    simp only [mink_add_right, mink_smul_right, hO]
    have h1 : 0 ≤ (-3 + 4 * c7) * S7 := mul_nonneg (by nlinarith) hS.le
    have h2 : 1 / 2 ≤ -2 * c7 + 4 * c7 ^ 2 := by nlinarith
    nlinarith
  · rw [Mat3.mink_apply_adj, show M4.mat.invSO = M4.inv.mat from rfl, M4i_w54_eq]
    simp only [mink_add_right, mink_smul_right, hO]
    have h1 : 0 ≤ (-3 - 2 * c7 + 8 * c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    nlinarith

lemma KB_M5 {p : Vec3} (hp : KA p) : KB (M5.mat.apply p) := by
  rcases hp with ⟨hH, hbis, hw3, hw4⟩
  have hc := c7_bounds
  have hS := S7_pos
  have hC1 : 0 < C7 - 1 := by linarith [C7_gt_one]
  refine ⟨M5.isHPoint_apply hH, ?_, ?_, ?_⟩
  · rw [Mat3.mink_apply_adj, show M5.mat.invSO = M5.inv.mat from rfl, M5i_bis0_eq]
    simp only [mink_add_right, mink_smul_right]
    have h1 : 0 ≤ -1 + 2 * c7 ^ 2 := by nlinarith
    have h2 : 0 ≤ (-3 / 4 * c7 + c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    have h3 : 0 ≤ (1 / 4 + 1 / 4 * c7) * S7 := mul_nonneg (by nlinarith) hS.le
    have hstep : (-1 + 2 * c7 ^ 2) * (C7 - 1) + (((-3 / 4 * c7 + c7 ^ 2) * S7) * S7 +
        ((1 / 4 + 1 / 4 * c7) * S7) * S7) ≤
        (-1 + 2 * c7 ^ 2) * mink p bis0 + (((-3 / 4 * c7 + c7 ^ 2) * S7) * mink p w3 +
        ((1 / 4 + 1 / 4 * c7) * S7) * mink p w4) := by nlinarith
    have hsq : ((-3 / 4 * c7 + c7 ^ 2) * S7) * S7 + ((1 / 4 + 1 / 4 * c7) * S7) * S7 =
        (1 / 4 - 1 / 2 * c7 + c7 ^ 2) * S7 ^ 2 := by ring
    have hS2 : 3 / 2 ≤ S7 ^ 2 := by rw [S7_sq_poly]; nlinarith
    have hq : 1 / 2 ≤ 1 / 4 - 1 / 2 * c7 + c7 ^ 2 := by nlinarith
    have hprod : 3 / 4 ≤ (1 / 4 - 1 / 2 * c7 + c7 ^ 2) * S7 ^ 2 := by nlinarith
    have hC1_ub : C7 - 1 ≤ 3 / 2 := by rw [C7_eq_poly]; nlinarith [c7_lt_91]
    have h1' : 1 / 2 ≤ -1 + 2 * c7 ^ 2 := by nlinarith
    have hterm1 : 1 / 2 * (C7 - 1) ≤ (-1 + 2 * c7 ^ 2) * (C7 - 1) := mul_le_mul_of_nonneg_right h1' hC1.le
    linarith
  · rw [Mat3.mink_apply_adj, show M5.mat.invSO = M5.inv.mat from rfl, M5i_w3_eq]
    simp only [mink_add_right, mink_smul_right]
    have h1 : 0 ≤ (-1 / 2 + 4 * c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
    nlinarith
  · rw [Mat3.mink_apply_adj, show M5.mat.invSO = M5.inv.mat from rfl,
        show M5.inv.mat.apply w54 = w4 from by
          have := congrArg M5.inv.mat.apply M5_apply_w4
          rw [← Mat3.apply_mul, show M5.inv.mat.mul M5.mat = Mat3.one from M5.inv_mul,
              Mat3.apply_one] at this
          exact this.symm]
    exact hw4

lemma KA_M3 {p : Vec3} (hp : KB p) : KA (M3.mat.apply p) := by
  have hB := KB_M3 hp
  rcases hp with ⟨hH, _, _, hw54⟩
  have ht : 1 ≤ p.t := isHPoint_t_ge_one hH
  have hO : mink p O3 = p.t := by dsimp [mink, O3]; ring
  have hc := c7_bounds
  have hS := S7_pos
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [Mat3.mink_apply_adj, show M3.mat.invSO = M3.inv.mat from rfl, M3i_w4_eq]
  simp only [mink_add_right, mink_smul_right, hO]
  have h1 : 0 ≤ (-3 - 2 * c7 + 8 * c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
  nlinarith

lemma KA_M4 {p : Vec3} (hp : KA p) : KA (M4.mat.apply p) := by
  rcases hp with ⟨hH, hbis, hw3, hw4⟩
  have hc := c7_bounds
  have hS := S7_pos
  have hC1 : 0 < C7 - 1 := by linarith [C7_gt_one]
  refine ⟨M4.isHPoint_apply hH, ?_, ?_, ?_⟩
  · rw [Mat3.mink_apply_adj, show M4.mat.invSO = M4.inv.mat from rfl, M4i_bis0_A_eq]
    simp only [mink_add_right, mink_smul_right]
    have h1 : 1 ≤ -1 + c7 + 2 * c7 ^ 2 := by nlinarith
    have h2 : 0 ≤ (5 / 8 - 1 / 4 * c7) * S7 := mul_nonneg (by nlinarith) hS.le
    have h3 : 0 ≤ (-1 / 8 + 3 / 4 * c7) * S7 := mul_nonneg (by nlinarith) hS.le
    nlinarith
  · rw [Mat3.mink_apply_adj, show M4.mat.invSO = M4.inv.mat from rfl, M4i_w3_A_eq]
    simp only [mink_add_right, mink_smul_right]
    have h1 : 0 ≤ (1 + c7) * S7 := mul_nonneg (by nlinarith) hS.le
    have h2 : 1 ≤ -1 + c7 + 2 * c7 ^ 2 := by nlinarith
    have h3 : 0 ≤ -c7 + 2 * c7 ^ 2 := by nlinarith
    nlinarith
  · rw [Mat3.mink_apply_adj, show M4.mat.invSO = M4.inv.mat from rfl,
        show M4.inv.mat.apply w4 = w4 from by
          have := congrArg M4.inv.mat.apply M4_apply_w4
          rw [← Mat3.apply_mul, show M4.inv.mat.mul M4.mat = Mat3.one from M4.inv_mul,
              Mat3.apply_one] at this
          exact this.symm]
    exact hw4

-- Sibling & Root disjointness lemmas
lemma O3_ne_Rpow_F7_KB {p : Vec3} (hp : KB p) (k : ℕ) :
    ((Rpow k).mul F7).mat.apply p ≠ O3 := by
  intro heq
  have hm := congrArg (mink O3) heq
  have h1 : mink O3 O3 = 1 := by dsimp [mink, O3]; ring
  have hinv := Rpow_inv_eq (k % 7) (by omega)
  rw [h1, Iso.apply_mul, mink_comm, Mat3.mink_apply_adj,
      show (Rpow k).mat.invSO = (Rpow k).inv.mat from rfl,
      ← Rpow_mod k, hinv, Rpow_apply_O3,
      Mat3.mink_apply_adj, show F7.mat.invSO = F7.inv.mat from rfl, F7_inv, F7_apply_O3] at hm
  have hge := mink_v0_of_bis0 hp.1 hp.2.1
  linarith [C7_gt_one]

lemma O3_ne_Rpow_F7_KA {p : Vec3} (hp : KA p) (k : ℕ) :
    ((Rpow k).mul F7).mat.apply p ≠ O3 := by
  intro heq
  have hm := congrArg (mink O3) heq
  have h1 : mink O3 O3 = 1 := by dsimp [mink, O3]; ring
  have hinv := Rpow_inv_eq (k % 7) (by omega)
  rw [h1, Iso.apply_mul, mink_comm, Mat3.mink_apply_adj,
      show (Rpow k).mat.invSO = (Rpow k).inv.mat from rfl,
      ← Rpow_mod k, hinv, Rpow_apply_O3,
      Mat3.mink_apply_adj, show F7.mat.invSO = F7.inv.mat from rfl, F7_inv, F7_apply_O3] at hm
  have hge := mink_v0_of_bis0 hp.1 hp.2.1
  linarith [C7_gt_one]

lemma disj_M3_KB_M4_KB {p q : Vec3} (hp : KB p) (hq : KB q) :
    M3.mat.apply p ≠ M4.mat.apply q := by
  intro heq
  have h1 : S7 ≤ mink (M3.mat.apply p) (M3.mat.apply w54) := by
    rw [M3.mink_apply]; exact hp.2.2.2
  have h2 : S7 ≤ mink (M4.mat.apply q) (M4.mat.apply w3) := by
    rw [M4.mink_apply]; exact hq.2.2.1
  rw [heq, M3_w54_eq_neg_M4_w3, mink_neg_right] at h1
  linarith [S7_pos]

lemma disj_M3_KB_M4_KA {p q : Vec3} (hp : KB p) (hq : KA q) :
    M3.mat.apply p ≠ M4.mat.apply q := by
  intro heq
  have h1 : S7 ≤ mink (M3.mat.apply p) (M3.mat.apply w54) := by
    rw [M3.mink_apply]; exact hp.2.2.2
  have h2 : S7 ≤ mink (M4.mat.apply q) (M4.mat.apply w3) := by
    rw [M4.mink_apply]; exact hq.2.2.1
  rw [heq, M3_w54_eq_neg_M4_w3, mink_neg_right] at h1
  linarith [S7_pos]

lemma disj_M4_KB_M5_KA {p q : Vec3} (hp : KB p) (hq : KA q) :
    M4.mat.apply p ≠ M5.mat.apply q := by
  intro heq
  have h1 : S7 ≤ mink (M4.mat.apply p) (M4.mat.apply w54) := by
    rw [M4.mink_apply]; exact hp.2.2.2
  have h2 : S7 ≤ mink (M5.mat.apply q) (M5.mat.apply w3) := by
    rw [M5.mink_apply]; exact hq.2.2.1
  rw [heq, M4_w54_eq_neg_M5_w3, mink_neg_right] at h1
  linarith [S7_pos]

lemma disj_M3_KB_M5_KA {p q : Vec3} (hp : KB p) (hq : KA q) :
    M3.mat.apply p ≠ M5.mat.apply q := by
  intro heq
  have h1 : S7 ≤ mink (M3.mat.apply p) (M3.mat.apply w54) := by
    rw [M3.mink_apply]; exact hp.2.2.2
  rw [heq, M3_w54_eq_neg_M4_w3, mink_neg_right] at h1
  have hrel : M5.inv.mul M4 = M4.inv.mul M3 := by
    dsimp [M3, M4, M5]
    rw [Iso.inv_mul_eq, Iso.inv_mul_eq, F7_inv, Rpow_inv_eq 5 (by omega), Rpow_inv_eq 4 (by omega),
        Iso.mul_assoc, ← Iso.mul_assoc (Rpow 2), Rpow_add,
        Iso.mul_assoc, ← Iso.mul_assoc (Rpow 3), Rpow_add]
  have h2 : 0 < mink (M5.mat.apply q) (M4.mat.apply w3) := by
    rw [Mat3.mink_apply_adj, show M5.mat.invSO = M5.inv.mat from rfl, ← Mat3.apply_mul,
        show M5.inv.mat.mul M4.mat = (M5.inv.mul M4).mat from rfl, hrel,
        show (M4.inv.mul M3).mat = M4.inv.mat.mul M3.mat from rfl, Mat3.apply_mul,
        M3_apply_w3, M4i_w3_A_eq]
    simp only [mink_add_right, mink_smul_right]
    have hc := c7_bounds
    have hS := S7_pos
    have hC1 : 0 < C7 - 1 := by linarith [C7_gt_one]
    rcases hq with ⟨_, hbis, hw3, hw4⟩
    have ha1 : 0 ≤ (1 + c7) * S7 := mul_nonneg (by nlinarith) hS.le
    have ha2 : 1 ≤ -1 + c7 + 2 * c7 ^ 2 := by nlinarith
    have ha3 : 0 ≤ -c7 + 2 * c7 ^ 2 := by nlinarith
    nlinarith
  linarith [S7_pos]

lemma disj_root_shift {p q : Vec3} (hp : KB p) (hq : KB q) (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    F7.mat.apply p ≠ ((Rpow m).mul F7).mat.apply q := by
  intro heq
  have h1 : S7 ≤ mink (F7.mat.apply p) (F7.mat.apply w54) := by
    rw [F7.mink_apply]; exact hp.2.2.2
  rw [heq] at h1
  have hq3 : S7 ≤ mink (((Rpow m).mul F7).mat.apply q) (((Rpow m).mul F7).mat.apply w3) := by
    rw [((Rpow m).mul F7).mink_apply]; exact hq.2.2.1
  have hq54 : S7 ≤ mink (((Rpow m).mul F7).mat.apply q) (((Rpow m).mul F7).mat.apply w54) := by
    rw [((Rpow m).mul F7).mink_apply]; exact hq.2.2.2
  have hqt : 1 ≤ (((Rpow m).mul F7).mat.apply q).t :=
    isHPoint_t_ge_one (((Rpow m).mul F7).isHPoint_apply hq.1)
  have hqO : mink (((Rpow m).mul F7).mat.apply q) O3 = (((Rpow m).mul F7).mat.apply q).t := by
    dsimp [mink, O3]; ring
  have hc := c7_bounds
  have hS := S7_pos
  have hneg : 0 < mink (((Rpow m).mul F7).mat.apply q) (F7.mat.apply w54).neg := by
    interval_cases m
    · rw [Rpow_one] at hq3 ⊢
      rw [F7_w54_eq_neg_R7F7_w3, show ∀ v : Vec3, v.neg.neg = v from fun v => by
        apply Vec3.ext <;> dsimp [Vec3.neg] <;> ring]
      linarith
    · rw [root_sep_2]
      simp only [mink_add_right, mink_smul_right, hqO]
      have ha1 : 0 ≤ (4 - 4 * c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
      have ha2 : 0 ≤ -2 + 4 * c7 ^ 2 := by nlinarith
      nlinarith
    · rw [root_sep_3]
      simp only [mink_add_right, mink_smul_right, hqO]
      have ha1 : 0 ≤ (-3 - 2 * c7 + 8 * c7 ^ 2) * S7 := mul_nonneg (by nlinarith) hS.le
      have ha2 : 0 ≤ 2 + 2 * c7 - 4 * c7 ^ 2 := by nlinarith
      have ha3 : 0 < -2 + 4 * c7 ^ 2 := by nlinarith
      nlinarith
  rw [mink_neg_right] at hneg
  linarith

lemma disj_root_KB {p q : Vec3} (hp : KB p) (hq : KB q) (m1 m2 : Fin 7) (hne : m1 ≠ m2) :
    ((Rpow m1.val).mul F7).mat.apply p ≠ ((Rpow m2.val).mul F7).mat.apply q := by
  intro heq
  let d := (m2.val + 7 - m1.val) % 7
  have hd_ne : d ≠ 0 := by
    intro h0
    apply hne
    ext
    omega
  have hd_lt : d < 7 := Nat.mod_lt _ (by omega)
  have hshift : F7.mat.apply p = ((Rpow d).mul F7).mat.apply q := by
    have h1 := congrArg (Rpow m1.val).inv.mat.apply heq
    rw [← Iso.apply_mul, ← Iso.apply_mul, ← Iso.mul_assoc, ← Iso.mul_assoc,
        Iso.inv_mul_self, Iso.one_mul, Rpow_inv_eq m1.val (by omega), Rpow_add, ← Rpow_mod] at h1
    have heqd : (7 - m1.val + m2.val) % 7 = d := by
      dsimp [d]; congr 1; omega
    rw [heqd] at h1
    exact h1
  by_cases hle : d ≤ 3
  · exact disj_root_shift hp hq d (by omega) hle hshift
  · have hshift2 : F7.mat.apply q = ((Rpow (7 - d)).mul F7).mat.apply p := by
      have h2 := congrArg (Rpow d).inv.mat.apply hshift.symm
      rw [← Iso.apply_mul, ← Iso.apply_mul, ← Iso.mul_assoc, Iso.inv_mul_self, Iso.one_mul,
          Rpow_inv_eq d (by omega)] at h2
      exact h2
    exact disj_root_shift hq hp (7 - d) (by omega) (by omega) hshift2

-- Part 5: Substitution tree, layer lists, and Fibonacci counts
noncomputable def subtree (g : Iso) (isB : Bool) : ℕ → List (Iso × Bool)
  | 0 => [(g, isB)]
  | d + 1 =>
    if isB then
      subtree (g.mul M3) true d ++ subtree (g.mul M4) true d ++ subtree (g.mul M5) false d
    else
      subtree (g.mul M3) true d ++ subtree (g.mul M4) false d

noncomputable def expandOne (x : Iso × Bool) : List (Iso × Bool) :=
  if x.2 then [(x.1.mul M3, true), (x.1.mul M4, true), (x.1.mul M5, false)]
  else [(x.1.mul M3, true), (x.1.mul M4, false)]

noncomputable def expand (L : List (Iso × Bool)) : List (Iso × Bool) :=
  L.flatMap expandOne

noncomputable def layerList (d : ℕ) : List (Iso × Bool) :=
  (List.finRange 7).flatMap (fun m => subtree ((Rpow m.val).mul F7) true d)

lemma subtree_succ_eq_expand (g : Iso) (isB : Bool) (d : ℕ) :
    subtree g isB (d + 1) = expand (subtree g isB d) := by
  induction d generalizing g isB with
  | zero =>
    cases isB <;> simp [subtree, expand, expandOne]
  | succ d ih =>
    cases isB
    · conv_lhs => rw [subtree]
      conv_rhs => rw [subtree]
      simp only [Bool.false_eq_true, ↓reduceIte, expand, List.flatMap_append]
      rw [ih, ih]; rfl
    · conv_lhs => rw [subtree]
      conv_rhs => rw [subtree]
      simp only [↓reduceIte, expand, List.flatMap_append]
      rw [ih, ih, ih]; rfl

lemma list_flatMap_flatMap {α β γ : Type*} (L : List α) (f : α → List β) (g : β → List γ) :
    (L.flatMap f).flatMap g = L.flatMap (fun a => (f a).flatMap g) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

lemma layerList_succ (d : ℕ) : layerList (d + 1) = expand (layerList d) := by
  dsimp [layerList, expand]
  rw [list_flatMap_flatMap]
  congr 1
  funext m
  exact subtree_succ_eq_expand ((Rpow m.val).mul F7) true d

lemma layerList_zero :
    layerList 0 = (List.finRange 7).map (fun m => ((Rpow m.val).mul F7, true)) := by
  dsimp [layerList, subtree]
  induction (List.finRange 7) with
  | nil => rfl
  | cons a t ih => simp [ih]

def countB (L : List (Iso × Bool)) : ℕ := L.countP (fun x => x.2)
def countA (L : List (Iso × Bool)) : ℕ := L.countP (fun x => !x.2)

lemma countB_add_countA (L : List (Iso × Bool)) : countB L + countA L = L.length := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    cases hb : x.2 <;> simp [countB, countA, hb] at ih ⊢ <;> omega

lemma countB_expand (L : List (Iso × Bool)) :
    countB (expand L) = 2 * countB L + countA L := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    cases hb : x.2 <;> simp [expand, expandOne, countB, countA, hb] at ih ⊢ <;> omega

lemma countA_expand (L : List (Iso × Bool)) :
    countA (expand L) = countB L + countA L := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    cases hb : x.2 <;> simp [expand, expandOne, countB, countA, hb] at ih ⊢ <;> omega

lemma layerList_counts (d : ℕ) :
    countA (layerList d) = 7 * Nat.fib (2 * d) ∧
    countB (layerList d) = 7 * Nat.fib (2 * d + 1) := by
  induction d with
  | zero =>
    rw [layerList_zero]
    simp [countA, countB, List.countP_map, Function.comp_def, Nat.fib]
  | succ d ih =>
    rw [layerList_succ, countA_expand, countB_expand, ih.1, ih.2]
    have hf1 : Nat.fib (2 * d + 2) = Nat.fib (2 * d) + Nat.fib (2 * d + 1) := by
      rw [show 2 * d + 2 = (2 * d) + 1 + 1 by ring, Nat.fib_add_two]
    have hf2 : Nat.fib (2 * d + 3) = Nat.fib (2 * d + 1) + Nat.fib (2 * d + 2) := by
      rw [show 2 * d + 3 = (2 * d + 1) + 1 + 1 by ring, Nat.fib_add_two]
    constructor
    · rw [show 2 * (d + 1) = 2 * d + 2 by ring]; omega
    · rw [show 2 * (d + 1) + 1 = 2 * d + 3 by ring]; omega

lemma layerList_length (d : ℕ) : (layerList d).length = 7 * Nat.fib (2 * d + 2) := by
  have hc := layerList_counts d
  have hsum := countB_add_countA (layerList d)
  have hf : Nat.fib (2 * d + 2) = Nat.fib (2 * d) + Nat.fib (2 * d + 1) := by
    rw [show 2 * d + 2 = (2 * d) + 1 + 1 by ring, Nat.fib_add_two]
  omega

lemma fib_ge_one : ∀ n : ℕ, 1 ≤ n → 1 ≤ Nat.fib n
  | 0, h => by omega
  | 1, _ => by simp [Nat.fib]
  | 2, _ => by simp [Nat.fib]
  | n + 2, _ => by
    have h1 := fib_ge_one (n + 1) (by omega)
    rw [Nat.fib_add_two]
    omega

lemma layerList_length_ge_seven (d : ℕ) : 7 ≤ (layerList d).length := by
  rw [layerList_length]
  have := fib_ge_one (2 * d + 2) (by omega)
  omega

-- Part 6: Cone membership, tree injectivity (Nodup), horizontal links, and group closure
lemma subtree_mem_cone (g : Iso) (isB : Bool) (d : ℕ) :
    ∀ x ∈ subtree g isB d,
      if isB then KB (g.inv.mat.apply (x.1.mat.apply O3))
      else KA (g.inv.mat.apply (x.1.mat.apply O3)) := by
  induction d generalizing g isB with
  | zero =>
    intro x hx
    simp only [subtree, List.mem_singleton] at hx
    subst hx
    rw [← Iso.apply_mul, Iso.inv_mul_self, show Iso.one.mat = Mat3.one from rfl, Mat3.apply_one]
    cases isB <;> simp [KB_O3, KA_O3]
  | succ d ih =>
    intro x hx
    cases isB
    · simp only [subtree, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · have h := ih (g.mul M3) true x hx
        simp only [↓reduceIte] at h
        have heq : g.inv.mat.apply (x.1.mat.apply O3) =
            M3.mat.apply ((g.mul M3).inv.mat.apply (x.1.mat.apply O3)) := by
          rw [Iso.inv_mul_eq, Iso.apply_mul, Iso.apply_inv_apply]
        rw [heq]; exact KA_M3 h
      · have h := ih (g.mul M4) false x hx
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have heq : g.inv.mat.apply (x.1.mat.apply O3) =
            M4.mat.apply ((g.mul M4).inv.mat.apply (x.1.mat.apply O3)) := by
          rw [Iso.inv_mul_eq, Iso.apply_mul, Iso.apply_inv_apply]
        rw [heq]; exact KA_M4 h
    · simp only [subtree, ↓reduceIte, List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · have h := ih (g.mul M3) true x hx
        simp only [↓reduceIte] at h
        have heq : g.inv.mat.apply (x.1.mat.apply O3) =
            M3.mat.apply ((g.mul M3).inv.mat.apply (x.1.mat.apply O3)) := by
          rw [Iso.inv_mul_eq, Iso.apply_mul, Iso.apply_inv_apply]
        rw [heq]; exact KB_M3 h
      · have h := ih (g.mul M4) true x hx
        simp only [↓reduceIte] at h
        have heq : g.inv.mat.apply (x.1.mat.apply O3) =
            M4.mat.apply ((g.mul M4).inv.mat.apply (x.1.mat.apply O3)) := by
          rw [Iso.inv_mul_eq, Iso.apply_mul, Iso.apply_inv_apply]
        rw [heq]; exact KB_M4 h
      · have h := ih (g.mul M5) false x hx
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have heq : g.inv.mat.apply (x.1.mat.apply O3) =
            M5.mat.apply ((g.mul M5).inv.mat.apply (x.1.mat.apply O3)) := by
          rw [Iso.inv_mul_eq, Iso.apply_mul, Iso.apply_inv_apply]
        rw [heq]; exact KB_M5 h

lemma mem_subtree_disj_M3_M4_B (g : Iso) (d1 d2 : ℕ) (v : Vec3)
    (h1 : v ∈ (subtree (g.mul M3) true d1).map (fun x => x.1.mat.apply O3))
    (h2 : v ∈ (subtree (g.mul M4) true d2).map (fun x => x.1.mat.apply O3)) : False := by
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨x1, hx1, rfl⟩
  rcases h2 with ⟨x2, hx2, heq⟩
  have hc1 := subtree_mem_cone (g.mul M3) true d1 x1 hx1
  have hc2 := subtree_mem_cone (g.mul M4) true d2 x2 hx2
  simp only [↓reduceIte] at hc1 hc2
  apply disj_M3_KB_M4_KB hc1 hc2
  have h1' : M3.mat.apply ((g.mul M3).inv.mat.apply (x1.1.mat.apply O3)) =
      g.inv.mat.apply (x1.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  have h2' : M4.mat.apply ((g.mul M4).inv.mat.apply (x2.1.mat.apply O3)) =
      g.inv.mat.apply (x2.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  rw [h1', h2', heq]

lemma mem_subtree_disj_M3_M4_A (g : Iso) (d1 d2 : ℕ) (v : Vec3)
    (h1 : v ∈ (subtree (g.mul M3) true d1).map (fun x => x.1.mat.apply O3))
    (h2 : v ∈ (subtree (g.mul M4) false d2).map (fun x => x.1.mat.apply O3)) : False := by
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨x1, hx1, rfl⟩
  rcases h2 with ⟨x2, hx2, heq⟩
  have hc1 := subtree_mem_cone (g.mul M3) true d1 x1 hx1
  have hc2 := subtree_mem_cone (g.mul M4) false d2 x2 hx2
  simp only [↓reduceIte, Bool.false_eq_true] at hc1 hc2
  apply disj_M3_KB_M4_KA hc1 hc2
  have h1' : M3.mat.apply ((g.mul M3).inv.mat.apply (x1.1.mat.apply O3)) =
      g.inv.mat.apply (x1.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  have h2' : M4.mat.apply ((g.mul M4).inv.mat.apply (x2.1.mat.apply O3)) =
      g.inv.mat.apply (x2.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  rw [h1', h2', heq]

lemma mem_subtree_disj_M4_M5 (g : Iso) (d1 d2 : ℕ) (v : Vec3)
    (h1 : v ∈ (subtree (g.mul M4) true d1).map (fun x => x.1.mat.apply O3))
    (h2 : v ∈ (subtree (g.mul M5) false d2).map (fun x => x.1.mat.apply O3)) : False := by
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨x1, hx1, rfl⟩
  rcases h2 with ⟨x2, hx2, heq⟩
  have hc1 := subtree_mem_cone (g.mul M4) true d1 x1 hx1
  have hc2 := subtree_mem_cone (g.mul M5) false d2 x2 hx2
  simp only [↓reduceIte, Bool.false_eq_true] at hc1 hc2
  apply disj_M4_KB_M5_KA hc1 hc2
  have h1' : M4.mat.apply ((g.mul M4).inv.mat.apply (x1.1.mat.apply O3)) =
      g.inv.mat.apply (x1.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  have h2' : M5.mat.apply ((g.mul M5).inv.mat.apply (x2.1.mat.apply O3)) =
      g.inv.mat.apply (x2.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  rw [h1', h2', heq]

lemma mem_subtree_disj_M3_M5 (g : Iso) (d1 d2 : ℕ) (v : Vec3)
    (h1 : v ∈ (subtree (g.mul M3) true d1).map (fun x => x.1.mat.apply O3))
    (h2 : v ∈ (subtree (g.mul M5) false d2).map (fun x => x.1.mat.apply O3)) : False := by
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨x1, hx1, rfl⟩
  rcases h2 with ⟨x2, hx2, heq⟩
  have hc1 := subtree_mem_cone (g.mul M3) true d1 x1 hx1
  have hc2 := subtree_mem_cone (g.mul M5) false d2 x2 hx2
  simp only [↓reduceIte, Bool.false_eq_true] at hc1 hc2
  apply disj_M3_KB_M5_KA hc1 hc2
  have h1' : M3.mat.apply ((g.mul M3).inv.mat.apply (x1.1.mat.apply O3)) =
      g.inv.mat.apply (x1.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  have h2' : M5.mat.apply ((g.mul M5).inv.mat.apply (x2.1.mat.apply O3)) =
      g.inv.mat.apply (x2.1.mat.apply O3) := by
    rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul]
  rw [h1', h2', heq]

lemma subtree_verts_nodup (g : Iso) (isB : Bool) (d : ℕ) :
    ((subtree g isB d).map (fun x => x.1.mat.apply O3)).Nodup := by
  induction d generalizing g isB with
  | zero => simp [subtree]
  | succ d ih =>
    cases isB
    · simp only [subtree, Bool.false_eq_true, ↓reduceIte, List.map_append, List.nodup_append]
      refine ⟨ih _ true, ih _ false, ?_⟩
      intro v hv1 w hv2 heq
      subst heq
      exact mem_subtree_disj_M3_M4_A g d d v hv1 hv2
    · simp only [subtree, ↓reduceIte, List.map_append, List.nodup_append]
      refine ⟨⟨ih _ true, ih _ true, ?_⟩, ih _ false, ?_⟩
      · intro v hv1 w hv2 heq; subst heq; exact mem_subtree_disj_M3_M4_B g d d v hv1 hv2
      · intro v hv1 w hv2 heq; subst heq
        simp only [List.mem_append] at hv1
        rcases hv1 with hv1 | hv1
        · exact mem_subtree_disj_M3_M5 g d d v hv1 hv2
        · exact mem_subtree_disj_M4_M5 g d d v hv1 hv2

lemma subtree_verts_disjoint_depths (g : Iso) (isB : Bool) {d1 d2 : ℕ} (hlt : d1 < d2) :
    ∀ v, v ∈ (subtree g isB d1).map (fun x => x.1.mat.apply O3) →
      v ∉ (subtree g isB d2).map (fun x => x.1.mat.apply O3) := by
  induction d1 generalizing g isB d2 with
  | zero =>
    obtain ⟨d2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d2 ≠ 0)
    intro v hv1 hv2
    simp only [subtree, List.map_cons, List.map_nil, List.mem_singleton] at hv1
    subst hv1
    have hneq_child : ∀ (k : ℕ) (b : Bool),
        g.mat.apply O3 ∉ (subtree (g.mul ((Rpow k).mul F7)) b d2').map (fun x => x.1.mat.apply O3) := by
      intro k b hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, heq⟩
      have hc := subtree_mem_cone (g.mul ((Rpow k).mul F7)) b d2' x hx
      have heq2 : ((Rpow k).mul F7).mat.apply ((g.mul ((Rpow k).mul F7)).inv.mat.apply (x.1.mat.apply O3)) = O3 := by
        rw [← Iso.apply_mul, Iso.inv_mul_eq, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul, heq,
            ← Iso.apply_mul, Iso.inv_mul_self, show Iso.one.mat = Mat3.one from rfl, Mat3.apply_one]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc
        exact O3_ne_Rpow_F7_KA hc k heq2
      · simp only [↓reduceIte] at hc
        exact O3_ne_Rpow_F7_KB hc k heq2
    cases isB
    · simp only [subtree, Bool.false_eq_true, ↓reduceIte, List.map_append, List.mem_append] at hv2
      rcases hv2 with h | h
      · exact hneq_child 3 true h
      · exact hneq_child 4 false h
    · simp only [subtree, ↓reduceIte, List.map_append, List.mem_append] at hv2
      rcases hv2 with (h | h) | h
      · exact hneq_child 3 true h
      · exact hneq_child 4 true h
      · exact hneq_child 5 false h
  | succ d1 ih =>
    obtain ⟨d2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d2 ≠ 0)
    have hlt' : d1 < d2' := by omega
    intro v hv1 hv2
    cases isB
    · simp only [subtree, Bool.false_eq_true, ↓reduceIte, List.map_append, List.mem_append] at hv1 hv2
      rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2
      · exact ih (g.mul M3) true hlt' v hv1 hv2
      · exact mem_subtree_disj_M3_M4_A g d1 d2' v hv1 hv2
      · exact mem_subtree_disj_M3_M4_A g d2' d1 v hv2 hv1
      · exact ih (g.mul M4) false hlt' v hv1 hv2
    · simp only [subtree, ↓reduceIte, List.map_append, List.mem_append] at hv1 hv2
      rcases hv1 with (hv1 | hv1) | hv1 <;> rcases hv2 with (hv2 | hv2) | hv2
      · exact ih (g.mul M3) true hlt' v hv1 hv2
      · exact mem_subtree_disj_M3_M4_B g d1 d2' v hv1 hv2
      · exact mem_subtree_disj_M3_M5 g d1 d2' v hv1 hv2
      · exact mem_subtree_disj_M3_M4_B g d2' d1 v hv2 hv1
      · exact ih (g.mul M4) true hlt' v hv1 hv2
      · exact mem_subtree_disj_M4_M5 g d1 d2' v hv1 hv2
      · exact mem_subtree_disj_M3_M5 g d2' d1 v hv2 hv1
      · exact mem_subtree_disj_M4_M5 g d2' d1 v hv2 hv1
      · exact ih (g.mul M5) false hlt' v hv1 hv2

lemma mem_root_subtree_disj (m1 m2 : Fin 7) (hne : m1 ≠ m2) (d1 d2 : ℕ) (v : Vec3)
    (h1 : v ∈ (subtree ((Rpow m1.val).mul F7) true d1).map (fun x => x.1.mat.apply O3))
    (h2 : v ∈ (subtree ((Rpow m2.val).mul F7) true d2).map (fun x => x.1.mat.apply O3)) : False := by
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨x1, hx1, rfl⟩
  rcases h2 with ⟨x2, hx2, heq⟩
  have hc1 := subtree_mem_cone ((Rpow m1.val).mul F7) true d1 x1 hx1
  have hc2 := subtree_mem_cone ((Rpow m2.val).mul F7) true d2 x2 hx2
  simp only [↓reduceIte] at hc1 hc2
  apply disj_root_KB hc1 hc2 m1 m2 hne
  rw [Iso.apply_inv_apply, Iso.apply_inv_apply, heq]

lemma layerList_verts_nodup (d : ℕ) :
    ((layerList d).map (fun x => x.1.mat.apply O3)).Nodup := by
  dsimp [layerList]
  rw [List.map_flatMap]
  rw [List.nodup_flatMap]
  constructor
  · intro m _
    exact subtree_verts_nodup ((Rpow m.val).mul F7) true d
  · exact (List.nodup_finRange 7).imp (fun {m1 m2} hne v hv1 hv2 =>
      mem_root_subtree_disj m1 m2 hne d d v hv1 hv2)

lemma layerList_verts_disjoint {d1 d2 : ℕ} (hne : d1 ≠ d2) (v : Vec3)
    (h1 : v ∈ (layerList d1).map (fun x => x.1.mat.apply O3))
    (h2 : v ∈ (layerList d2).map (fun x => x.1.mat.apply O3)) : False := by
  dsimp [layerList] at h1 h2
  rw [List.map_flatMap, List.mem_flatMap] at h1 h2
  rcases h1 with ⟨m1, _, hm1⟩
  rcases h2 with ⟨m2, _, hm2⟩
  by_cases hm : m1 = m2
  · subst hm
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact subtree_verts_disjoint_depths ((Rpow m1.val).mul F7) true hlt v hm1 hm2
    · exact subtree_verts_disjoint_depths ((Rpow m1.val).mul F7) true hgt v hm2 hm1
  · exact mem_root_subtree_disj m1 m2 hm d1 d2 v hm1 hm2

lemma mink_O3_layerList {d : ℕ} {x : Iso × Bool} (hx : x ∈ layerList d) :
    C7 ≤ mink O3 (x.1.mat.apply O3) := by
  dsimp [layerList] at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨m, _, hxm⟩
  have hc := subtree_mem_cone ((Rpow m.val).mul F7) true d x hxm
  simp only [↓reduceIte] at hc
  let p := ((Rpow m.val).mul F7).inv.mat.apply (x.1.mat.apply O3)
  have hxp : x.1.mat.apply O3 = ((Rpow m.val).mul F7).mat.apply p := by
    dsimp [p]
    rw [← Iso.apply_mul, Iso.mul_inv_self, show Iso.one.mat = Mat3.one from rfl, Mat3.apply_one]
  rw [hxp]
  have hinv := Rpow_inv_eq (m.val % 7) (by omega)
  rw [Iso.apply_mul, mink_comm, Mat3.mink_apply_adj,
      show (Rpow m.val).mat.invSO = (Rpow m.val).inv.mat from rfl,
      ← Rpow_mod m.val, hinv, Rpow_apply_O3,
      Mat3.mink_apply_adj, show F7.mat.invSO = F7.inv.mat from rfl, F7_inv, F7_apply_O3]
  exact mink_v0_of_bis0 hc.1 hc.2.1

lemma O3_not_mem_layerList (d : ℕ) :
    O3 ∉ (layerList d).map (fun x => x.1.mat.apply O3) := by
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨x, hx, heq⟩
  have hm := mink_O3_layerList hx
  rw [heq] at hm
  have h1 : mink O3 O3 = 1 := by dsimp [mink, O3]; ring
  linarith [C7_gt_one]

-- Horizontal cyclic links
def stepLink (x y : Iso × Bool) : Prop :=
  x.1.mul ((Rpow (if x.2 then 6 else 5)).mul F7) = y.1.mul (Rpow 1)

def adjLinks : List (Iso × Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => stepLink x y ∧ adjLinks (y :: t)

def IsCyclicLink (L : List (Iso × Bool)) : Prop :=
  ∃ hne : L ≠ [], adjLinks L ∧ stepLink (L.getLast hne) (L.head hne)

lemma stepLink_M3_M4 (g : Iso) (b : Bool) : stepLink (g.mul M3, true) (g.mul M4, b) := by
  dsimp [stepLink, M3, M4]
  simp only [Iso.mul_assoc]
  rw [← Iso.mul_assoc F7 (Rpow 6) F7, F7_Rpow6_F7,
      ← Iso.mul_assoc (Rpow 3) (Rpow 1), Rpow_add]

lemma stepLink_M4_M5 (g : Iso) : stepLink (g.mul M4, true) (g.mul M5, false) := by
  dsimp [stepLink, M4, M5]
  simp only [Iso.mul_assoc]
  rw [← Iso.mul_assoc F7 (Rpow 6) F7, F7_Rpow6_F7,
      ← Iso.mul_assoc (Rpow 4) (Rpow 1), Rpow_add]

lemma stepLink_boundary {x y : Iso × Bool} (h : stepLink x y) :
    stepLink (x.1.mul (if x.2 then M5 else M4), false) (y.1.mul M3, true) := by
  dsimp [stepLink] at h ⊢
  have hy : y.1 = (x.1.mul ((Rpow (if x.2 then 6 else 5)).mul F7)).mul (Rpow 6) := by
    have := congrArg (fun z => z.mul (Rpow 6)) h
    rw [Iso.mul_assoc y.1, Rpow_add, Rpow_seven, Iso.mul_one] at this
    exact this.symm
  rw [hy]
  cases hb : x.2
  · simp only [Bool.false_eq_true, ↓reduceIte, M4, M3]
    simp only [Iso.mul_assoc]
    rw [← Iso.mul_assoc F7 (Rpow 5) F7, F7_Rpow5_F7]
    rw [← Iso.mul_assoc (Rpow 4) (Rpow 1), Rpow_add]
    rw [← Iso.mul_assoc (Rpow 6) (Rpow 3), Rpow_add, ← Rpow_mod 9]
    simp only [Iso.mul_assoc]
  · simp only [↓reduceIte, M5, M3]
    simp only [Iso.mul_assoc]
    rw [← Iso.mul_assoc F7 (Rpow 5) F7, F7_Rpow5_F7]
    rw [← Iso.mul_assoc (Rpow 5) (Rpow 1), Rpow_add]
    rw [← Iso.mul_assoc (Rpow 6) (Rpow 3), Rpow_add, ← Rpow_mod 9]
    simp only [Iso.mul_assoc]

lemma adjLinks_append {L1 L2 : List (Iso × Bool)} (h1 : adjLinks L1) (h2 : adjLinks L2)
    (h1ne : L1 ≠ []) (h2ne : L2 ≠ [])
    (hmid : stepLink (L1.getLast h1ne) (L2.head h2ne)) :
    adjLinks (L1 ++ L2) := by
  induction L1 with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      cases L2 with
      | nil => contradiction
      | cons b s =>
        exact ⟨hmid, h2⟩
    | cons b s =>
      exact ⟨h1.1, ih h1.2 (List.cons_ne_nil _ _) hmid⟩

lemma expandOne_ne_nil (x : Iso × Bool) : expandOne x ≠ [] := by
  cases hb : x.2 <;> simp [expandOne, hb]

lemma expandOne_head (x : Iso × Bool) :
    (expandOne x).head (expandOne_ne_nil x) = (x.1.mul M3, true) := by
  cases hb : x.2 <;> simp [expandOne, hb]

lemma expandOne_getLast (x : Iso × Bool) :
    (expandOne x).getLast (expandOne_ne_nil x) = (x.1.mul (if x.2 then M5 else M4), false) := by
  cases hb : x.2 <;> simp [expandOne, hb]

lemma expandOne_adjLinks (x : Iso × Bool) : adjLinks (expandOne x) := by
  cases hb : x.2
  · simp [expandOne, hb, adjLinks, stepLink_M3_M4]
  · simp [expandOne, hb, adjLinks, stepLink_M3_M4, stepLink_M4_M5]

lemma expand_ne_nil {L : List (Iso × Bool)} (hne : L ≠ []) : expand L ≠ [] := by
  cases L with
  | nil => contradiction
  | cons x t =>
    dsimp [expand]
    rw [List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (expandOne_ne_nil x) _

lemma expand_head {L : List (Iso × Bool)} (hne : L ≠ []) :
    (expand L).head (expand_ne_nil hne) = ((L.head hne).1.mul M3, true) := by
  cases L with
  | nil => contradiction
  | cons x t =>
    simp only [expand, List.flatMap_cons, List.head_cons]
    rw [List.head_append_of_ne_nil (expandOne_ne_nil x)]
    exact expandOne_head x

lemma expand_getLast {L : List (Iso × Bool)} (hne : L ≠ []) :
    (expand L).getLast (expand_ne_nil hne) =
      ((L.getLast hne).1.mul (if (L.getLast hne).2 then M5 else M4), false) := by
  induction L with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getLast_singleton]
      exact expandOne_getLast x
    | cons y s =>
      have hne' : expand (y :: s) ≠ [] := expand_ne_nil (List.cons_ne_nil y s)
      have heq : expand (x :: y :: s) = expandOne x ++ expand (y :: s) := List.flatMap_cons
      simp only [heq, List.getLast_cons (List.cons_ne_nil y s)]
      rw [List.getLast_append_of_ne_nil _ hne']
      exact ih (List.cons_ne_nil y s)

lemma expand_adjLinks {L : List (Iso × Bool)} (h : adjLinks L) : adjLinks (expand L) := by
  induction L with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil =>
      simpa [expand] using expandOne_adjLinks x
    | cons y s =>
      simp only [expand, List.flatMap_cons]
      apply adjLinks_append (expandOne_adjLinks x) (ih h.2)
        (expandOne_ne_nil x) (expand_ne_nil (List.cons_ne_nil y s))
      rw [expandOne_getLast x, expand_head (List.cons_ne_nil y s), List.head_cons]
      exact stepLink_boundary h.1

lemma IsCyclicLink_expand {L : List (Iso × Bool)} (h : IsCyclicLink L) :
    IsCyclicLink (expand L) := by
  rcases h with ⟨hne, hadj, hcyc⟩
  refine ⟨expand_ne_nil hne, expand_adjLinks hadj, ?_⟩
  rw [expand_getLast hne, expand_head hne]
  exact stepLink_boundary hcyc

lemma IsCyclicLink_layerList (d : ℕ) : IsCyclicLink (layerList d) := by
  induction d with
  | zero =>
    have h0 : layerList 0 =
        [((Rpow 0).mul F7, true), ((Rpow 1).mul F7, true), ((Rpow 2).mul F7, true),
         ((Rpow 3).mul F7, true), ((Rpow 4).mul F7, true), ((Rpow 5).mul F7, true),
         ((Rpow 6).mul F7, true)] := by
      rw [layerList_zero]; rfl
    rw [h0]
    have hstep : ∀ k : ℕ, stepLink ((Rpow k).mul F7, true) ((Rpow ((k + 1) % 7)).mul F7, true) := by
      intro k
      dsimp [stepLink]
      rw [Iso.mul_assoc, ← Iso.mul_assoc F7 (Rpow 6) F7, F7_Rpow6_F7,
          ← Iso.mul_assoc (Rpow k) (Rpow 1), Rpow_add, Rpow_mod, Iso.mul_assoc]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · simp only [adjLinks]
      exact ⟨hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, trivial⟩
    · simpa using hstep 6
  | succ d ih =>
    rw [layerList_succ]
    exact IsCyclicLink_expand ih

lemma adjLinks_getElem {L : List (Iso × Bool)} (h : adjLinks L) :
    ∀ (i : ℕ) (hi : i + 1 < L.length), stepLink L[i] L[i + 1] := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    cases t with
    | nil => intro i hi; simp at hi
    | cons b s =>
      intro i hi
      cases i with
      | zero => exact h.1
      | succ i =>
        exact ih h.2 i (by simpa using hi)

lemma IsCyclicLink_getElem {L : List (Iso × Bool)} (h : IsCyclicLink L)
    (i : ℕ) (hi : i < L.length) :
    stepLink L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  rcases h with ⟨hne, hadj, hcyc⟩
  by_cases hlt : i + 1 < L.length
  · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    exact adjLinks_getElem hadj i hlt
  · have hi_eq : i = L.length - 1 := by omega
    have hmod : (i + 1) % L.length = 0 := by
      rw [show i + 1 = L.length by omega, Nat.mod_self]
    simp only [hmod]
    have hlast : L[i] = L.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1
    have hhead : L[0] = L.head hne := (List.head_eq_getElem hne).symm
    rw [hlast, hhead]
    exact hcyc

-- Group closure InGamma and S_all
inductive InGamma : Iso → Prop
  | one : InGamma Iso.one
  | mul_R {g : Iso} : InGamma g → InGamma (g.mul R7)
  | mul_F {g : Iso} : InGamma g → InGamma (g.mul F7)

lemma InGamma_Rpow : ∀ k : ℕ, InGamma (Rpow k)
  | 0 => by rw [Rpow_zero]; exact InGamma.one
  | k + 1 => by
    rw [← Rpow_add, Rpow_one]
    exact InGamma.mul_R (InGamma_Rpow k)

lemma InGamma_mul {g h : Iso} (hg : InGamma g) (hh : InGamma h) : InGamma (g.mul h) := by
  induction hh with
  | one => rw [Iso.mul_one]; exact hg
  | mul_R _ ih => rw [← Iso.mul_assoc]; exact InGamma.mul_R ih
  | mul_F _ ih => rw [← Iso.mul_assoc]; exact InGamma.mul_F ih

lemma InGamma_inv {g : Iso} (hg : InGamma g) : InGamma g.inv := by
  induction hg with
  | one =>
    have : Iso.one.inv = Iso.one := by
      apply Iso.ext; apply Mat3.ext <;> dsimp [Iso.inv, Iso.one, Mat3.one, Mat3.invSO] <;> ring
    rw [this]; exact InGamma.one
  | mul_R _ ih =>
    rw [Iso.inv_mul_eq, ← Rpow_one, Rpow_inv_eq 1 (by omega)]
    exact InGamma_mul (InGamma_Rpow 6) ih
  | mul_F _ ih =>
    rw [Iso.inv_mul_eq, F7_inv]
    exact InGamma_mul (by simpa [Iso.one_mul] using InGamma.mul_F InGamma.one) ih

lemma InGamma_layerList (d : ℕ) : ∀ x ∈ layerList d, InGamma x.1 := by
  induction d with
  | zero =>
    intro x hx
    rw [layerList_zero, List.mem_map] at hx
    rcases hx with ⟨m, _, rfl⟩
    exact InGamma.mul_F (InGamma_Rpow m.val)
  | succ d ih =>
    intro x hx
    rw [layerList_succ] at hx
    dsimp [expand] at hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨p, hp, hxp⟩
    have hgp := ih p hp
    cases hb : p.2 <;> simp only [expandOne, hb, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hxp
    · rcases hxp with rfl | rfl
      · exact InGamma_mul hgp (InGamma.mul_F (InGamma_Rpow 3))
      · exact InGamma_mul hgp (InGamma.mul_F (InGamma_Rpow 4))
    · rcases hxp with rfl | rfl | rfl
      · exact InGamma_mul hgp (InGamma.mul_F (InGamma_Rpow 3))
      · exact InGamma_mul hgp (InGamma.mul_F (InGamma_Rpow 4))
      · exact InGamma_mul hgp (InGamma.mul_F (InGamma_Rpow 5))

def InSAll (h : Iso) : Prop :=
  ∃ m : Fin 7, h = Rpow m.val ∨ ∃ d : ℕ, ∃ x ∈ layerList d, h = x.1.mul (Rpow m.val)

lemma InSAll_mul_R7 {h : Iso} (hh : InSAll h) : InSAll (h.mul R7) := by
  rcases hh with ⟨m, rfl | ⟨d, x, hx, rfl⟩⟩
  · refine ⟨⟨(m.val + 1) % 7, Nat.mod_lt _ (by omega)⟩, Or.inl ?_⟩
    rw [← Rpow_one, Rpow_add, Rpow_mod]
  · refine ⟨⟨(m.val + 1) % 7, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨d, x, hx, ?_⟩⟩
    rw [Iso.mul_assoc, ← Rpow_one, Rpow_add, Rpow_mod]

lemma InSAll_of_layer_Rpow {d : ℕ} {x : Iso × Bool} (hx : x ∈ layerList d) (k : ℕ) :
    InSAll (x.1.mul (Rpow k)) :=
  ⟨⟨k % 7, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨d, x, hx, by rw [Rpow_mod]⟩⟩

lemma InSAll_mul_F7 {h : Iso} (hh : InSAll h) : InSAll (h.mul F7) := by
  rcases hh with ⟨m, rfl | ⟨d, x, hx, rfl⟩⟩
  · refine ⟨⟨0, by omega⟩, Or.inr ⟨0, ((Rpow m.val).mul F7, true), ?_, by rw [Rpow_zero, Iso.mul_one]⟩⟩
    rw [layerList_zero, List.mem_map]
    exact ⟨m, List.mem_finRange m, rfl⟩
  · rw [Iso.mul_assoc]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hLlen : 0 < (layerList d).length := by linarith [layerList_length_ge_seven d]
    have hcyc := IsCyclicLink_layerList d
    let prevIdx := (i + (layerList d).length - 1) % (layerList d).length
    have hprev_lt : prevIdx < (layerList d).length := Nat.mod_lt _ hLlen
    have hprev_succ : (prevIdx + 1) % (layerList d).length = i := by
      dsimp [prevIdx]
      rw [Nat.mod_add_mod]
      have : i + (layerList d).length - 1 + 1 = i + (layerList d).length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hlink_prev : stepLink (layerList d)[prevIdx] (layerList d)[i] := by
      have := IsCyclicLink_getElem hcyc prevIdx hprev_lt
      simpa only [hprev_succ] using this
    have hnext_lt : (i + 1) % (layerList d).length < (layerList d).length := Nat.mod_lt _ hLlen
    have hlink_next : stepLink (layerList d)[i] ((layerList d)[(i + 1) % (layerList d).length]'hnext_lt) :=
      IsCyclicLink_getElem hcyc i hi
    have hprev_mem : (layerList d)[prevIdx] ∈ layerList d := List.getElem_mem hprev_lt
    have hnext_mem : ((layerList d)[(i + 1) % (layerList d).length]'hnext_lt) ∈ layerList d :=
      List.getElem_mem hnext_lt
    fin_cases m
    · rw [Rpow_zero, Iso.one_mul]
      cases d with
      | zero =>
        have hmem : (layerList 0)[i] ∈ (List.finRange 7).map (fun m => ((Rpow m.val).mul F7, true)) := by
          rw [← layerList_zero]; exact List.getElem_mem hi
        rw [List.mem_map] at hmem
        rcases hmem with ⟨r, _, heq⟩
        rw [← heq, Iso.mul_assoc, F7_sq, Iso.mul_one]
        exact ⟨r, Or.inl rfl⟩
      | succ d' =>
        have hmem : (layerList (d' + 1))[i] ∈ expand (layerList d') := by
          rw [← layerList_succ]; exact List.getElem_mem hi
        dsimp [expand] at hmem
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨p, hp, hxp⟩
        cases hb : p.2 <;> simp only [expandOne, hb, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hxp
        · rcases hxp with heq | heq <;> rw [heq]
          · simp only [M3, Iso.mul_assoc, F7_sq, Iso.mul_one]; exact InSAll_of_layer_Rpow hp 3
          · simp only [M4, Iso.mul_assoc, F7_sq, Iso.mul_one]; exact InSAll_of_layer_Rpow hp 4
        · rcases hxp with heq | heq | heq <;> rw [heq]
          · simp only [M3, Iso.mul_assoc, F7_sq, Iso.mul_one]; exact InSAll_of_layer_Rpow hp 3
          · simp only [M4, Iso.mul_assoc, F7_sq, Iso.mul_one]; exact InSAll_of_layer_Rpow hp 4
          · simp only [M5, Iso.mul_assoc, F7_sq, Iso.mul_one]; exact InSAll_of_layer_Rpow hp 5
    · dsimp [stepLink] at hlink_prev
      rw [← Iso.mul_assoc, ← hlink_prev, Iso.mul_assoc, Iso.mul_assoc, F7_sq, Iso.mul_one]
      exact InSAll_of_layer_Rpow hprev_mem _
    · dsimp [stepLink] at hlink_prev
      have h2 : (Rpow 2).mul F7 = (Rpow 1).mul ((Rpow 1).mul F7) := by
        rw [← Iso.mul_assoc, Rpow_add]
      rw [h2, ← Iso.mul_assoc, ← hlink_prev, Iso.mul_assoc, Iso.mul_assoc,
          ← Iso.mul_assoc F7 (Rpow 1) F7, F7_Rpow1_F7]
      cases hb : (layerList d)[prevIdx].2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Iso.mul_assoc (Rpow 5) (Rpow 6), Rpow_add, ← Rpow_mod 11]
        have hchild : ((layerList d)[prevIdx].1.mul M4, false) ∈ layerList (d + 1) := by
          rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
          refine ⟨(layerList d)[prevIdx], hprev_mem, ?_⟩
          simp [expandOne, hb]
        have heq : (layerList d)[prevIdx].1.mul ((Rpow 4).mul (F7.mul (Rpow 6))) =
            ((layerList d)[prevIdx].1.mul M4).mul (Rpow 6) := by
          simp [M4, Iso.mul_assoc]
        rw [heq]
        exact InSAll_of_layer_Rpow hchild 6
      · simp only [↓reduceIte]
        rw [← Iso.mul_assoc (Rpow 6) (Rpow 6), Rpow_add, ← Rpow_mod 12]
        have hchild : ((layerList d)[prevIdx].1.mul M5, false) ∈ layerList (d + 1) := by
          rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
          refine ⟨(layerList d)[prevIdx], hprev_mem, ?_⟩
          simp [expandOne, hb]
        have heq : (layerList d)[prevIdx].1.mul ((Rpow 5).mul (F7.mul (Rpow 6))) =
            ((layerList d)[prevIdx].1.mul M5).mul (Rpow 6) := by
          simp [M5, Iso.mul_assoc]
        rw [heq]
        exact InSAll_of_layer_Rpow hchild 6
    · have hchild : ((layerList d)[i].1.mul M3, true) ∈ layerList (d + 1) := by
        rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
        refine ⟨(layerList d)[i], List.getElem_mem hi, ?_⟩
        cases hb : (layerList d)[i].2 <;> simp [expandOne, hb]
      simpa [M3, Rpow_zero, Iso.mul_one] using InSAll_of_layer_Rpow hchild 0
    · have hchild : ((layerList d)[i].1.mul M4, (layerList d)[i].2) ∈ layerList (d + 1) := by
        rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
        refine ⟨(layerList d)[i], List.getElem_mem hi, ?_⟩
        cases hb : (layerList d)[i].2 <;> simp [expandOne, hb]
      simpa [M4, Rpow_zero, Iso.mul_one] using InSAll_of_layer_Rpow hchild 0
    · cases hb : (layerList d)[i].2
      · dsimp [stepLink] at hlink_next
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlink_next
        rw [hlink_next]
        exact InSAll_of_layer_Rpow hnext_mem 1
      · have hchild : ((layerList d)[i].1.mul M5, false) ∈ layerList (d + 1) := by
          rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
          refine ⟨(layerList d)[i], List.getElem_mem hi, ?_⟩
          simp [expandOne, hb]
        simpa [M5, Rpow_zero, Iso.mul_one] using InSAll_of_layer_Rpow hchild 0
    · cases hb : (layerList d)[i].2
      · cases d with
        | zero =>
          have hmem : (layerList 0)[i] ∈ (List.finRange 7).map (fun m => ((Rpow m.val).mul F7, true)) := by
            rw [← layerList_zero]; exact List.getElem_mem hi
          rw [List.mem_map] at hmem
          rcases hmem with ⟨_, _, heq⟩
          have : (layerList 0)[i].2 = true := by rw [← heq]
          rw [hb] at this; contradiction
        | succ d' =>
          have hmem : (layerList (d' + 1))[i] ∈ expand (layerList d') := by
            rw [← layerList_succ]; exact List.getElem_mem hi
          dsimp [expand] at hmem
          rw [List.mem_flatMap] at hmem
          rcases hmem with ⟨p, hp, hxp⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          have hcyc' := IsCyclicLink_layerList d'
          have hLlen' : 0 < (layerList d').length := by linarith [layerList_length_ge_seven d']
          have hlink_p := IsCyclicLink_getElem hcyc' j hj
          have hpnext_lt : (j + 1) % (layerList d').length < (layerList d').length := Nat.mod_lt _ hLlen'
          have hpnext_mem : ((layerList d')[(j + 1) % (layerList d').length]'hpnext_lt) ∈ layerList d' :=
            List.getElem_mem hpnext_lt
          dsimp [stepLink] at hlink_p
          cases hbp : (layerList d')[j].2
          · simp only [expandOne, hbp, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hxp
            rcases hxp with heq | heq
            · have : (layerList (d' + 1))[i].2 = true := by rw [heq]
              rw [hb] at this; contradiction
            · rw [heq]
              simp only [M4, Iso.mul_assoc]
              rw [← Iso.mul_assoc F7 (Rpow 6) F7, F7_Rpow6_F7,
                  ← Iso.mul_assoc (Rpow 4) (Rpow 1), Rpow_add]
              simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hlink_p
              have : (layerList d')[j].1.mul ((Rpow 5).mul (F7.mul (Rpow 1))) =
                  (((layerList d')[(j + 1) % (layerList d').length]'hpnext_lt).1).mul (Rpow 2) := by
                rw [← Iso.mul_assoc, ← Iso.mul_assoc,
                    show ((layerList d')[j].1.mul (Rpow 5)).mul F7 =
                      (layerList d')[j].1.mul ((Rpow 5).mul F7) from Iso.mul_assoc _ _ _,
                    hlink_p, Iso.mul_assoc, Rpow_add]
              rw [this]
              exact InSAll_of_layer_Rpow hpnext_mem 2
          · simp only [expandOne, hbp, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hxp
            rcases hxp with heq | heq | heq
            · have : (layerList (d' + 1))[i].2 = true := by rw [heq]
              rw [hb] at this; contradiction
            · have : (layerList (d' + 1))[i].2 = true := by rw [heq]
              rw [hb] at this; contradiction
            · rw [heq]
              simp only [M5, Iso.mul_assoc]
              rw [← Iso.mul_assoc F7 (Rpow 6) F7, F7_Rpow6_F7,
                  ← Iso.mul_assoc (Rpow 5) (Rpow 1), Rpow_add]
              simp only [hbp, ↓reduceIte] at hlink_p
              have : (layerList d')[j].1.mul ((Rpow 6).mul (F7.mul (Rpow 1))) =
                  (((layerList d')[(j + 1) % (layerList d').length]'hpnext_lt).1).mul (Rpow 2) := by
                rw [← Iso.mul_assoc, ← Iso.mul_assoc,
                    show ((layerList d')[j].1.mul (Rpow 6)).mul F7 =
                      (layerList d')[j].1.mul ((Rpow 6).mul F7) from Iso.mul_assoc _ _ _,
                    hlink_p, Iso.mul_assoc, Rpow_add]
              rw [this]
              exact InSAll_of_layer_Rpow hpnext_mem 2
      · dsimp [stepLink] at hlink_next
        simp only [hb, ↓reduceIte] at hlink_next
        rw [hlink_next]
        exact InSAll_of_layer_Rpow hnext_mem 1

lemma InGamma_imp_InSAll {h : Iso} (hh : InGamma h) : InSAll h := by
  induction hh with
  | one => exact ⟨⟨0, by omega⟩, Or.inl Rpow_zero.symm⟩
  | mul_R _ ih => exact InSAll_mul_R7 ih
  | mul_F _ ih => exact InSAll_mul_F7 ih

-- Master separation theorem
lemma mink_ge_C7_of_InGamma_ne {g1 g2 : Iso} (h1 : InGamma g1) (h2 : InGamma g2)
    (hne : g1.mat.apply O3 ≠ g2.mat.apply O3) :
    C7 ≤ mink (g1.mat.apply O3) (g2.mat.apply O3) := by
  have hh : InGamma (g1.inv.mul g2) := InGamma_mul (InGamma_inv h1) h2
  rcases InGamma_imp_InSAll hh with ⟨m, hm | ⟨d, x, hx, hm⟩⟩
  · exfalso
    apply hne
    have hO : (g1.inv.mul g2).mat.apply O3 = O3 := by rw [hm, Rpow_apply_O3]
    have h2' := congrArg g1.mat.apply hO
    rw [← Iso.apply_mul, ← Iso.mul_assoc, Iso.mul_inv_self, Iso.one_mul] at h2'
    exact h2'.symm
  · have hmink : mink (g1.mat.apply O3) (g2.mat.apply O3) = mink O3 (x.1.mat.apply O3) := by
      calc mink (g1.mat.apply O3) (g2.mat.apply O3)
          = mink (g1.inv.mat.apply (g1.mat.apply O3)) (g1.inv.mat.apply (g2.mat.apply O3)) :=
            (g1.inv.mink_apply _ _).symm
        _ = mink O3 ((g1.inv.mul g2).mat.apply O3) := by
            rw [← Iso.apply_mul, Iso.inv_mul_self, show Iso.one.mat = Mat3.one from rfl,
                Mat3.apply_one, ← Iso.apply_mul]
        _ = mink O3 (x.1.mat.apply O3) := by
            rw [hm, Iso.apply_mul, Rpow_apply_O3]
    rw [hmink]
    exact mink_O3_layerList hx

-- Part 7: Finite layer configuration, exact contact edge counting, and main theorem H1
noncomputable def frames (k : ℕ) : List Iso :=
  Iso.one :: (List.range k).flatMap (fun d => (layerList d).map Prod.fst)

noncomputable def verts (k : ℕ) : List Vec3 :=
  (frames k).map (fun g => g.mat.apply O3)

lemma frames_length_eq (k : ℕ) : (frames k).length = 7 * Nat.fib (2 * k + 1) - 6 := by
  have hsum : ((List.range k).flatMap (fun d => (layerList d).map Prod.fst)).length =
      7 * Nat.fib (2 * k + 1) - 7 := by
    induction k with
    | zero => simp [Nat.fib]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
          layerList_length]
      have hf : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Nat.fib_add_two]
      have hge := fib_ge_one (2 * k + 1) (by omega)
      omega
  dsimp [frames]
  rw [hsum]
  have hge := fib_ge_one (2 * k + 1) (by omega)
  omega

lemma frames_InGamma (k : ℕ) : ∀ g ∈ frames k, InGamma g := by
  intro g hg
  dsimp [frames] at hg
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  rcases hg with rfl | ⟨d, _, x, hx, rfl⟩
  · exact InGamma.one
  · exact InGamma_layerList d x hx

lemma verts_nodup (k : ℕ) : (verts k).Nodup := by
  dsimp [verts, frames]
  rw [List.map_cons, List.nodup_cons]
  constructor
  · rw [show Iso.one.mat.apply O3 = O3 from Mat3.apply_one O3,
        List.map_flatMap, List.mem_flatMap]
    rintro ⟨d, _, hmem⟩
    rw [List.map_map] at hmem
    exact O3_not_mem_layerList d hmem
  · rw [List.map_flatMap, List.nodup_flatMap]
    constructor
    · intro d _
      rw [List.map_map]
      exact layerList_verts_nodup d
    · exact (List.nodup_range (n := k)).imp (fun {d1 d2} hne v hv1 hv2 => by
        dsimp only at hv1 hv2
        rw [List.map_map] at hv1 hv2
        exact layerList_verts_disjoint hne v hv1 hv2)

-- Exact edge list for layers 0..k
noncomputable def horizEdges (d : ℕ) : List (Vec3 × Vec3) :=
  let L := layerList d
  (List.finRange L.length).map (fun i =>
    (L[i.val].1.mat.apply O3,
     (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by linarith [layerList_length_ge_seven d]))).1.mat.apply O3))

noncomputable def cwEdges : ℕ → List (Vec3 × Vec3)
  | 0 => (layerList 0).map (fun x => (O3, x.1.mat.apply O3))
  | d + 1 => (layerList d).flatMap (fun p =>
      (expandOne p).map (fun c => (p.1.mat.apply O3, c.1.mat.apply O3)))

noncomputable def ccwEdges : ℕ → List (Vec3 × Vec3)
  | 0 => []
  | d + 1 =>
    let L := layerList d
    (List.finRange L.length).map (fun i =>
      ((L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by linarith [layerList_length_ge_seven d]))).1.mat.apply O3,
       (L[i.val].1.mul (if L[i.val].2 then M5 else M4)).mat.apply O3))

noncomputable def layerEdges (d : ℕ) : List (Vec3 × Vec3) :=
  horizEdges d ++ cwEdges d ++ ccwEdges d

noncomputable def allEdges (k : ℕ) : List (Vec3 × Vec3) :=
  (List.range k).flatMap layerEdges

lemma horizEdges_length (d : ℕ) : (horizEdges d).length = (layerList d).length := by
  simp [horizEdges]

lemma cwEdges_length (d : ℕ) : (cwEdges d).length = (layerList d).length := by
  cases d with
  | zero => simp [cwEdges]
  | succ d' =>
    rw [layerList_succ]
    dsimp [cwEdges, expand]
    induction (layerList d') with
    | nil => rfl
    | cons p t ih => simp [List.flatMap_cons, ih]

lemma ccwEdges_length (d : ℕ) : (ccwEdges d).length = countA (layerList d) := by
  cases d with
  | zero =>
    have hc := (layerList_counts 0).1
    simp [ccwEdges, hc, Nat.fib]
  | succ d' =>
    simp only [ccwEdges, List.length_map, List.length_finRange]
    rw [layerList_succ, countA_expand, countB_add_countA]

lemma allEdges_length_real (k : ℕ) :
    ((allEdges k).length : ℝ) = (7 : ℝ) * (3 * (Nat.fib (2 * k + 1) : ℝ) - Nat.fib (2 * k) - 3) := by
  induction k with
  | zero =>
    simp [allEdges, Nat.fib]
  | succ k ih =>
    rw [allEdges, List.range_succ, List.flatMap_append, List.length_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    push_cast
    rw [show ((List.range k).flatMap layerEdges).length = (allEdges k).length from rfl, ih]
    dsimp [layerEdges]
    rw [List.length_append, List.length_append, horizEdges_length, cwEdges_length, ccwEdges_length,
        layerList_length, (layerList_counts k).1]
    have hf1 : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k + 2) := by rfl
    have hf2 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Nat.fib_add_two]
    rw [hf1, hf2]
    push_cast
    ring

-- Membership of vertices and mink = C7 for every edge
lemma mem_verts_O3 (k : ℕ) : O3 ∈ verts k := by
  dsimp [verts, frames]
  rw [List.map_cons, show Iso.one.mat.apply O3 = O3 from Mat3.apply_one O3]
  exact List.mem_cons_self

lemma mem_verts_of_layer {k d : ℕ} (hd : d < k) {x : Iso × Bool} (hx : x ∈ layerList d) :
    x.1.mat.apply O3 ∈ verts k := by
  dsimp [verts, frames]
  rw [List.map_cons]
  apply List.mem_cons_of_mem
  rw [List.map_flatMap, List.mem_flatMap]
  refine ⟨d, List.mem_range.mpr hd, ?_⟩
  rw [List.map_map, List.mem_map]
  exact ⟨x, hx, rfl⟩

lemma horizEdges_valid {k d : ℕ} (hd : d < k) {e : Vec3 × Vec3} (he : e ∈ horizEdges d) :
    e.1 ∈ verts k ∧ e.2 ∈ verts k ∧ mink e.1 e.2 = C7 := by
  dsimp [horizEdges] at he
  rw [List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  have hlen : 0 < (layerList d).length := by linarith [layerList_length_ge_seven d]
  have hi_next : (i.val + 1) % (layerList d).length < (layerList d).length := Nat.mod_lt _ hlen
  refine ⟨mem_verts_of_layer hd (List.getElem_mem i.isLt),
          mem_verts_of_layer hd (List.getElem_mem hi_next), ?_⟩
  have hlink := IsCyclicLink_getElem (IsCyclicLink_layerList d) i.val i.isLt
  dsimp [stepLink] at hlink
  have hnext : (layerList d)[(i.val + 1) % (layerList d).length].1.mat.apply O3 =
      ((layerList d)[i.val].1.mul ((Rpow (if (layerList d)[i.val].2 then 6 else 5)).mul F7)).mat.apply O3 := by
    rw [hlink, Iso.apply_mul, Rpow_apply_O3]
  rw [hnext, Iso.apply_mul, (layerList d)[i.val].1.mink_apply]
  exact mink_O3_Rpow_F7 _

lemma cwEdges_valid {k d : ℕ} (hd : d < k) {e : Vec3 × Vec3} (he : e ∈ cwEdges d) :
    e.1 ∈ verts k ∧ e.2 ∈ verts k ∧ mink e.1 e.2 = C7 := by
  cases d with
  | zero =>
    dsimp [cwEdges] at he
    rw [List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩
    refine ⟨mem_verts_O3 k, mem_verts_of_layer hd hx, ?_⟩
    rw [layerList_zero, List.mem_map] at hx
    rcases hx with ⟨m, _, rfl⟩
    exact mink_O3_Rpow_F7 m.val
  | succ d' =>
    dsimp [cwEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨p, hp, hc⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨c, hcp, rfl⟩
    have hc_mem : c ∈ layerList (d' + 1) := by
      rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]; exact ⟨p, hp, hcp⟩
    refine ⟨mem_verts_of_layer (by omega) hp, mem_verts_of_layer hd hc_mem, ?_⟩
    cases hb : p.2 <;> simp only [expandOne, hb, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hcp
    · rcases hcp with rfl | rfl
      · rw [Iso.apply_mul, p.1.mink_apply]; exact mink_O3_Rpow_F7 3
      · rw [Iso.apply_mul, p.1.mink_apply]; exact mink_O3_Rpow_F7 4
    · rcases hcp with rfl | rfl | rfl
      · rw [Iso.apply_mul, p.1.mink_apply]; exact mink_O3_Rpow_F7 3
      · rw [Iso.apply_mul, p.1.mink_apply]; exact mink_O3_Rpow_F7 4
      · rw [Iso.apply_mul, p.1.mink_apply]; exact mink_O3_Rpow_F7 5

lemma ccwEdges_valid {k d : ℕ} (hd : d < k) {e : Vec3 × Vec3} (he : e ∈ ccwEdges d) :
    e.1 ∈ verts k ∧ e.2 ∈ verts k ∧ mink e.1 e.2 = C7 := by
  cases d with
  | zero => simp [ccwEdges] at he
  | succ d' =>
    dsimp [ccwEdges] at he
    rw [List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    have hlen : 0 < (layerList d').length := by linarith [layerList_length_ge_seven d']
    have hi_next : (i.val + 1) % (layerList d').length < (layerList d').length := Nat.mod_lt _ hlen
    have hga_mem : ((layerList d')[i.val].1.mul (if (layerList d')[i.val].2 then M5 else M4), false) ∈
        layerList (d' + 1) := by
      rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
      refine ⟨(layerList d')[i.val], List.getElem_mem i.isLt, ?_⟩
      cases hb : (layerList d')[i.val].2 <;> simp [expandOne, hb]
    refine ⟨mem_verts_of_layer (by omega) (List.getElem_mem hi_next),
            mem_verts_of_layer hd hga_mem, ?_⟩
    have hlink := IsCyclicLink_getElem (IsCyclicLink_layerList d') i.val i.isLt
    dsimp [stepLink] at hlink
    have hrel : ((layerList d')[i.val].1.mul (if (layerList d')[i.val].2 then M5 else M4)).mul
        ((Rpow 6).mul F7) = (layerList d')[(i.val + 1) % (layerList d').length].1.mul (Rpow 2) := by
      cases hb : (layerList d')[i.val].2
      · simp only [Bool.false_eq_true, ↓reduceIte, M4]
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlink
        rw [Iso.mul_assoc, Iso.mul_assoc, ← Iso.mul_assoc F7 (Rpow 6) F7, F7_Rpow6_F7,
            ← Iso.mul_assoc (Rpow 4) (Rpow 1), Rpow_add, ← Iso.mul_assoc,
            ← Iso.mul_assoc ((layerList d')[i.val].1.mul (Rpow (4 + 1))) F7 (Rpow 1),
            show ((layerList d')[i.val].1.mul (Rpow (4 + 1))).mul F7 =
              (layerList d')[i.val].1.mul ((Rpow 5).mul F7) from Iso.mul_assoc _ _ _,
            hlink, Iso.mul_assoc, Rpow_add]
      · simp only [↓reduceIte, M5]
        simp only [hb, ↓reduceIte] at hlink
        rw [Iso.mul_assoc, Iso.mul_assoc, ← Iso.mul_assoc F7 (Rpow 6) F7, F7_Rpow6_F7,
            ← Iso.mul_assoc (Rpow 5) (Rpow 1), Rpow_add, ← Iso.mul_assoc,
            ← Iso.mul_assoc ((layerList d')[i.val].1.mul (Rpow (5 + 1))) F7 (Rpow 1),
            show ((layerList d')[i.val].1.mul (Rpow (5 + 1))).mul F7 =
              (layerList d')[i.val].1.mul ((Rpow 6).mul F7) from Iso.mul_assoc _ _ _,
            hlink, Iso.mul_assoc, Rpow_add]
    have hpnext_eq : (layerList d')[(i.val + 1) % (layerList d').length].1.mat.apply O3 =
        (((layerList d')[i.val].1.mul (if (layerList d')[i.val].2 then M5 else M4)).mul
          ((Rpow 6).mul F7)).mat.apply O3 := by
      rw [hrel, Iso.apply_mul, Rpow_apply_O3]
    rw [mink_comm, hpnext_eq, Iso.apply_mul,
        ((layerList d')[i.val].1.mul (if (layerList d')[i.val].2 then M5 else M4)).mink_apply]
    exact mink_O3_Rpow_F7 6

lemma allEdges_valid {k : ℕ} {e : Vec3 × Vec3} (he : e ∈ allEdges k) :
    e.1 ∈ verts k ∧ e.2 ∈ verts k ∧ mink e.1 e.2 = C7 := by
  dsimp [allEdges] at he
  rw [List.mem_flatMap] at he
  rcases he with ⟨d, hd, hde⟩
  rw [List.mem_range] at hd
  dsimp [layerEdges] at hde
  simp only [List.mem_append] at hde
  rcases hde with (h | h) | h
  · exact horizEdges_valid hd h
  · exact cwEdges_valid hd h
  · exact ccwEdges_valid hd h

-- Unordered edge Nodup via layer membership tags
def inLayer (v : Vec3) : ℕ → Prop
  | 0 => v = O3
  | d + 1 => v ∈ (layerList d).map (fun x => x.1.mat.apply O3)

lemma inLayer_unique {v : Vec3} {l1 l2 : ℕ} (h1 : inLayer v l1) (h2 : inLayer v l2) : l1 = l2 := by
  cases l1 with
  | zero =>
    cases l2 with
    | zero => rfl
    | succ d2 =>
      exfalso; dsimp [inLayer] at h1 h2; subst h1; exact O3_not_mem_layerList d2 h2
  | succ d1 =>
    cases l2 with
    | zero =>
      exfalso; dsimp [inLayer] at h1 h2; subst h2; exact O3_not_mem_layerList d1 h1
    | succ d2 =>
      by_contra hne
      exact layerList_verts_disjoint (by omega) v h1 h2

lemma horizEdges_layers {d : ℕ} {e : Vec3 × Vec3} (he : e ∈ horizEdges d) :
    inLayer e.1 (d + 1) ∧ inLayer e.2 (d + 1) := by
  dsimp [horizEdges] at he
  rw [List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  have hlen : 0 < (layerList d).length := by linarith [layerList_length_ge_seven d]
  exact ⟨List.mem_map_of_mem (List.getElem_mem i.isLt),
         List.mem_map_of_mem (List.getElem_mem (Nat.mod_lt _ hlen))⟩

lemma cwEdges_layers {d : ℕ} {e : Vec3 × Vec3} (he : e ∈ cwEdges d) :
    inLayer e.1 d ∧ inLayer e.2 (d + 1) := by
  cases d with
  | zero =>
    dsimp [cwEdges] at he; rw [List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩
    exact ⟨rfl, List.mem_map_of_mem hx⟩
  | succ d' =>
    dsimp [cwEdges] at he; rw [List.mem_flatMap] at he
    rcases he with ⟨p, hp, hc⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨c, hcp, rfl⟩
    have hc_mem : c ∈ layerList (d' + 1) := by
      rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]; exact ⟨p, hp, hcp⟩
    exact ⟨List.mem_map_of_mem hp, List.mem_map_of_mem hc_mem⟩

lemma ccwEdges_layers {d : ℕ} {e : Vec3 × Vec3} (he : e ∈ ccwEdges d) :
    inLayer e.1 d ∧ inLayer e.2 (d + 1) := by
  cases d with
  | zero => simp [ccwEdges] at he
  | succ d' =>
    dsimp [ccwEdges] at he; rw [List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    have hlen : 0 < (layerList d').length := by linarith [layerList_length_ge_seven d']
    have hga_mem : ((layerList d')[i.val].1.mul (if (layerList d')[i.val].2 then M5 else M4), false) ∈
        layerList (d' + 1) := by
      rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
      refine ⟨(layerList d')[i.val], List.getElem_mem i.isLt, ?_⟩
      cases hb : (layerList d')[i.val].2 <;> simp [expandOne, hb]
    exact ⟨List.mem_map_of_mem (List.getElem_mem (Nat.mod_lt _ hlen)),
           List.mem_map_of_mem hga_mem⟩

lemma layerList_getElem_inj (d : ℕ) {a b : ℕ} (ha : a < (layerList d).length)
    (hb : b < (layerList d).length)
    (h : (layerList d)[a].1.mat.apply O3 = (layerList d)[b].1.mat.apply O3) : a = b := by
  have hnodup := layerList_verts_nodup d
  have hmap : ((layerList d).map (fun x => x.1.mat.apply O3))[a]'(by simpa using ha) =
      ((layerList d).map (fun x => x.1.mat.apply O3))[b]'(by simpa using hb) := by
    simpa using h
  exact (List.Nodup.getElem_inj_iff hnodup).mp hmap

lemma succ_mod_ne_self {a m : ℕ} (ha : a < m) (hm : 2 ≤ m) : a ≠ (a + 1) % m := by
  by_cases hlt : a + 1 < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show a + 1 = m by omega, Nat.mod_self]; omega

lemma succ_mod_inj {a b m : ℕ} (ha : a < m) (hb : b < m) (h : (a + 1) % m = (b + 1) % m) : a = b := by
  by_cases h1 : a + 1 < m <;> by_cases h2 : b + 1 < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show b + 1 = m by omega, Nat.mod_self] at h; omega
  · rw [show a + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
  · omega

lemma succ_mod_no_two_cycle {a b m : ℕ} (ha : a < m) (hb : b < m) (hm : 3 ≤ m)
    (h1 : a = (b + 1) % m) (h2 : (a + 1) % m = b) : False := by
  by_cases hb1 : b + 1 < m <;> by_cases ha1 : a + 1 < m
  · rw [Nat.mod_eq_of_lt hb1] at h1; rw [Nat.mod_eq_of_lt ha1] at h2; omega
  · rw [Nat.mod_eq_of_lt hb1] at h1; rw [show a + 1 = m by omega, Nat.mod_self] at h2; omega
  · rw [show b + 1 = m by omega, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt ha1] at h2; omega
  · rw [show b + 1 = m by omega, Nat.mod_self] at h1; omega

lemma horizEdges_sym2_nodup (d : ℕ) :
    ((horizEdges d).map (fun e => s(e.1, e.2))).Nodup := by
  dsimp [horizEdges]
  rw [List.map_map]
  have hge7 := layerList_length_ge_seven d
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
  intro i _ j _ heq
  dsimp [Function.comp] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · ext; exact layerList_getElem_inj d i.isLt j.isLt h1
  · exfalso
    have e1 := layerList_getElem_inj d i.isLt (Nat.mod_lt _ (by omega)) h1
    have e2 := layerList_getElem_inj d (Nat.mod_lt _ (by omega)) j.isLt h2
    exact succ_mod_no_two_cycle i.isLt j.isLt (by omega) e1 e2

lemma cwEdges_snd_map (d : ℕ) :
    (cwEdges d).map Prod.snd = (layerList d).map (fun x => x.1.mat.apply O3) := by
  cases d with
  | zero =>
    dsimp [cwEdges]; rw [List.map_map]; rfl
  | succ d' =>
    rw [layerList_succ]
    dsimp [cwEdges, expand]
    rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext p
    rw [List.map_map]; rfl

lemma cwEdges_sym2_nodup (d : ℕ) :
    ((cwEdges d).map (fun e => s(e.1, e.2))).Nodup := by
  have hsnd : ((cwEdges d).map Prod.snd).Nodup := by
    rw [cwEdges_snd_map]; exact layerList_verts_nodup d
  rw [List.Nodup, List.pairwise_map] at hsnd ⊢
  refine hsnd.imp_of_mem (fun {e1 e2} h1 h2 hne heq => ?_)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h⟩ | ⟨h, _⟩
  · exact hne h
  · have hl1 := cwEdges_layers h1
    have hl2 := cwEdges_layers h2
    have := inLayer_unique hl1.1 (h ▸ hl2.2)
    omega

lemma ccwEdges_sym2_nodup (d : ℕ) :
    ((ccwEdges d).map (fun e => s(e.1, e.2))).Nodup := by
  cases d with
  | zero => simp [ccwEdges]
  | succ d' =>
    dsimp [ccwEdges]
    rw [List.map_map]
    have hge7 := layerList_length_ge_seven d'
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro i _ j _ heq
    dsimp [Function.comp] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have e1 := layerList_getElem_inj d' (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
      ext
      exact succ_mod_inj i.isLt j.isLt e1
    · exfalso
      have hmi : (i.val + 1) % (layerList d').length < (layerList d').length :=
        Nat.mod_lt _ (by omega)
      have hl1 : inLayer ((layerList d')[(i.val + 1) % (layerList d').length]'hmi |>.1.mat.apply O3) (d' + 1) :=
        List.mem_map_of_mem (List.getElem_mem hmi)
      have hga_mem : ((layerList d')[j.val].1.mul (if (layerList d')[j.val].2 then M5 else M4), false) ∈
          layerList (d' + 1) := by
        rw [layerList_succ]; dsimp [expand]; rw [List.mem_flatMap]
        refine ⟨(layerList d')[j.val], List.getElem_mem j.isLt, ?_⟩
        cases hb : (layerList d')[j.val].2 <;> simp [expandOne, hb]
      have hl2 : inLayer (((layerList d')[j.val].1.mul (if (layerList d')[j.val].2 then M5 else M4)).mat.apply O3) (d' + 2) :=
        List.mem_map_of_mem hga_mem
      have := inLayer_unique hl1 (h1 ▸ hl2)
      omega

lemma nodup_flatMap_idx_eq {α β : Type*} {L : List α} {f : α → List β}
    (hnd : (L.flatMap f).Nodup) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    {b : β} (hbi : b ∈ f L[i]) (hbj : b ∈ f L[j]) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hj' : j' < t.length := by simpa using hj
        have hmem_t : b ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[j']'hj', List.getElem_mem hj', hbj⟩
        exact hnd.2.2 b hbi b hmem_t rfl
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hi' : i' < t.length := by simpa using hi
        have hmem_t : b ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[i']'hi', List.getElem_mem hi', hbi⟩
        exact hnd.2.2 b hbj b hmem_t rfl
      | succ j' =>
        congr 1
        exact ih hnd.2.1 (by simpa using hi) (by simpa using hj) hbi hbj

lemma cwEdges_ccwEdges_disj (d : ℕ) :
    ∀ s1 ∈ (cwEdges d).map (fun e => s(e.1, e.2)),
      ∀ s2 ∈ (ccwEdges d).map (fun e => s(e.1, e.2)), s1 ≠ s2 := by
  cases d with
  | zero => intro _ _ _ h2; simp [ccwEdges] at h2
  | succ d' =>
    intro s1 h1 s2 h2 heq
    subst heq
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨e1, he1, rfl⟩
    rcases h2 with ⟨e2, he2, heq2⟩
    have hl1 := cwEdges_layers he1
    have hl2 := ccwEdges_layers he2
    rw [Sym2.eq_iff] at heq2
    have hpair : e1.1 = e2.1 ∧ e1.2 = e2.2 := by
      rcases heq2 with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨h1.symm, h2.symm⟩
      · exfalso; have := inLayer_unique hl2.1 (h1 ▸ hl1.2); omega
    dsimp [cwEdges] at he1
    rw [List.mem_flatMap] at he1
    rcases he1 with ⟨p, hp, hce1⟩
    rw [List.mem_map] at hce1
    rcases hce1 with ⟨c1, hc1, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    dsimp [ccwEdges] at he2
    rw [List.mem_map] at he2
    rcases he2 with ⟨i, _, rfl⟩
    dsimp only at hpair
    have hnd : ((layerList d').flatMap (fun q => (expandOne q).map (fun x => x.1.mat.apply O3))).Nodup := by
      have h := layerList_verts_nodup (d' + 1)
      rw [layerList_succ] at h
      dsimp [expand] at h
      rwa [List.map_flatMap] at h
    have hb_j : c1.1.mat.apply O3 ∈ (expandOne (layerList d')[j]).map (fun x => x.1.mat.apply O3) :=
      List.mem_map_of_mem hc1
    have hc2 : ((layerList d')[i.val].1.mul (if (layerList d')[i.val].2 then M5 else M4), false) ∈
        expandOne (layerList d')[i.val] := by
      cases hb : (layerList d')[i.val].2 <;> simp [expandOne, hb]
    have hb_i : c1.1.mat.apply O3 ∈ (expandOne (layerList d')[i.val]).map (fun x => x.1.mat.apply O3) := by
      rw [hpair.2]
      exact List.mem_map_of_mem hc2
    have hji : j = i.val := nodup_flatMap_idx_eq hnd hj i.isLt hb_j hb_i
    subst hji
    have hge7 := layerList_length_ge_seven d'
    have hsame := layerList_getElem_inj d' hj (Nat.mod_lt _ (by omega)) hpair.1
    exact succ_mod_ne_self hj (by omega) hsame

lemma layerEdges_sym2_nodup (d : ℕ) :
    ((layerEdges d).map (fun e => s(e.1, e.2))).Nodup := by
  dsimp [layerEdges]
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨horizEdges_sym2_nodup d, cwEdges_sym2_nodup d, ?_⟩, ccwEdges_sym2_nodup d, ?_⟩
  · intro s1 h1 s2 h2 heq; subst heq
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨e1, he1, rfl⟩
    rcases h2 with ⟨e2, he2, heq2⟩
    have hl1 := horizEdges_layers he1
    have hl2 := cwEdges_layers he2
    rw [Sym2.eq_iff] at heq2
    rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩
    · have := inLayer_unique hl2.1 (h ▸ hl1.1); omega
    · have := inLayer_unique hl2.1 (h ▸ hl1.2); omega
  · intro s1 h1 s2 h2 heq; subst heq
    rw [List.mem_append] at h1
    rcases h1 with h1 | h1
    · rw [List.mem_map] at h1 h2
      rcases h1 with ⟨e1, he1, rfl⟩
      rcases h2 with ⟨e2, he2, heq2⟩
      have hl1 := horizEdges_layers he1
      have hl2 := ccwEdges_layers he2
      rw [Sym2.eq_iff] at heq2
      rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩
      · have := inLayer_unique hl2.1 (h ▸ hl1.1); omega
      · have := inLayer_unique hl2.1 (h ▸ hl1.2); omega
    · exact cwEdges_ccwEdges_disj d _ h1 _ h2 rfl

lemma layerEdges_sym2_disj {d1 d2 : ℕ} (hne : d1 ≠ d2) :
    ∀ s1 ∈ (layerEdges d1).map (fun e => s(e.1, e.2)),
      ∀ s2 ∈ (layerEdges d2).map (fun e => s(e.1, e.2)), s1 ≠ s2 := by
  intro s1 h1 s2 h2 heq; subst heq
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨e1, he1, rfl⟩
  rcases h2 with ⟨e2, he2, heq2⟩
  have hmax : ∀ {d : ℕ} {e : Vec3 × Vec3}, e ∈ layerEdges d →
      (inLayer e.1 (d + 1) ∧ inLayer e.2 (d + 1)) ∨ (inLayer e.1 d ∧ inLayer e.2 (d + 1)) := by
    intro d e he
    dsimp [layerEdges] at he
    simp only [List.mem_append] at he
    rcases he with (h | h) | h
    · exact Or.inl (horizEdges_layers h)
    · exact Or.inr (cwEdges_layers h)
    · exact Or.inr (ccwEdges_layers h)
  have hl1 := hmax he1
  have hl2 := hmax he2
  rw [Sym2.eq_iff] at heq2
  rcases hl1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hl2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
  rcases heq2 with ⟨p, q⟩ | ⟨p, q⟩
  · exact hne (by have := inLayer_unique a2 (p ▸ a1); omega)
  · exact hne (by have := inLayer_unique a2 (p ▸ b1); omega)
  · have hA := inLayer_unique a2 (p ▸ a1); have hB := inLayer_unique b2 (q ▸ b1); omega
  · have hA := inLayer_unique a2 (p ▸ b1); have hB := inLayer_unique b2 (q ▸ a1); omega
  · have hA := inLayer_unique a2 (p ▸ a1); have hB := inLayer_unique b2 (q ▸ b1); omega
  · have hA := inLayer_unique a2 (p ▸ b1); have hB := inLayer_unique b2 (q ▸ a1); omega
  · exact hne (by have := inLayer_unique a2 (p ▸ a1); omega)
  · have hA := inLayer_unique a2 (p ▸ b1); have hB := inLayer_unique b2 (q ▸ a1); omega

lemma allEdges_sym2_nodup (k : ℕ) :
    ((allEdges k).map (fun e => s(e.1, e.2))).Nodup := by
  dsimp [allEdges]
  rw [List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro d _; exact layerEdges_sym2_nodup d
  · exact (List.nodup_range (n := k)).imp (fun {d1 d2} hne s hs1 hs2 =>
      layerEdges_sym2_disj hne s hs1 s hs2 rfl)

-- Main lower bound for a fixed k
lemma maxContacts_ge_allEdges (k : ℕ) :
    (allEdges k).length ≤ maxContacts orderSevenDiameter (7 * Nat.fib (2 * k + 1) - 6) := by
  set n := 7 * Nat.fib (2 * k + 1) - 6 with hn_def
  have hflen : (frames k).length = n := frames_length_eq k
  have hvlen : (verts k).length = n := by dsimp [verts]; rw [List.length_map, hflen]
  let pt : Fin n → Vec3 := fun i => (frames k)[i.val]'(by omega) |>.mat.apply O3
  have hpt_eq : ∀ i : Fin n, pt i = (verts k)[i.val]'(by omega) := by
    intro i
    simp only [pt, verts, List.getElem_map]
  have hpt_H : ∀ i : Fin n, isHPoint (pt i) := fun i =>
    ((frames k)[i.val]'(by omega)).isHPoint_apply isHPoint_O3
  let centers : Fin n → Disk := fun i => toDisk (pt i) (hpt_H i)
  have hsep : ∀ i j : Fin n, i ≠ j →
      orderSevenDiameter ≤ hyperbolicDistance (centers i) (centers j) := by
    intro i j hij
    rw [orderSeven_le_dist_iff (hpt_H i) (hpt_H j)]
    have h1 : InGamma ((frames k)[i.val]'(by omega)) :=
      frames_InGamma k _ (List.getElem_mem _)
    have h2 : InGamma ((frames k)[j.val]'(by omega)) :=
      frames_InGamma k _ (List.getElem_mem _)
    have hne : pt i ≠ pt j := by
      intro heq
      rw [hpt_eq, hpt_eq] at heq
      have hidx := (List.Nodup.getElem_inj_iff (verts_nodup k)).mp heq
      exact hij (Fin.ext hidx)
    exact mink_ge_C7_of_InGamma_ne h1 h2 hne
  let E : Set (Fin n × Fin n) :=
    {ij | ij.1 < ij.2 ∧ hyperbolicDistance (centers ij.1) (centers ij.2) = orderSevenDiameter}
  have hcard_le : (allEdges k).length ≤ E.ncard := by
    classical
    let S : Finset (Sym2 Vec3) := ((allEdges k).map (fun e => s(e.1, e.2))).toFinset
    let T : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun ij => ij.1 < ij.2 ∧
        hyperbolicDistance (centers ij.1) (centers ij.2) = orderSevenDiameter)
    have hScard : S.card = (allEdges k).length := by
      dsimp [S]
      rw [List.toFinset_card_of_nodup (allEdges_sym2_nodup k), List.length_map]
    have hTcard : E.ncard = T.card := by
      have hset : (T : Set (Fin n × Fin n)) = E := by
        ext ij; simp [T, E]
      rw [← hset, Set.ncard_coe_finset]
    rw [← hScard, hTcard]
    refine Finset.card_le_card_of_surjOn (fun ij => s(pt ij.1, pt ij.2)) ?_
    intro s hs
    dsimp [S] at hs
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hs
    rcases hs with ⟨e, he, rfl⟩
    obtain ⟨hu, hv, hmink⟩ := allEdges_valid he
    obtain ⟨i1, hi1, hve1⟩ := List.getElem_of_mem hu
    obtain ⟨i2, hi2, hve2⟩ := List.getElem_of_mem hv
    let f1 : Fin n := ⟨i1, by omega⟩
    let f2 : Fin n := ⟨i2, by omega⟩
    have hf1 : pt f1 = e.1 := by rw [hpt_eq]; exact hve1
    have hf2 : pt f2 = e.2 := by rw [hpt_eq]; exact hve2
    have hne : f1 ≠ f2 := by
      intro h
      have he12 : e.1 = e.2 := by rw [← hf1, ← hf2, h]
      have h1 : mink e.1 e.1 = 1 := by
        rw [mink_self, ← hf1]; exact (hpt_H f1).2
      rw [← he12, h1] at hmink
      linarith [C7_gt_one]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(f1, f2), ?_, by simp [hf1, hf2]⟩
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hlt, ?_⟩
      rw [dist_eq_orderSeven_iff (hpt_H f1) (hpt_H f2), hf1, hf2]
      exact hmink
    · refine ⟨(f2, f1), ?_, by simp [hf1, hf2, Sym2.eq_swap]⟩
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hgt, ?_⟩
      rw [dist_eq_orderSeven_iff (hpt_H f2) (hpt_H f1), hf1, hf2, mink_comm]
      exact hmink
  have hmem : E.ncard ∈ {e | ∃ cs : Fin n → Disk,
      (∀ (i j : Fin n), i ≠ j → orderSevenDiameter ≤ hyperbolicDistance (cs i) (cs j)) ∧
      e = {ij : Fin n × Fin n | ij.1 < ij.2 ∧
        hyperbolicDistance (cs ij.1) (cs ij.2) = orderSevenDiameter}.ncard} :=
    ⟨centers, hsep, rfl⟩
  have hbdd : BddAbove {e | ∃ cs : Fin n → Disk,
      (∀ (i j : Fin n), i ≠ j → orderSevenDiameter ≤ hyperbolicDistance (cs i) (cs j)) ∧
      e = {ij : Fin n × Fin n | ij.1 < ij.2 ∧
        hyperbolicDistance (cs ij.1) (cs ij.2) = orderSevenDiameter}.ncard} := by
    refine ⟨n * n, ?_⟩
    rintro e ⟨cs, _, rfl⟩
    calc {ij : Fin n × Fin n | ij.1 < ij.2 ∧
            hyperbolicDistance (cs ij.1) (cs ij.2) = orderSevenDiameter}.ncard
        ≤ (Set.univ : Set (Fin n × Fin n)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card (Fin n × Fin n) := Set.ncard_univ (Fin n × Fin n)
      _ = n * n := by simp [Nat.card_eq_fintype_card]
  exact hcard_le.trans (le_csSup hbdd hmem)

end OMA.P_arxiv_2512_24832_R1_H4_R1_H1

theorem OMA.solution : OMA.R_arxiv_2512_24832_R1_H4_R1.H1 := by
  intro k
  rw [← OMA.P_arxiv_2512_24832_R1_H4_R1_H1.allEdges_length_real k]
  exact_mod_cast OMA.P_arxiv_2512_24832_R1_H4_R1_H1.maxContacts_ge_allEdges k
