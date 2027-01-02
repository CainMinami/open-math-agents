import OMAStatements.S_arxiv_2307_03312_c2
import Mathlib

/-!
Proof of arxiv-2307.03312-c2. The theorem is due to M. V. de Hoop, J. Ilmavirta, M. Lassas and A. Varilly-Alvarado,
theorem Generic Reconstruction of https://arxiv.org/abs/2307.03312, who prove it with blow-ups, semicontinuity and
Groebner bases; the companions are those of the paper (and of Helbig and Carcione in the orthorhombic case). The
argument below is a direct elimination with explicit nondegeneracy polynomials.
-/

namespace C2R

open OMA.S_arxiv_2307_03312_c2

theorem core2 (a11 a12 a13 a22 a23 a33 c11 c12 c13 c22 c23 c33 : ℝ)
    (hS : a13 + a23 ≠ 0) (hD : a22 - a11 ≠ 0)
    (hR : 2 * (a13 + a23) ^ 2 * (a23 - a13) - (a22 - a11) * (a13 + a23) * (a12 + 2 * a33 - a11)
      + a13 * (a22 - a11) ^ 2 ≠ 0)
    (ht : ∀ x z : ℝ, (c11 * x ^ 2 + 2 * c13 * x * z + c33 * z ^ 2)
        + (c33 * x ^ 2 + 2 * c23 * x * z + c22 * z ^ 2)
      = (a11 * x ^ 2 + 2 * a13 * x * z + a33 * z ^ 2)
        + (a33 * x ^ 2 + 2 * a23 * x * z + a22 * z ^ 2))
    (hd : ∀ x z : ℝ, (c11 * x ^ 2 + 2 * c13 * x * z + c33 * z ^ 2)
        * (c33 * x ^ 2 + 2 * c23 * x * z + c22 * z ^ 2)
        - (c13 * x ^ 2 + (c12 + c33) * x * z + c23 * z ^ 2) ^ 2
      = (a11 * x ^ 2 + 2 * a13 * x * z + a33 * z ^ 2)
        * (a33 * x ^ 2 + 2 * a23 * x * z + a22 * z ^ 2)
        - (a13 * x ^ 2 + (a12 + a33) * x * z + a23 * z ^ 2) ^ 2) :
    c11 = a11 ∧ c12 = a12 ∧ c13 = a13 ∧ c22 = a22 ∧ c23 = a23 ∧ c33 = a33 := by
  have t1 := ht 1 0
  have t2 := ht 0 1
  have t3 := ht 1 1
  have d1 := hd 1 0
  have d7 := hd 0 1
  have e1 := hd 1 1
  have e2 := hd 1 (-1)
  have e3 := hd 2 1
  have e4 := hd 2 (-1)
  obtain ⟨u, rfl⟩ : ∃ u, c33 = a33 - u := ⟨a33 - c33, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, c13 = a13 + v := ⟨c13 - a13, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, c12 = a12 + w := ⟨c12 - a12, by ring⟩
  obtain rfl : c11 = a11 + u := by linarith
  obtain rfl : c22 = a22 + u := by linarith
  obtain rfl : c23 = a23 - v := by linarith
  have K1 : u * (a22 - a11) = 2 * v * (a13 + a23) := by linear_combination d1 - d7
  have K3 : u * (a33 - a11) - 2 * a13 * v = u ^ 2 + v ^ 2 := by linear_combination d1
  have K4 : u * a23 - v * (a11 + a12) - w * a13 = v * (u + w) := by
    linear_combination ((e3 - e4) - 2 * (e1 - e2)) / 24
  have K2 : w * (a13 + a23) = u * (a13 + a23) + v * (a22 - a11) := by
    linear_combination (-1 / 4) * (e1 - e2)
  obtain ⟨t, rfl⟩ : ∃ t, v = (a22 - a11) * t := ⟨v / (a22 - a11), by field_simp⟩
  obtain rfl : u = 2 * (a13 + a23) * t := by
    apply mul_right_cancel₀ hD
    linear_combination K1
  have M3 : t * (2 * (a13 + a23) * (a33 - a11) - 2 * a13 * (a22 - a11)
      - t * (4 * (a13 + a23) ^ 2 + (a22 - a11) ^ 2)) = 0 := by linear_combination K3
  have M4 : t * (2 * (a13 + a23) ^ 2 * a23 - (a22 - a11) * (a13 + a23) * (a11 + a12)
      - a13 * (2 * (a13 + a23) ^ 2 + (a22 - a11) ^ 2)
      - (a22 - a11) * t * (4 * (a13 + a23) ^ 2 + (a22 - a11) ^ 2)) = 0 := by
    linear_combination (a13 + a23) * K4 + (a13 + (a22 - a11) * t) * K2
  have ht0 : t = 0 := by
    by_contra h
    have N3 := (mul_eq_zero.mp M3).resolve_left h
    have N4 := (mul_eq_zero.mp M4).resolve_left h
    apply hR
    linear_combination N4 - (a22 - a11) * N3
  subst ht0
  have hw : w = 0 := by
    apply mul_right_cancel₀ hS
    linear_combination K2
  subst hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem sqlem (a b c d e l m n : ℝ)
    (h : ∀ z : ℝ, a + b * z + c * z ^ 2 + d * z ^ 3 + e * z ^ 4 = (l + m * z + n * z ^ 2) ^ 2) :
    b ^ 2 * e - d ^ 2 * a = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  have ha : a = l ^ 2 := by linear_combination h0
  have hb : b = 2 * l * m := by linear_combination (8 * (h1 - h2) - (h3 - h4)) / 12
  have hd : d = 2 * m * n := by linear_combination ((h3 - h4) - 2 * (h1 - h2)) / 12
  have he : e = n ^ 2 := by linear_combination (h3 + h4 - 4 * (h1 + h2) + 6 * h0) / 24
  rw [ha, hb, hd, he]; ring

theorem prodlem (f g : Polynomial ℝ) (h : ∀ x, f.eval x * g.eval x = 0) :
    (∀ x, f.eval x = 0) ∨ (∀ x, g.eval x = 0) := by
  have h0 : f * g = 0 := Polynomial.funext fun x => by simpa using h x
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; intro x; simp [h1]
  · right; intro x; simp [h1]

/-- Voigt parameters of a monoclinic tensor. -/
structure Par where
  (b11 b12 b13 b15 b22 b23 b25 b33 b35 b44 b46 b55 b66 : ℝ)

def G11 (b : Par) (x y z : ℝ) : ℝ := b.b11 * x ^ 2 + b.b66 * y ^ 2 + b.b55 * z ^ 2 + 2 * b.b15 * x * z
def G22 (b : Par) (x y z : ℝ) : ℝ := b.b66 * x ^ 2 + b.b22 * y ^ 2 + b.b44 * z ^ 2 + 2 * b.b46 * x * z
def G33 (b : Par) (x y z : ℝ) : ℝ := b.b55 * x ^ 2 + b.b44 * y ^ 2 + b.b33 * z ^ 2 + 2 * b.b35 * x * z
def G12 (b : Par) (x y z : ℝ) : ℝ := (b.b12 + b.b66) * x * y + (b.b25 + b.b46) * y * z
def G23 (b : Par) (x y z : ℝ) : ℝ := (b.b25 + b.b46) * x * y + (b.b23 + b.b44) * y * z
def G13 (b : Par) (x y z : ℝ) : ℝ :=
  b.b15 * x ^ 2 + b.b46 * y ^ 2 + b.b35 * z ^ 2 + (b.b13 + b.b55) * x * z
def TT (b : Par) (x y z : ℝ) : ℝ := G11 b x y z + G22 b x y z + G33 b x y z
def EE (b : Par) (x y z : ℝ) : ℝ :=
  G11 b x y z * G22 b x y z + G11 b x y z * G33 b x y z + G22 b x y z * G33 b x y z
    - G12 b x y z ^ 2 - G13 b x y z ^ 2 - G23 b x y z ^ 2
def DD (b : Par) (x y z : ℝ) : ℝ :=
  G11 b x y z * G22 b x y z * G33 b x y z + 2 * G12 b x y z * G13 b x y z * G23 b x y z
    - G11 b x y z * G23 b x y z ^ 2 - G22 b x y z * G13 b x y z ^ 2 - G33 b x y z * G12 b x y z ^ 2

def Same (c b : Par) : Prop := ∀ x y z : ℝ, TT c x y z = TT b x y z ∧ EE c x y z = EE b x y z ∧
  DD c x y z = DD b x y z

theorem rootlem {p q r p' q' r' : ℝ} (h1 : p' + q' + r' = p + q + r)
    (h2 : p' * q' + p' * r' + q' * r' = p * q + p * r + q * r) (h3 : p' * q' * r' = p * q * r) :
    p' = p ∨ p' = q ∨ p' = r := by
  have : (p' - p) * ((p' - q) * (p' - r)) = 0 := by
    linear_combination p' ^ 2 * h1 - p' * h2 + h3
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · rcases mul_eq_zero.mp h with h | h
    · right; left; linarith
    · right; right; linarith

theorem picklem {x p q r s t : ℝ} (i : x = p ∨ x = q ∨ x = r) (j : x = p ∨ x = s ∨ x = t)
    (h1 : q ≠ s) (h2 : q ≠ t) (h3 : r ≠ s) (h4 : r ≠ t) : x = p := by
  rcases i with i | i | i
  · exact i
  · rcases j with j | j | j
    · exact j
    · exact absurd (i.symm.trans j) h1
    · exact absurd (i.symm.trans j) h2
  · rcases j with j | j | j
    · exact j
    · exact absurd (i.symm.trans j) h3
    · exact absurd (i.symm.trans j) h4

/-- changing signs of the off-diagonal entries -/
def comp1 (b : Par) : Par := { b with b12 := -b.b12 - 2 * b.b66, b23 := -b.b23 - 2 * b.b44, b25 := -b.b25 - 2 * b.b46 }
def comp2 (b : Par) : Par := { b with b12 := -b.b12 - 2 * b.b66, b13 := -b.b13 - 2 * b.b55 }
def comp3 (b : Par) : Par := { b with b13 := -b.b13 - 2 * b.b55, b23 := -b.b23 - 2 * b.b44 }

def Orth (b : Par) : Prop := b.b15 = 0 ∧ b.b25 = 0 ∧ b.b35 = 0 ∧ b.b46 = 0

theorem same_comp1 (b : Par) : Same (comp1 b) b := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩ <;> simp only [TT, EE, DD, G11, G22, G33, G12, G13, G23, comp1] <;> ring

theorem same_comp2 (b : Par) (h : Orth b) : Same (comp2 b) b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro x y z
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [TT, EE, DD, G11, G22, G33, G12, G13, G23, comp2, h1, h2, h3, h4] <;> ring

theorem same_comp3 (b : Par) (h : Orth b) : Same (comp3 b) b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro x y z
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [TT, EE, DD, G11, G22, G33, G12, G13, G23, comp3, h1, h2, h3, h4] <;> ring

theorem coreO (b c : Par) (hb : Orth b) (hc : Orth c) (H : Same c b)
    (n1 : b.b11 ≠ b.b22) (n2 : b.b11 ≠ b.b44) (n3 : b.b55 ≠ b.b22) (n4 : b.b55 ≠ b.b44)
    (n5 : b.b11 ≠ b.b33) (n6 : b.b66 ≠ b.b44) (n7 : b.b66 ≠ b.b33) (n8 : b.b66 ≠ b.b55)
    (n9 : b.b22 ≠ b.b55) (n10 : b.b22 ≠ b.b33)
    (A0 : b.b12 + b.b66 ≠ 0) (B0 : b.b13 + b.b55 ≠ 0) :
    c = b ∨ c = comp1 b ∨ c = comp2 b ∨ c = comp3 b := by
  obtain ⟨b11, b12, b13, b15, b22, b23, b25, b33, b35, b44, b46, b55, b66⟩ := b
  obtain ⟨c11, c12, c13, c15, c22, c23, c25, c33, c35, c44, c46, c55, c66⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := hb
  obtain ⟨h1', h2', h3', h4'⟩ := hc
  simp only at h1 h2 h3 h4 h1' h2' h3' h4' n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 A0 B0
  subst h1 h2 h3 h4 h1' h2' h3' h4'
  simp only [Same, TT, EE, DD, G11, G22, G33, G12, G13, G23] at H
  obtain ⟨x1, x2, x3⟩ := H 1 0 0
  obtain ⟨y1, y2, y3⟩ := H 0 1 0
  obtain ⟨z1, z2, z3⟩ := H 0 0 1
  have r66 : c66 = b66 := by
    have i := rootlem (p := b66) (q := b11) (r := b55) (p' := c66) (q' := c11) (r' := c55)
      (by linarith) (by linarith) (by linarith)
    have j := rootlem (p := b66) (q := b22) (r := b44) (p' := c66) (q' := c22) (r' := c44)
      (by linarith) (by linarith) (by linarith)
    exact picklem i j n1 n2 n3 n4
  have r55 : c55 = b55 := by
    have i := rootlem (p := b55) (q := b11) (r := b66) (p' := c55) (q' := c11) (r' := c66)
      (by linarith) (by linarith) (by linarith)
    have j := rootlem (p := b55) (q := b33) (r := b44) (p' := c55) (q' := c33) (r' := c44)
      (by linarith) (by linarith) (by linarith)
    exact picklem i j n5 n2 n7 n6
  have r44 : c44 = b44 := by
    have i := rootlem (p := b44) (q := b22) (r := b66) (p' := c44) (q' := c22) (r' := c66)
      (by linarith) (by linarith) (by linarith)
    have j := rootlem (p := b44) (q := b33) (r := b55) (p' := c44) (q' := c33) (r' := c55)
      (by linarith) (by linarith) (by linarith)
    exact picklem i j n10 n9 n7 n8
  subst r66 r55 r44
  obtain rfl : c11 = b11 := by linarith
  obtain rfl : c22 = b22 := by linarith
  obtain rfl : c33 = b33 := by linarith
  have a1 := (H 1 1 0).2.1
  have a2 := (H 1 0 1).2.1
  have a3 := (H 0 1 1).2.1
  have a4 := (H 1 1 1).2.2
  have s1 : (c12 + c66) ^ 2 = (b12 + c66) ^ 2 := by linear_combination -a1
  have s2 : (c13 + c55) ^ 2 = (b13 + c55) ^ 2 := by linear_combination -a2
  have s3 : (c23 + c44) ^ 2 = (b23 + c44) ^ 2 := by linear_combination -a3
  have s4 : (c12 + c66) * (c13 + c55) * (c23 + c44) = (b12 + c66) * (b13 + c55) * (b23 + c44) := by
    linear_combination (1 / 2) * a4 + (1 / 2) * (c55 + c44 + c33) * s1
      + (1 / 2) * (c66 + c22 + c44) * s2 + (1 / 2) * (c11 + c66 + c55) * s3
  have AB : (b12 + c66) * (b13 + c55) ≠ 0 := mul_ne_zero A0 B0
  simp only [comp1, comp2, comp3, Par.mk.injEq, true_and, and_true]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s1 with k1 | k1 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s2 with k2 | k2
  · left
    have : c23 + c44 = b23 + c44 := by
      apply mul_left_cancel₀ AB; rw [k1, k2] at s4; linear_combination s4
    exact ⟨by linarith, by linarith, by linarith⟩
  · right; right; right
    have : c23 + c44 = -(b23 + c44) := by
      apply mul_left_cancel₀ AB; rw [k1, k2] at s4; linear_combination -s4
    exact ⟨by linarith, by linarith, by linarith⟩
  · right; left
    have : c23 + c44 = -(b23 + c44) := by
      apply mul_left_cancel₀ AB; rw [k1, k2] at s4; linear_combination -s4
    refine ⟨by linarith, by linarith, by linarith, by norm_num⟩
  · right; right; left
    have : c23 + c44 = b23 + c44 := by
      apply mul_left_cancel₀ AB; rw [k1, k2] at s4; linear_combination s4
    exact ⟨by linarith, by linarith, by linarith⟩

theorem coreM (b c : Par) (H : Same c b)
    (hS : b.b15 + b.b35 ≠ 0) (hD : b.b33 - b.b11 ≠ 0)
    (hR : 2 * (b.b15 + b.b35) ^ 2 * (b.b35 - b.b15)
      - (b.b33 - b.b11) * (b.b15 + b.b35) * (b.b13 + 2 * b.b55 - b.b11)
      + b.b15 * (b.b33 - b.b11) ^ 2 ≠ 0)
    (hQ : (4 * (b.b11 - b.b55) * (b.b15 - b.b35) + 8 * b.b15 * (b.b13 + b.b55)) ^ 2
        * ((b.b55 - b.b33) ^ 2 + 4 * b.b35 ^ 2)
      - (4 * (b.b15 - b.b35) * (b.b55 - b.b33) + 8 * b.b35 * (b.b13 + b.b55)) ^ 2
        * ((b.b11 - b.b55) ^ 2 + 4 * b.b15 ^ 2) ≠ 0)
    (hN : (b.b44 - b.b66) * b.b15 - (b.b55 - b.b11) * b.b46 ≠ 0)
    (hC : b.b25 + b.b46 ≠ 0) :
    c = b ∨ c = comp1 b := by
  obtain ⟨b11, b12, b13, b15, b22, b23, b25, b33, b35, b44, b46, b55, b66⟩ := b
  obtain ⟨c11, c12, c13, c15, c22, c23, c25, c33, c35, c44, c46, c55, c66⟩ := c
  simp only at hS hD hR hQ hN hC
  simp only [Same, TT, EE, DD, G11, G22, G33, G12, G13, G23] at H
  have hq : c66 = b66 ∧ c46 = b46 ∧ c44 = b44 := by
    have key := prodlem
      (Polynomial.C (c66 - b66) + Polynomial.C (2 * (c46 - b46)) * Polynomial.X
        + Polynomial.C (c44 - b44) * Polynomial.X ^ 2)
      ((Polynomial.C c66 + Polynomial.C (2 * c46) * Polynomial.X + Polynomial.C c44 * Polynomial.X ^ 2) ^ 2
        - (Polynomial.C (b11 + b55) + Polynomial.C (2 * b15 + 2 * b35) * Polynomial.X
            + Polynomial.C (b55 + b33) * Polynomial.X ^ 2)
          * (Polynomial.C c66 + Polynomial.C (2 * c46) * Polynomial.X + Polynomial.C c44 * Polynomial.X ^ 2)
        + (Polynomial.C b11 + Polynomial.C (2 * b15) * Polynomial.X + Polynomial.C b55 * Polynomial.X ^ 2)
          * (Polynomial.C b55 + Polynomial.C (2 * b35) * Polynomial.X + Polynomial.C b33 * Polynomial.X ^ 2)
        - (Polynomial.C b15 + Polynomial.C (b13 + b55) * Polynomial.X + Polynomial.C b35 * Polynomial.X ^ 2) ^ 2)
      (by
        intro z
        obtain ⟨k1, k2, k3⟩ := H 1 0 z
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination (c66 + 2 * c46 * z + c44 * z ^ 2) ^ 2 * k1
          - (c66 + 2 * c46 * z + c44 * z ^ 2) * k2 + k3)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X] at key
    rcases key with key | key
    · have k0 := key 0
      have k1 := key 1
      have k2 := key (-1)
      exact ⟨by linarith, by linarith, by linarith⟩
    · exfalso
      apply hQ
      apply sqlem _ _ (4 * (b15 - b35) ^ 2 + 2 * (b11 - b55) * (b55 - b33) + 4 * (b13 + b55) ^ 2
          + 8 * b15 * b35) _ _
        (b11 + b55 - 2 * c66) (2 * b15 + 2 * b35 - 4 * c46) (b55 + b33 - 2 * c44)
      intro z
      linear_combination -4 * key z
  obtain ⟨rfl, rfl, rfl⟩ := hq
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := core2 b11 b13 b15 b33 b35 b55 c11 c13 c15 c33 c35 c55 hS hD hR
    (by
      intro x z
      obtain ⟨k1, k2, k3⟩ := H x 0 z
      linear_combination k1)
    (by
      intro x z
      obtain ⟨k1, k2, k3⟩ := H x 0 z
      linear_combination k2 - (c66 * x ^ 2 + c44 * z ^ 2 + 2 * c46 * x * z) * k1)
  subst r1 r2 r3 r4 r5 r6
  obtain rfl : c22 = b22 := by
    have := (H 0 1 0).1
    linarith
  have e1 := (H 1 1 0).2.1
  have e2 := (H 0 1 1).2.1
  have e3 := (H 1 1 1).2.1
  have d1 := (H 1 1 0).2.2
  have d2 := (H 2 1 0).2.2
  have f1 : (c12 + c66) ^ 2 + (c25 + c46) ^ 2 = (b12 + c66) ^ 2 + (b25 + c46) ^ 2 := by
    linear_combination -e1
  have f2 : (c25 + c46) ^ 2 + (c23 + c44) ^ 2 = (b25 + c46) ^ 2 + (b23 + c44) ^ 2 := by
    linear_combination -e2
  have f3 : (c25 + c46) * ((c12 + c66) + (c23 + c44)) = (b25 + c46) * ((b12 + c66) + (b23 + c44)) := by
    linear_combination (-e3 + e1 + e2) / 2
  have g1 : ((c12 + c66) ^ 2 - (b12 + c66) ^ 2) * (c55 - c11)
      = 2 * ((c12 + c66) * (c25 + c46) - (b12 + c66) * (b25 + c46)) * c15 := by
    linear_combination -(d2 - 4 * d1) / 12 - c11 * f1
  have g2 : ((c12 + c66) ^ 2 - (b12 + c66) ^ 2) * (c44 - c66)
      = 2 * ((c12 + c66) * (c25 + c46) - (b12 + c66) * (b25 + c46)) * c46 := by
    linear_combination -(16 * d1 - d2) / 12 - c66 * f1
  have x0 : (c12 + c66) ^ 2 - (b12 + c66) ^ 2 = 0 := by
    apply mul_right_cancel₀ hN
    linear_combination c15 * g2 - c46 * g1
  rw [x0] at g1 g2
  have z0 : (c12 + c66) * (c25 + c46) - (b12 + c66) * (b25 + c46) = 0 := by
    apply mul_right_cancel₀ hN
    linear_combination (-(c44 - c66) / 2) * g1 + ((c55 - c11) / 2) * g2
  have C2 : (c25 + c46) ^ 2 = (b25 + c46) ^ 2 := by linear_combination f1 - x0
  simp only [comp1, Par.mk.injEq, true_and, and_true]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp C2 with k | k
  · left
    have hA : c12 + c66 = b12 + c66 := by
      apply mul_right_cancel₀ hC; rw [k] at z0; linear_combination z0
    have hB : c23 + c44 = b23 + c44 := by
      apply mul_left_cancel₀ hC; rw [k, hA] at f3; linear_combination f3
    exact ⟨by linarith, by linarith, by linarith⟩
  · right
    have hA : c12 + c66 = -(b12 + c66) := by
      apply mul_right_cancel₀ hC; rw [k] at z0; linear_combination -z0
    have hB : c23 + c44 = -(b23 + c44) := by
      apply mul_left_cancel₀ hC; rw [k, hA] at f3; linear_combination -f3
    exact ⟨by linarith, by linarith, by linarith⟩

theorem eval_slow {n : ℕ} (a : Tensor n) (p : Fin n → ℝ) :
    MvPolynomial.eval p (slownessPoly a)
      = (Matrix.of fun i l => (∑ j, ∑ k, a i j k l * p j * p k) - if i = l then 1 else 0).det := by
  unfold slownessPoly
  rw [RingHom.map_det]
  congr 1
  ext i l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, christoffel, Matrix.of_apply,
    map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.one_apply]
  split_ifs <;> simp


def vo (i j : Fin 3) : Fin 6 := (!![0, 5, 4; 5, 1, 3; 4, 3, 2] : Matrix (Fin 3) (Fin 3) (Fin 6)) i j
def VV (b : Par) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![b.b11, b.b12, b.b13, 0, b.b15, 0;
     b.b12, b.b22, b.b23, 0, b.b25, 0;
     b.b13, b.b23, b.b33, 0, b.b35, 0;
     0, 0, 0, b.b44, 0, b.b46;
     b.b15, b.b25, b.b35, 0, b.b55, 0;
     0, 0, 0, b.b46, 0, b.b66]
def ten (b : Par) : Tensor 3 := fun i j k l => VV b (vo i j) (vo k l)

theorem vo_symm (i j : Fin 3) : vo i j = vo j i := by revert i j; decide
theorem VV_symm (b : Par) (i j : Fin 6) : VV b i j = VV b j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem ten_mem (b : Par) : ten b ∈ monoclinic := by
  refine ⟨fun i j k l => ⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [ten]; rw [vo_symm i j]
  · simp only [ten]; rw [VV_symm]

def par (a : Tensor 3) : Par :=
  ⟨a 0 0 0 0, a 0 0 1 1, a 0 0 2 2, a 0 0 0 2, a 1 1 1 1, a 1 1 2 2, a 1 1 0 2, a 2 2 2 2, a 2 2 0 2,
   a 1 2 1 2, a 1 2 0 1, a 0 2 0 2, a 0 1 0 1⟩

theorem ten_par (a : Tensor 3) (h : a ∈ monoclinic) : ten (par a) = a := by
  obtain ⟨hs, z1, z2, z3, z4, z5, z6, z7, z8⟩ := h
  have s1 : ∀ i j k l, a i j k l = a j i k l := fun i j k l => (hs i j k l).1
  have s2 : ∀ i j k l, a i j k l = a k l i j := fun i j k l => (hs i j k l).2
  have s3 : ∀ i j k l, a i j k l = a i j l k := fun i j k l => by
    rw [s2 i j k l, s1 k l i j, s2 l k i j]
  have p1 : ∀ k l, a 1 0 k l = a 0 1 k l := fun k l => s1 _ _ _ _
  have p2 : ∀ k l, a 2 0 k l = a 0 2 k l := fun k l => s1 _ _ _ _
  have p3 : ∀ k l, a 2 1 k l = a 1 2 k l := fun k l => s1 _ _ _ _
  have q1 : ∀ k l, a k l 1 0 = a k l 0 1 := fun k l => s3 _ _ _ _
  have q2 : ∀ k l, a k l 2 0 = a k l 0 2 := fun k l => s3 _ _ _ _
  have q3 : ∀ k l, a k l 2 1 = a k l 1 2 := fun k l => s3 _ _ _ _
  have t1 := s2 1 1 0 0
  have t2 := s2 2 2 0 0
  have t3 := s2 2 2 1 1
  have t4 := s2 1 2 0 0
  have t5 := s2 1 2 1 1
  have t6 := s2 1 2 2 2
  have t7 := s2 0 2 0 0
  have t8 := s2 0 2 1 1
  have t9 := s2 0 2 2 2
  have t10 := s2 0 2 1 2
  have t11 := s2 0 1 0 0
  have t12 := s2 0 1 1 1
  have t13 := s2 0 1 2 2
  have t14 := s2 0 1 1 2
  have t15 := s2 0 1 0 2
  funext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [ten, VV, vo, par, p1, p2, p3, q1, q2, q3, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12,
      t13, t14, t15, z1, z2, z3, z4, z5, z6, z7, z8]

theorem par_ten (b : Par) : par (ten b) = b := rfl

structure P2 where
  (b11 b12 b13 b22 b23 b33 : ℝ)
def vo2 (i j : Fin 2) : Fin 3 := (!![0, 2; 2, 1] : Matrix (Fin 2) (Fin 2) (Fin 3)) i j
def V2 (b : P2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![b.b11, b.b12, b.b13; b.b12, b.b22, b.b23; b.b13, b.b23, b.b33]
def ten2 (b : P2) : Tensor 2 := fun i j k l => V2 b (vo2 i j) (vo2 k l)
def par2 (a : Tensor 2) : P2 := ⟨a 0 0 0 0, a 0 0 1 1, a 0 0 0 1, a 1 1 1 1, a 1 1 0 1, a 0 1 0 1⟩

theorem ten2_mem (b : P2) : ten2 b ∈ stiffness 2 := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> exact ⟨rfl, rfl⟩

theorem ten2_par (a : Tensor 2) (hs : a ∈ stiffness 2) : ten2 (par2 a) = a := by
  have s1 : ∀ i j k l, a i j k l = a j i k l := fun i j k l => (hs i j k l).1
  have s2 : ∀ i j k l, a i j k l = a k l i j := fun i j k l => (hs i j k l).2
  have s3 : ∀ i j k l, a i j k l = a i j l k := fun i j k l => by
    rw [s2 i j k l, s1 k l i j, s2 l k i j]
  have p1 : ∀ k l, a 1 0 k l = a 0 1 k l := fun k l => s1 _ _ _ _
  have q1 : ∀ k l, a k l 1 0 = a k l 0 1 := fun k l => s3 _ _ _ _
  have t1 := s2 1 1 0 0
  have t2 := s2 0 1 0 0
  have t3 := s2 0 1 1 1
  funext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [ten2, V2, vo2, par2, p1, q1, t1, t2, t3]

theorem eval2 (b : P2) (x z : ℝ) : MvPolynomial.eval ![x, z] (slownessPoly (ten2 b))
    = (b.b11 * x ^ 2 + 2 * b.b13 * x * z + b.b33 * z ^ 2 - 1)
        * (b.b33 * x ^ 2 + 2 * b.b23 * x * z + b.b22 * z ^ 2 - 1)
        - (b.b13 * x ^ 2 + (b.b12 + b.b33) * x * z + b.b23 * z ^ 2) ^ 2 := by
  rw [eval_slow, Matrix.det_fin_two]
  simp [Fin.sum_univ_two, ten2, V2, vo2]
  ring

theorem eval3 (b : Par) (x y z : ℝ) : MvPolynomial.eval ![x, y, z] (slownessPoly (ten b)) =
    (Matrix.det !![b.b11 * x ^ 2 + b.b66 * y ^ 2 + b.b55 * z ^ 2 + 2 * b.b15 * x * z - 1,
       (b.b12 + b.b66) * x * y + (b.b25 + b.b46) * y * z,
       b.b15 * x ^ 2 + b.b46 * y ^ 2 + b.b35 * z ^ 2 + (b.b13 + b.b55) * x * z;
       (b.b12 + b.b66) * x * y + (b.b25 + b.b46) * y * z,
       b.b66 * x ^ 2 + b.b22 * y ^ 2 + b.b44 * z ^ 2 + 2 * b.b46 * x * z - 1,
       (b.b25 + b.b46) * x * y + (b.b23 + b.b44) * y * z;
       b.b15 * x ^ 2 + b.b46 * y ^ 2 + b.b35 * z ^ 2 + (b.b13 + b.b55) * x * z,
       (b.b25 + b.b46) * x * y + (b.b23 + b.b44) * y * z,
       b.b55 * x ^ 2 + b.b44 * y ^ 2 + b.b33 * z ^ 2 + 2 * b.b35 * x * z - 1]) := by
  rw [eval_slow]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, ten, VV, vo] <;> ring

theorem eval3' (b : Par) (x y z : ℝ) : MvPolynomial.eval ![x, y, z] (slownessPoly (ten b)) =
    -1 + TT b x y z - EE b x y z + DD b x y z := by
  rw [eval3, Matrix.det_fin_three]
  simp only [TT, EE, DD, G11, G22, G33, G12, G13, G23, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
  ring

theorem key3 (c b : Par) : slownessPoly (ten c) = slownessPoly (ten b) ↔ Same c b := by
  constructor
  · intro h x y z
    have k : ∀ s : ℝ, -1 + s ^ 2 * TT c x y z - s ^ 4 * EE c x y z + s ^ 6 * DD c x y z
        = -1 + s ^ 2 * TT b x y z - s ^ 4 * EE b x y z + s ^ 6 * DD b x y z := by
      intro s
      have h1 := eval3' c (s * x) (s * y) (s * z)
      have h2 := eval3' b (s * x) (s * y) (s * z)
      rw [h, h2] at h1
      have e : ∀ d : Par, -1 + TT d (s * x) (s * y) (s * z) - EE d (s * x) (s * y) (s * z)
          + DD d (s * x) (s * y) (s * z)
          = -1 + s ^ 2 * TT d x y z - s ^ 4 * EE d x y z + s ^ 6 * DD d x y z := by
        intro d
        simp only [TT, EE, DD, G11, G22, G33, G12, G13, G23]
        ring
      rw [e, e] at h1
      exact h1.symm
    have k1 := k 1
    have k2 := k 2
    have k3 := k 3
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro h
    apply MvPolynomial.funext
    intro p
    have hp : p = ![p 0, p 1, p 2] := by
      funext i; fin_cases i <;> rfl
    rw [hp, eval3', eval3']
    obtain ⟨h1, h2, h3⟩ := h (p 0) (p 1) (p 2)
    rw [h1, h2, h3]

theorem ten_inj {b c : Par} (h : ten b = ten c) : b = c := by
  rw [← par_ten b, ← par_ten c, h]

theorem orth_mem (b : Par) (h : Orth b) : ten b ∈ orthorhombic := ⟨ten_mem b, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem orth_par (a : Tensor 3) (h : a ∈ orthorhombic) : Orth (par a) := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem part1 : ∃ D : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ,
      (∃ a ∈ stiffness 2, evalAt D a ≠ 0) ∧
      ∀ a ∈ stiffness 2, evalAt D a ≠ 0 →
        ∀ b ∈ stiffness 2, slownessPoly b = slownessPoly a → b = a := by
  have ev : ∃ D : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ, ∀ b : P2, evalAt D (ten2 b) =
      (b.b13 + b.b23) * (b.b22 - b.b11) * (2 * (b.b13 + b.b23) ^ 2 * (b.b23 - b.b13)
        - (b.b22 - b.b11) * (b.b13 + b.b23) * (b.b12 + 2 * b.b33 - b.b11)
        + b.b13 * (b.b22 - b.b11) ^ 2) := by
    let b11 : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ := MvPolynomial.X (0, 0, 0, 0)
    let b12 : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ := MvPolynomial.X (0, 0, 1, 1)
    let b13 : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ := MvPolynomial.X (0, 0, 0, 1)
    let b22 : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ := MvPolynomial.X (1, 1, 1, 1)
    let b23 : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ := MvPolynomial.X (1, 1, 0, 1)
    let b33 : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ := MvPolynomial.X (0, 1, 0, 1)
    refine ⟨(b13 + b23) * (b22 - b11) * (2 * (b13 + b23) ^ 2 * (b23 - b13)
        - (b22 - b11) * (b13 + b23) * (b12 + 2 * b33 - b11)
        + b13 * (b22 - b11) ^ 2), fun b => ?_⟩
    simp [evalAt, b11, b12, b13, b22, b23, b33, ten2, V2, vo2]
  obtain ⟨D, hD⟩ := ev
  refine ⟨D, ⟨ten2 ⟨0, 0, 0, 1, 1, 0⟩, ten2_mem _, by rw [hD]; norm_num⟩, ?_⟩
  intro a ha hne b hb h
  rw [← ten2_par a ha, ← ten2_par b hb] at *
  generalize par2 a = A at *
  generalize par2 b = B at *
  rw [hD] at hne
  have h12 := left_ne_zero_of_mul hne
  have hk : ∀ x z : ℝ, _ := fun x z => (eval2 B x z).symm.trans ((congrArg _ h).trans (eval2 A x z))
  have hd : ∀ x z : ℝ, (B.b11 * x ^ 2 + 2 * B.b13 * x * z + B.b33 * z ^ 2)
        * (B.b33 * x ^ 2 + 2 * B.b23 * x * z + B.b22 * z ^ 2)
        - (B.b13 * x ^ 2 + (B.b12 + B.b33) * x * z + B.b23 * z ^ 2) ^ 2
      = (A.b11 * x ^ 2 + 2 * A.b13 * x * z + A.b33 * z ^ 2)
        * (A.b33 * x ^ 2 + 2 * A.b23 * x * z + A.b22 * z ^ 2)
        - (A.b13 * x ^ 2 + (A.b12 + A.b33) * x * z + A.b23 * z ^ 2) ^ 2 := by
    intro x z
    have k1 := hk x z
    have k2 := hk (2 * x) (2 * z)
    linear_combination (k2 - 4 * k1) / 12
  have ht : ∀ x z : ℝ, (B.b11 * x ^ 2 + 2 * B.b13 * x * z + B.b33 * z ^ 2)
        + (B.b33 * x ^ 2 + 2 * B.b23 * x * z + B.b22 * z ^ 2)
      = (A.b11 * x ^ 2 + 2 * A.b13 * x * z + A.b33 * z ^ 2)
        + (A.b33 * x ^ 2 + 2 * A.b23 * x * z + A.b22 * z ^ 2) := by
    intro x z
    linear_combination hd x z - hk x z
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := core2 _ _ _ _ _ _ _ _ _ _ _ _ (left_ne_zero_of_mul h12)
    (right_ne_zero_of_mul h12) (right_ne_zero_of_mul hne) ht hd
  have : B = A := by
    cases A; cases B
    simp only at r1 r2 r3 r4 r5 r6
    subst r1 r2 r3 r4 r5 r6
    rfl
  rw [this]

/-- the variable belonging to a tensor entry -/
noncomputable def mv (i j k l : Fin 3) : MvPolynomial (Fin 3 × Fin 3 × Fin 3 × Fin 3) ℝ :=
  MvPolynomial.X (i, j, k, l)

theorem evalAt_mul {n : ℕ} (D E : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ) (a : Tensor n) :
    evalAt (D * E) a = evalAt D a * evalAt E a := by simp [evalAt]

theorem part2 : GenericallyToOne orthorhombic 4 := by
  have ev : ∃ D : MvPolynomial (Fin 3 × Fin 3 × Fin 3 × Fin 3) ℝ, ∀ b : Par, evalAt D (ten b) =
      (b.b11 - b.b22) * ((b.b11 - b.b44) * ((b.b55 - b.b22) * ((b.b55 - b.b44) * ((b.b11 - b.b33)
      * ((b.b66 - b.b44) * ((b.b66 - b.b33) * ((b.b66 - b.b55) * ((b.b22 - b.b33)
      * ((b.b12 + b.b66) * ((b.b13 + b.b55) * (b.b23 + b.b44))))))))))) := by
    refine ⟨(mv 0 0 0 0 - mv 1 1 1 1) * ((mv 0 0 0 0 - mv 1 2 1 2) * ((mv 0 2 0 2 - mv 1 1 1 1)
      * ((mv 0 2 0 2 - mv 1 2 1 2) * ((mv 0 0 0 0 - mv 2 2 2 2)
      * ((mv 0 1 0 1 - mv 1 2 1 2) * ((mv 0 1 0 1 - mv 2 2 2 2) * ((mv 0 1 0 1 - mv 0 2 0 2)
      * ((mv 1 1 1 1 - mv 2 2 2 2)
      * ((mv 0 0 1 1 + mv 0 1 0 1) * ((mv 0 0 2 2 + mv 0 2 0 2) * (mv 1 1 2 2 + mv 1 2 1 2))))))))))),
      fun b => ?_⟩
    simp [evalAt, mv, ten, VV, vo]
  obtain ⟨D, hD⟩ := ev
  refine ⟨D, ⟨ten ⟨1, 0, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 6⟩, orth_mem _ ⟨rfl, rfl, rfl, rfl⟩,
    by rw [hD]; norm_num⟩, ?_⟩
  intro a ha hne
  have hO := orth_par a ha
  rw [← ten_par a ha.1] at *
  generalize par a = b at *
  rw [hD] at hne
  simp only [ne_eq, mul_eq_zero, not_or, sub_eq_zero] at hne
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n10, A0, B0, C0⟩ := hne
  have hset : {c | c ∈ orthorhombic ∧ slownessPoly c = slownessPoly (ten b)}
      = {ten b, ten (comp1 b), ten (comp2 b), ten (comp3 b)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, h⟩
      have hOc := orth_par c hc
      rw [← ten_par c hc.1] at h ⊢
      rw [key3] at h
      rcases coreO b (par c) hO hOc h n1 n2 n3 n4 n5 n6 n7 n8 (Ne.symm n3) n10 A0 B0 with h | h | h | h <;>
        rw [h] <;> simp
    · have hO1 : Orth (comp1 b) := by
        obtain ⟨h1, h2, h3, h4⟩ := hO
        have h2' : b.b25 = 0 := h2
        have h4' : b.b46 = 0 := h4
        exact ⟨h1, by simp [comp1, h2', h4'], h3, h4⟩
      have hO2 : Orth (comp2 b) := hO
      have hO3 : Orth (comp3 b) := hO
      rintro (h | h | h | h) <;> subst h
      · exact ⟨orth_mem b hO, rfl⟩
      · exact ⟨orth_mem _ hO1, (key3 _ _).mpr (same_comp1 b)⟩
      · exact ⟨orth_mem _ hO2, (key3 _ _).mpr (same_comp2 b hO)⟩
      · exact ⟨orth_mem _ hO3, (key3 _ _).mpr (same_comp3 b hO)⟩
  rw [hset]
  have d12 : ∀ c d : Par, c.b12 ≠ d.b12 → ten c ≠ ten d := fun c d h e => h (by rw [ten_inj e])
  have d13 : ∀ c d : Par, c.b13 ≠ d.b13 → ten c ≠ ten d := fun c d h e => h (by rw [ten_inj e])
  have e1 : b.b12 ≠ -b.b12 - 2 * b.b66 := fun h => A0 (by linarith)
  have e2 : b.b13 ≠ -b.b13 - 2 * b.b55 := fun h => B0 (by linarith)
  have i1 : ten b ≠ ten (comp1 b) := d12 _ _ e1
  have i2 : ten b ≠ ten (comp2 b) := d12 _ _ e1
  have i3 : ten b ≠ ten (comp3 b) := d13 _ _ e2
  have i4 : ten (comp1 b) ≠ ten (comp2 b) := d13 _ _ e2
  have i5 : ten (comp1 b) ≠ ten (comp3 b) := d12 _ _ e1.symm
  have i6 : ten (comp2 b) ≠ ten (comp3 b) := d12 _ _ e1.symm
  rw [Set.encard_insert_of_notMem (by simp [i1, i2, i3]), Set.encard_insert_of_notMem (by simp [i4, i5]),
    Set.encard_pair i6]
  norm_num

theorem part3 : GenericallyToOne monoclinic 2 := by
  have ev : ∃ D : MvPolynomial (Fin 3 × Fin 3 × Fin 3 × Fin 3) ℝ, ∀ b : Par, evalAt D (ten b) =
      (b.b15 + b.b35) * ((b.b33 - b.b11) * ((2 * (b.b15 + b.b35) ^ 2 * (b.b35 - b.b15)
      - (b.b33 - b.b11) * (b.b15 + b.b35) * (b.b13 + 2 * b.b55 - b.b11)
      + b.b15 * (b.b33 - b.b11) ^ 2) *
      (((4 * (b.b11 - b.b55) * (b.b15 - b.b35) + 8 * b.b15 * (b.b13 + b.b55)) ^ 2
        * ((b.b55 - b.b33) ^ 2 + 4 * b.b35 ^ 2)
      - (4 * (b.b15 - b.b35) * (b.b55 - b.b33) + 8 * b.b35 * (b.b13 + b.b55)) ^ 2
        * ((b.b11 - b.b55) ^ 2 + 4 * b.b15 ^ 2)) *
      (((b.b44 - b.b66) * b.b15 - (b.b55 - b.b11) * b.b46) * (b.b25 + b.b46))))) := by
    let b11 := mv 0 0 0 0
    let b13 := mv 0 0 2 2
    let b15 := mv 0 0 0 2
    let b25 := mv 1 1 0 2
    let b33 := mv 2 2 2 2
    let b35 := mv 2 2 0 2
    let b44 := mv 1 2 1 2
    let b46 := mv 1 2 0 1
    let b55 := mv 0 2 0 2
    let b66 := mv 0 1 0 1
    refine ⟨(b15 + b35) * ((b33 - b11) * ((2 * (b15 + b35) ^ 2 * (b35 - b15)
      - (b33 - b11) * (b15 + b35) * (b13 + 2 * b55 - b11)
      + b15 * (b33 - b11) ^ 2) *
      (((4 * (b11 - b55) * (b15 - b35) + 8 * b15 * (b13 + b55)) ^ 2
        * ((b55 - b33) ^ 2 + 4 * b35 ^ 2)
      - (4 * (b15 - b35) * (b55 - b33) + 8 * b35 * (b13 + b55)) ^ 2
        * ((b11 - b55) ^ 2 + 4 * b15 ^ 2)) *
      (((b44 - b66) * b15 - (b55 - b11) * b46) * (b25 + b46))))), fun b => ?_⟩
    simp [evalAt, b11, b13, b15, b25, b33, b35, b44, b46, b55, b66, mv, ten, VV, vo]
  obtain ⟨D, hD⟩ := ev
  refine ⟨D, ⟨ten ⟨1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0⟩, ten_mem _, by rw [hD]; norm_num⟩, ?_⟩
  intro a ha hne
  rw [← ten_par a ha] at *
  generalize par a = b at *
  rw [hD] at hne
  have n1 := left_ne_zero_of_mul hne
  have m1 := right_ne_zero_of_mul hne
  have n2 := left_ne_zero_of_mul m1
  have m2 := right_ne_zero_of_mul m1
  have n3 := left_ne_zero_of_mul m2
  have m3 := right_ne_zero_of_mul m2
  have n4 := left_ne_zero_of_mul m3
  have m4 := right_ne_zero_of_mul m3
  have n5 := left_ne_zero_of_mul m4
  have n6 := right_ne_zero_of_mul m4
  have hset : {c | c ∈ monoclinic ∧ slownessPoly c = slownessPoly (ten b)} = {ten b, ten (comp1 b)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, h⟩
      rw [← ten_par c hc] at h ⊢
      rw [key3] at h
      rcases coreM b (par c) h n1 n2 n3 n4 n5 n6 with h | h <;> rw [h] <;> simp
    · rintro (h | h) <;> subst h
      · exact ⟨ten_mem b, rfl⟩
      · exact ⟨ten_mem _, (key3 _ _).mpr (same_comp1 b)⟩
  rw [hset]
  have i1 : ten b ≠ ten (comp1 b) := by
    intro e
    have h := congrArg Par.b25 (ten_inj e)
    apply n6
    simp only [comp1] at h
    linarith
  rw [Set.encard_pair i1]
  norm_num

end C2R

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03312_c2.main :=
  ⟨C2R.part1, C2R.part2, C2R.part3⟩
