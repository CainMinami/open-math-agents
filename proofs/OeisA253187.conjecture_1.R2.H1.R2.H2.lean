import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2
import Mathlib

/-!
# Representation of every d ≡ 7 (mod 24) by 2x² + 2y² + 3z²

Step OeisA253187.conjecture_1.R2.H1.R2.H2.

For d ≡ 7 (mod 24), Dirichlet's theorem gives a prime p > 3 with
p ≡ 7d - 8 (mod 12d), so p = bd - 8 with b ≡ 7 (mod 12) and p ≡ 5 (mod 12).
Quadratic reciprocity yields J(-3d | p) = J(-3 | p) * J(d | p) = (-1) * (-1) = 1,
producing an integer t with p ∣ 4dt² + 3. Setting a = (4dt² + 3) / p gives
a ≡ 3 (mod 4), b ≡ 3 (mod 4), and the positive-definite Gram matrix

    [2a  4t  0]
    [4t  2b  4]
    [ 0   4  d]

has determinant 12, represents d at (0, 0, 1), never takes values ≡ 1 (mod 8),
and takes a value ≡ 5 (mod 8) at (1, 0, 1). Under unimodular reduction of the
first two leading minors, the unique reduced form of determinant 12 with these
two mod-8 invariants is diag(2, 2, 3).
-/

namespace TwoTwoThree

/-- Six entries of an integral symmetric Gram matrix in traditional order. -/
def form (a b c d e f x y z : ℤ) : ℤ :=
  a*x^2+b*y^2+c*z^2+2*d*y*z+2*e*x*z+2*f*x*y

def Shape (a b c d e f : ℤ) : Prop :=
  a = 2 ∧ b = 2 ∧ c = 3 ∧ d = 0 ∧ e = 0 ∧ f = 0

instance (a b c d e f : ℤ) : Decidable (Shape a b c d e f) := by
  unfold Shape
  infer_instance

def every (l r : ℤ) (fn : ℤ → Bool) : Bool :=
  (List.range (r - l + 1).toNat).all fun i => fn (i + l)

def test (p : Prop) [Decidable p] (fn : Unit → Bool) : Bool :=
  if p then fn () else true

def noMod8One (a b c d e f : ℤ) : Bool :=
  (List.range 4).all fun x =>
  (List.range 4).all fun y =>
  (List.range 4).all fun z =>
    decide (form a b c d e f x y z % 8 ≠ 1)

def hasMod8Five (a b c d e f : ℤ) : Bool :=
  (List.range 4).any fun x =>
  (List.range 4).any fun y =>
  (List.range 4).any fun z =>
    decide (form a b c d e f x y z % 8 = 5)

/-- Exhaustive check of reduced ternary forms of determinant 12. -/
def scan : Bool :=
  every 1 3 fun a =>
  test (a % 8 ≠ 1) fun _ =>
  every 1 10 fun T =>
  test (3*a^2 ≤ 4*T ∧ 3*T^2 ≤ 4*a*12) fun _ =>
  every (-(T/2)) (T/2) fun H =>
  let v := a*12 + H^2
  test (v % T = 0) fun _ =>
  every (-(a/2)) (a/2) fun f =>
  test ((T + f^2) % a = 0) fun _ =>
  every (-(a/2)) (a/2) fun e =>
  test ((v/T + e^2) % a = 0 ∧ (H + e*f) % a = 0) fun _ =>
  let b := (T + f^2) / a
  let c := (v/T + e^2) / a
  let d := (H + e*f) / a
  test (b % 8 ≠ 1 ∧ c % 8 ≠ 1) fun _ =>
  test (noMod8One a b c d e f = true ∧ hasMod8Five a b c d e f = true) fun _ =>
  decide (Shape a b c d e f)

theorem table12 : scan = true := by decide +kernel

theorem atValue {l r : ℤ} {p : ℤ → Bool} (h : every l r p = true)
    (x : ℤ) (h₁ : l ≤ x) (h₂ : x ≤ r) : p x = true := by
  have h := List.all_eq_true.mp h (x - l).toNat (List.mem_range.mpr (by omega))
  rwa [show ((x - l).toNat : ℤ) + l = x by omega] at h

theorem onTest {p : Prop} [Decidable p] {fn : Unit → Bool} (h : test p fn = true)
    (hp : p) : fn () = true := by
  simpa [test, hp] using h

/-- The two unimodularly invariant mod-8 conditions. -/
def Local (a b c d e f : ℤ) : Prop :=
  (∀ x y z : ℤ, form a b c d e f x y z % 8 ≠ 1) ∧
  (∃ x y z : ℤ, form a b c d e f x y z % 8 = 5)

private lemma form_mod4_eq (a b c d e f x y z : ℤ) :
    form a b c d e f x y z % 8 = form a b c d e f (x % 4) (y % 4) (z % 4) % 8 := by
  have hsub : (8 : ℤ) ∣ form a b c d e f x y z - form a b c d e f (x % 4) (y % 4) (z % 4) := by
    let qx := x / 4; let qy := y / 4; let qz := z / 4
    let rx := x % 4; let ry := y % 4; let rz := z % 4
    have ex : x = rx + 4 * qx := by dsimp [rx, qx]; omega
    have ey : y = ry + 4 * qy := by dsimp [ry, qy]; omega
    have ez : z = rz + 4 * qz := by dsimp [rz, qz]; omega
    refine ⟨a*(2*qx^2 + qx*rx) + b*(2*qy^2 + qy*ry) + c*(2*qz^2 + qz*rz)
      + d*(4*qy*qz + qy*rz + qz*ry)
      + e*(4*qx*qz + qx*rz + qz*rx)
      + f*(4*qx*qy + qx*ry + qy*rx), ?_⟩
    change form a b c d e f x y z - form a b c d e f rx ry rz = _
    unfold form
    rw [ex, ey, ez]
    ring
  obtain ⟨k, hk⟩ := hsub
  omega

theorem local_to_bool {a b c d e f : ℤ} (hl : Local a b c d e f) :
    noMod8One a b c d e f = true ∧ hasMod8Five a b c d e f = true := by
  constructor
  · unfold noMod8One
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro x _ y _ z _
    exact hl.1 x y z
  · obtain ⟨x, y, z, h5⟩ := hl.2
    unfold hasMod8Five
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨(x % 4).toNat, by omega, (y % 4).toNat, by omega, (z % 4).toNat, by omega, ?_⟩
    have hx : ((x % 4).toNat : ℤ) = x % 4 := Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
    have hy : ((y % 4).toNat : ℤ) = y % 4 := Int.toNat_of_nonneg (Int.emod_nonneg y (by decide))
    have hz : ((z % 4).toNat : ℤ) = z % 4 := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
    rw [hx, hy, hz, ← form_mod4_eq]
    exact h5

theorem bounds {a T : ℤ} (ha : 0 < a) (hT : 0 < T)
    (h₁ : 3*a^2 ≤ 4*T) (h₂ : 3*T^2 ≤ 4*a*12) : a ≤ 3 ∧ T ≤ 10 := by
  have h₃ : 27*a^4 ≤ 64*a*12 := by
    nlinarith only [h₂, mul_self_le_mul_self (by positivity) h₁]
  have h₄ : 27*a^3 ≤ 64*12 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [h₃]
  have ha' : a ≤ 3 := by
    by_contra! h
    have : (4 : ℤ)^3 ≤ a^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    omega
  exact ⟨ha', by nlinarith⟩

theorem terminal {a b c d e f : ℤ} (ha : 0 < a) (hT : 0 < a*b - f^2)
    (hd : a*b*c + 2*d*e*f - a*d^2 - b*e^2 - c*f^2 = 12)
    (hl : Local a b c d e f)
    (h₁ : 3*a^2 ≤ 4*(a*b - f^2)) (h₂ : 3*(a*b - f^2)^2 ≤ 4*a*12)
    (hH : -(a*b - f^2) ≤ 2*(a*d - e*f) ∧ 2*(a*d - e*f) ≤ a*b - f^2)
    (hf : -a ≤ 2*f ∧ 2*f ≤ a) (he : -a ≤ 2*e ∧ 2*e ≤ a) :
    Shape a b c d e f := by
  let T := a*b - f^2
  let U := a*c - e^2
  let H := a*d - e*f
  obtain ⟨ha', hT'⟩ := bounds ha hT h₁ h₂
  have hi : a*12 + H^2 = T*U := by unfold T U H; linear_combination -a * hd
  have ha8 : a % 8 ≠ 1 := by simpa [form] using hl.1 1 0 0
  have hb8 : b % 8 ≠ 1 := by simpa [form] using hl.1 0 1 0
  have hc8 : c % 8 ≠ 1 := by simpa [form] using hl.1 0 0 1
  have hc := onTest (atValue table12 a ha ha') ha8
  have hc := onTest (atValue hc T hT hT') ⟨h₁, h₂⟩
  have hc := atValue hc H (by unfold T H; omega) (by unfold T H; omega)
  dsimp only at hc
  rw [hi, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hT.ne'] at hc
  have hc := atValue (onTest hc rfl) f (by omega) (by omega)
  rw [show T + f^2 = a*b by unfold T; ring, Int.mul_emod_right,
    Int.mul_ediv_cancel_left _ ha.ne'] at hc
  have hc := atValue (onTest hc rfl) e (by omega) (by omega)
  rw [show U + e^2 = a*c by unfold U; ring, show H + e*f = a*d by unfold H; ring,
    Int.mul_emod_right, Int.mul_emod_right, Int.mul_ediv_cancel_left _ ha.ne',
    Int.mul_ediv_cancel_left _ ha.ne'] at hc
  have hc := onTest hc ⟨rfl, rfl⟩
  have hc := onTest hc ⟨hb8, hc8⟩
  exact of_decide_eq_true (onTest hc (local_to_bool hl))

def Prepared (m : ℤ) : Prop :=
  ∃ x y z : ℤ, m = 2*x^2 + 2*y^2 + 3*z^2

theorem fromShape {a b c d e f : ℤ} (h : Shape a b c d e f) (x y z : ℤ) :
    Prepared (form a b c d e f x y z) := by
  unfold form
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨x, y, z, by ring⟩

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

theorem normalize {a b c d e f : ℤ} (ha : 0 < a) (hT : 0 < a*b - f^2)
    (hd : a*b*c + 2*d*e*f - a*d^2 - b*e^2 - c*f^2 = 12)
    (hl : Local a b c d e f)
    (h₁ : 3*a^2 ≤ 4*(a*b - f^2)) (h₂ : 3*(a*b - f^2)^2 ≤ 4*a*12)
    (x y z : ℤ) : Prepared (form a b c d e f x y z) := by
  obtain ⟨j, hj⟩ := round_ex (a*d - e*f) (a*b - f^2) hT
  obtain ⟨i, hi⟩ := round_ex f a ha
  obtain ⟨l, hl'⟩ := round_ex (e + j*f) a ha
  let b' := b + 2*i*f + i^2*a
  let c' := c + 2*j*d + j^2*b + 2*l*(e + j*f) + l^2*a
  let d' := d + j*b + l*f + i*(e + j*f + l*a)
  let e' := e + j*f + l*a
  let f' := f + i*a
  have t : a*b' - f'^2 = a*b - f^2 := by unfold b' f'; ring
  have u : a*d' - e'*f' = a*d - e*f + j*(a*b - f^2) := by unfold d' e' f'; ring
  have base (r s t : ℤ) : form a b' c' d' e' f' r s t =
      form a b c d e f (r + i*s + l*t) (s + j*t) t := by
    unfold b' c' d' e' f' form; ring
  have newLocal : Local a b' c' d' e' f' := by
    refine ⟨fun r s t => by rw [base]; exact hl.1 _ _ _, ?_⟩
    obtain ⟨u0, v0, w0, h0⟩ := hl.2
    refine ⟨u0 - i*(v0 - j*w0) - l*w0, v0 - j*w0, w0, ?_⟩
    rw [base, show u0 - i*(v0 - j*w0) - l*w0 + i*(v0 - j*w0) + l*w0 = u0 by ring, sub_add_cancel]
    exact h0
  have key := terminal ha (by rw [t]; exact hT)
    (by unfold b' c' d' e' f'; linear_combination hd) newLocal
    (by rwa [t]) (by rwa [t]) (by rwa [t, u]) hi hl'
  have key := fromShape key (x - i*(y - j*z) - l*z) (y - j*z) z
  rwa [base, show x - i*(y - j*z) - l*z + i*(y - j*z) + l*z = x by ring, sub_add_cancel] at key

theorem shorter {a T u r : ℤ} (ha : 0 < a) (hT : 0 < T)
    (h : 4*T < 3*a^2) (hr : -a ≤ 2*r ∧ 2*r ≤ a)
    (hu : a*u = T + r^2) : 0 < u ∧ u < a := by
  have : 4*r^2 ≤ a^2 := by nlinarith [hr.1, hr.2]
  constructor
  · apply (mul_pos_iff_of_pos_left ha).mp
    nlinarith [sq_nonneg r]
  · apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith

theorem descent :
    ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a*b - f^2 →
    a*b*c + 2*d*e*f - a*d^2 - b*e^2 - c*f^2 = 12 →
    Local a b c d e f →
    (a + (a*b - f^2)).toNat ≤ n →
    ∀ x y z, Prepared (form a b c d e f x y z) := by
  intro n
  induction n with
  | zero => intro a b c d e f ha ht _ _ hn; omega
  | succ n ih =>
    intro a b c d e f ha ht hd hl hn x y z
    by_cases h₁ : 4*(a*b - f^2) < 3*a^2
    · obtain ⟨i, hi⟩ := round_ex f a ha
      let a' := b + 2*i*f + i^2*a
      have t : a'*a - (f + i*a)^2 = a*b - f^2 := by unfold a'; ring
      obtain ⟨ha', hlt⟩ := shorter (u := a') ha ht h₁ hi (by unfold a'; ring)
      have hl' : Local a' a c e (d + i*e) (f + i*a) := by
        refine ⟨fun r s t => by
                  rw [show form a' a c e (d + i*e) (f + i*a) r s t = form a b c d e f (i*r + s) r t by unfold a' form; ring]
                  exact hl.1 _ _ _, ?_⟩
        obtain ⟨u0, v0, w0, h0⟩ := hl.2
        refine ⟨v0, u0 - i*v0, w0, ?_⟩
        rw [show form a' a c e (d + i*e) (f + i*a) v0 (u0 - i*v0) w0 = form a b c d e f u0 v0 w0 by unfold a' form; ring]
        exact h0
      have key := ih a' a c e (d + i*e) (f + i*a) ha' (by rwa [t])
        (by unfold a'; linear_combination hd) hl' (by rw [t]; omega) y (x - i*y) z
      rwa [show form a' a c e (d + i*e) (f + i*a) y (x - i*y) z =
        form a b c d e f x y z by unfold a' form; ring] at key
    by_cases h₂ : 4*a*12 < 3*(a*b - f^2)^2
    · obtain ⟨j, hj⟩ := round_ex (a*d - e*f) (a*b - f^2) ht
      let b' := c + 2*j*d + j^2*b
      obtain ⟨ht', hlt⟩ := shorter (u := a*b' - (e + j*f)^2) ht (mul_pos ha (by decide : (0 : ℤ) < 12))
        (by linarith only [h₂]) hj (by unfold b'; linear_combination a*hd)
      have hl' : Local a b' b (d + j*b) f (e + j*f) := by
        refine ⟨fun r s t => by
                  rw [show form a b' b (d + j*b) f (e + j*f) r s t = form a b c d e f r (j*s + t) s by unfold b' form; ring]
                  exact hl.1 _ _ _, ?_⟩
        obtain ⟨u0, v0, w0, h0⟩ := hl.2
        refine ⟨u0, w0, v0 - j*w0, ?_⟩
        rw [show form a b' b (d + j*b) f (e + j*f) u0 w0 (v0 - j*w0) = form a b c d e f u0 v0 w0 by unfold b' form; ring]
        exact h0
      have key := ih a b' b (d + j*b) f (e + j*f) ha ht'
        (by unfold b'; linear_combination hd) hl' (by omega) x z (y - j*z)
      rwa [show form a b' b (d + j*b) f (e + j*f) x z (y - j*z) =
        form a b c d e f x y z by unfold b' form; ring] at key
    exact normalize ha ht hd hl (le_of_not_gt h₁) (le_of_not_gt h₂) x y z

open scoped NumberTheorySymbols
open ZMod

theorem jac_neg_three (p : ℕ) (hp : p % 12 = 5) : J(-3 | p) = -1 := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp_mod4 : p % 4 = 1 := by omega
  rw [show (-3 : ℤ) = (-1) * ((3 : ℕ) : ℤ) by norm_num, jacobiSym.mul_left,
      jacobiSym.at_neg_one hp_odd,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp_mod4 (by decide : Odd 3)]
  have h1 : ZMod.χ₄ (p : ZMod 4) = 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp [show p % 2 = 1 by omega, hp_mod4]
  rw [h1, one_mul, jacobiSym.mod_left]
  have h3 : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
  rw [h3, jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
  decide

theorem jac_d_mod_p (d p b : ℕ) (hd : d % 24 = 7) (hp : p % 12 = 5) (hrel : p + 8 = b * d) :
    J((d : ℤ) | p) = -1 := by
  have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
  have hp_mod4 : p % 4 = 1 := by omega
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp_mod4 hd_odd]
  have hmod : (p : ℤ) % (d : ℤ) = ((d : ℤ) - 8) % (d : ℤ) := by
    have hrelZ : (p : ℤ) + 8 = (b : ℤ) * (d : ℤ) := by exact_mod_cast hrel
    have h1 : (p : ℤ) = ((d : ℤ) - 8) + ((b : ℤ) - 1) * (d : ℤ) := by linarith
    rw [h1, Int.add_mul_emod_self_right]
  rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left]
  have hsub : (d : ℤ) - 8 = (-8 : ℤ) + 1 * (d : ℤ) := by ring
  rw [hsub, jacobiSym.mod_left, Int.add_mul_emod_self_right, ← jacobiSym.mod_left]
  rw [show (-8 : ℤ) = (-1) * 2 * (2 * 2) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hd_odd, jacobiSym.at_two hd_odd]
  have hχ4 : ZMod.χ₄ (d : ZMod 4) = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp [show d % 2 = 1 by omega, show d % 4 = 3 by omega]
  have hχ8 : ZMod.χ₈ (d : ZMod 8) = 1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show d % 2 = 1 by omega, show d % 8 = 7 by omega]
  have h4 : J((2 * 2 : ℤ) | d) = 1 := by
    rw [jacobiSym.mul_left, jacobiSym.at_two hd_odd, hχ8]; ring
  rw [hχ4, hχ8, h4]
  ring

theorem solve_congr (d p b : ℕ) (hd : d % 24 = 7) (hp_prime : p.Prime) (hp : p % 12 = 5)
    (hrel : p + 8 = b * d) :
    ∃ t a : ℤ, 4 * (d : ℤ) * t ^ 2 + 3 = (p : ℤ) * a ∧ 0 < a ∧ a % 4 = 3 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hjac : J((-3 * (d : ℤ)) | p) = 1 := by
    rw [jacobiSym.mul_left, jac_neg_three p hp, jac_d_mod_p d p b hd hp hrel]
    ring
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hjac
  -- 2 * d is nonzero in ZMod p
  have hp_gt3 : 3 < p := by have := hp_prime.two_le; omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hd_ne : ((d : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h
    have h8 : p ∣ 8 := by
      have hbd : p ∣ b * d := dvd_mul_of_dvd_right hdvd b
      rw [← hrel] at hbd
      exact (Nat.dvd_add_right (dvd_refl p)).mp hbd
    have hle := Nat.le_of_dvd (by decide) h8
    have hp5 : p = 5 := by omega
    subst hp5
    exact absurd h8 (by decide)
  have h2d_ne : ((2 : ZMod p) * (d : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hd_ne
  let v : ZMod p := r * ((2 : ZMod p) * (d : ZMod p))⁻¹
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective v
  have hv_sq : ((4 * (d : ℤ) * t ^ 2 + 3 : ℤ) : ZMod p) = 0 := by
    have h1 : ((2 * (d : ℤ) * t : ℤ) : ZMod p) = r := by
      push_cast
      rw [ht]
      dsimp [v]
      rw [← mul_assoc, mul_comm ((2 : ZMod p) * (d : ZMod p)) r, mul_assoc,
          mul_inv_cancel₀ h2d_ne, mul_one]
    have h2 : (((2 * (d : ℤ) * t) ^ 2 + 3 * (d : ℤ) : ℤ) : ZMod p) = 0 := by
      have hsq : ((2 * (d : ℤ) * t : ℤ) : ZMod p) ^ 2 = ((-3 * (d : ℤ) : ℤ) : ZMod p) := by
        rw [h1, sq]
        exact hr.symm
      push_cast at hsq ⊢
      linear_combination hsq
    have hfac : ((d : ℤ) : ZMod p) * ((4 * (d : ℤ) * t ^ 2 + 3 : ℤ) : ZMod p) = 0 := by
      convert h2 using 1
      push_cast; ring
    have hdZ : ((d : ℤ) : ZMod p) ≠ 0 := by simpa using hd_ne
    exact (mul_eq_zero.mp hfac).resolve_left hdZ
  have hdvd : (p : ℤ) ∣ 4 * (d : ℤ) * t ^ 2 + 3 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hv_sq
  obtain ⟨a, ha⟩ := hdvd
  have ha_pos : 0 < a := by
    have hd_pos : (0 : ℤ) < d := by omega
    have hp_pos : (0 : ℤ) < p := by omega
    nlinarith [sq_nonneg t]
  have ha_mod4 : a % 4 = 3 := by
    have h4 : ((p : ℤ) * a) % 4 = 3 := by
      rw [← ha, show 4 * (d : ℤ) * t ^ 2 + 3 = 3 + 4 * ((d : ℤ) * t ^ 2) by ring,
          Int.add_mul_emod_self_left]
      decide
    have hp4 : (p : ℤ) % 4 = 1 := by omega
    have hm : ((p : ℤ) * a) % 4 = ((p : ℤ) % 4 * (a % 4)) % 4 := Int.mul_emod _ _ _
    rw [hp4, one_mul] at hm
    omega
  exact ⟨t, a, ha, ha_pos, ha_mod4⟩

theorem rep_mod24_7 (d : ℕ) (hd : d % 24 = 7) :
    ∃ x y z : ℕ, 2 * x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = d := by
  have hd_pos : 0 < d := by omega
  have hM_ne : 12 * d ≠ 0 := by omega
  have : NeZero (12 * d) := ⟨hM_ne⟩
  have hcop : Nat.Coprime (7 * d - 8) (12 * d) := by
    have h7d : 8 ≤ 7 * d := by omega
    rw [Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_⟩
    · -- Coprime to 12
      rw [show (12 : ℕ) = 4 * 3 by decide, Nat.coprime_mul_iff_right]
      constructor
      · rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by intro ⟨k, hk⟩; omega)).symm).pow_right 2
      · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by intro ⟨k, hk⟩; omega)).symm
    · -- Coprime to d
      have h1 : (7 * d - 8) + 8 = 7 * d := Nat.sub_add_cancel h7d
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgd : Nat.gcd (7 * d - 8) d ∣ 8 := by
        have hda : Nat.gcd (7 * d - 8) d ∣ 7 * d - 8 := Nat.gcd_dvd_left _ _
        have hdb : Nat.gcd (7 * d - 8) d ∣ 7 * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 7
        rw [← h1] at hdb
        exact (Nat.dvd_add_right hda).mp hdb
      have hodd : ¬ 2 ∣ Nat.gcd (7 * d - 8) d := by
        intro h2
        have := h2.trans (Nat.gcd_dvd_right _ _)
        omega
      have hle := Nat.le_of_dvd (by decide) hgd
      have hpos := Nat.pos_of_dvd_of_pos hgd (by decide)
      interval_cases g : Nat.gcd (7 * d - 8) d <;> simp_all
  have hunit : IsUnit ((7 * d - 8 : ℕ) : ZMod (12 * d)) :=
    (ZMod.isUnit_iff_coprime (7 * d - 8) (12 * d)).mpr hcop
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 12 * d) (a := ((7 * d - 8 : ℕ) : ZMod (12 * d))) hunit 3
  have hp_eq : p % (12 * d) = (7 * d - 8) % (12 * d) := by
    have := congrArg ZMod.val hp_mod
    simpa [ZMod.val_natCast] using this
  have h7d_lt : 7 * d - 8 < 12 * d := by omega
  rw [Nat.mod_eq_of_lt h7d_lt] at hp_eq
  let q := p / (12 * d)
  have hp_decomp : p = 12 * d * q + (7 * d - 8) := by
    have hdiv := Nat.div_add_mod p (12 * d)
    dsimp [q]
    omega
  let b := 12 * q + 7
  have hrel : p + 8 = b * d := by
    dsimp [b]
    have h7d : 8 ≤ 7 * d := by omega
    zify [h7d] at hp_decomp ⊢
    linarith
  have hp12 : p % 12 = 5 := by
    have hm : (p + 8) % 12 = (b * d) % 12 := congrArg (· % 12) hrel
    rw [Nat.mul_mod] at hm
    have hb12 : b % 12 = 7 := by dsimp [b]; omega
    have hd12 : d % 12 = 7 := by omega
    rw [hb12, hd12] at hm
    omega
  obtain ⟨t, a, ha_eq, ha_pos, ha_mod4⟩ := solve_congr d p b hd hp_prime hp12 hrel
  have hb_pos : (0 : ℤ) < (b : ℤ) := by
    dsimp [b]; positivity
  have hb_mod4 : (b : ℤ) % 4 = 3 := by dsimp [b]; omega
  have hd_mod8 : (d : ℤ) % 8 = 7 := by omega
  have hdet : (2 * a) * (2 * (b : ℤ)) * (d : ℤ) + 2 * 4 * 0 * (4 * t) -
      (2 * a) * 4 ^ 2 - (2 * (b : ℤ)) * 0 ^ 2 - (d : ℤ) * (4 * t) ^ 2 = 12 := by
    have hrelZ : (p : ℤ) + 8 = (b : ℤ) * (d : ℤ) := by exact_mod_cast hrel
    linear_combination -4 * a * hrelZ - 4 * ha_eq
  have hT_pos : 0 < (2 * a) * (2 * (b : ℤ)) - (4 * t) ^ 2 := by
    have hdZ : (0 : ℤ) < (d : ℤ) := by omega
    have hmul : (d : ℤ) * ((2 * a) * (2 * (b : ℤ)) - (4 * t) ^ 2) = 12 + 32 * a := by
      linarith only [hdet]
    nlinarith
  have hLocal : Local (2 * a) (2 * (b : ℤ)) (d : ℤ) 4 0 (4 * t) := by
    constructor
    · intro x y z
      have hx2 : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
        have := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
        have hsq : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq]
        have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hxm with h | h | h | h <;> rw [h] <;> decide
      have hy2 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
        have := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
        have hsq : y ^ 2 % 4 = (y % 4) ^ 2 % 4 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq]
        have hym : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
        rcases hym with h | h | h | h <;> rw [h] <;> decide
      have hz2 : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
        have := Int.emod_nonneg z (by decide : (8 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 8)
        have hsq : z ^ 2 % 8 = (z % 8) ^ 2 % 8 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq]
        have hzm : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
            z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
        rcases hzm with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      have hform : form (2 * a) (2 * (b : ℤ)) (d : ℤ) 4 0 (4 * t) x y z =
          2 * (a * x ^ 2) + 2 * ((b : ℤ) * y ^ 2) + (d : ℤ) * z ^ 2 + 8 * (y * z + t * x * y) := by
        unfold form; ring
      rw [hform, Int.add_mul_emod_self_left]
      have hax : (a * x ^ 2) % 4 = (3 * (x ^ 2 % 4)) % 4 := by
        rw [Int.mul_emod, ha_mod4]
      have hby : ((b : ℤ) * y ^ 2) % 4 = (3 * (y ^ 2 % 4)) % 4 := by
        rw [Int.mul_emod, hb_mod4]
      have hdz : ((d : ℤ) * z ^ 2) % 8 = (7 * (z ^ 2 % 8)) % 8 := by
        rw [Int.mul_emod, hd_mod8]
      have h2ax : (2 * (a * x ^ 2)) % 8 = 2 * ((a * x ^ 2) % 4) := by omega
      have h2by : (2 * ((b : ℤ) * y ^ 2)) % 8 = 2 * (((b : ℤ) * y ^ 2) % 4) := by omega
      rw [Int.add_emod, Int.add_emod (2 * (a * x ^ 2)), h2ax, h2by, hax, hby, hdz]
      rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> rcases hz2 with h3 | h3 | h3 <;>
        rw [h1, h2, h3] <;> decide
    · refine ⟨1, 0, 1, ?_⟩
      unfold form
      omega
  have hprep := descent ((2 * a) + ((2 * a) * (2 * (b : ℤ)) - (4 * t) ^ 2)).toNat
    (2 * a) (2 * (b : ℤ)) (d : ℤ) 4 0 (4 * t)
    (by omega) hT_pos hdet hLocal le_rfl 0 0 1
  have hval : form (2 * a) (2 * (b : ℤ)) (d : ℤ) 4 0 (4 * t) 0 0 1 = (d : ℤ) := by
    unfold form; ring
  rw [hval] at hprep
  obtain ⟨x, y, z, hxyz⟩ := hprep
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs, sq_abs]
  linarith

end TwoTwoThree

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2.H2 := by
  intro d _ h24 _ _
  exact TwoTwoThree.rep_mod24_7 d h24
