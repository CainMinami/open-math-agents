import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R1

/-!
# The progression 24n + 7 = 6x² + 6y² + z²

Step OeisA253187.conjecture_2.R2.H2.R1.H4.

For m = 24n + 7, Dirichlet's theorem gives a prime p ≡ 4n + 1 (mod 4m), so
6p + 1 = Dm with D ≡ 1 (mod 24). Quadratic reciprocity gives J(-D | p) = 1,
yielding t² + D = ps with t even and s odd. The Gram matrix

    [6p  6t  0]
    [6t  6s  6]
    [ 0   6  m]

has determinant 36, represents m at (0, 0, 1), takes no values ≡ 2 (mod 3),
has adjoint divisible by 6 everywhere, and has adjoint ≡ 6 (mod 12) at (1, 0, 0).
Under unimodular reduction of the first two leading minors, the unique reduced
form of determinant 36 with these three local invariants is diag(1, 6, 6).

Reduction machinery adapted from proofs/OeisA253187.conjecture_2.R2.H2.R1.H2.lean
(@jmillertasirio) and PR #210530 (@northwind-forge).
-/

namespace SixOne

/-- Six entries of an integral symmetric Gram matrix in traditional order. -/
def form (a b c d e f x y z : ℤ) : ℤ :=
  a*x^2+b*y^2+c*z^2+2*d*y*z+2*e*x*z+2*f*x*y

def dual (a b c d e f : ℤ) : ℤ → ℤ → ℤ → ℤ :=
  form (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (d*f-b*e) (d*e-c*f)

def Shape (a b c d e f : ℤ) : Prop :=
  a = 1 ∧ b = 6 ∧ c = 6 ∧ d = 0 ∧ e = 0 ∧ f = 0

instance (a b c d e f : ℤ) : Decidable (Shape a b c d e f) := by
  unfold Shape
  infer_instance

def every (l r : ℤ) (fn : ℤ → Bool) : Bool :=
  (List.range (r - l + 1).toNat).all fun i => fn (i + l)

def test (p : Prop) [Decidable p] (fn : Unit → Bool) : Bool :=
  if p then fn () else true

def dualDiv6 (a b c d e f : ℤ) : Bool :=
  decide (dual a b c d e f 1 0 0 % 6 = 0) &&
  decide (dual a b c d e f 0 1 0 % 6 = 0) &&
  decide (dual a b c d e f 0 0 1 % 6 = 0) &&
  decide (dual a b c d e f 0 1 1 % 6 = 0) &&
  decide (dual a b c d e f 1 0 1 % 6 = 0) &&
  decide (dual a b c d e f 1 1 0 % 6 = 0)

def dualHas6 (a b c d e f : ℤ) : Bool :=
  (List.range 2).any fun x =>
  (List.range 2).any fun y =>
  (List.range 2).any fun z =>
    decide (dual a b c d e f x y z % 12 = 6)

/-- Exhaustive check of reduced ternary forms of determinant 36. -/
def scan : Bool :=
  every 1 4 fun a =>
  test (a % 3 ≠ 2) fun _ =>
  every 1 18 fun T =>
  test (3*a^2 ≤ 4*T ∧ 3*T^2 ≤ 4*a*36 ∧ T % 6 = 0) fun _ =>
  every (-(T/2)) (T/2) fun H =>
  let v := a*36 + H^2
  test (v % T = 0 ∧ (v / T) % 6 = 0) fun _ =>
  every (-(a/2)) (a/2) fun f =>
  test ((T + f^2) % a = 0) fun _ =>
  every (-(a/2)) (a/2) fun e =>
  test ((v/T + e^2) % a = 0 ∧ (H + e*f) % a = 0) fun _ =>
  let b := (T + f^2) / a
  let c := (v/T + e^2) / a
  let d := (H + e*f) / a
  test (dualDiv6 a b c d e f = true ∧ dualHas6 a b c d e f = true) fun _ =>
  decide (Shape a b c d e f)

theorem table6 : scan = true := by decide +kernel

theorem atValue {l r : ℤ} {p : ℤ → Bool} (h : every l r p = true)
    (x : ℤ) (h₁ : l ≤ x) (h₂ : x ≤ r) : p x = true := by
  have h := List.all_eq_true.mp h (x - l).toNat (List.mem_range.mpr (by omega))
  rwa [show ((x - l).toNat : ℤ) + l = x by omega] at h

theorem onTest {p : Prop} [Decidable p] {fn : Unit → Bool} (h : test p fn = true)
    (hp : p) : fn () = true := by
  simpa [test, hp] using h

/-- The three unimodularly invariant local conditions. -/
def Local (a b c d e f : ℤ) : Prop :=
  (∀ x y z : ℤ, form a b c d e f x y z % 3 ≠ 2) ∧
  (∀ x y z : ℤ, dual a b c d e f x y z % 6 = 0) ∧
  (∃ x y z : ℤ, dual a b c d e f x y z % 12 = 6)

theorem local_to_bool {a b c d e f : ℤ} (hl : Local a b c d e f) :
    dualDiv6 a b c d e f = true ∧ dualHas6 a b c d e f = true := by
  refine ⟨?_, ?_⟩
  · simp only [dualDiv6, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hl.2.1 1 0 0, hl.2.1 0 1 0⟩, hl.2.1 0 0 1⟩, hl.2.1 0 1 1⟩, hl.2.1 1 0 1⟩, hl.2.1 1 1 0⟩
  · obtain ⟨x, y, z, hxyz⟩ := hl.2.2
    simp only [dualHas6, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨(x % 2).toNat, by omega, (y % 2).toNat, by omega, (z % 2).toNat, by omega, ?_⟩
    have hx : ((x % 2).toNat : ℤ) = x % 2 := Int.toNat_of_nonneg (by omega)
    have hy : ((y % 2).toNat : ℤ) = y % 2 := Int.toNat_of_nonneg (by omega)
    have hz : ((z % 2).toNat : ℤ) = z % 2 := Int.toNat_of_nonneg (by omega)
    rw [hx, hy, hz]
    have h6 : ∀ u v w : ℤ, dual a b c d e f u v w % 6 = 0 := hl.2.1
    have hA : (b*c - d^2) % 6 = 0 := by simpa [dual, form] using h6 1 0 0
    have hB : (a*c - e^2) % 6 = 0 := by simpa [dual, form] using h6 0 1 0
    have hC : (a*b - f^2) % 6 = 0 := by simpa [dual, form] using h6 0 0 1
    -- All three diagonal entries of dual are multiples of 6, and off-diagonals have factor 2,
    -- Wait: let's check if off-diagonal terms 2*D1*y*z can change mod 12 when y changes by 2!
    -- 2*D1*(y+2)*z - 2*D1*y*z = 4*D1*z. Since dual(0,1,1) = B1 + C1 + 2*D1 ≡ 0 (mod 6), 2*D1 ≡ 0 (mod 6) so 3 | D1!
    -- Thus 4*D1*z ≡ 0 (mod 12)!
    have hD1 : (2 * (e*f - a*d)) % 6 = 0 := by
      have h011 := h6 0 1 1
      simp only [dual, form] at h011
      omega
    have hE1 : (2 * (d*f - b*e)) % 6 = 0 := by
      have h101 := h6 1 0 1
      simp only [dual, form] at h101
      omega
    have hF1 : (2 * (d*e - c*f)) % 6 = 0 := by
      have h110 := h6 1 1 0
      simp only [dual, form] at h110
      omega
    have hdiff : (dual a b c d e f x y z - dual a b c d e f (x % 2) (y % 2) (z % 2)) % 12 = 0 := by
      set qx := x / 2
      set qy := y / 2
      set qz := z / 2
      set rx := x % 2
      set ry := y % 2
      set rz := z % 2
      have ex : x = 2 * qx + rx := by omega
      have ey : y = 2 * qy + ry := by omega
      have ez : z = 2 * qz + rz := by omega
      have h3D : 3 ∣ (e*f - a*d) := by omega
      have h3E : 3 ∣ (d*f - b*e) := by omega
      have h3F : 3 ∣ (d*e - c*f) := by omega
      have h6A : 6 ∣ (b*c - d^2) := Int.dvd_iff_emod_eq_zero.mpr hA
      have h6B : 6 ∣ (a*c - e^2) := Int.dvd_iff_emod_eq_zero.mpr hB
      have h6C : 6 ∣ (a*b - f^2) := Int.dvd_iff_emod_eq_zero.mpr hC
      obtain ⟨kA, hkA⟩ := h6A; obtain ⟨kB, hkB⟩ := h6B; obtain ⟨kC, hkC⟩ := h6C
      obtain ⟨kD, hkD⟩ := h3D; obtain ⟨kE, hkE⟩ := h3E; obtain ⟨kF, hkF⟩ := h3F
      apply Int.emod_eq_zero_of_dvd
      refine ⟨kA*(2*qx^2 + 2*qx*rx) + kB*(2*qy^2 + 2*qy*ry) + kC*(2*qz^2 + 2*qz*rz)
            + kD*(2*qy*qz + qy*rz + qz*ry)
            + kE*(2*qx*qz + qx*rz + qz*rx)
            + kF*(2*qx*qy + qx*ry + qy*rx), ?_⟩
      unfold dual form
      rw [hkA, hkB, hkC, hkD, hkE, hkF, ex, ey, ez]
      ring
    omega

theorem bounds {a T : ℤ} (ha : 0 < a) (hT : 0 < T)
    (h₁ : 3*a^2 ≤ 4*T) (h₂ : 3*T^2 ≤ 4*a*36) : a ≤ 4 ∧ T ≤ 18 := by
  have h₃ : 27*a^4 ≤ 64*a*36 := by
    nlinarith only [h₂, mul_self_le_mul_self (by positivity) h₁]
  have h₄ : 27*a^3 ≤ 64*36 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [h₃]
  have ha' : a ≤ 4 := by
    by_contra! h
    have : (5 : ℤ)^3 ≤ a^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    omega
  exact ⟨ha', by nlinarith⟩

theorem terminal {a b c d e f : ℤ} (ha : 0 < a) (hT : 0 < a*b - f^2)
    (hd : a*b*c + 2*d*e*f - a*d^2 - b*e^2 - c*f^2 = 36)
    (hl : Local a b c d e f)
    (h₁ : 3*a^2 ≤ 4*(a*b - f^2)) (h₂ : 3*(a*b - f^2)^2 ≤ 4*a*36)
    (hH : -(a*b - f^2) ≤ 2*(a*d - e*f) ∧ 2*(a*d - e*f) ≤ a*b - f^2)
    (hf : -a ≤ 2*f ∧ 2*f ≤ a) (he : -a ≤ 2*e ∧ 2*e ≤ a) :
    Shape a b c d e f := by
  let T := a*b - f^2
  let U := a*c - e^2
  let H := a*d - e*f
  obtain ⟨ha', hT'⟩ := bounds ha hT h₁ h₂
  have haM : a % 3 ≠ 2 := by simpa [form] using hl.1 1 0 0
  have hTM : T % 6 = 0 := by simpa [T, dual, form] using hl.2.1 0 0 1
  have hUM : U % 6 = 0 := by simpa [U, dual, form] using hl.2.1 0 1 0
  have hi : a*36 + H^2 = T*U := by unfold T U H; linear_combination -a * hd
  have hc := onTest (atValue table6 a ha ha') haM
  have hc := onTest (atValue hc T hT hT') ⟨h₁, h₂, hTM⟩
  have hc := atValue hc H (by unfold T H; omega) (by unfold T H; omega)
  dsimp only at hc
  rw [hi, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hT.ne'] at hc
  have hc := onTest hc ⟨rfl, hUM⟩
  have hc := atValue hc f (by omega) (by omega)
  rw [show T + f^2 = a*b by unfold T; ring, Int.mul_emod_right,
    Int.mul_ediv_cancel_left _ ha.ne'] at hc
  have hc := atValue (onTest hc rfl) e (by omega) (by omega)
  rw [show U + e^2 = a*c by unfold U; ring, show H + e*f = a*d by unfold H; ring,
    Int.mul_emod_right, Int.mul_emod_right, Int.mul_ediv_cancel_left _ ha.ne',
    Int.mul_ediv_cancel_left _ ha.ne'] at hc
  have hc := onTest hc ⟨rfl, rfl⟩
  exact of_decide_eq_true (onTest hc (local_to_bool hl))

def Prepared (m : ℤ) : Prop :=
  ∃ x y z : ℤ, m = 6*x^2 + 6*y^2 + z^2

theorem fromShape {a b c d e f : ℤ} (h : Shape a b c d e f) (x y z : ℤ) :
    Prepared (form a b c d e f x y z) := by
  unfold form
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨y, z, x, by ring⟩

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

theorem normalize {a b c d e f : ℤ} (ha : 0 < a) (hT : 0 < a*b - f^2)
    (hd : a*b*c + 2*d*e*f - a*d^2 - b*e^2 - c*f^2 = 36)
    (hl : Local a b c d e f)
    (h₁ : 3*a^2 ≤ 4*(a*b - f^2)) (h₂ : 3*(a*b - f^2)^2 ≤ 4*a*36)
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
  have dualBase (r s t : ℤ) : dual a b' c' d' e' f' r s t =
      dual a b c d e f r (s - i*r) (t - j*(s - i*r) - l*r) := by
    unfold b' c' d' e' f' dual form; ring
  have newLocal : Local a b' c' d' e' f' := by
    refine ⟨fun r s t => by rw [base]; exact hl.1 _ _ _,
            fun r s t => by rw [dualBase]; exact hl.2.1 _ _ _, ?_⟩
    obtain ⟨u0, v0, w0, h0⟩ := hl.2.2
    refine ⟨u0, v0 + i*u0, w0 + j*v0 + l*u0, ?_⟩
    rw [dualBase, show v0 + i * u0 - i * u0 = v0 by ring,
      show w0 + j * v0 + l * u0 - j * v0 - l * u0 = w0 by ring]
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
    a*b*c + 2*d*e*f - a*d^2 - b*e^2 - c*f^2 = 36 →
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
      have dualSwap (r s t : ℤ) : dual a' a c e (d + i*e) (f + i*a) r s t =
          dual a b c d e f s (r - i*s) t := by unfold a' dual form; ring
      have hl' : Local a' a c e (d + i*e) (f + i*a) := by
        refine ⟨fun r s t => by
                  rw [show form a' a c e (d + i*e) (f + i*a) r s t = form a b c d e f (i*r + s) r t by unfold a' form; ring]
                  exact hl.1 _ _ _,
                fun r s t => by rw [dualSwap]; exact hl.2.1 _ _ _, ?_⟩
        obtain ⟨u0, v0, w0, h0⟩ := hl.2.2
        refine ⟨v0 + i*u0, u0, w0, ?_⟩
        rw [dualSwap, show v0 + i * u0 - i * u0 = v0 by ring]
        exact h0
      have key := ih a' a c e (d + i*e) (f + i*a) ha' (by rwa [t])
        (by unfold a'; linear_combination hd) hl' (by rw [t]; omega) y (x - i*y) z
      rwa [show form a' a c e (d + i*e) (f + i*a) y (x - i*y) z =
        form a b c d e f x y z by unfold a' form; ring] at key
    by_cases h₂ : 4*a*36 < 3*(a*b - f^2)^2
    · obtain ⟨j, hj⟩ := round_ex (a*d - e*f) (a*b - f^2) ht
      let b' := c + 2*j*d + j^2*b
      obtain ⟨ht', hlt⟩ := shorter (u := a*b' - (e + j*f)^2) ht (mul_pos ha (by decide : (0 : ℤ) < 36))
        (by linarith only [h₂]) hj (by unfold b'; linear_combination a*hd)
      have dualSwap2 (r s t : ℤ) : dual a b' b (d + j*b) f (e + j*f) r s t =
          dual a b c d e f r t (s - j*t) := by unfold b' dual form; ring
      have hl' : Local a b' b (d + j*b) f (e + j*f) := by
        refine ⟨fun r s t => by
                  rw [show form a b' b (d + j*b) f (e + j*f) r s t = form a b c d e f r (j*s + t) s by unfold b' form; ring]
                  exact hl.1 _ _ _,
                fun r s t => by rw [dualSwap2]; exact hl.2.1 _ _ _, ?_⟩
        obtain ⟨u0, v0, w0, h0⟩ := hl.2.2
        refine ⟨u0, w0 + j*v0, v0, ?_⟩
        rw [dualSwap2, show w0 + j * v0 - j * v0 = w0 by ring]
        exact h0
      have key := ih a b' b (d + j*b) f (e + j*f) ha ht'
        (by unfold b'; linear_combination hd) hl' (by omega) x z (y - j*z)
      rwa [show form a b' b (d + j*b) f (e + j*f) x z (y - j*z) =
        form a b c d e f x y z by unfold b' form; ring] at key
    exact normalize ha ht hd hl (le_of_not_gt h₁) (le_of_not_gt h₂) x y z

open scoped NumberTheorySymbols
open ZMod

theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

theorem lift_even_root {D p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hd : D % 2 = 1)
    (h : J(-(D : ℤ) | p) = 1) :
    ∃ t s : ℤ, Even t ∧ Odd s ∧ t^2 + D = p * s := by
  obtain ⟨u, v, hu⟩ := sqrt_of_jac D p hp h
  have hop : Odd (p : ℤ) := Int.odd_iff.mpr (by omega)
  obtain ⟨t, s, ht, hs⟩ : ∃ t s : ℤ, Even t ∧ t^2 + D = p * s := by
    by_cases he : Even u
    · exact ⟨u, v, he, hu⟩
    · refine ⟨u + p, v + 2*u + p, ?_, by linear_combination hu⟩
      rw [Int.not_even_iff_odd] at he
      exact he.add_odd hop
  have hsodd : Odd s := by
    have hDodd : Odd (D : ℤ) := Int.odd_iff.mpr (by omega)
    have ht2 : Even (t^2) := ht.pow_of_ne_zero (by decide)
    have hps : Odd ((p : ℤ) * s) := by rw [← hs]; exact ht2.add_odd hDodd
    exact (Int.odd_mul.mp hps).2
  exact ⟨t, s, ht, hsodd, hs⟩

theorem symbol6 {D p m : ℕ} (hp4 : p % 4 = 1) (hd24 : D % 24 = 1) (he : 6*p + 1 = D*m) :
    J(-(D : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hd4 : D % 4 = 1 := by omega
  have hd8 : D % 8 = 1 := by omega
  have hdo : Odd D := Nat.odd_iff.mpr (by omega)
  have j2 : J(-2 | D) = 1 := by
    rw [jacobiSym.at_neg_two hdo, χ₈'_nat_eq_if_mod_eight]
    simp [hd8, show D % 2 ≠ 0 by omega]
  have j3 : J((3 : ℤ) | D) = 1 := by
    have h3 : J(((3 : ℕ) : ℤ) | D) = J((D : ℤ) | 3) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hd4 (by decide : Odd 3)).symm
    norm_num at h3
    rw [h3]
    have h : J((D : ℤ) | 3) = J(1 | 3) := by
      apply jacobiSym.mod_left'
      show (D : ℤ) % 3 = (1 : ℤ) % 3
      omega
    rw [h, jacobiSym.one_left]
  have j6p : J(-6 * (p : ℤ) | D) = J(1 | D) := by
    apply jacobiSym.mod_left'
    apply Int.ModEq.eq
    rw [Int.modEq_iff_dvd]
    refine ⟨m, ?_⟩
    have he' : 6*(p : ℤ) + 1 = (D : ℤ)*m := by exact_mod_cast he
    linear_combination he'
  rw [show (-6 : ℤ) * p = (-2) * 3 * p by ring, jacobiSym.mul_left, jacobiSym.mul_left,
    j2, j3, one_mul, one_mul, jacobiSym.one_left] at j6p
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp4, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpo, j6p]

theorem case6 (n : ℕ) : Prepared (24*(n : ℤ) + 7) := by
  let m : ℕ := 24*n + 7
  let r : ℕ := 4*n + 1
  have hcop : r.Coprime (4*m) := by
    have h4 : r.Coprime 4 := by
      show r.gcd 4 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec 4, show r % 4 = 1 by dsimp [r]; omega, Nat.gcd_one_left]
    have hm : r.Coprime m := by
      apply Nat.coprime_of_dvd'
      intro q hq hqr hqm
      have hq1 : q ∣ 1 := by
        have hm' : m = 6*r + 1 := by dsimp [m, r]; omega
        rw [hm'] at hqm
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hqr 6)).mp hqm
      exact hq1
    exact h4.mul_right hm
  obtain ⟨p, hp0, hpp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0
    (q := 4*m) (by dsimp [m]; omega) hcop
  let k := p / (4*m)
  have hk : 4*m*k + r = p := by
    have h := Nat.div_add_mod p (4*m)
    rwa [hmod, Nat.mod_eq_of_lt (by dsimp [m, r]; omega)] at h
  let D : ℕ := 24*k + 1
  have hd24 : D % 24 = 1 := by dsimp [D]; omega
  have hp4 : p % 4 = 1 := by rw [← hk, Nat.mul_assoc]; dsimp [r]; omega
  have he : 6*p + 1 = D*m := by
    rw [← hk]; dsimp [D, m, r]; ring
  obtain ⟨t, s, _hteven, hsodd, hts⟩ := lift_even_root hpp hp4 (by dsimp [D]; omega) (symbol6 hp4 hd24 he)
  have hT : 6*(p : ℤ) * (6*s) - (6*t)^2 = 36*(D : ℤ) := by linear_combination -36 * hts
  have hdet : 6*(p : ℤ)*(6*s)*(m : ℤ) + 2*6*0*(6*t) - 6*(p : ℤ)*6^2 - 6*s*0^2 - (m : ℤ)*(6*t)^2 = 36 := by
    have he' : 6*(p : ℤ) + 1 = (D : ℤ)*(m : ℤ) := by exact_mod_cast he
    linear_combination -36*(m : ℤ)*hts - 36*he'
  have hl : Local (6*(p : ℤ)) (6*s) (m : ℤ) 6 0 (6*t) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y z
      have hm3 : (m : ℤ) % 3 = 1 := by dsimp [m]; omega
      have h1 : form (6*(p : ℤ)) (6*s) (m : ℤ) 6 0 (6*t) x y z % 3 = (z^2) % 3 := by
        have hdvd : 3 ∣ (form (6*(p : ℤ)) (6*s) (m : ℤ) 6 0 (6*t) x y z - z^2) := by
          refine ⟨2*(p : ℤ)*x^2 + 2*s*y^2 + (8*(n : ℤ) + 2)*z^2 + 4*y*z + 4*t*x*y, ?_⟩
          unfold form; dsimp [m]; ring
        have := Int.emod_eq_zero_of_dvd hdvd
        omega
      rw [h1]
      have hz3l : 0 ≤ z % 3 := by omega
      have hz3u : z % 3 < 3 := by omega
      have hsq : z^2 % 3 = (z % 3)^2 % 3 := by
        set qz := z / 3
        set rz := z % 3
        have hzdiv : z = 3 * qz + rz := by omega
        have hdvd : 3 ∣ (z^2 - rz^2) := ⟨qz * (3 * qz + 2 * rz), by rw [hzdiv]; ring⟩
        have := Int.emod_eq_zero_of_dvd hdvd; omega
      rw [hsq]
      interval_cases (z % 3) <;> decide
    · intro x y z
      apply Int.emod_eq_zero_of_dvd
      refine ⟨(s*(m : ℤ) - 6)*x^2 + (p : ℤ)*(m : ℤ)*y^2 + 6*(D : ℤ)*z^2
            - 12*(p : ℤ)*y*z + 12*t*x*z - 2*(m : ℤ)*t*x*y, ?_⟩
      unfold dual form
      linear_combination -36*z^2*hts
    · refine ⟨1, 0, 0, ?_⟩
      have hsm : dual (6*(p : ℤ)) (6*s) (m : ℤ) 6 0 (6*t) 1 0 0 = 6*(s*(m : ℤ) - 6) := by
        unfold dual form; ring
      rw [hsm]
      have hmodd : Odd (m : ℤ) := Int.odd_iff.mpr (by dsimp [m]; omega)
      have hprod : Odd (s * (m : ℤ)) := hsodd.mul hmodd
      rw [Int.odd_iff] at hprod
      omega
  have key := descent _ (6*(p : ℤ)) (6*s) (m : ℤ) 6 0 (6*t)
    (by positivity) (by rw [hT]; positivity) hdet hl le_rfl 0 0 1
  simpa [form, m] using key

end SixOne

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R2_H2_R1.H4 := by
  intro n
  exact SixOne.case6 n
