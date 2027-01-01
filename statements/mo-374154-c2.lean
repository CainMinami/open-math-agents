-- corrects: mo-374154
import Mathlib

/-!
Hirzebruch surfaces in Cox coordinates, with the quotient convention for ℙ(E).
The two pairs (a,b), (u,v) are base and fibre coordinates. In the usual
grading their weights are (1,0), (1,0), (0,1), (-n,1). We use the equivalent
torus parameters (r,t) with second standard parameter s = r^n t.
The complete system of O(d) twisted by the pullback of O(k) is the Cox
piece of degree (k,d), i.e. the free complex vector space on all monomials
of that degree. Its dual has coordinates indexed by those monomials.
See Cox, The homogeneous coordinate ring of a toric variety, Prop. 1.1.
-/
namespace OMA.S_mo_374154_c2
noncomputable section

structure Frame where
  a : ℂ
  b : ℂ
  u : ℂ
  v : ℂ
  base : a ≠ 0 ∨ b ≠ 0
  fibre : u ≠ 0 ∨ v ≠ 0

def Rescale (n : ℕ) (p q : Frame) : Prop :=
  ∃ r t : ℂ, r ≠ 0 ∧ t ≠ 0 ∧ q.a = r * p.a ∧ q.b = r * p.b ∧
    q.u = r ^ n * t * p.u ∧ q.v = t * p.v

def Hirzebruch (n : ℕ) := Quot (Rescale n)

structure Degree (n d k : ℕ) where
  A : ℕ
  B : ℕ
  U : ℕ
  V : ℕ
  horizontal : A + B = k + V * n
  vertical : U + V = d

def evaluation {n d k : ℕ} (p : Frame) (m : Degree n d k) : ℂ :=
  p.a ^ m.A * p.b ^ m.B * p.u ^ m.U * p.v ^ m.V

abbrev Rows (n d k : ℕ) := Σ i : Fin (d + 1), Fin (k + i.val * n + 1)

def patch (n : ℕ) (x y : ℂ) : Hirzebruch n :=
  Quot.mk (Rescale n) ⟨1, x, 1, y, Or.inl one_ne_zero, Or.inl one_ne_zero⟩

/-- Projective descent of the complete evaluation vector, the affine
trivialization on a u ≠ 0, and equations for the image there in arbitrary
homogeneous coordinates. Each image point has unique affine parameters. -/
theorem main :
    ∀ n d k : ℕ, 1 ≤ d → 1 ≤ k →
    ∃ (e : Rows n d k ≃ Degree n d k)
      (Φ : Hirzebruch n → Projectivization ℂ (Degree n d k → ℂ)),
      (∀ z, (e z).V = z.1.val ∧ (e z).B = z.2.val) ∧
      (∀ p : Frame, ∃ h : (evaluation p : Degree n d k → ℂ) ≠ 0,
        Φ (Quot.mk (Rescale n) p) = Projectivization.mk ℂ (evaluation p) h) ∧
      (∀ p : Frame, p.a ≠ 0 → p.u ≠ 0 →
        Quot.mk (Rescale n) p = patch n (p.b / p.a) (p.a ^ n * p.v / p.u)) ∧
      (∀ (x y : ℂ) (w : Degree n d k → ℂ) (hw : w ≠ 0),
        Φ (patch n x y) = Projectivization.mk ℂ w hw ↔
          ∃ c : ℂ, c ≠ 0 ∧ ∀ z : Rows n d k,
            w (e z) = c * x ^ z.2.val * y ^ z.1.val) ∧
      Function.Injective (fun p : ℂ × ℂ => Φ (patch n p.1 p.2)) := by
  sorry

end
end OMA.S_mo_374154_c2
