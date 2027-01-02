import OMAStatements.S_mo_360489_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-360489-c2.lean (declaration OMA.S_mo_360489_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Write B for the polar form; over 𝔽₂ it is alternating, B(v, v) = 2Q(v) = 0.
-- (1) If Q(u) = 1, the transvection τ(v) = v + B(u, v)u is a linear involution preserving Q, so
-- l(τ v) = l(v) gives B(u, v)·l(u) = 0 for all v; by nondegeneracy l(u) = 0.
-- (2) Let x ≠ 0 with Q(x) = 0. Then g ≥ 2 by the hypothesis. Take y with B(x, y) = 1 and the
-- projection π(w) = w + B(w, y)x + B(w, x)y onto the orthogonal of span(x, y). Since 𝔽₂^{2g}
-- has more than 4 elements, some z = π(w) is nonzero; take v with B(z, v) = 1, then
-- B(z, π v) = 1 as well. One of z, π v, z + π v has Q = 1 (their Q values sum to B(z, π v) = 1);
-- call it u. Then B(x, u) = 0, so Q(x + u) = 1 and l(x) = l(x + u) - l(u) = 0 by (1).
-- The idea of (1) and of reducing (2) to a vector u ⊥ x with Q(u) = 1 follows the comment of
-- Cameron-Lyons on review issue #259653.

namespace W74mo360489

open QuadraticMap

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V)

theorem zadd (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

theorem zmul (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

theorem polar_self_zero (x : V) : polar Q x x = 0 := by
  rw [polar_self, two_nsmul, zadd]

/-- The transvection `v ↦ v + B(u, v) u`. -/
def tau (u : V) : V →ₗ[ZMod 2] V := LinearMap.id + (polarBilin Q u).smulRight u

theorem tau_apply (u v : V) : tau Q u v = v + polar Q u v • u := by
  simp [tau]

theorem tau_invol (u : V) : Function.Involutive (tau Q u) := by
  intro v
  rw [tau_apply, tau_apply, polar_add_right, polar_smul_right, polar_self_zero, smul_eq_mul,
    mul_zero, add_zero, add_assoc, ← add_smul, zadd, zero_smul, add_zero]

theorem tau_Q (u : V) (hu : Q u = 1) (v : V) : Q (tau Q u v) = Q v := by
  rw [tau_apply, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, polar_smul_right, hu,
    polar_comm Q v u, smul_eq_mul, smul_eq_mul, mul_one, zmul, add_assoc, zadd, add_zero]

/-- The transvection as an isometry. -/
def tauIso (u : V) (hu : Q u = 1) : Q.IsometryEquiv Q :=
  { LinearEquiv.ofInvolutive (tau Q u) (tau_invol Q u) with
    map_app' := tau_Q Q u hu }

theorem l_of_one (hQ : (polarBilin Q).SeparatingLeft) (l : Module.Dual (ZMod 2) V)
    (hl : ∀ (f : Q.IsometryEquiv Q) (v : V), l (f v) = l v) (u : V) (hu : Q u = 1) : l u = 0 := by
  by_contra hne
  have h1 : l u = 1 := by
    generalize l u = a at hne ⊢
    fin_cases a
    · exact absurd rfl hne
    · rfl
  have hu0 : u = 0 := by
    apply hQ
    intro v
    have h := hl (tauIso Q u hu) v
    change l (tau Q u v) = l v at h
    rw [tau_apply, map_add, map_smul, h1, smul_eq_mul, mul_one] at h
    rw [polarBilin_apply_apply]
    have h' := congrArg (· - l v) h
    simp only [add_sub_cancel_left, sub_self] at h'
    exact h'
  rw [hu0, QuadraticMap.map_zero] at hu
  exact zero_ne_one hu

theorem exists_perp (hQ : (polarBilin Q).SeparatingLeft) [Fintype V] (h4 : 4 < Fintype.card V)
    (x : V) (hx : x ≠ 0) : ∃ u, polar Q x u = 0 ∧ Q u = 1 := by
  have hy : ∃ y, polar Q x y = 1 := by
    by_contra hno
    push_neg at hno
    apply hx
    apply hQ
    intro y
    rw [polarBilin_apply_apply]
    have := hno y
    generalize polar Q x y = a at this ⊢
    fin_cases a
    · rfl
    · exact absurd rfl this
  obtain ⟨y, hxy⟩ := hy
  have hyx : polar Q y x = 1 := by rw [polar_comm]; exact hxy
  let π : V → V := fun w => w + polar Q w y • x + polar Q w x • y
  have hπx : ∀ w, polar Q x (π w) = 0 := by
    intro w
    simp only [π, polar_add_right, polar_smul_right, smul_eq_mul, polar_self_zero, hxy,
      polar_comm Q w x]
    generalize polar Q x w = a
    generalize polar Q w y = b
    revert a b
    decide
  have hπy : ∀ w, polar Q y (π w) = 0 := by
    intro w
    simp only [π, polar_add_right, polar_smul_right, smul_eq_mul, polar_self_zero, hyx,
      polar_comm Q w y]
    generalize polar Q y w = a
    generalize polar Q w x = b
    revert a b
    decide
  have hz : ∃ w, π w ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hsurj : Function.Surjective (fun p : ZMod 2 × ZMod 2 => p.1 • x + p.2 • y) := by
      intro w
      refine ⟨(polar Q w y, polar Q w x), ?_⟩
      have h0 := hno w
      simp only [π] at h0
      have hself : ∀ t : V, t + t = 0 := fun t => by
        rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
      have hw' : w + (polar Q w y • x + polar Q w x • y) = 0 := by rw [← add_assoc]; exact h0
      have h2 : w = polar Q w y • x + polar Q w x • y := by
        calc w = w + ((polar Q w y • x + polar Q w x • y) + (polar Q w y • x + polar Q w x • y)) :=
              by rw [hself, add_zero]
          _ = (w + (polar Q w y • x + polar Q w x • y)) + (polar Q w y • x + polar Q w x • y) :=
              (add_assoc _ _ _).symm
          _ = polar Q w y • x + polar Q w x • y := by rw [hw', zero_add]
      exact h2.symm
    have := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_prod, ZMod.card] at this
    omega
  obtain ⟨w, hw⟩ := hz
  set z := π w with hzdef
  have hv : ∃ v, polar Q z v = 1 := by
    by_contra hno
    push_neg at hno
    apply hw
    apply hQ
    intro v
    rw [polarBilin_apply_apply]
    have := hno v
    generalize polar Q z v = a at this ⊢
    fin_cases a
    · rfl
    · exact absurd rfl this
  obtain ⟨v, hzv⟩ := hv
  have hzx : polar Q z x = 0 := by rw [polar_comm]; exact hπx w
  have hzy : polar Q z y = 0 := by rw [polar_comm]; exact hπy w
  have hzv' : polar Q z (π v) = 1 := by
    simp only [π, polar_add_right, polar_smul_right, smul_eq_mul, hzx, hzy, hzv, mul_zero,
      add_zero]
  have hsum : Q (z + π v) = Q z + Q (π v) + 1 := by
    rw [QuadraticMap.map_add (⇑Q), hzv']
  have hxz : polar Q x z = 0 := hπx w
  have hxv : polar Q x (π v) = 0 := hπx v
  by_cases h1 : Q z = 1
  · exact ⟨z, hxz, h1⟩
  by_cases h2 : Q (π v) = 1
  · exact ⟨π v, hxv, h2⟩
  refine ⟨z + π v, by rw [polar_add_right, hxz, hxv, add_zero], ?_⟩
  rw [hsum]
  generalize Q z = a at h1 ⊢
  generalize Q (π v) = b at h2 ⊢
  revert a b
  decide

end W74mo360489

open W74mo360489 QuadraticMap in
theorem OMA.solution : type_of% @OMA.S_mo_360489_c2.main := by
  intro g hg Q hQ hcase l hl
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  have hQx : Q x = 0 ∨ Q x = 1 := by
    generalize Q x = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hQx with h0 | h1
  · have hg2 : 1 < g := by
      rcases hcase with h | h
      · exact h
      · exact absurd (h x hx0) (by rw [h0]; decide)
    have h4 : 4 < Fintype.card (Fin (2 * g) → ZMod 2) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      calc 4 < 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨u, hxu, hu⟩ := exists_perp Q hQ.1 h4 x hx0
    have hxu1 : Q (x + u) = 1 := by
      rw [QuadraticMap.map_add (⇑Q), h0, hu, hxu]
      rfl
    have e1 := l_of_one Q hQ.1 l hl (x + u) hxu1
    have e2 := l_of_one Q hQ.1 l hl u hu
    rw [map_add, e2, add_zero] at e1
    exact e1
  · exact l_of_one Q hQ.1 l hl x h1
