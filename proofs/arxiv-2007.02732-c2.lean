import OMAStatements.S_arxiv_2007_02732_c2
import Mathlib

/-!
Proof of arxiv-2007.02732-c2. The argument is by the author of this edition; the setting is that of
M. Reeks and A. Savage, https://arxiv.org/abs/2007.02732.

Outline. For a supertrace φ on AWA_N(A) let D1 and D2 be multiplication by the central elements
x_1 + ... + x_N and x_1^2 + ... + x_N^2. Both act as derivations for the juxtaposition product, and
on a cycle of length l they are given by l X and l X^2 + (l^3 - l)/12 κ (theorem `casimir`, proved
with the equivariant dots z_i = x_i - J_i, J_i a Jucys-Murphy element with teleporters, which
satisfy [z_i, z_j] = (z_j - z_i) T_ij). Comparing both sides of the relation under D1 and D2 gives,
for the defect v(r, s) of the relation for X^r and X^s, the equations
m v(r+1, s) + n v(r, s+1) = 0 and m v(r+2, s) + n v(r, s+2) = 0 by induction on r + s, so v = 0 as
soon as v(0, 0) = v(1, 0) = 0, and these two are checked directly by sliding dots.
-/

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

section sgnl
variable (k : Type*) [Field k]
theorem z2 : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
theorem par1 : ∀ p q : ZMod 2, p ≠ q → p + q = 1 := by decide
theorem par2 : ∀ p q r : ZMod 2, p + r + q + r = p + q := by decide
theorem par3 : ∀ p x y : ZMod 2, ¬ x = y + p → p + x ≠ y := by decide
theorem par4 : ∀ p q r : ZMod 2, p = r + q → p + r = q := by decide

theorem sgn_zero_left (p : ZMod 2) : sgn k 0 p = 1 := by simp [sgn]
theorem sgn_zero_right (p : ZMod 2) : sgn k p 0 = 1 := by simp [sgn]
theorem sgn_one_one : sgn k 1 1 = -1 := by simp [sgn, ZMod.val_one]
theorem sgn_comm (p q : ZMod 2) : sgn k p q = sgn k q p := by simp [sgn, mul_comm]
theorem sgn_sq (p q : ZMod 2) : sgn k p q * sgn k p q = 1 := by
  rcases z2 p with rfl | rfl <;> rcases z2 q with rfl | rfl <;>
    simp [sgn_zero_left, sgn_zero_right, sgn_one_one]
theorem one_add_one_z2 : (1 : ZMod 2) + 1 = 0 := by decide
theorem sgn_add_left (p q r : ZMod 2) : sgn k (p + q) r = sgn k p r * sgn k q r := by
  rcases z2 p with rfl | rfl <;> rcases z2 q with rfl | rfl <;> rcases z2 r with rfl | rfl <;>
    simp [sgn_zero_left, sgn_zero_right, sgn_one_one, one_add_one_z2]
theorem sgn_add_right (p q r : ZMod 2) : sgn k p (q + r) = sgn k p q * sgn k p r := by
  rw [sgn_comm, sgn_add_left, sgn_comm k q, sgn_comm k r]
end sgnl

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem split (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] (a : A) :
    ∃ a0 ∈ 𝒜 0, ∃ a1 ∈ 𝒜 1, a = a0 + a1 := by
  classical
  refine ⟨_, (DirectSum.decompose 𝒜 a 0).2, _, (DirectSum.decompose 𝒜 a 1).2, ?_⟩
  have h := DirectSum.sum_support_decompose 𝒜 a
  rw [Finset.sum_subset (Finset.subset_univ _)] at h
  · have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [this, Finset.sum_pair (by decide)] at h
    exact h.symm
  · intro x _ hx
    simpa using hx

variable (F : SymFrob k 𝒜 ι)

theorem tr_dual_repr (i : ι) (a : A) : F.tr (F.dual i * a) = F.basis.repr a i := by
  conv_lhs => rw [← F.basis.sum_repr a]
  rw [Finset.mul_sum, map_sum]
  simp [F.tr_dual]

theorem ex1 (a : A) : ∑ i, F.tr (F.dual i * a) • F.basis i = a := by
  simp only [tr_dual_repr]
  exact F.basis.sum_repr a

theorem tr_mixed {p q : ZMod 2} (h : p ≠ q) {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    F.tr (a * b) = 0 := by
  apply F.tr_odd
  have := SetLike.mul_mem_graded ha hb
  have h1 : p + q = 1 := par1 p q h
  rwa [h1] at this

theorem nd_hom {p : ZMod 2} {d : A} (hd : d ∈ 𝒜 p) (h : ∀ u, F.tr (d * u) = 0) : d = 0 := by
  have h2 : ∀ u, F.tr (u * d) = 0 := by
    intro u
    obtain ⟨u0, h0, u1, h1, rfl⟩ := split 𝒜 u
    rw [add_mul, map_add, F.tr_comm _ _ _ h0 _ hd, F.tr_comm _ _ _ h1 _ hd, h, h]
    simp
  rw [← ex1 F d]
  simp [h2]

theorem nd {d : A} (h : ∀ u, F.tr (d * u) = 0) : d = 0 := by
  obtain ⟨d0, h0, d1, h1, rfl⟩ := split 𝒜 d
  have e0 : d0 = 0 := by
    apply nd_hom F h0
    intro u
    obtain ⟨u0, g0, u1, g1, rfl⟩ := split 𝒜 u
    have := h u0
    rw [add_mul, map_add, tr_mixed F (by decide) h1 g0] at this
    rw [mul_add, map_add, tr_mixed F (by decide) h0 g1]
    simpa using this
  have e1 : d1 = 0 := by
    apply nd_hom F h1
    intro u
    have := h u
    rw [e0] at this
    simpa using this
  rw [e0, e1, add_zero]

theorem nd_basis {d : A} (h : ∀ j, F.tr (d * F.basis j) = 0) : d = 0 := by
  apply nd F
  intro u
  rw [← F.basis.sum_repr u, Finset.mul_sum, map_sum]
  simp [h]

theorem ex2 (a : A) : ∑ i, F.tr (a * F.basis i) • F.dual i = a := by
  rw [← sub_eq_zero]
  apply nd_basis F
  intro j
  rw [sub_mul, map_sub, Finset.sum_mul, map_sum]
  simp [F.tr_dual]

theorem dual_mem (i : ι) : F.dual i ∈ 𝒜 (F.par i) := by
  have key : ∀ p q : ZMod 2, p ≠ q → F.par i = p → ∀ a ∈ 𝒜 p, ∀ b ∈ 𝒜 q, F.dual i = a + b →
      F.dual i ∈ 𝒜 p := by
    intro p q hpq hi a ha b hb hab
    have : b = 0 := by
      apply nd_basis F
      intro j
      by_cases hj : F.par j = q
      · have h1 : i ≠ j := by rintro rfl; exact hpq (hi ▸ hj)
        have h2 := F.tr_dual i j
        rw [if_neg h1, hab, add_mul, map_add,
          tr_mixed F (by rw [hj]; exact hpq) ha (F.basis_mem j), zero_add] at h2
        exact h2
      · exact tr_mixed F (Ne.symm hj) hb (F.basis_mem j)
    rw [hab, this, add_zero]; exact ha
  obtain ⟨a0, h0, a1, h1, h⟩ := split 𝒜 (F.dual i)
  rcases z2 (F.par i) with hp | hp
  · rw [hp]; exact key 0 1 (by decide) hp a0 h0 a1 h1 h
  · rw [hp]; exact key 1 0 (by decide) hp a1 h1 a0 h0 (by rw [h, add_comm])

section cas
variable {W : Type*} [AddCommGroup W] [Module k W] (B : A →ₗ[k] A →ₗ[k] W)

theorem cas1 (a : A) : ∑ b, B (a * F.basis b) (F.dual b) = ∑ b, B (F.basis b) (F.dual b * a) := by
  have h1 : ∀ b, B (a * F.basis b) (F.dual b) =
      ∑ e, F.tr (F.dual e * (a * F.basis b)) • B (F.basis e) (F.dual b) := by
    intro b
    conv_lhs => rw [← ex1 F (a * F.basis b)]
    simp [map_sum]
  have h2 : ∀ b, B (F.basis b) (F.dual b * a) =
      ∑ e, F.tr (F.dual b * a * F.basis e) • B (F.basis b) (F.dual e) := by
    intro b
    conv_lhs => rw [← ex2 F (F.dual b * a)]
    simp [map_sum]
  simp only [h1, h2]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem cas2 {p : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) :
    ∑ b, sgn k p (F.par b) • B (F.basis b * a) (F.dual b) =
      ∑ b, sgn k p (F.par b) • B (F.basis b) (a * F.dual b) := by
  have h1 : ∀ b, B (F.basis b * a) (F.dual b) =
      ∑ e, F.tr (F.dual e * (F.basis b * a)) • B (F.basis e) (F.dual b) := by
    intro b
    conv_lhs => rw [← ex1 F (F.basis b * a)]
    simp [map_sum]
  have h2 : ∀ b, B (F.basis b) (a * F.dual b) =
      ∑ e, F.tr (a * F.dual b * F.basis e) • B (F.basis b) (F.dual e) := by
    intro b
    conv_lhs => rw [← ex2 F (a * F.dual b)]
    simp [map_sum]
  simp only [h1, h2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← mul_assoc, F.tr_comm _ _ _ (SetLike.mul_mem_graded (dual_mem F e) (F.basis_mem b)) _ ha,
    sgn_add_left, sgn_comm k (F.par e), sgn_comm k (F.par b), mul_assoc a]
  linear_combination (sgn k p (F.par e) * F.tr (a * (F.dual e * F.basis b))) * sgn_sq k p (F.par b)

theorem cas3 : ∑ b, sgn k (F.par b) (F.par b) • B (F.dual b) (F.basis b) =
    ∑ b, B (F.basis b) (F.dual b) := by
  have h1 : ∀ b, B (F.dual b) (F.basis b) =
      ∑ e, F.tr (F.dual e * F.dual b) • B (F.basis e) (F.basis b) := by
    intro b
    conv_lhs => rw [← ex1 F (F.dual b)]
    simp [map_sum]
  have h2 : ∀ b, B (F.basis b) (F.dual b) =
      ∑ e, F.tr (F.dual e * F.dual b) • B (F.basis b) (F.basis e) := by
    intro b
    conv_lhs => rw [← ex1 F (F.dual b)]
    simp [map_sum]
  simp only [h1, h2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  by_cases h : F.par e = F.par b
  · rw [F.tr_comm _ _ _ (dual_mem F e) _ (dual_mem F b), h, ← mul_assoc, sgn_sq, one_mul]
  · rw [tr_mixed F h (dual_mem F e) (dual_mem F b), tr_mixed F (Ne.symm h) (dual_mem F b) (dual_mem F e),
      mul_zero]
end cas

theorem diamond_mem {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    diamond F q a b ∈ 𝒜 (p + q) := by
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded ha (F.basis_mem c)) hb)
    (dual_mem F c)
  have e : p + F.par c + q + F.par c = p + q := par2 _ _ _
  rwa [e] at this

/-- N(c) = ∑ (-1)^(|b||c|) b c b^∨. -/
noncomputable def NN (q : ZMod 2) : A →ₗ[k] A :=
  ∑ b, sgn k q (F.par b) • (LinearMap.mulRight k (F.dual b) ∘ₗ LinearMap.mulLeft k (F.basis b))

theorem NN_apply (q : ZMod 2) (c : A) :
    NN F q c = ∑ b, sgn k q (F.par b) • (F.basis b * c * F.dual b) := by
  simp [NN]

theorem diamond_eq (q : ZMod 2) (a b : A) : diamond F q a b = a * NN F q b := by
  rw [NN_apply, diamond, Finset.mul_sum]
  simp [mul_assoc]

theorem kappa_eq : kappa F = ∑ b, NN F (F.par b) (F.basis b) * F.dual b := by
  simp only [NN_apply, kappa, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [sgn_comm, smul_mul_assoc]

theorem kappa_mem : kappa F ∈ 𝒜 0 := by
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded (F.basis_mem a)
    (F.basis_mem b)) (dual_mem F a)) (dual_mem F b)
  have e : F.par a + F.par b + F.par a + F.par b = 0 := by
    generalize F.par a = r; generalize F.par b = s; revert r s; decide
  rwa [e] at this

/-- bilinear (u, v) ↦ u c v. -/
noncomputable def mid (c : A) : A →ₗ[k] A →ₗ[k] A :=
  (LinearMap.mul k A).comp (LinearMap.mulRight k c)

theorem mid_apply (c u v : A) : mid (k := k) c u v = u * c * v := by simp [mid]

/-- the parity operator with sign. -/
theorem basis_expand_par {p : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) (e : ι) (h : F.par e ≠ p) :
    F.tr (F.dual e * a) = 0 := tr_mixed F h (dual_mem F e) ha

theorem NN_center {q r : ZMod 2} {c e : A} (hc : c ∈ 𝒜 q) (he : e ∈ 𝒜 r) :
    e * NN F q c = sgn k r q • (NN F q c * e) := by
  rw [NN_apply, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  have h1 : ∀ b, e * sgn k q (F.par b) • (F.basis b * c * F.dual b) =
      ∑ i, F.tr (F.dual i * (e * F.basis b)) • (sgn k q (F.par b) • (F.basis i * c * F.dual b)) := by
    intro b
    have h := ex1 F (e * F.basis b)
    calc _ = sgn k q (F.par b) • ((e * F.basis b) * c * F.dual b) := by
          rw [mul_smul_comm]; simp only [mul_assoc]
      _ = _ := by
          conv_lhs => rw [← h]
          simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
          exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have h2 : ∀ b, sgn k r q • (sgn k q (F.par b) • (F.basis b * c * F.dual b) * e) =
      ∑ i, F.tr (F.dual b * e * F.basis i) • (sgn k r q • (sgn k q (F.par b) •
        (F.basis b * c * F.dual i))) := by
    intro b
    have h := ex2 F (F.dual b * e)
    calc _ = sgn k r q • sgn k q (F.par b) • (F.basis b * c * (F.dual b * e)) := by
          rw [smul_mul_assoc]; simp only [mul_assoc]
      _ = _ := by
          conv_lhs => rw [← h]
          simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [smul_smul]
          congr 1
          ring
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : F.par i = r + F.par b
  · rw [← mul_assoc (F.dual i), smul_smul (sgn k r q)]
    congr 2
    rw [h, sgn_add_right, sgn_comm k r q, ← mul_assoc, sgn_sq, one_mul]
  · rw [mul_assoc (F.dual i), tr_mixed F h (dual_mem F i) (SetLike.mul_mem_graded he (F.basis_mem b))]
    simp

theorem NN_comm {p q : ZMod 2} {u v : A} (hu : u ∈ 𝒜 p) :
    NN F (p + q) (u * v) = sgn k p q • NN F (q + p) (v * u) := by
  rw [NN_apply, NN_apply, Finset.smul_sum]
  have h1 : ∀ b, sgn k (p + q) (F.par b) • (F.basis b * (u * v) * F.dual b) =
      ∑ i, (sgn k (p + q) (F.par b) * F.tr (F.dual i * (F.basis b * u))) •
        (F.basis i * v * F.dual b) := by
    intro b
    have h := ex1 F (F.basis b * u)
    calc _ = sgn k (p + q) (F.par b) • ((F.basis b * u) * v * F.dual b) := by
          simp only [mul_assoc]
      _ = _ := by
          conv_lhs => rw [← h]
          simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
  have h2 : ∀ b, sgn k p q • (sgn k (q + p) (F.par b) • (F.basis b * (v * u) * F.dual b)) =
      ∑ i, (sgn k p q * sgn k (q + p) (F.par b) * F.tr (u * F.dual b * F.basis i)) •
        (F.basis b * v * F.dual i) := by
    intro b
    have h := ex2 F (u * F.dual b)
    calc _ = (sgn k p q * sgn k (q + p) (F.par b)) • (F.basis b * v * (u * F.dual b)) := by
          simp only [mul_assoc, smul_smul]
      _ = _ := by
          conv_lhs => rw [← h]
          simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  by_cases h : F.par i = F.par b + p
  · rw [← mul_assoc (F.dual i), F.tr_comm _ _ _ (SetLike.mul_mem_graded (dual_mem F i) (F.basis_mem b)) _ hu,
      mul_assoc u, h]
    have : sgn k (p + q) (F.par b) * sgn k (F.par b + p + F.par b) p =
        sgn k p q * sgn k (q + p) (F.par b + p) := by
      generalize F.par b = r
      rcases z2 p with rfl | rfl <;> rcases z2 q with rfl | rfl <;> rcases z2 r with rfl | rfl <;>
        simp [sgn_zero_left, sgn_zero_right, sgn_one_one, one_add_one_z2]
    rw [← mul_assoc, this]
  · have e1 := tr_mixed F h (dual_mem F i) (SetLike.mul_mem_graded (F.basis_mem b) hu)
    have e2 : F.tr (u * F.dual i * F.basis b) = 0 := by
      refine tr_mixed F ?_ (SetLike.mul_mem_graded hu (dual_mem F i)) (F.basis_mem b)
      exact par3 _ _ _ h
    rw [e1, e2, mul_zero, mul_zero]

theorem kappa_center {r : ZMod 2} {e : A} (he : e ∈ 𝒜 r) : e * kappa F = kappa F * e := by
  rw [kappa_eq, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ b, e * (NN F (F.par b) (F.basis b) * F.dual b) =
      ∑ i, (sgn k r (F.par b) * F.tr (e * F.dual b * F.basis i)) •
        (NN F (F.par b) (F.basis b) * F.dual i) := by
    intro b
    have h := ex2 F (e * F.dual b)
    calc _ = sgn k r (F.par b) • (NN F (F.par b) (F.basis b) * (e * F.dual b)) := by
          rw [← mul_assoc, NN_center F (F.basis_mem b) he, smul_mul_assoc, mul_assoc]
      _ = _ := by
          conv_lhs => rw [← h]
          simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
  have h2 : ∀ b, NN F (F.par b) (F.basis b) * F.dual b * e =
      ∑ i, F.tr (F.dual b * e * F.basis i) • (NN F (F.par b) (F.basis b) * F.dual i) := by
    intro b
    conv_lhs => rw [mul_assoc, ← ex2 F (F.dual b * e)]
    simp only [Finset.mul_sum, mul_smul_comm]
  have h3 : ∑ i, NN F (r + F.par i) (e * F.basis i) * F.dual i =
      ∑ b, ∑ i, F.tr (F.dual b * e * F.basis i) • (NN F (F.par b) (F.basis b) * F.dual i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← ex1 F (e * F.basis i)]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_mul_assoc, mul_assoc]
    by_cases h : F.par b = r + F.par i
    · rw [h]
    · rw [tr_mixed F h (dual_mem F b) (SetLike.mul_mem_graded he (F.basis_mem i)), zero_smul, zero_smul]
  have h4 : ∑ i, NN F (r + F.par i) (e * F.basis i) * F.dual i =
      ∑ b, ∑ i, (sgn k r (F.par b) * F.tr (e * F.dual b * F.basis i)) •
        (NN F (F.par b) (F.basis b) * F.dual i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NN_comm F he]
    conv_lhs => rw [← ex1 F (F.basis i * e)]
    rw [map_sum, Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_smul, smul_mul_assoc]
    by_cases h : F.par b = F.par i + r
    · rw [← mul_assoc (F.dual b), F.tr_comm _ _ _ (SetLike.mul_mem_graded (dual_mem F b) (F.basis_mem i)) _ he,
        mul_assoc e, ← h, ← mul_assoc]
      congr 2
      rw [sgn_add_left, sgn_comm k r, sgn_comm k r]
      linear_combination (sgn k (F.par b) r) * sgn_sq k (F.par i) r
    · rw [tr_mixed F h (dual_mem F b) (SetLike.mul_mem_graded (F.basis_mem i) he)]
      have e2 : F.tr (e * F.dual b * F.basis i) = 0 := by
        refine tr_mixed F ?_ (SetLike.mul_mem_graded he (dual_mem F b)) (F.basis_mem i)
        exact par3 _ _ _ h
      rw [e2]; simp
  simp only [h1, h2]
  rw [← h4, h3]

theorem kappa_center' (e : A) : e * kappa F = kappa F * e := by
  obtain ⟨a, ha, b, hb, rfl⟩ := split 𝒜 e
  rw [add_mul, mul_add, kappa_center F ha, kappa_center F hb]

theorem diamond_kappa (q : ZMod 2) (a b : A) :
    diamond F q a (kappa F * b) = kappa F * diamond F q a b := by
  simp only [diamond, Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [← mul_assoc]
  rw [mul_assoc a, kappa_center', ← mul_assoc a, kappa_center']

theorem kappa_diamond (q : ZMod 2) (a b : A) :
    diamond F q (kappa F * a) b = kappa F * diamond F q a b := by
  simp only [diamond, Finset.mul_sum, mul_smul_comm, mul_assoc]

theorem sum_diamond_dual (c : A) :
    ∑ b, diamond F (F.par b) (c * F.basis b) (F.dual b) = kappa F * c := by
  rw [← kappa_center', kappa, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [diamond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm]
  simp only [mul_assoc]

end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Elements of an algebra satisfying the relations of the affine wreath product algebra. -/
structure AW (F : SymFrob k 𝒜 ι) (n : ℕ) (R : Type*) [Ring R] [Algebra k R] where
  x : Fin n → R
  g : Equiv.Perm (Fin n) → R
  t : Fin n → A →ₗ[k] R
  H : ZMod 2 → Submodule k R
  g_one : g 1 = 1
  g_mul : ∀ π σ, g (π * σ) = g π * g σ
  t_one : ∀ i, t i 1 = 1
  t_mul : ∀ i a b, t i (a * b) = t i a * t i b
  t_comm : ∀ i j, i ≠ j → ∀ p q a b, a ∈ 𝒜 p → b ∈ 𝒜 q → t i a * t j b = sgn k p q • (t j b * t i a)
  x_comm : ∀ i j, x i * x j = x j * x i
  x_t : ∀ i j a, x i * t j a = t j a * x i
  g_t : ∀ π i a, g π * t i a = t (π i) a * g π
  far : ∀ i j l : Fin n, j.val = i.val + 1 → l ≠ i → l ≠ j → g (swap i j) * x l = x l * g (swap i j)
  left : ∀ i j : Fin n, j.val = i.val + 1 → g (swap i j) * x i =
    x j * g (swap i j) - ∑ b, t j (F.basis b) * t i (F.dual b)
  right : ∀ i j : Fin n, j.val = i.val + 1 → g (swap i j) * x j =
    x i * g (swap i j) + ∑ b, t j (F.basis b) * t i (F.dual b)
  Hx : ∀ i, x i ∈ H 0
  Hg : ∀ π, g π ∈ H 0
  Ht : ∀ i p a, a ∈ 𝒜 p → t i a ∈ H p
  Hmul : ∀ p q u v, u ∈ H p → v ∈ H q → u * v ∈ H (p + q)

namespace AW
variable {F : SymFrob k 𝒜 ι} {n : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F n R)

theorem Hone : (1 : R) ∈ S.H 0 := by rw [← S.g_one]; exact S.Hg 1
theorem Hmul0 {q : ZMod 2} {u v : R} (hu : u ∈ S.H 0) (hv : v ∈ S.H q) : u * v ∈ S.H q := by
  have := S.Hmul _ _ _ _ hu hv; rwa [zero_add] at this
theorem Hmul1 {q : ZMod 2} {u v : R} (hu : u ∈ S.H q) (hv : v ∈ S.H 0) : u * v ∈ S.H q := by
  have := S.Hmul _ _ _ _ hu hv; rwa [add_zero] at this

/-- The teleporter between strands i and j. -/
noncomputable def τ (i j : Fin n) : R := ∑ b, S.t i (F.basis b) * S.t j (F.dual b)

/-- teleporter times transposition. -/
noncomputable def T (i j : Fin n) : R := S.τ i j * S.g (swap i j)

/-- the bilinear map (a, b) ↦ a_i b_j -/
noncomputable def bil (i j : Fin n) : A →ₗ[k] A →ₗ[k] R :=
  ((LinearMap.mul k R).comp (S.t i)).compl₂ (S.t j)

theorem bil_apply (i j : Fin n) (a b : A) : S.bil i j a b = S.t i a * S.t j b := by simp [bil]

theorem τ_symm {i j : Fin n} (h : i ≠ j) : S.τ i j = S.τ j i := by
  have h3 := cas3 F (S.bil j i)
  simp only [bil_apply] at h3
  rw [τ, τ, ← h3]
  exact Finset.sum_congr rfl fun b _ => S.t_comm i j h _ _ _ _ (F.basis_mem b) (dual_mem F b)

theorem τ_tok_hom {i j : Fin n} (h : i ≠ j) {p : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) :
    S.τ i j * S.t i a = S.t j a * S.τ i j := by
  have h3 := cas2 F (S.bil i j) ha
  simp only [bil_apply] at h3
  rw [τ, Finset.sum_mul, Finset.mul_sum]
  calc _ = _ := Finset.sum_congr rfl fun b _ => ?_
    _ = _ := h3
    _ = _ := Finset.sum_congr rfl fun b _ => ?_
  · rw [mul_assoc, S.t_comm j i h.symm _ _ _ _ (dual_mem F b) ha, S.t_mul, mul_smul_comm, mul_assoc,
      sgn_comm]
  · rw [← mul_assoc, S.t_comm j i h.symm _ _ _ _ ha (F.basis_mem b), S.t_mul, smul_mul_assoc, mul_assoc]

theorem τ_tok {i j : Fin n} (h : i ≠ j) (a : A) : S.τ i j * S.t i a = S.t j a * S.τ i j := by
  obtain ⟨a0, h0, a1, h1, rfl⟩ := split 𝒜 a
  rw [map_add, map_add, mul_add, add_mul, S.τ_tok_hom h h0, S.τ_tok_hom h h1]

theorem τ_tok' {i j : Fin n} (h : i ≠ j) (a : A) : S.τ i j * S.t j a = S.t i a * S.τ i j := by
  rw [S.τ_symm h, S.τ_tok h.symm]

theorem τ_far_hom {i j l : Fin n} (hi : l ≠ i) (hj : l ≠ j) {p : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) :
    S.τ i j * S.t l a = S.t l a * S.τ i j := by
  rw [τ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, S.t_comm j l hj.symm _ _ _ _ (dual_mem F b) ha, mul_smul_comm, ← mul_assoc,
    S.t_comm i l hi.symm _ _ _ _ (F.basis_mem b) ha, smul_mul_assoc, smul_smul, sgn_sq, one_smul,
    mul_assoc]

theorem τ_far {i j l : Fin n} (hi : l ≠ i) (hj : l ≠ j) (a : A) :
    S.τ i j * S.t l a = S.t l a * S.τ i j := by
  obtain ⟨a0, h0, a1, h1, rfl⟩ := split 𝒜 a
  rw [map_add, mul_add, add_mul, S.τ_far_hom hi hj h0, S.τ_far_hom hi hj h1]

theorem T_tok {i j : Fin n} (h : i ≠ j) (l : Fin n) (a : A) : S.T i j * S.t l a = S.t l a * S.T i j := by
  rw [T, mul_assoc, S.g_t, ← mul_assoc, ← mul_assoc]
  congr 1
  by_cases hi : l = i
  · subst hi; rw [swap_apply_left, S.τ_tok' h]
  by_cases hj : l = j
  · subst hj; rw [swap_apply_right, S.τ_tok h]
  rw [swap_apply_of_ne_of_ne hi hj, S.τ_far hi hj]

theorem g_τ (π : Perm (Fin n)) (i j : Fin n) : S.g π * S.τ i j = S.τ (π i) (π j) * S.g π := by
  rw [τ, τ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, S.g_t, mul_assoc, S.g_t, mul_assoc]

theorem g_T (π : Perm (Fin n)) (i j : Fin n) : S.g π * S.T i j = S.T (π i) (π j) * S.g π := by
  rw [T, T, ← mul_assoc, S.g_τ, mul_assoc, mul_assoc, ← S.g_mul, ← S.g_mul, mul_swap_eq_swap_mul]

theorem T_symm {i j : Fin n} (h : i ≠ j) : S.T i j = S.T j i := by
  rw [T, T, S.τ_symm h, swap_comm]

theorem x_τ (l i j : Fin n) : S.x l * S.τ i j = S.τ i j * S.x l := by
  rw [τ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, S.x_t, mul_assoc, S.x_t, mul_assoc]

theorem T_τ {i j : Fin n} (h : i ≠ j) (a b : Fin n) : S.T i j * S.τ a b = S.τ a b * S.T i j := by
  rw [τ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, S.T_tok h, mul_assoc, S.T_tok h, mul_assoc]

theorem Hτ (i j : Fin n) : S.τ i j ∈ S.H 0 := by
  refine Submodule.sum_mem _ fun b _ => ?_
  have := S.Hmul _ _ _ _ (S.Ht i _ _ (F.basis_mem b)) (S.Ht j _ _ (dual_mem F b))
  have e : F.par b + F.par b = 0 := by rcases z2 (F.par b) with h | h <;> rw [h] <;> decide
  rwa [e] at this

theorem HT (i j : Fin n) : S.T i j ∈ S.H 0 := S.Hmul0 (S.Hτ i j) (S.Hg _)

/-- triple relation: T_ij T_il = T_jl T_ij -/
theorem triple {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    S.T i j * S.T i l = S.T j l * S.T i j := by
  conv_lhs => rw [T, mul_assoc, S.g_T, swap_apply_left, swap_apply_of_ne_of_ne hil.symm hjl.symm,
    ← mul_assoc, ← S.T_τ hjl, mul_assoc]
  rfl

theorem g_sq_swap (i j : Fin n) : S.g (swap i j) * S.g (swap i j) = 1 := by
  rw [← S.g_mul, swap_mul_self, S.g_one]

theorem T_sq (i j : Fin n) (h : i ≠ j) : S.T i j * S.T i j = S.τ i j * S.τ i j := by
  have e : S.T i j * S.T i j = S.τ i j * (S.g (swap i j) * S.T i j) := by
    conv_lhs => rw [T, mul_assoc]
    rfl
  rw [e, S.g_T, swap_apply_left, swap_apply_right, ← S.T_symm h, T,
    mul_assoc, S.g_sq_swap, mul_one]

/-- The Jucys-Murphy type element. -/
noncomputable def J (i : Fin n) : R := ∑ a, if a < i then S.T a i else 0

/-- The equivariant dot z_i = x_i - J_i. -/
noncomputable def z (i : Fin n) : R := S.x i - S.J i

theorem J_tok (i l : Fin n) (a : A) : S.J i * S.t l a = S.t l a * S.J i := by
  rw [J, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · exact S.T_tok h.ne l a
  · simp

theorem z_tok (i l : Fin n) (a : A) : S.z i * S.t l a = S.t l a * S.z i := by
  rw [z, sub_mul, mul_sub, S.J_tok, S.x_t]

theorem HJ (i : Fin n) : S.J i ∈ S.H 0 := by
  refine Submodule.sum_mem _ fun b _ => ?_
  split_ifs
  · exact S.HT _ _
  · exact Submodule.zero_mem _

theorem Hz (i : Fin n) : S.z i ∈ S.H 0 := Submodule.sub_mem _ (S.Hx i) (S.HJ i)

theorem g_J (π : Perm (Fin n)) (i : Fin n) :
    S.g π * S.J i = (∑ a, if π⁻¹ a < i then S.T a (π i) else 0) * S.g π := by
  rw [J, Finset.mul_sum, Finset.sum_mul]
  rw [← Equiv.sum_comp π (fun a => (if π⁻¹ a < i then S.T a (π i) else 0) * S.g π)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show π⁻¹ (π b) = b by simp]
  split_ifs
  · exact S.g_T _ _ _
  · simp

theorem z_adj (i j l : Fin n) (h : j.val = i.val + 1) :
    S.g (swap i j) * S.z l = S.z (swap i j l) * S.g (swap i j) := by
  have hne : i ≠ j := by rintro rfl; omega
  rw [z, mul_sub, S.g_J, swap_inv]
  by_cases hi : l = i
  · subst hi
    rw [swap_apply_left, S.left _ _ h, z, sub_mul, sub_sub]
    congr 1
    have e : S.J j = (∑ a, if swap l j a < l then S.T a j else 0) + S.T l j := by
      rw [J, ← Finset.sum_erase_add _ _ (Finset.mem_univ l),
        ← Finset.sum_erase_add _ (fun a => if swap l j a < l then S.T a j else 0) (Finset.mem_univ l)]
      rw [swap_apply_left, if_pos (Fin.lt_def.2 (by omega)), if_neg (fun h' => by rw [Fin.lt_def] at h'; omega),
        add_zero]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.ne_of_mem_erase ha
      by_cases haj : a = j
      · subst haj; simp
      rw [swap_apply_of_ne_of_ne ha' haj]
      congr 1
      have : a.val ≠ l.val := fun h' => ha' (Fin.ext h')
      rw [Fin.lt_def, Fin.lt_def]
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    rw [e, add_mul, add_comm]
    congr 1
    conv_rhs => rw [T, mul_assoc, S.g_sq_swap, mul_one, S.τ_symm hne]
    rfl
  by_cases hj : l = j
  · subst hj
    rw [swap_apply_right, S.right _ _ h, z, sub_mul, add_sub_assoc]
    rw [sub_eq_add_neg (S.x i * _)]
    congr 1
    have e : (∑ a, if swap i l a < l then S.T a i else 0) = S.J i + S.T l i := by
      rw [J, ← Finset.sum_erase_add _ _ (Finset.mem_univ l),
        ← Finset.sum_erase_add _ (fun a => if a < i then S.T a i else 0) (Finset.mem_univ l)]
      rw [swap_apply_right, if_pos (Fin.lt_def.2 (by omega)), if_neg (fun h' => by rw [Fin.lt_def] at h'; omega),
        add_zero]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.ne_of_mem_erase ha
      by_cases haj : a = i
      · subst haj; simp
      rw [swap_apply_of_ne_of_ne haj ha']
      congr 1
      have : a.val ≠ i.val := fun h' => haj (Fin.ext h')
      rw [Fin.lt_def, Fin.lt_def]
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    rw [e, add_mul]
    have e2 : S.T l i * S.g (swap i l) = ∑ b, S.t l (F.basis b) * S.t i (F.dual b) := by
      conv_lhs => rw [T, swap_comm l i, mul_assoc, S.g_sq_swap, mul_one]
      rfl
    rw [e2]; abel
  · rw [swap_apply_of_ne_of_ne hi hj, S.far _ _ _ h hi hj, z, sub_mul]
    congr 2
    rw [J]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have h1 : l.val ≠ i.val := fun h' => hi (Fin.ext h')
    have h2 : l.val ≠ j.val := fun h' => hj (Fin.ext h')
    by_cases hai : a = i
    · subst hai; rw [swap_apply_left, Fin.lt_def, Fin.lt_def]
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    by_cases haj : a = j
    · subst haj; rw [swap_apply_right, Fin.lt_def, Fin.lt_def]
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    rw [swap_apply_of_ne_of_ne hai haj]

end AW

theorem adj_induct {n : ℕ} (P : Perm (Fin n) → Prop) (h1 : P 1) (hm : ∀ π σ, P π → P σ → P (π * σ))
    (hs : ∀ i j : Fin n, j.val = i.val + 1 → P (swap i j)) (π : Perm (Fin n)) : P π := by
  rcases n with _ | n
  · rw [Subsingleton.elim π 1]; exact h1
  have h : π ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]; trivial
  induction h using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hs _ _ (by simp)
  | one => exact h1
  | mul x y _ _ hx hy => exact hm _ _ hx hy

namespace AW
variable {F : SymFrob k 𝒜 ι} {n : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F n R)

theorem g_z (π : Perm (Fin n)) : ∀ l, S.g π * S.z l = S.z (π l) * S.g π := by
  induction π using adj_induct with
  | h1 => intro l; simp [S.g_one]
  | hm π σ h1 h2 => intro l; rw [S.g_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc, Perm.mul_apply]
  | hs i j h => intro l; exact S.z_adj i j l h

theorem T_z {i j : Fin n} (h : i ≠ j) (l : Fin n) : S.T i j * S.z l = S.z (swap i j l) * S.T i j := by
  rw [T, mul_assoc, S.g_z, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [τ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, ← S.z_tok, ← mul_assoc, ← S.z_tok, mul_assoc]

theorem J_zero (i : Fin n) (hi : i.val = 0) : S.J i = 0 := by
  rw [J]
  refine Finset.sum_eq_zero fun a _ => if_neg fun h => ?_
  rw [Fin.lt_def] at h; omega

theorem zz {i j : Fin n} (h : i ≠ j) :
    S.z i * S.z j - S.z j * S.z i = (S.z j - S.z i) * S.T i j := by
  have hn : 1 < n := by
    by_contra hn
    apply h; apply Fin.ext; omega
  let o : Fin n := ⟨0, by omega⟩
  let e : Fin n := ⟨1, hn⟩
  have hoe : o ≠ e := by simp [o, e]
  have base : S.z o * S.z e - S.z e * S.z o = (S.z e - S.z o) * S.T o e := by
    have h0 : S.z o = S.x o := by rw [z, S.J_zero o rfl, sub_zero]
    have h1 : S.x e = S.z e + S.T o e := by
      rw [z]
      have : S.J e = S.T o e := by
        rw [J, Finset.sum_eq_single o]
        · rw [if_pos (by simp [o, e, Fin.lt_def])]
        · intro b _ hb
          apply if_neg
          intro hlt; rw [Fin.lt_def] at hlt; apply hb; apply Fin.ext; simp [o, e] at hlt ⊢; omega
        · simp
      rw [this]; abel
    have hx := S.x_comm o e
    rw [← h0, h1, mul_add, add_mul, S.T_z hoe, swap_apply_left] at hx
    rw [sub_mul]
    rw [sub_eq_sub_iff_add_eq_add, hx]; abel
  let π : Perm (Fin n) := swap o i * swap e (swap o i j)
  have p1 : π o = i := by
    simp only [π, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hoe, swap_apply_left]
    intro h'
    have := congrArg (swap o i) h'
    rw [swap_apply_left, swap_apply_self] at this
    exact h this
  have p2 : π e = j := by simp [π]
  have h2 : S.g π * (S.z o * S.z e - S.z e * S.z o) * S.g π⁻¹ =
      S.g π * ((S.z e - S.z o) * S.T o e) * S.g π⁻¹ := by rw [base]
  have inv : S.g π * S.g π⁻¹ = 1 := by rw [← S.g_mul, mul_inv_cancel, S.g_one]
  have l1 : ∀ a b, S.g π * (S.z a * S.z b) = S.z (π a) * S.z (π b) * S.g π := by
    intro a b; rw [← mul_assoc, S.g_z, mul_assoc, S.g_z, mul_assoc]
  have l2 : ∀ a, S.g π * (S.z a * S.T o e) = S.z (π a) * S.T (π o) (π e) * S.g π := by
    intro a; rw [← mul_assoc, S.g_z, mul_assoc, S.g_T, mul_assoc]
  rw [mul_sub, l1, l1, sub_mul (S.z e), mul_sub, l2, l2, ← sub_mul, ← sub_mul, mul_assoc, inv, mul_one,
    mul_assoc, inv, mul_one, p1, p2] at h2
  rw [h2, sub_mul]

/-- the sum of the dots -/
noncomputable def P : R := ∑ i, S.x i
/-- the sum of the squares of the dots -/
noncomputable def p2 : R := ∑ i, S.x i * S.x i

theorem sum_adj (i j : Fin n) (h : i ≠ j) (f f' : Fin n → R)
    (hf : ∀ l, l ≠ i → l ≠ j → f l = f' l) (hij : f i + f j = f' i + f' j) :
    ∑ l, f l = ∑ l, f' l := by
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), ← Finset.sum_erase_add _ f' (Finset.mem_univ i)]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ f hj, ← Finset.sum_erase_add _ f' hj]
  have : ∑ x ∈ (Finset.univ.erase i).erase j, f x = ∑ x ∈ (Finset.univ.erase i).erase j, f' x := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hl
    exact hf l hl.2.1 hl.1
  rw [this, add_assoc, add_assoc, add_comm (f j), hij, add_comm (f' i)]

theorem g_P (π : Perm (Fin n)) : S.g π * S.P = S.P * S.g π := by
  induction π using adj_induct with
  | h1 => simp [S.g_one]
  | hm π σ h1 h2 => rw [S.g_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  | hs i j h =>
    have hne : i ≠ j := by rintro rfl; omega
    rw [P, Finset.mul_sum, Finset.sum_mul]
    refine sum_adj i j hne _ _ (fun l h1 h2 => S.far _ _ _ h h1 h2) ?_
    rw [S.left _ _ h, S.right _ _ h]; abel

theorem g_p2 (π : Perm (Fin n)) : S.g π * S.p2 = S.p2 * S.g π := by
  induction π using adj_induct with
  | h1 => simp [S.g_one]
  | hm π σ h1 h2 => rw [S.g_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  | hs i j h =>
    have hne : i ≠ j := by rintro rfl; omega
    rw [p2, Finset.mul_sum, Finset.sum_mul]
    refine sum_adj i j hne _ _ (fun l h1 h2 => ?_) ?_
    · rw [← mul_assoc, S.far _ _ _ h h1 h2, mul_assoc, S.far _ _ _ h h1 h2, mul_assoc]
    · have hl := S.left _ _ h
      have hr := S.right _ _ h
      have e1 := S.x_τ i j i
      have e2 := S.x_τ j j i
      rw [τ] at e1 e2
      rw [← mul_assoc, ← mul_assoc, hl, hr, sub_mul, add_mul, mul_assoc, mul_assoc, hl, hr, mul_sub,
        mul_add, ← e1, ← e2, mul_assoc, mul_assoc]
      abel

theorem P_tok (l : Fin n) (a : A) : S.P * S.t l a = S.t l a * S.P := by
  rw [P, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => S.x_t i l a
theorem p2_tok (l : Fin n) (a : A) : S.p2 * S.t l a = S.t l a * S.p2 := by
  rw [p2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, S.x_t, ← mul_assoc, S.x_t, mul_assoc]
theorem P_x (l : Fin n) : S.P * S.x l = S.x l * S.P := by
  rw [P, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => S.x_comm i l
theorem p2_x (l : Fin n) : S.p2 * S.x l = S.x l * S.p2 := by
  rw [p2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, S.x_comm, ← mul_assoc, S.x_comm, mul_assoc]
theorem HP : S.P ∈ S.H 0 := Submodule.sum_mem _ fun i _ => S.Hx i
theorem Hp2 : S.p2 ∈ S.H 0 := Submodule.sum_mem _ fun i _ => S.Hmul0 (S.Hx i) (S.Hx i)

end AW
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

theorem pow_iter {α : Type*} (π : Perm α) (Q : α → Prop) (h : ∀ i, Q i → Q (π i)) {i j : α}
    [Finite α] (hs : π.SameCycle i j) (hi : Q i) : Q j := by
  obtain ⟨m, _, _, rfl⟩ := hs.exists_pow_eq''
  have : ∀ m : ℕ, Q ((π ^ m) i) := by
    intro m
    induction m with
    | zero => simpa using hi
    | succ m ih => rw [pow_succ', Perm.mul_apply]; exact h _ ih
  exact this m

theorem same_apply {α : Type*} (π : Perm α) (i : α) : π.SameCycle i (π i) := ⟨1, by simp⟩

theorem split_aux {α : Type*} [DecidableEq α] (σ : Perm α) {i j : α} (h : ¬ σ.SameCycle i j) :
    ∀ m : ℕ, ∀ l, (σ ^ (m + 1)) l = i → (swap i j * σ).SameCycle l j := by
  intro m
  have hone : ∀ l, σ l = i → (swap i j * σ).SameCycle l j := by
    intro l hl
    have := same_apply (swap i j * σ) l
    rwa [Perm.mul_apply, hl, swap_apply_left] at this
  induction m with
  | zero => intro l hl; exact hone l (by simpa using hl)
  | succ m ih =>
    intro l hl
    by_cases h1 : σ l = i
    · exact hone l h1
    have h2 : (σ ^ (m + 1)) (σ l) = i := by rw [← Perm.mul_apply, ← pow_succ]; exact hl
    have h3 : σ l ≠ j := by
      intro hj
      apply h
      rw [hj] at h2
      exact Perm.SameCycle.symm ⟨(m + 1 : ℕ), by rw [zpow_natCast]; exact h2⟩
    have := same_apply (swap i j * σ) l
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h3] at this
    exact this.trans (ih _ h2)

theorem split_same {α : Type*} [DecidableEq α] [Finite α] (σ : Perm α) {i j : α}
    (h : ¬ σ.SameCycle i j) {l : α} (hl : σ.SameCycle l i) : (swap i j * σ).SameCycle l j := by
  obtain ⟨m, hm, _, h1⟩ := hl.exists_pow_eq''
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact split_aux σ h m l h1

theorem split_full {α : Type*} [DecidableEq α] [Finite α] (σ : Perm α) {i j : α}
    (h : ¬ σ.SameCycle i j) (hall : ∀ l, σ.SameCycle l i ∨ σ.SameCycle l j) (l : α) :
    (swap i j * σ).SameCycle l j := by
  rcases hall l with h1 | h1
  · exact split_same σ h h1
  · have h2 := split_same σ (fun h' => h h'.symm) h1
    rw [swap_comm] at h2
    exact h2.trans (split_same σ h (Perm.SameCycle.refl _ _))

theorem rot_same {n : ℕ} (i j : Fin n) : (finRotate n).SameCycle i j := by
  rcases n with _ | _ | n
  · exact i.elim0
  · rw [show i = j from Fin.ext (by omega)]
  · apply isCycle_finRotate.sameCycle <;>
    · rw [← Perm.mem_support, support_finRotate]; exact Finset.mem_univ _

theorem full_conj {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) (h : ∀ i j, π.SameCycle i j) :
    ∃ c, c * π * c⁻¹ = finRotate n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hmv : ∀ i, π i ≠ i := by
    intro i hi
    have : ∀ j, j = i := by
      intro j
      refine pow_iter π (fun x => x = i) (fun x hx => by rw [hx, hi]) (h i j) rfl
    have h0 := this 0
    have h1 := this 1
    rw [← h0] at h1
    simp at h1
  have hc : π.IsCycle := ⟨0, hmv 0, fun y _ => h 0 y⟩
  have hs : π.support = Finset.univ := by
    ext i; simp [Perm.mem_support, hmv i]
  have := hc.isConj isCycle_finRotate (by rw [hs, support_finRotate])
  exact isConj_iff.1 this

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace AW
variable {F : SymFrob k 𝒜 ι} {n : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F n R)
  {V : Type*} [AddCommGroup V] [Module k V] (φ : R →ₗ[k] V)

/-- supertraces -/
def IsTr : Prop := ∀ p q u v, u ∈ S.H p → v ∈ S.H q → φ (u * v) = sgn k p q • φ (v * u)

variable {φ} (hφ : S.IsTr φ)
include hφ

theorem tr0 {q : ZMod 2} {u v : R} (hu : u ∈ S.H 0) (hv : v ∈ S.H q) : φ (u * v) = φ (v * u) := by
  rw [hφ _ _ _ _ hu hv, sgn_zero_left, one_smul]
theorem tr0' {q : ZMod 2} {u v : R} (hu : u ∈ S.H q) (hv : v ∈ S.H 0) : φ (u * v) = φ (v * u) :=
  (S.tr0 hφ hv hu).symm

theorem move1 {w : R} (hw : w ∈ S.H 0) (hwt : ∀ i a, w * S.t i a = S.t i a * w) {p : ZMod 2} {c : A}
    (hc : c ∈ 𝒜 p) (π : Perm (Fin n)) {i j : Fin n} (h : π.SameCycle i j) :
    φ (w * S.t i c * S.g π) = φ (w * S.t j c * S.g π) := by
  refine pow_iter π (fun j => φ (w * S.t i c * S.g π) = φ (w * S.t j c * S.g π)) ?_ h rfl
  intro l hl
  rw [hl, hwt, mul_assoc, S.tr0' hφ (S.Ht _ _ _ hc) (S.Hmul0 hw (S.Hg _)), mul_assoc, S.g_t, mul_assoc]

theorem move2 {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (π : Perm (Fin n)) {i : Fin n} :
    ∀ m : ℕ, ∀ j, i ≠ j → (π ^ (m + 1)) j = i →
      φ (S.t i a * S.t j b * S.g π) = φ (S.t i (a * b) * S.g π) := by
  have step : ∀ j, i ≠ j → φ (S.t i a * S.t j b * S.g π) = φ (S.t i a * S.t (π j) b * S.g π) := by
    intro j hij
    rw [S.t_comm i j hij _ _ _ _ ha hb, smul_mul_assoc, map_smul, mul_assoc,
      hφ _ _ _ _ (S.Ht j _ _ hb) (S.Hmul1 (S.Ht i _ _ ha) (S.Hg π)), smul_smul, sgn_comm k p q, sgn_sq,
      one_smul, mul_assoc, S.g_t, mul_assoc]
  intro m
  induction m with
  | zero => intro j hij hj; rw [step j hij, show π j = i by simpa using hj, S.t_mul]
  | succ m ih =>
    intro j hij hj
    rw [step j hij]
    by_cases h : i = π j
    · rw [← h, S.t_mul]
    · exact ih _ h (by rw [← Perm.mul_apply, ← pow_succ]; exact hj)

theorem collect {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (π : Perm (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (h : π.SameCycle j i) :
    φ (S.t i a * S.t j b * S.g π) = φ (S.t i (a * b) * S.g π) := by
  obtain ⟨m, hm, _, h1⟩ := h.exists_pow_eq''
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact S.move2 hφ ha hb π m j hij h1

theorem canon {p : ZMod 2} {c : A} (hc : c ∈ 𝒜 p) (hn : 2 ≤ n) (π : Perm (Fin n))
    (h : ∀ i j, π.SameCycle i j) (i : Fin n) :
    φ (S.t i c * S.g π) = φ (S.t ⟨0, by omega⟩ c * S.g (finRotate n)) := by
  obtain ⟨w, hw⟩ := full_conj hn π h
  have e1 : S.t i c * S.g π = S.g w⁻¹ * (S.t (w i) c * S.g (w * π)) := by
    rw [S.g_mul, ← mul_assoc (S.t _ _), ← S.g_t, ← mul_assoc, ← mul_assoc, ← S.g_mul, inv_mul_cancel,
      S.g_one, one_mul]
  rw [e1, S.tr0 hφ (S.Hg _) (S.Hmul1 (S.Ht _ _ _ hc) (S.Hg _)), mul_assoc, ← S.g_mul, hw]
  have := S.move1 hφ S.Hone (fun i a => by simp) hc (finRotate n) (rot_same (w i) ⟨0, by omega⟩)
  simpa using this

/-- merging two cycles by a teleporter-transposition -/
theorem merge {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (σ : Perm (Fin n)) {i j : Fin n}
    (h : ¬ σ.SameCycle i j) (hall : ∀ l, σ.SameCycle l i ∨ σ.SameCycle l j) :
    φ (S.T i j * (S.t i a * S.t j b) * S.g σ) =
      φ (S.t ⟨0, i.pos⟩ (diamond F q a b) * S.g (finRotate n)) := by
  have hij : i ≠ j := by rintro rfl; exact h (Perm.SameCycle.refl _ _)
  have hn : 2 ≤ n := by
    by_contra hn; apply hij; apply Fin.ext; omega
  have hfull : ∀ x y, (swap i j * σ).SameCycle x y := fun x y =>
    (split_full σ h hall x).trans (split_full σ h hall y).symm
  rw [← S.canon hφ (diamond_mem F ha hb) hn _ hfull i]
  have e : S.T i j * (S.t i a * S.t j b) * S.g σ =
      ∑ c, sgn k q (F.par c) • (S.t i (a * F.basis c) * S.t j (b * F.dual c) * S.g (swap i j * σ)) := by
    rw [← mul_assoc, S.T_tok hij, mul_assoc (S.t i a), S.T_tok hij, T, τ, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S.g_mul, S.t_mul, S.t_mul]
    have := S.t_comm j i hij.symm _ _ _ _ hb (F.basis_mem c)
    calc _ = S.t i a * (S.t j b * S.t i (F.basis c)) * S.t j (F.dual c) * S.g (swap i j) * S.g σ := by
          simp only [mul_assoc]
      _ = _ := by
          rw [this]; simp only [mul_assoc, mul_smul_comm, smul_mul_assoc]
  rw [e, map_sum, diamond, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_smul, smul_mul_assoc, map_smul,
    S.collect hφ (SetLike.mul_mem_graded ha (F.basis_mem c)) (SetLike.mul_mem_graded hb (dual_mem F c)) _
      hij (hfull j i)]
  simp only [mul_assoc]

end AW

section via
variable {l N : ℕ} (e : Fin l ↪ Fin N)

theorem via_mul (π σ : Perm (Fin l)) : (π * σ).viaEmbedding e = π.viaEmbedding e * σ.viaEmbedding e := by
  rw [← Perm.viaEmbeddingHom_apply, map_mul]; rfl
theorem via_one : (1 : Perm (Fin l)).viaEmbedding e = 1 := by
  rw [← Perm.viaEmbeddingHom_apply, map_one]
theorem via_swap (i j : Fin l) : (swap i j).viaEmbedding e = swap (e i) (e j) := by
  ext y
  congr 1
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [Perm.viaEmbedding_apply]
    by_cases h1 : x = i
    · subst h1; simp
    by_cases h2 : x = j
    · subst h2; simp
    rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne (e.injective.ne h1) (e.injective.ne h2)]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hy, swap_apply_of_ne_of_ne]
    · rintro rfl; exact hy ⟨_, rfl⟩
    · rintro rfl; exact hy ⟨_, rfl⟩
theorem via_conj (w : Perm (Fin N)) (π : Perm (Fin l)) (e' : Fin l ↪ Fin N) (h : ∀ i, w (e i) = e' i) :
    w * π.viaEmbedding e = π.viaEmbedding e' * w := by
  ext y
  congr 1
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [Perm.viaEmbedding_apply, h, h, Perm.viaEmbedding_apply]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hy, Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨x, hx⟩
    apply hy
    exact ⟨x, w.injective (by rw [h, hx])⟩
end via

namespace AW
variable {F : SymFrob k 𝒜 ι} {N l : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F N R)

/-- the substructure carried by a block of strands, with homogeneous elements supercommuting
with Z -/
noncomputable def block (e : Fin l ↪ Fin N) (he : ∀ i j : Fin l, j.val = i.val + 1 → (e j).val = (e i).val + 1)
    (Z : R) (zp : ZMod 2) (hx : ∀ i, S.x (e i) * Z = Z * S.x (e i))
    (hg : ∀ π : Perm (Fin l), S.g (π.viaEmbedding e) * Z = Z * S.g (π.viaEmbedding e))
    (ht : ∀ i p a, a ∈ 𝒜 p → S.t (e i) a * Z = sgn k p zp • (Z * S.t (e i) a)) : AW F l R where
  x i := S.x (e i)
  g π := S.g (π.viaEmbedding e)
  t i := S.t (e i)
  H p :=
    { carrier := {u | u ∈ S.H p ∧ u * Z = sgn k p zp • (Z * u)}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨Submodule.add_mem _ ha hb, by rw [add_mul, ha', hb', mul_add, smul_add]⟩
      zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        exact ⟨Submodule.smul_mem _ _ ha, by rw [smul_mul_assoc, ha', mul_smul_comm, smul_comm]⟩ }
  g_one := by rw [via_one, S.g_one]
  g_mul π σ := by rw [via_mul, S.g_mul]
  t_one i := S.t_one _
  t_mul i := S.t_mul _
  t_comm i j h := S.t_comm _ _ (e.injective.ne h)
  x_comm i j := S.x_comm _ _
  x_t i j := S.x_t _ _
  g_t π i a := by rw [S.g_t, Perm.viaEmbedding_apply]
  far i j m h h1 h2 := by
    rw [via_swap]; exact S.far _ _ _ (he i j h) (e.injective.ne h1) (e.injective.ne h2)
  left i j h := by rw [via_swap]; exact S.left _ _ (he i j h)
  right i j h := by rw [via_swap]; exact S.right _ _ (he i j h)
  Hx i := ⟨S.Hx _, by rw [hx, sgn_zero_left, one_smul]⟩
  Hg π := ⟨S.Hg _, by rw [hg, sgn_zero_left, one_smul]⟩
  Ht i p a ha := ⟨S.Ht _ _ _ ha, ht _ _ _ ha⟩
  Hmul := by
    rintro p q u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨S.Hmul _ _ _ _ hu hv, ?_⟩
    rw [mul_assoc, hv', mul_smul_comm, ← mul_assoc, hu', smul_mul_assoc, smul_smul, sgn_add_left,
      mul_assoc, mul_comm (sgn k p zp)]

theorem block_tr {V : Type*} [AddCommGroup V] [Module k V] {φ : R →ₗ[k] V} (hφ : S.IsTr φ)
    (e : Fin l ↪ Fin N) (he) (Z : R) (zp : ZMod 2) (hx) (hg) (ht) (hZ : Z ∈ S.H zp) :
    (S.block e he Z zp hx hg ht).IsTr (φ.comp (LinearMap.mulRight k Z)) := by
  rintro p q u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  have h1 : Z * u = sgn k p zp • (u * Z) := by rw [hu', smul_smul, sgn_sq, one_smul]
  rw [mul_assoc, hφ _ _ _ _ hu (S.Hmul _ _ _ _ hv hZ), mul_assoc, h1, mul_smul_comm, map_smul, smul_smul,
    sgn_add_right, mul_assoc, mul_assoc, sgn_sq, mul_one]
end AW
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

/-! Sums over Fin (N+1) -/
section sums
variable {k : Type*} [Field k] {N : ℕ}

/-- sum over nonzero residues -/
def S0 (h : Fin (N + 1) → k) : k := ∑ d, if d = 0 then 0 else h d

theorem S0_neg (h : Fin (N + 1) → k) : S0 (fun d => h (-d)) = S0 h := by
  rw [S0, S0, ← Equiv.sum_comp (Equiv.neg (Fin (N + 1)))]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp

theorem S0_add (h h' : Fin (N + 1) → k) : S0 (fun d => h d + h' d) = S0 h + S0 h' := by
  simp only [S0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem S0_mul (c : k) (h : Fin (N + 1) → k) : S0 (fun d => c * h d) = c * S0 h := by
  simp only [S0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem S0_congr {h h' : Fin (N + 1) → k} (e : ∀ d, d ≠ 0 → h d = h' d) : S0 h = S0 h' := by
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · rfl
  · exact e d hd

theorem sum_diff (h : Fin (N + 1) → k) :
    ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if j = i then 0 else h (j - i)) = (N + 1 : k) * S0 h := by
  have : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), (if j = i then 0 else h (j - i)) = S0 h := by
    intro i
    have e := Equiv.sum_comp (Equiv.subRight i) (fun d => if d = 0 then 0 else h d)
    rw [S0, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sub_eq_zero]
  simp [this]

theorem sum_lt (h : Fin (N + 1) → k) :
    ∑ i : Fin (N + 1), ∑ a : Fin (N + 1), (if a < i then h (a - i) + h (i - a) else 0) =
      (N + 1 : k) * S0 h := by
  have e1 : ∀ i a : Fin (N + 1), (if a < i then h (a - i) + h (i - a) else 0) =
      (if a < i then h (a - i) else 0) + (if a < i then h (i - a) else 0) := by
    intro i a; split_ifs <;> simp
  simp only [e1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i a : Fin (N + 1) => if a < i then h (i - a) else 0),
    ← Finset.sum_add_distrib, ← sum_diff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases lt_trichotomy a i with h1 | h1 | h1
  · rw [if_pos h1, if_neg h1.not_gt, if_neg h1.ne, add_zero]
  · subst h1; simp
  · rw [if_pos h1, if_neg h1.not_gt, if_neg h1.ne', zero_add]

theorem neg_val {d : Fin (N + 1)} (hd : d ≠ 0) : (-d).val = N + 1 - d.val := by
  have h1 : d.val ≠ 0 := fun h => hd (Fin.ext h)
  rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]

theorem neg_val_k {d : Fin (N + 1)} (hd : d ≠ 0) : ((-d).val : k) = (N + 1 : k) - (d.val : k) := by
  rw [neg_val hd, Nat.cast_sub (by omega)]; push_cast; ring

theorem tele (G δ : ℕ → k) (h : ∀ m, G (m + 1) = G m + δ m) (M : ℕ) :
    G (M + 1) = G 0 + ∑ m ∈ Finset.range (M + 1), δ m ∧
    ∑ m ∈ Finset.range (M + 1), G m = (M + 1) * G 0 + ∑ m ∈ Finset.range (M + 1), ((M : k) - m) * δ m := by
  induction M with
  | zero => simp [h]
  | succ M ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [h, h1, Finset.sum_range_succ _ (M + 1), add_assoc], ?_⟩
    rw [Finset.sum_range_succ, h2, h1, Finset.sum_range_succ _ (M + 1)]
    have : ∑ m ∈ Finset.range (M + 1), (((M + 1 : ℕ) : k) - m) * δ m =
        ∑ m ∈ Finset.range (M + 1), ((M : k) - m) * δ m + ∑ m ∈ Finset.range (M + 1), δ m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; ring
    rw [this]; push_cast; ring

/-- summation for G with G(d+1) = G(d) + α(d) - α(-d) -/
theorem sum_G (G α : Fin (N + 1) → k) (h0 : G (0 + 1) = G 0)
    (h : ∀ d, d ≠ 0 → G (d + 1) = G d + (α d - α (-d))) :
    ∑ d, G d = (N + 1) * G 0 + (N + 1) * S0 α - 2 * S0 (fun d => (d.val : k) * α d) := by
  let δ : Fin (N + 1) → k := fun d => if d = 0 then 0 else α d - α (-d)
  have hδ : ∀ d, G (d + 1) = G d + δ d := by
    intro d
    by_cases hd : d = 0
    · subst hd; simpa [δ] using h0
    · simp only [δ, if_neg hd]; exact h d hd
  have key := (tele (fun m => G (Fin.ofNat (N + 1) m)) (fun m => δ (Fin.ofNat (N + 1) m)) (by
    intro m
    rw [← hδ]
    congr 1
    apply Fin.ext
    simp [Fin.val_add]) N).2
  have conv : ∀ f : Fin (N + 1) → k, ∑ m ∈ Finset.range (N + 1), f (Fin.ofNat (N + 1) m) = ∑ d, f d := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range (fun m => f (Fin.ofNat (N + 1) m))]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    apply Fin.ext
    simp [Nat.mod_eq_of_lt d.2]
  rw [conv] at key
  rw [key]
  have e0 : (Fin.ofNat (N + 1) 0) = 0 := rfl
  have e1 : ∑ m ∈ Finset.range (N + 1), ((N : k) - m) * δ (Fin.ofNat (N + 1) m) =
      ∑ d : Fin (N + 1), ((N : k) - d.val) * δ d := by
    rw [← conv]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    simp [Nat.mod_eq_of_lt hm]
  have e2 : ∑ d : Fin (N + 1), ((N : k) - d.val) * δ d =
      S0 (fun d => ((N : k) - d.val) * α d) - S0 (fun d => ((d.val : k) - 1) * α d) := by
    rw [← S0_neg (fun d => ((d.val : k) - 1) * α d), S0, S0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d = 0
    · simp [hd, δ]
    · simp only [δ, if_neg hd, neg_val_k hd]; ring
  have e3 : S0 (fun d => ((N : k) - d.val) * α d) - S0 (fun d => ((d.val : k) - 1) * α d) =
      (N + 1) * S0 α - 2 * S0 (fun d => (d.val : k) * α d) := by
    rw [← S0_mul, ← S0_mul, S0, S0, S0, S0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · simp
    · ring
  rw [e1, e2, e3, e0]; ring

theorem sub_val_le {l d : Fin (N + 1)} (h : l ≤ d) : (d - l).val = d.val - l.val := by
  rw [Fin.sub_val_of_le h]

theorem sub_val_lt {l d : Fin (N + 1)} (h : l < d) : (l - d).val = N + 1 - d.val + l.val := by
  rw [Fin.lt_def] at h
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]

/-- cyclic reindexing of 0 < l < d -/
theorem cyc_reindex (f : Fin (N + 1) → Fin (N + 1) → k) :
    ∑ q ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter (fun q => 0 < q.1 ∧ q.1 < q.2), f q.1 q.2 =
    ∑ q ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter (fun q => 0 < q.1 ∧ q.1 < q.2),
      f (q.2 - q.1) (-q.1) := by
  symm
  refine Finset.sum_nbij' (fun q => (q.2 - q.1, -q.1)) (fun q => (-q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, d⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have hl : l ≠ 0 := h1.ne'
    rw [Fin.lt_def, Fin.lt_def, neg_val hl, sub_val_le h2.le]
    rw [Fin.lt_def] at h1 h2
    have := d.2
    simp only [Fin.val_zero] at h1 ⊢
    omega
  · rintro ⟨l, d⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have hd : d ≠ 0 := (h1.trans h2).ne'
    rw [Fin.lt_def, Fin.lt_def, neg_val hd, sub_val_lt h2]
    rw [Fin.lt_def] at h1 h2
    have := d.2
    simp only [Fin.val_zero] at h1 ⊢
    omega
  · rintro ⟨l, d⟩ _; simp
  · rintro ⟨l, d⟩ _; simp
  · rintro ⟨l, d⟩ _; simp

theorem cyc_zero (M : Fin (N + 1) → Fin (N + 1) → k)
    (hM : ∀ l d, 0 < l → l < d → M l d = M (d - l) (-l)) [CharZero k] :
    ∑ q ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter (fun q => 0 < q.1 ∧ q.1 < q.2),
      (2 * (N + 1 : k) - 3 * (q.2.val : k)) * M q.1 q.2 = 0 := by
  set D := (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter (fun q => 0 < q.1 ∧ q.1 < q.2)
  have r1 : ∀ w : Fin (N + 1) → Fin (N + 1) → k, ∑ q ∈ D, w q.1 q.2 * M q.1 q.2 =
      ∑ q ∈ D, w (q.2 - q.1) (-q.1) * M q.1 q.2 := by
    intro w
    rw [cyc_reindex (fun l d => w l d * M l d)]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [← hM _ _ hq.1 hq.2]
  have a1 := r1 (fun _ d => (d.val : k))
  have a2 := r1 (fun l _ => ((-l).val : k))
  have a3 : ∑ q ∈ D, (q.2.val : k) * M q.1 q.2 + ∑ q ∈ D, (((-q.1 : Fin (N + 1))).val : k) * M q.1 q.2 +
      ∑ q ∈ D, (((-(q.2 - q.1) : Fin (N + 1))).val : k) * M q.1 q.2 =
      ∑ q ∈ D, (2 * (N + 1 : k)) * M q.1 q.2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨h1, h2⟩ := hq
    rw [neg_val_k h1.ne', neg_sub, sub_val_lt h2, Nat.cast_add, Nat.cast_sub q.2.2.le]
    push_cast; ring
  have a4 : ∑ q ∈ D, (2 * (N + 1 : k) - 3 * (q.2.val : k)) * M q.1 q.2 =
      ∑ q ∈ D, (2 * (N + 1 : k)) * M q.1 q.2 - 3 * ∑ q ∈ D, (q.2.val : k) * M q.1 q.2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [a4, ← a3, ← a2, ← a1]; ring

theorem poly_sum (n : k) [CharZero k] (M : ℕ) : ∑ m ∈ Finset.range (M + 1), (if m = 0 then 0 else (n - m) * (2 * n - 3 * m)) =
    2 * n ^ 2 * M - 5 * n * M * (M + 1) / 2 + M * (M + 1) * (2 * M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, if_neg (by omega)]
    push_cast; ring

theorem count_ge (d : Fin (N + 1)) : ((Finset.univ.filter (fun l : Fin (N + 1) => d ≤ l)).card : k) =
    (N + 1 : k) - d.val := by
  have : (Finset.univ.filter (fun l : Fin (N + 1) => d ≤ l)) = Finset.Ici d := by ext; simp
  rw [this, Fin.card_Ici, Nat.cast_sub d.2.le]; push_cast; ring

/-- the final count -/
theorem final_count [CharZero k] (M : Fin (N + 1) → Fin (N + 1) → k) (K : k)
    (hM : ∀ l d, 0 < l → l < d → M l d = M (d - l) (-l))
    (hK : ∀ l d, d ≠ 0 → d ≤ l → M l d = K) (β : Fin (N + 1) → k)
    (hβ : ∀ d, d ≠ 0 → β d = ∑ l, if l = 0 then 0 else M l d) :
    2 * (N + 1 : k) * S0 β - 3 * S0 (fun d => (d.val : k) * β d) = (N + 1) * N ^ 2 / 2 * K := by
  have e1 : 2 * (N + 1 : k) * S0 β - 3 * S0 (fun d => (d.val : k) * β d) =
      ∑ d : Fin (N + 1), ∑ l : Fin (N + 1),
        ((if 0 < l ∧ l < d then (2 * (N + 1 : k) - 3 * (d.val : k)) * M l d else 0) +
         (if d ≠ 0 ∧ d ≤ l then (2 * (N + 1 : k) - 3 * (d.val : k)) * K else 0)) := by
    rw [← S0_mul, ← S0_mul, S0, S0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d = 0
    · subst hd
      simp
    · rw [if_neg hd, if_neg hd, hβ d hd]
      have : 2 * (N + 1 : k) * (∑ l, if l = 0 then 0 else M l d) -
          3 * ((d.val : k) * ∑ l, if l = 0 then 0 else M l d) =
          (2 * (N + 1 : k) - 3 * (d.val : k)) * ∑ l, if l = 0 then 0 else M l d := by ring
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = 0
      · subst hl
        have : ¬ (d ≤ 0) := fun h => hd (le_antisymm h (Fin.zero_le _))
        simp [this]
      · have hl0 : 0 < l := Fin.pos_of_ne_zero hl
        by_cases hld : l < d
        · rw [if_neg hl, if_pos ⟨hl0, hld⟩, if_neg (fun h => absurd h.2 (not_le.2 hld)), add_zero]
        · rw [if_neg hl, if_neg (fun h => hld h.2), if_pos ⟨hd, not_lt.1 hld⟩, hK l d hd (not_lt.1 hld), zero_add]
  rw [e1]
  simp only [Finset.sum_add_distrib]
  have e2 : ∑ d : Fin (N + 1), ∑ l : Fin (N + 1),
      (if 0 < l ∧ l < d then (2 * (N + 1 : k) - 3 * (d.val : k)) * M l d else 0) = 0 := by
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
    exact cyc_zero M hM
  have e3 : ∑ d : Fin (N + 1), ∑ l : Fin (N + 1),
      (if d ≠ 0 ∧ d ≤ l then (2 * (N + 1 : k) - 3 * (d.val : k)) * K else 0) =
      (N + 1) * N ^ 2 / 2 * K := by
    have : ∀ d : Fin (N + 1), ∑ l : Fin (N + 1),
        (if d ≠ 0 ∧ d ≤ l then (2 * (N + 1 : k) - 3 * (d.val : k)) * K else 0) =
        (if d.val = 0 then 0 else ((N + 1 : k) - d.val) * (2 * (N + 1 : k) - 3 * (d.val : k))) * K := by
      intro d
      by_cases hd : d = 0
      · subst hd; simp
      · have hd' : d.val ≠ 0 := fun h => hd (Fin.ext h)
        rw [if_neg hd']
        simp only [ne_eq, hd, not_false_eq_true, true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count_ge]; ring
    simp only [this]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range
      (fun m => if m = 0 then 0 else ((N + 1 : k) - m) * (2 * (N + 1 : k) - 3 * (m : k))), poly_sum]
    ring
  rw [e2, e3, zero_add]

theorem sum_ite_val (d : Fin (N + 1)) (a b : k) :
    ∑ l : Fin (N + 1), (if l.val < d.val then a else b) = d.val * a + ((N + 1 : k) - d.val) * b := by
  have h1 := count_ge (k := k) d
  have h2 : ((Finset.univ.filter (fun l : Fin (N + 1) => l.val < d.val)).card : k) = d.val := by
    have : (Finset.univ.filter (fun l : Fin (N + 1) => l.val < d.val)) = Finset.Iio d := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [this, Fin.card_Iio]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h2]
  congr 2
  rw [← h1]
  congr 2
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_lt]
end sums
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rot_pow {N : ℕ} (i : Fin (N + 1)) (m : ℕ) : ((finRotate (N + 1)) ^ m) i = i + Fin.ofNat (N + 1) m := by
  induction m with
  | zero => apply Fin.ext; simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add]

theorem rot_pow' {N : ℕ} (i s : Fin (N + 1)) : ((finRotate (N + 1)) ^ s.val) i = i + s := by
  rw [rot_pow]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt s.2]

/-- facts on the permutation (0 d) ρ -/
theorem cut_apply {N : ℕ} {d : Fin (N + 1)} (m : Fin (N + 1)) (h1 : m.val + 1 < N + 1) (h2 : m.val + 1 ≠ d.val) :
    (swap 0 d * finRotate (N + 1)) m = ⟨m.val + 1, h1⟩ := by
  have e : m + 1 = ⟨m.val + 1, h1⟩ := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' h1]
  rw [Perm.mul_apply, finRotate_apply, e, swap_apply_of_ne_of_ne]
  · intro h; have := congrArg Fin.val h; simp at this
  · intro h; exact h2 (congrArg Fin.val h)

theorem cut_lo {N : ℕ} {d : Fin (N + 1)} (hd : d ≠ 0) : ∀ m : ℕ, ∀ h : m < N + 1, m < d.val →
    (swap 0 d * finRotate (N + 1)).SameCycle 0 ⟨m, h⟩ := by
  intro m
  induction m with
  | zero => intro h _; exact Perm.SameCycle.refl _ _
  | succ m ih =>
    intro h hm
    have h1 := ih (by omega) (by omega)
    have h2 := same_apply (swap 0 d * finRotate (N + 1)) ⟨m, by omega⟩
    rw [cut_apply _ h (by simp; omega)] at h2
    exact h1.trans h2

theorem cut_hi {N : ℕ} {d : Fin (N + 1)} : ∀ m : ℕ, ∀ h : d.val + m < N + 1,
    (swap 0 d * finRotate (N + 1)).SameCycle d ⟨d.val + m, h⟩ := by
  intro m
  induction m with
  | zero => intro h; exact Perm.SameCycle.refl _ _
  | succ m ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := same_apply (swap 0 d * finRotate (N + 1)) ⟨d.val + m, by omega⟩
    rw [cut_apply _ (by simp; omega) (by simp; omega)] at h2
    exact h1.trans h2

theorem cut_not {N : ℕ} {d : Fin (N + 1)} (hd : d ≠ 0) {l : Fin (N + 1)} (hl : d ≤ l) :
    ¬ (swap 0 d * finRotate (N + 1)).SameCycle 0 l := by
  intro h
  have hd0 : d.val ≠ 0 := fun h => hd (Fin.ext h)
  have h00 : (0 : Fin (N + 1)).val = 0 := rfl
  have := pow_iter _ (fun m => m.val < d.val) ?_ h (by show (0 : Fin (N + 1)).val < d.val; omega)
  · rw [Fin.le_def] at hl; omega
  · intro m hm
    have hdl := d.2
    by_cases h1 : m.val + 1 = d.val
    · have e : m + 1 = d := by
        apply Fin.ext; rw [Fin.val_add_one_of_lt' (by omega), h1]
      rw [Perm.mul_apply, finRotate_apply, e, swap_apply_right]; show (0 : Fin (N + 1)).val < d.val; omega
    · rw [cut_apply m (by omega) h1]; show m.val + 1 < d.val; omega

theorem cut_all {N : ℕ} {d : Fin (N + 1)} (hd : d ≠ 0) {l : Fin (N + 1)} (hl : d ≤ l) (m : Fin (N + 1)) :
    (swap 0 d * finRotate (N + 1)).SameCycle m 0 ∨ (swap 0 d * finRotate (N + 1)).SameCycle m l := by
  have hi : ∀ x : Fin (N + 1), d ≤ x → (swap 0 d * finRotate (N + 1)).SameCycle d x := by
    intro x hx
    rw [Fin.le_def] at hx
    have := cut_hi (d := d) (x.val - d.val) (by omega)
    have e : (⟨d.val + (x.val - d.val), by omega⟩ : Fin (N + 1)) = x := Fin.ext (by simp; omega)
    rwa [e] at this
  by_cases hm : m.val < d.val
  · exact Or.inl (cut_lo hd m.val m.2 hm).symm
  · exact Or.inr ((hi m (by rw [Fin.le_def]; omega)).symm.trans (hi l hl))

namespace AW
section gen
variable {F : SymFrob k 𝒜 ι} {n : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F n R)

/-- even elements commuting with the tokens -/
structure Gd (w : R) : Prop where
  h : w ∈ S.H 0
  c : ∀ i a, w * S.t i a = S.t i a * w

variable {S}
theorem Gd.mul {u v : R} (hu : S.Gd u) (hv : S.Gd v) : S.Gd (u * v) :=
  ⟨S.Hmul0 hu.h hv.h, fun i a => by rw [mul_assoc, hv.c, ← mul_assoc, hu.c, mul_assoc]⟩
theorem Gd.add {u v : R} (hu : S.Gd u) (hv : S.Gd v) : S.Gd (u + v) :=
  ⟨Submodule.add_mem _ hu.h hv.h, fun i a => by rw [add_mul, mul_add, hu.c, hv.c]⟩
theorem Gd.zero : S.Gd 0 := ⟨Submodule.zero_mem _, fun i a => by simp⟩
theorem Gd.one : S.Gd 1 := ⟨S.Hone, fun i a => by simp⟩
theorem Gd.sum {κ : Type*} {s : Finset κ} {f : κ → R} (h : ∀ i ∈ s, S.Gd (f i)) : S.Gd (∑ i ∈ s, f i) :=
  ⟨Submodule.sum_mem _ fun i hi => (h i hi).h, fun i a => by
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => (h j hj).c i a⟩
variable (S)
theorem GdT {i j : Fin n} (h : i ≠ j) : S.Gd (S.T i j) := ⟨S.HT i j, fun l a => S.T_tok h l a⟩
theorem Gdz (i : Fin n) : S.Gd (S.z i) := ⟨S.Hz i, fun l a => S.z_tok i l a⟩
theorem GdJ (i : Fin n) : S.Gd (S.J i) := ⟨S.HJ i, fun l a => S.J_tok i l a⟩

/-- equivariant families -/
structure Fam (e : Fin n → R) : Prop where
  gd : ∀ i, S.Gd (e i)
  eq : ∀ π l, S.g π * e l = e (π l) * S.g π

theorem famz : S.Fam S.z := ⟨S.Gdz, S.g_z⟩

/-- E_i = ∑_{j ≠ i} T_ij -/
noncomputable def E (i : Fin n) : R := ∑ j, if j = i then 0 else S.T i j

theorem famE : S.Fam S.E := by
  refine ⟨fun i => Gd.sum fun j _ => ?_, fun π l => ?_⟩
  · split_ifs with h
    · exact Gd.zero
    · exact S.GdT (Ne.symm h)
  · rw [E, E, Finset.mul_sum, Finset.sum_mul,
      ← Equiv.sum_comp π (fun j => (if j = π l then 0 else S.T (π l) j) * S.g π)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [EmbeddingLike.apply_eq_iff_eq]
    split_ifs
    · simp
    · exact S.g_T _ _ _

variable {S}
theorem Fam.T_e {e : Fin n → R} (he : S.Fam e) (i j l : Fin n) :
    S.T i j * e l = e (swap i j l) * S.T i j := by
  rw [T, mul_assoc, he.eq, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [τ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, ← (he.gd _).c, ← mul_assoc, ← (he.gd _).c, mul_assoc]
end gen

section cas
variable {F : SymFrob k 𝒜 ι} {N : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F (N + 1) R)
  (φ : R →ₗ[k] k) (c : A)

/-- w ↦ φ(w c_1 ρ) -/
noncomputable def ff : R →ₗ[k] k := φ.comp (LinearMap.mulRight k (S.t 0 c * S.g (finRotate (N + 1))))

theorem ff_apply (w : R) : S.ff φ c w = φ (w * (S.t 0 c * S.g (finRotate (N + 1)))) := rfl

variable {φ} (hφ : S.IsTr φ) {p : ZMod 2} {c} (hc : c ∈ 𝒜 p)
include hφ hc

theorem ff_cyc {v v' w : R} (hv : S.Gd v) (hv' : S.Gd v') (hw : S.Gd w)
    (h : S.g (finRotate (N + 1)) * v = v' * S.g (finRotate (N + 1))) :
    S.ff φ c (v * w) = S.ff φ c (w * v') := by
  rw [ff_apply, ff_apply, mul_assoc, S.tr0 hφ hv.h (S.Hmul0 hw.h (S.Hmul1 (S.Ht _ _ _ hc) (S.Hg _)))]
  congr 1
  rw [mul_assoc, mul_assoc, h, ← mul_assoc (S.t _ _), ← hv'.c]
  simp only [mul_assoc]

theorem ff_rot {v v' : R} (hv : S.Gd v) (hv' : S.Gd v')
    (h : S.g (finRotate (N + 1)) * v = v' * S.g (finRotate (N + 1))) :
    S.ff φ c v = S.ff φ c v' := by
  simpa using S.ff_cyc hφ hc hv hv' Gd.one h

theorem ff_shift (W : Perm (Fin (N + 1)) → R) (hW : ∀ π, S.Gd (W π))
    (h : ∀ π σ, S.g π * W σ = W (π * σ) * S.g π) (m : ℕ) :
    S.ff φ c (W 1) = S.ff φ c (W (finRotate (N + 1) ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ih, pow_succ', S.ff_rot hφ hc (hW _) (hW _) (h _ _)]

theorem ff_eT {e : Fin (N + 1) → R} (he : S.Fam e) (l i j s : Fin (N + 1)) (hij : i ≠ j) :
    S.ff φ c (e l * S.T i j) = S.ff φ c (e (l + s) * S.T (i + s) (j + s)) := by
  have := S.ff_shift hφ hc (fun π => e (π l) * S.T (π i) (π j))
    (fun π => (he.gd _).mul (S.GdT (π.injective.ne hij)))
    (fun π σ => by rw [← mul_assoc, he.eq, mul_assoc, S.g_T, mul_assoc]; rfl) s.val
  simpa [rot_pow'] using this

theorem ff_ee {e : Fin (N + 1) → R} (he : S.Fam e) (i j s : Fin (N + 1)) :
    S.ff φ c (e i * e j) = S.ff φ c (e (i + s) * e (j + s)) := by
  have := S.ff_shift hφ hc (fun π => e (π i) * e (π j))
    (fun π => (he.gd _).mul (he.gd _))
    (fun π σ => by rw [← mul_assoc, he.eq, mul_assoc, he.eq, mul_assoc]; rfl) s.val
  simpa [rot_pow'] using this

theorem ff_TT (i j a b s : Fin (N + 1)) (hij : i ≠ j) (hab : a ≠ b) :
    S.ff φ c (S.T i j * S.T a b) = S.ff φ c (S.T (i + s) (j + s) * S.T (a + s) (b + s)) := by
  have := S.ff_shift hφ hc (fun π => S.T (π i) (π j) * S.T (π a) (π b))
    (fun π => (S.GdT (π.injective.ne hij)).mul (S.GdT (π.injective.ne hab)))
    (fun π σ => by rw [← mul_assoc, S.g_T, mul_assoc, S.g_T, mul_assoc]; rfl) s.val
  simpa [rot_pow'] using this

theorem a1 {e : Fin (N + 1) → R} (he : S.Fam e) {i j : Fin (N + 1)} (hij : i ≠ j) :
    S.ff φ c (e i * S.T i j) = S.ff φ c (e 0 * S.T 0 (j - i)) := by
  rw [S.ff_eT hφ hc he 0 0 (j - i) i (by intro h; apply hij; rw [eq_comm, sub_eq_zero] at h; exact h.symm)]
  simp

theorem a2 {e : Fin (N + 1) → R} (he : S.Fam e) {i j : Fin (N + 1)} (hij : i ≠ j) :
    S.ff φ c (e j * S.T i j) = S.ff φ c (e 0 * S.T 0 (i - j)) := by
  rw [S.T_symm hij, S.a1 hφ hc he hij.symm]

theorem bval {e : Fin (N + 1) → R} (he : S.Fam e) {d : Fin (N + 1)} (hd : d ≠ 0) :
    ∀ m : ℕ, ∀ hm : m < N + 1, S.ff φ c (e ⟨m, hm⟩ * S.T 0 d) =
      if m < d.val then S.ff φ c (e 0 * S.T 0 d) else S.ff φ c (e 0 * S.T 0 (-d)) := by
  have hd0 : d.val ≠ 0 := fun h => hd (Fin.ext h)
  intro m
  induction m with
  | zero => intro hm; rw [if_pos (by omega)]; rfl
  | succ m ih =>
    intro hm
    by_cases h : m + 1 = d.val
    · rw [if_neg (by omega)]
      have : (⟨m + 1, hm⟩ : Fin (N + 1)) = d := Fin.ext h
      rw [this, S.a2 hφ hc he hd.symm, zero_sub]
    · have h1 := ih (by omega)
      have e1 : (⟨m, by omega⟩ : Fin (N + 1)) + 1 = ⟨m + 1, hm⟩ := by
        apply Fin.ext; rw [Fin.val_add_one_of_lt' (by simpa using hm)]
      rw [S.ff_cyc hφ hc (he.gd _) (he.gd _) (S.GdT hd.symm) (he.eq _ _), finRotate_apply, e1,
        he.T_e, swap_apply_of_ne_of_ne] at h1
      · rw [h1]
        by_cases h2 : m < d.val
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
      · intro h'; have := congrArg Fin.val h'; simp at this
      · intro h'; exact h (congrArg Fin.val h')

theorem sumval {e : Fin (N + 1) → R} (he : S.Fam e) {d : Fin (N + 1)} (hd : d ≠ 0) :
    ∑ l, S.ff φ c (e l * S.T 0 d) = d.val * S.ff φ c (e 0 * S.T 0 d) +
      ((N + 1 : k) - d.val) * S.ff φ c (e 0 * S.T 0 (-d)) := by
  rw [← sum_ite_val]
  exact Finset.sum_congr rfl fun l _ => S.bval hφ hc he hd l.val l.2

/-- f(∑ e · ∑ J) -/
theorem sum_e_J [CharZero k] {e : Fin (N + 1) → R} (he : S.Fam e) :
    S.ff φ c ((∑ l, e l) * ∑ i, S.J i) =
      (N + 1) * S0 (fun d => (d.val : k) * S.ff φ c (e 0 * S.T 0 d)) := by
  set α : Fin (N + 1) → k := fun d => S.ff φ c (e 0 * S.T 0 d) with hα
  let B : Fin (N + 1) → k := fun d => d.val * α d + ((N + 1 : k) - d.val) * α (-d)
  have h1 : S.ff φ c ((∑ l, e l) * ∑ i, S.J i) = ∑ i, ∑ a, if a < i then B (i - a) else 0 := by
    simp only [J, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · have hne : i - a ≠ 0 := sub_ne_zero.2 h.ne'
      simp only [B, hα]
      rw [← S.sumval hφ hc he hne, Finset.sum_mul, map_sum, ← Equiv.sum_comp (Equiv.addRight a)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [S.ff_eT hφ hc he l 0 (i - a) a hne.symm]
      simp
    · simp
  have h2 : ∀ d, d ≠ 0 → B (-d) = B d := by
    intro d hd
    simp only [B, neg_neg, neg_val_k hd]; ring
  have h3 : ∑ i : Fin (N + 1), ∑ a : Fin (N + 1), (if a < i then B (a - i) + B (i - a) else 0) =
      2 * ∑ i, ∑ a, if a < i then B (i - a) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [← neg_sub i a, h2 _ (sub_ne_zero.2 h.ne')]; ring
    · simp
  have h4 : S0 B = 2 * S0 (fun d => (d.val : k) * α d) := by
    have : S0 B = S0 (fun d => (d.val : k) * α d) + S0 (fun d => (fun x : Fin (N + 1) => (x.val : k) * α x) (-d)) := by
      rw [← S0_add]
      refine S0_congr fun d hd => ?_
      simp only [B, neg_val_k hd]
    rw [this, S0_neg (fun x : Fin (N + 1) => (x.val : k) * α x)]; ring
  have h5 := sum_lt B
  rw [h3, ← h1, h4] at h5
  have : (2 : k) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ this
  rw [h5]; ring

theorem ff_sum_comm {e : Fin (N + 1) → R} (he : S.Fam e) {w : R} (hw : S.Gd w) :
    S.ff φ c (w * ∑ l, e l) = S.ff φ c ((∑ l, e l) * w) := by
  have hg : S.Gd (∑ l, e l) := Gd.sum fun i _ => he.gd i
  rw [S.ff_cyc hφ hc hg hg hw]
  rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (finRotate (N + 1)) (fun l => e l * S.g (finRotate (N + 1)))]
  exact Finset.sum_congr rfl fun l _ => he.eq _ _

/-- the cross terms -/
theorem cross {e : Fin (N + 1) → R} (he : S.Fam e) :
    S.ff φ c (∑ i, (e i * S.J i + S.J i * e i)) = (N + 1) * S0 (fun d => S.ff φ c (e 0 * S.T 0 d)) := by
  rw [← sum_lt, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [J, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [he.T_e, swap_apply_right, map_add, S.a2 hφ hc he h.ne, S.a1 hφ hc he h.ne]
  · simp

/-- the contribution of the z_i -/
theorem zpart : S.ff φ c ((∑ i, S.z i) * ∑ i, S.z i) = (N + 1) * ((N + 1) * S.ff φ c (S.z 0 * S.z 0) +
      (N + 1) * S0 (fun d => S.ff φ c (S.z 0 * S.T 0 d)) -
      2 * S0 (fun d => (d.val : k) * S.ff φ c (S.z 0 * S.T 0 d))) ∧
    S.ff φ c (∑ i, S.z i * S.z i) = (N + 1) * S.ff φ c (S.z 0 * S.z 0) := by
  have he := S.famz
  let G : Fin (N + 1) → k := fun d => S.ff φ c (S.z 0 * S.z d)
  have hG : ∀ i j, S.ff φ c (S.z i * S.z j) = G (j - i) := by
    intro i j
    simp only [G]
    rw [S.ff_ee hφ hc he 0 (j - i) i]; simp
  have hcyc : ∀ i j, G (j - i) = G (i + 1 - j) := by
    intro i j
    rw [← hG, ← hG, S.ff_cyc hφ hc (he.gd _) (he.gd _) (he.gd _) (he.eq _ _), finRotate_apply]
  constructor
  · rw [← sum_G G (fun d => S.ff φ c (S.z 0 * S.T 0 d))]
    · rw [Finset.sum_mul_sum, map_sum]
      have : ∀ i, S.ff φ c (∑ j, S.z i * S.z j) = ∑ d, G d := by
        intro i
        rw [map_sum, ← Equiv.sum_comp (Equiv.subRight i) G]
        exact Finset.sum_congr rfl fun j _ => hG i j
      simp [this]
    · have := hcyc 0 0
      simpa using this.symm
    · intro d hd
      have h1 := congrArg (S.ff φ c) (S.zz hd.symm)
      rw [map_sub, hG, hG, sub_mul, map_sub, S.a2 hφ hc he hd.symm, S.a1 hφ hc he hd.symm] at h1
      have h2 := hcyc d 0
      simp only [sub_zero, zero_sub] at h1 h2
      rw [← h2]
      linear_combination (-1 : k) * h1
  · have : ∀ i, S.ff φ c (S.z i * S.z i) = S.ff φ c (S.z 0 * S.z 0) := fun i => by rw [hG, sub_self]
    rw [map_sum, Finset.sum_congr rfl (fun i _ => this i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
end cas
end AW
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem S0_const {N : ℕ} (c : k) : S0 (fun _ : Fin (N + 1) => c) = N * c := by
  have h : ∀ d : Fin (N + 1), (if d = 0 then 0 else c) = c - (if d = 0 then c else 0) := by
    intro d; split_ifs <;> simp
  rw [S0, Finset.sum_congr rfl (fun d _ => h d), Finset.sum_sub_distrib]
  simp
  ring

namespace AW
section cas
variable {F : SymFrob k 𝒜 ι} {N : ℕ} {R : Type*} [Ring R] [Algebra k R]

theorem move3 {n : ℕ} (S : AW F n R) {V : Type*} [AddCommGroup V] [Module k V] {φ : R →ₗ[k] V}
    (hφ : S.IsTr φ) {w : R} (hw : S.Gd w) {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q)
    (σ : Perm (Fin n)) {i j l : Fin n} (h : ¬ σ.SameCycle i j) (hjl : σ.SameCycle j l) :
    φ (w * (S.t i a * S.t j b) * S.g σ) = φ (w * (S.t i a * S.t l b) * S.g σ) := by
  refine (pow_iter σ (fun l => ¬ σ.SameCycle i l ∧ φ (w * (S.t i a * S.t j b) * S.g σ) =
    φ (w * (S.t i a * S.t l b) * S.g σ)) ?_ hjl ⟨h, rfl⟩).2
  rintro l ⟨h1, h2⟩
  refine ⟨fun h3 => h1 (h3.trans (same_apply σ l).symm), ?_⟩
  have hil : i ≠ l := by rintro rfl; exact h1 (Perm.SameCycle.refl _ _)
  rw [h2]
  have e1 : w * (S.t i a * S.t l b) * S.g σ = sgn k p q • (S.t l b * (w * S.t i a * S.g σ)) := by
    rw [S.t_comm i l hil _ _ _ _ ha hb, mul_smul_comm, smul_mul_assoc, ← mul_assoc w, hw.c]
    simp only [mul_assoc]
  rw [e1, map_smul, hφ _ _ _ _ (S.Ht l _ _ hb) (S.Hmul1 (S.Hmul0 hw.h (S.Ht i _ _ ha)) (S.Hg σ)),
    smul_smul, sgn_comm k p q, sgn_sq, one_smul, mul_assoc, S.g_t]
  simp only [mul_assoc]

variable (S : AW F (N + 1) R) {φ : R →ₗ[k] k} {c : A} (hφ : S.IsTr φ) {p : ZMod 2} (hc : c ∈ 𝒜 p)
include hφ hc

/-- the value of the trace on a single cycle, with κ -/
theorem Kval {l d : Fin (N + 1)} (hd : d ≠ 0) (hl : d ≤ l) :
    S.ff φ c (S.T 0 l * S.T 0 d) = φ (S.t 0 (kappa F * c) * S.g (finRotate (N + 1))) := by
  have hl0 : (0 : Fin (N + 1)) ≠ l := by
    rintro rfl; exact hd (le_antisymm hl (Fin.zero_le _))
  have hn := cut_not hd hl
  have hnd := cut_not hd (le_refl d)
  have hdl : (swap 0 d * finRotate (N + 1)).SameCycle d l := by
    rcases cut_all hd hl d with h | h
    · exact absurd h.symm hnd
    · exact h
  have e1 : S.T 0 l * S.T 0 d * (S.t 0 c * S.g (finRotate (N + 1))) =
      ∑ b, S.T 0 l * (S.t 0 (c * F.basis b) * S.t d (F.dual b)) * S.g (swap 0 d * finRotate (N + 1)) := by
    have e2 : S.T 0 l * S.T 0 d * (S.t 0 c * S.g (finRotate (N + 1))) =
        S.T 0 l * (S.t 0 c * S.τ 0 d) * S.g (swap 0 d * finRotate (N + 1)) := by
      rw [mul_assoc, ← mul_assoc (S.T 0 d), S.T_tok hd.symm, S.g_mul]
      show S.T 0 l * (S.t 0 c * (S.τ 0 d * S.g (swap 0 d)) * S.g _) = _
      simp only [mul_assoc]
    rw [e2, τ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [S.t_mul, mul_assoc (S.t 0 c)]
  rw [ff_apply, e1, map_sum, ← sum_diamond_dual, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm1 := SetLike.mul_mem_graded hc (F.basis_mem b)
  rw [S.move3 hφ (S.GdT hl0) hm1 (dual_mem F b) _ hnd hdl,
    S.merge hφ hm1 (dual_mem F b) _ hn (cut_all hd hl)]
  rfl

theorem usq {i a : Fin (N + 1)} (h : a ≠ i) : S.ff φ c (S.T i a * S.T i a) =
    φ (S.t 0 (kappa F * c) * S.g (finRotate (N + 1))) := by
  have hne : a - i ≠ 0 := sub_ne_zero.2 h
  rw [← S.Kval hφ hc hne (le_refl _), S.ff_TT hφ hc 0 (a - i) 0 (a - i) i hne.symm hne.symm]
  simp

theorem sumE : ∑ i, S.E i = ∑ i, S.J i + ∑ i, S.J i := by
  have e1 : ∀ i j : Fin (N + 1), (if j = i then 0 else S.T i j) =
      (if j < i then S.T j i else 0) + (if i < j then S.T i j else 0) := by
    intro i j
    rcases lt_trichotomy j i with h | h | h
    · rw [if_neg h.ne, if_pos h, if_neg h.not_gt, add_zero, S.T_symm h.ne]
    · subst h; simp
    · rw [if_neg h.ne', if_pos h, if_neg h.not_gt, zero_add]
  simp only [E, J, e1, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

theorem sumJJ [CharZero k] : 3 * S.ff φ c (∑ i, S.J i * S.J i) = S.ff φ c (∑ i, S.E i * S.E i) +
    (N + 1) * N / 2 * φ (S.t 0 (kappa F * c) * S.g (finRotate (N + 1))) := by
  set K := φ (S.t 0 (kappa F * c) * S.g (finRotate (N + 1))) with hK
  let u : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → k := fun i a b => S.ff φ c (S.T i a * S.T i b)
  have ucyc : ∀ i a b, i ≠ a → i ≠ b → a ≠ b → u i a b = u a b i := by
    intro i a b h1 h2 h3
    simp only [u]
    rw [S.triple h1 h2 h3, S.T_symm h1]
  have usq' : ∀ i a, a ≠ i → u i a a = K := fun i a h => S.usq hφ hc h
  let f : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → k := fun i a b =>
    if a < i ∧ b < i ∧ a ≠ b then u i a b else 0
  have cyc : ∀ h : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → k,
      ∑ i, ∑ a, ∑ b, h i a b = ∑ i, ∑ a, ∑ b, h a b i := by
    intro h
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hJ : S.ff φ c (∑ i, S.J i * S.J i) = ∑ i, ∑ a, ∑ b, f i a b + (N + 1) * N / 2 * K := by
    have e1 : S.ff φ c (∑ i, S.J i * S.J i) =
        ∑ i, ∑ a, ∑ b, (f i a b + if b = a then (if a < i then K else 0) else 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [J, Finset.sum_mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a < i
      · by_cases hb : b < i
        · rw [if_pos ha, if_pos hb, S.T_symm ha.ne, S.T_symm hb.ne]
          by_cases hab : b = a
          · subst hab
            simp only [f, ne_eq, not_true_eq_false, and_false, if_false, if_true, if_pos ha, zero_add]
            exact usq' i b hb.ne
          · rw [if_neg hab, add_zero]
            simp only [f]
            rw [if_pos ⟨ha, hb, Ne.symm hab⟩]
        · have : b ≠ a := by rintro rfl; exact hb ha
          simp [f, hb, this]
      · simp [f, ha]
    rw [e1]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    have := sum_lt (N := N) (fun _ => K / 2)
    rw [S0_const] at this
    rw [show (N + 1 : k) * N / 2 * K = (N + 1) * (N * (K / 2)) by ring, ← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · ring
    · rfl
  have hE : S.ff φ c (∑ i, S.E i * S.E i) = 3 * ∑ i, ∑ a, ∑ b, f i a b + (N + 1) * N * K := by
    have e1 : S.ff φ c (∑ i, S.E i * S.E i) =
        ∑ i, ∑ a, ∑ b, ((f i a b + f a b i + f b i a) + if b = a then (if a = i then 0 else K) else 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [E, Finset.sum_mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a = i
      · subst ha
        simp [f]
      by_cases hb : b = i
      · subst hb
        have : b ≠ a := Ne.symm ha
        simp [f, this]
      rw [if_neg ha, if_neg hb]
      by_cases hab : b = a
      · subst hab
        have h1 : f i b b = 0 := by simp [f]
        have h2 : f b b i = 0 := by simp [f]
        have h3 : f b i b = 0 := by simp [f]
        rw [h1, h2, h3, if_pos rfl, if_neg ha]
        simpa using usq' i b hb
      · rw [if_neg hab, add_zero]
        have c1 := ucyc i a b (Ne.symm ha) (Ne.symm hb) (Ne.symm hab)
        have c2 := ucyc a b i (Ne.symm hab) ha hb
        show u i a b = _
        simp only [f]
        have ne1 : a ≠ b := Ne.symm hab
        rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2 <;>
          rcases lt_or_gt_of_ne ne1 with h3 | h3 <;>
          simp only [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt, ne_eq, ha, hb, ne1, hab, Ne.symm ha, Ne.symm hb,
            not_false_eq_true, and_true, true_and, and_false, false_and, if_true, if_false, add_zero, zero_add,
            and_self] <;> first
            | rfl
            | exact c1
            | exact c1.trans c2
            | exact absurd (h1.trans h2) h3.not_gt
            | exact absurd (h2.trans h1) h3.not_gt
    rw [e1]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← cyc f, ← cyc (fun i a b => f a b i), ← cyc f]
    have := sum_diff (N := N) (fun _ => K)
    rw [S0_const] at this
    rw [this]; ring
  rw [hJ, hE]; ring

/-- The quadratic Casimir on a cycle. -/
theorem casimir [CharZero k] : (N + 1) * S.ff φ c S.p2 - S.ff φ c (S.P * S.P) =
    (N + 1) ^ 2 * ((N + 1) ^ 2 - 1) / 12 * φ (S.t 0 (kappa F * c) * S.g (finRotate (N + 1))) := by
  set K := φ (S.t 0 (kappa F * c) * S.g (finRotate (N + 1))) with hK
  have hx : ∀ i, S.x i = S.z i + S.J i := fun i => by rw [z]; abel
  have hOm : S.Gd (∑ i, S.J i) := Gd.sum fun i _ => S.GdJ i
  have h1 : S.ff φ c S.p2 = S.ff φ c (∑ i, S.z i * S.z i) + S.ff φ c (∑ i, (S.z i * S.J i + S.J i * S.z i)) +
      S.ff φ c (∑ i, S.J i * S.J i) := by
    rw [← map_add, ← map_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, p2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, add_mul, mul_add, mul_add]; abel
  have h2 : S.ff φ c (S.P * S.P) = S.ff φ c ((∑ i, S.z i) * ∑ i, S.z i) +
      2 * S.ff φ c ((∑ i, S.z i) * ∑ i, S.J i) + S.ff φ c ((∑ i, S.J i) * ∑ i, S.J i) := by
    have : S.P = ∑ i, S.z i + ∑ i, S.J i := by
      rw [P, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hx i
    rw [this, add_mul, mul_add, mul_add, map_add, map_add, map_add,
      S.ff_sum_comm hφ hc S.famz hOm]; ring
  obtain ⟨z1, z2⟩ := S.zpart hφ hc
  have z3 := S.cross hφ hc S.famz
  have z4 := S.sum_e_J hφ hc S.famz
  have j1 := S.sumJJ hφ hc
  have j2 := S.sum_e_J hφ hc S.famE
  rw [S.sumE hφ hc, add_mul, map_add] at j2
  have j3 : S.ff φ c (∑ i, S.E i * S.E i) = (N + 1) * S0 (fun d => S.ff φ c (S.E 0 * S.T 0 d)) := by
    rw [← sum_diff, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [show S.E i * S.E i = S.E i * ∑ j, if j = i then 0 else S.T i j from rfl]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp
    · rw [S.a1 hφ hc S.famE (Ne.symm h)]
  have cnt := final_count (fun l d => S.ff φ c (S.T 0 l * S.T 0 d)) K (by
      intro l d h1 h2
      have hl : (0 : Fin (N + 1)) ≠ l := h1.ne
      have hd : (0 : Fin (N + 1)) ≠ d := (h1.trans h2).ne
      have h3 : (0 : Fin (N + 1)) ≠ d - l := (sub_ne_zero.2 h2.ne').symm
      have h4 : (0 : Fin (N + 1)) ≠ -l := (neg_ne_zero.2 hl.symm).symm
      rw [S.triple hl hd h2.ne, S.T_symm hl, S.ff_TT hφ hc 0 (d - l) 0 (-l) l h3 h4]
      simp)
    (fun l d hd hl => S.Kval hφ hc hd hl) (fun d => S.ff φ c (S.E 0 * S.T 0 d)) (by
      intro d hd
      simp only [E, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp)
  rw [h1, h2, z1, z2, z3, z4]
  rw [j3] at j1
  linear_combination ((N + 1 : k) / 3) * j1 - (1 / 2 : k) * j2 + ((N + 1 : k) / 6) * cnt
end cas
end AW
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- blocks of consecutive strands -/
def Adj {l N : ℕ} (e : Fin l ↪ Fin N) : Prop := ∀ i j : Fin l, j.val = i.val + 1 → (e j).val = (e i).val + 1

theorem via_comm {l l' N : ℕ} (e : Fin l ↪ Fin N) (e' : Fin l' ↪ Fin N) (hd : ∀ i j, e i ≠ e' j)
    (π : Perm (Fin l)) (π' : Perm (Fin l')) :
    π.viaEmbedding e * π'.viaEmbedding e' = π'.viaEmbedding e' * π.viaEmbedding e := by
  ext y
  congr 1
  rw [Perm.mul_apply, Perm.mul_apply]
  have h1 : ∀ i, e i ∉ Set.range e' := by rintro i ⟨j, hj⟩; exact hd i j hj.symm
  have h2 : ∀ j, e' j ∉ Set.range e := by rintro j ⟨i, hi⟩; exact hd i j hi
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ (h1 _), Perm.viaEmbedding_apply,
      Perm.viaEmbedding_apply_of_notMem _ _ _ (h1 _)]
  by_cases hy' : y ∈ Set.range e'
  · obtain ⟨x, rfl⟩ := hy'
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ (h2 _), Perm.viaEmbedding_apply,
      Perm.viaEmbedding_apply_of_notMem _ _ _ (h2 _)]
  rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hy, Perm.viaEmbedding_apply_of_notMem _ _ _ hy',
    Perm.viaEmbedding_apply_of_notMem _ _ _ hy]

namespace AW
variable {F : SymFrob k 𝒜 ι} {N : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F N R)

section blocks
variable {l l' : ℕ} (e : Fin l ↪ Fin N) (e' : Fin l' ↪ Fin N)

/-- sum of the dots of a block -/
noncomputable def PP : R := ∑ i, S.x (e i)
noncomputable def pp : R := ∑ i, S.x (e i) * S.x (e i)
/-- average of the dots of a block -/
noncomputable def Av : R := (l : k)⁻¹ • S.PP e
/-- the cycle on a block -/
noncomputable def rr : R := S.g ((finRotate l).viaEmbedding e)
/-- the element calL -/
noncomputable def L (h0 : 0 < l) (r : ℕ) (a : A) : R := S.t (e ⟨0, h0⟩) a * S.Av e ^ r * S.rr e

theorem g_x_via (he : Adj e) (π : Perm (Fin l)) (j : Fin N) (hj : ∀ i, e i ≠ j) :
    S.g (π.viaEmbedding e) * S.x j = S.x j * S.g (π.viaEmbedding e) := by
  induction π using adj_induct with
  | h1 => rw [via_one]; simp [S.g_one]
  | hm π σ h1 h2 => rw [via_mul, S.g_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  | hs i i' h => rw [via_swap]; exact S.far _ _ _ (he i i' h) (hj i).symm (hj i').symm

theorem g_t_via (π : Perm (Fin l)) (j : Fin N) (hj : ∀ i, e i ≠ j) (a : A) :
    S.g (π.viaEmbedding e) * S.t j a = S.t j a * S.g (π.viaEmbedding e) := by
  rw [S.g_t, Perm.viaEmbedding_apply_of_notMem]
  rintro ⟨i, hi⟩; exact hj i hi

theorem g_PP (he : Adj e) (π : Perm (Fin l)) :
    S.g (π.viaEmbedding e) * S.PP e = S.PP e * S.g (π.viaEmbedding e) :=
  (S.block e he 1 0 (fun _ => by simp) (fun _ => by simp)
    (fun i p a _ => by simp [sgn_zero_right])).g_P π

theorem g_Av (he : Adj e) (π : Perm (Fin l)) :
    S.g (π.viaEmbedding e) * S.Av e = S.Av e * S.g (π.viaEmbedding e) := by
  rw [Av, mul_smul_comm, S.g_PP e he, smul_mul_assoc]

theorem g_PP' (he : Adj e) (hd : ∀ i j, e i ≠ e' j) (π : Perm (Fin l)) :
    S.g (π.viaEmbedding e) * S.PP e' = S.PP e' * S.g (π.viaEmbedding e) := by
  rw [PP, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => S.g_x_via e he π _ fun i => hd i j

theorem g_Av' (he : Adj e) (hd : ∀ i j, e i ≠ e' j) (π : Perm (Fin l)) :
    S.g (π.viaEmbedding e) * S.Av e' = S.Av e' * S.g (π.viaEmbedding e) := by
  rw [Av, mul_smul_comm, S.g_PP' e e' he hd, smul_mul_assoc]

theorem x_PP (j : Fin N) : S.x j * S.PP e = S.PP e * S.x j := by
  rw [PP, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => S.x_comm _ _
theorem x_Av (j : Fin N) : S.x j * S.Av e = S.Av e * S.x j := by
  rw [Av, mul_smul_comm, S.x_PP, smul_mul_assoc]
theorem PP_t (j : Fin N) (a : A) : S.PP e * S.t j a = S.t j a * S.PP e := by
  rw [PP, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => S.x_t _ _ _
theorem Av_t (j : Fin N) (a : A) : S.Av e * S.t j a = S.t j a * S.Av e := by
  rw [Av, mul_smul_comm, ← S.PP_t, smul_mul_assoc]
theorem HPP : S.PP e ∈ S.H 0 := Submodule.sum_mem _ fun i _ => S.Hx _
theorem HAv : S.Av e ∈ S.H 0 := Submodule.smul_mem _ _ (S.HPP e)
theorem Hpow {u : R} (hu : u ∈ S.H 0) (r : ℕ) : u ^ r ∈ S.H 0 := by
  induction r with
  | zero => simpa using S.Hone
  | succ r ih => rw [pow_succ]; exact S.Hmul0 ih hu
theorem HL (h0 : 0 < l) (r : ℕ) {p : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) : S.L e h0 r a ∈ S.H p :=
  S.Hmul1 (S.Hmul1 (S.Ht _ _ _ ha) (S.Hpow (S.HAv e) r)) (S.Hg _)
theorem PP_Av : S.PP e * S.Av e = S.Av e * S.PP e := by
  rw [Av, mul_smul_comm, smul_mul_assoc]

/-- x commutes with L of a disjoint block -/
theorem x_L (he : Adj e) (h0 : 0 < l) (r : ℕ) (a : A) (j : Fin N) (hj : ∀ i, e i ≠ j) :
    S.x j * S.L e h0 r a = S.L e h0 r a * S.x j := by
  have h1 : Commute (S.x j) (S.t (e ⟨0, h0⟩) a) := S.x_t _ _ _
  have h2 : Commute (S.x j) (S.Av e) := S.x_Av e j
  have h3 : Commute (S.x j) (S.rr e) := (S.g_x_via e he _ j hj).symm
  exact (h1.mul_right (h2.pow_right r)).mul_right h3

theorem g_L (he : Adj e) (he' : Adj e') (hd : ∀ i j, e' i ≠ e j) (h0 : 0 < l) (r : ℕ) (a : A) (π : Perm (Fin l')) :
    S.g (π.viaEmbedding e') * S.L e h0 r a = S.L e h0 r a * S.g (π.viaEmbedding e') := by
  have h1 : Commute (S.g (π.viaEmbedding e')) (S.t (e ⟨0, h0⟩) a) := S.g_t_via e' π _ (fun i => hd i _) a
  have h2 : Commute (S.g (π.viaEmbedding e')) (S.Av e) := S.g_Av' e' e he' hd π
  have h3 : Commute (S.g (π.viaEmbedding e')) (S.rr e) := by
    show S.g _ * S.g _ = S.g _ * S.g _
    rw [← S.g_mul, ← S.g_mul, via_comm _ _ hd]
  exact (h1.mul_right (h2.pow_right r)).mul_right h3

theorem t_L (h0 : 0 < l) (r : ℕ) {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q)
    (j : Fin N) (hj : ∀ i, e i ≠ j) :
    S.t j a * S.L e h0 r b = sgn k p q • (S.L e h0 r b * S.t j a) := by
  have h2 : S.Av e ^ r * S.t j a = S.t j a * S.Av e ^ r := (show Commute (S.Av e) (S.t j a) from S.Av_t e j a).pow_left r
  have h3 : S.rr e * S.t j a = S.t j a * S.rr e := S.g_t_via e _ _ hj a
  rw [L, mul_assoc, mul_assoc, mul_assoc, h3, ← mul_assoc (S.Av e ^ r), h2, ← mul_assoc, ← mul_assoc,
    S.t_comm j _ (hj _).symm _ _ _ _ ha hb]
  simp only [mul_assoc, smul_mul_assoc]

variable {φ : R →ₗ[k] k} (hφ : S.IsTr φ)
include hφ

/-- Casimir on a block. -/
theorem half [CharZero k] (he : Adj e) (h0 : 0 < l) {p zp : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) (Z : R)
    (hx : ∀ i, S.x (e i) * Z = Z * S.x (e i))
    (hg : ∀ π : Perm (Fin l), S.g (π.viaEmbedding e) * Z = Z * S.g (π.viaEmbedding e))
    (ht : ∀ i p a, a ∈ 𝒜 p → S.t (e i) a * Z = sgn k p zp • (Z * S.t (e i) a)) (hZ : Z ∈ S.H zp) :
    φ (S.pp e * (S.t (e ⟨0, h0⟩) a * S.rr e) * Z) =
      l * φ (S.Av e ^ 2 * (S.t (e ⟨0, h0⟩) a * S.rr e) * Z) +
        ((l : k) ^ 3 - l) / 12 * φ (S.t (e ⟨0, h0⟩) (kappa F * a) * S.rr e * Z) := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have hn : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h := (S.block e he Z zp hx hg ht).casimir (S.block_tr hφ e he Z zp hx hg ht hZ) ha
  have h1 : (S.block e he Z zp hx hg ht).ff (φ.comp (LinearMap.mulRight k Z)) a (S.block e he Z zp hx hg ht).p2 =
      φ (S.pp e * (S.t (e ⟨0, h0⟩) a * S.rr e) * Z) := rfl
  have h2 : (S.block e he Z zp hx hg ht).ff (φ.comp (LinearMap.mulRight k Z)) a
      ((S.block e he Z zp hx hg ht).P * (S.block e he Z zp hx hg ht).P) =
      φ (S.PP e * S.PP e * (S.t (e ⟨0, h0⟩) a * S.rr e) * Z) := rfl
  have h3 : (φ.comp (LinearMap.mulRight k Z)) ((S.block e he Z zp hx hg ht).t 0 (kappa F * a) *
      (S.block e he Z zp hx hg ht).g (finRotate (n + 1))) =
      φ (S.t (e ⟨0, h0⟩) (kappa F * a) * S.rr e * Z) := rfl
  rw [h1, h2, h3] at h
  have h4 : S.PP e = ((n + 1 : ℕ) : k) • S.Av e := by rw [Av, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have h5 : φ (S.PP e * S.PP e * (S.t (e ⟨0, h0⟩) a * S.rr e) * Z) = ((n + 1 : ℕ) : k) ^ 2 *
      φ (S.Av e ^ 2 * (S.t (e ⟨0, h0⟩) a * S.rr e) * Z) := by
    rw [h4]
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, pow_two]
    ring
  rw [h5] at h
  apply mul_left_cancel₀ hn
  push_cast at h ⊢
  linear_combination h

theorem swapφ {p q : ZMod 2} {u v : R} (hu : u ∈ S.H p) (hv : v ∈ S.H q) :
    sgn k p q * φ (v * u) = φ (u * v) := by
  rw [hφ _ _ _ _ hu hv, smul_eq_mul]

theorem half2 [CharZero k] (he : Adj e) (he' : Adj e') (hd : ∀ i j, e i ≠ e' j) (h0 : 0 < l) (h0' : 0 < l')
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (r s : ℕ) :
    φ (S.pp e * (S.L e h0 r a * S.L e' h0' s b)) = l * φ (S.L e h0 (r + 2) a * S.L e' h0' s b) +
      ((l : k) ^ 3 - l) / 12 * φ (S.L e h0 r (kappa F * a) * S.L e' h0' s b) := by
  have hpr : ∀ π : Perm (Fin l), Commute (S.g (π.viaEmbedding e)) (S.Av e ^ r) := fun π =>
    (show Commute _ (S.Av e) from S.g_Av e he π).pow_right r
  have hta : ∀ i a, Commute (S.t (e i) a) (S.Av e ^ r) := fun i a =>
    (show Commute (S.t (e i) a) (S.Av e) from (S.Av_t e _ _).symm).pow_right r
  have key := S.half e hφ he h0 ha (S.Av e ^ r * S.L e' h0' s b) (zp := q)
    (fun i => by
      have h1 : Commute (S.x (e i)) (S.Av e ^ r) := (show Commute _ (S.Av e) from S.x_Av e _).pow_right r
      have h2 : Commute (S.x (e i)) (S.L e' h0' s b) := S.x_L e' he' h0' s b _ (fun j => (hd i j).symm)
      exact h1.mul_right h2)
    (fun π => by
      have h2 : Commute (S.g (π.viaEmbedding e)) (S.L e' h0' s b) := S.g_L e' e he' he hd h0' s b π
      exact (hpr π).mul_right h2)
    (fun i p' a' ha' => by
      rw [← mul_assoc, hta i a', mul_assoc, S.t_L e' h0' s ha' hb _ (fun j => (hd i j).symm), mul_smul_comm,
        mul_assoc])
    (S.Hmul0 (S.Hpow (S.HAv e) r) (S.HL e' h0' s hb))
  have e1 : ∀ c : A, S.L e h0 r c * S.L e' h0' s b = S.t (e ⟨0, h0⟩) c * S.rr e * (S.Av e ^ r * S.L e' h0' s b) := by
    intro c
    have : S.rr e * S.Av e ^ r = S.Av e ^ r * S.rr e := hpr (finRotate l)
    rw [L, mul_assoc (S.t _ _), ← this]
    simp only [mul_assoc]
  have e2 : S.L e h0 (r + 2) a * S.L e' h0' s b =
      S.Av e ^ 2 * (S.t (e ⟨0, h0⟩) a * S.rr e) * (S.Av e ^ r * S.L e' h0' s b) := by
    have h1 := hpr (finRotate l)
    have h2 : Commute (S.Av e ^ 2) (S.t (e ⟨0, h0⟩) a) :=
      (show Commute (S.Av e) _ from S.Av_t e _ _).pow_left 2
    rw [← mul_assoc (S.Av e ^ 2), h2.eq, L, pow_add, mul_assoc (S.t _ _), mul_assoc (S.Av e ^ r),
      ← (show Commute (S.rr e) (S.Av e ^ 2) from (show Commute _ (S.Av e) from S.g_Av e he _).pow_right 2).eq,
      ← mul_assoc (S.Av e ^ r), ← (show S.rr e * S.Av e ^ r = S.Av e ^ r * S.rr e from h1)]
    have h3 := (show Commute (S.rr e) (S.Av e ^ 2) from (show Commute _ (S.Av e) from S.g_Av e he _).pow_right 2).eq
    have h4 : S.Av e ^ r * S.Av e ^ 2 = S.Av e ^ 2 * S.Av e ^ r := by rw [← pow_add, ← pow_add, add_comm]
    calc _ = S.t (e ⟨0, h0⟩) a * S.rr e * (S.Av e ^ r * S.Av e ^ 2) * S.L e' h0' s b := by simp only [mul_assoc]
      _ = S.t (e ⟨0, h0⟩) a * (S.rr e * S.Av e ^ 2) * S.Av e ^ r * S.L e' h0' s b := by
          rw [h4]; simp only [mul_assoc]
      _ = _ := by rw [h3]; simp only [mul_assoc]
  rw [e1, e1, e2, ← mul_assoc (S.pp e)]
  exact key

theorem half1 (he : Adj e) (h0 : 0 < l) [CharZero k] (Z : R) (r : ℕ) (a : A) :
    φ (S.PP e * (S.L e h0 r a * Z)) = l * φ (S.L e h0 (r + 1) a * Z) := by
  have hn : (l : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h4 : S.PP e = (l : k) • S.Av e := by rw [Av, smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [h4, smul_mul_assoc, map_smul, smul_eq_mul]
  congr 2
  rw [← mul_assoc]
  congr 1
  rw [L, L, ← mul_assoc, ← mul_assoc, S.Av_t, pow_succ', mul_assoc (S.t _ _)]

/-- the two-block recursions -/
theorem two1 [CharZero k] (he : Adj e) (he' : Adj e') (h0 : 0 < l) (h0' : 0 < l')
    (hd : ∀ i j, e i ≠ e' j)
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (r s : ℕ)
    (hP : S.P = S.PP e + S.PP e') :
    φ (S.P * (S.L e h0 r a * S.L e' h0' s b)) = l * φ (S.L e h0 (r + 1) a * S.L e' h0' s b) +
      l' * φ (S.L e h0 r a * S.L e' h0' (s + 1) b) := by
  rw [hP, add_mul, map_add, S.half1 e hφ he h0]
  congr 1
  have h1 : Commute (S.PP e') (S.L e h0 r a) := by
    refine Commute.sum_left _ _ _ fun j _ => ?_
    exact S.x_L e he h0 r a _ (fun i => hd i j)
  rw [← mul_assoc, h1.eq, mul_assoc,
    ← S.swapφ hφ (S.HL e h0 r ha) (S.Hmul0 (S.HPP e') (S.HL e' h0' s hb)), mul_assoc, S.half1 e' hφ he' h0',
    ← S.swapφ hφ (S.HL e h0 r ha) (S.HL e' h0' (s + 1) hb)]
  ring

theorem two2 [CharZero k] (he : Adj e) (he' : Adj e') (h0 : 0 < l) (h0' : 0 < l')
    (hd : ∀ i j, e i ≠ e' j)
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (r s : ℕ)
    (hP : S.p2 = S.pp e + S.pp e') :
    φ (S.p2 * (S.L e h0 r a * S.L e' h0' s b)) = l * φ (S.L e h0 (r + 2) a * S.L e' h0' s b) +
      l' * φ (S.L e h0 r a * S.L e' h0' (s + 2) b) +
      ((l : k) ^ 3 - l) / 12 * φ (S.L e h0 r (kappa F * a) * S.L e' h0' s b) +
      ((l' : k) ^ 3 - l') / 12 * φ (S.L e h0 r a * S.L e' h0' s (kappa F * b)) := by
  rw [hP, add_mul, map_add, S.half2 e e' hφ he he' hd h0 h0' ha hb]
  have h1 : Commute (S.pp e') (S.L e h0 r a) := by
    refine Commute.sum_left _ _ _ fun j _ => ?_
    have : Commute (S.x (e' j)) (S.L e h0 r a) := S.x_L e he h0 r a _ (fun i => hd i j)
    exact this.mul_left this
  have hpp : S.pp e' ∈ S.H 0 := Submodule.sum_mem _ fun i _ => S.Hmul0 (S.Hx _) (S.Hx _)
  have hkb : kappa F * b ∈ 𝒜 q := by
    have := SetLike.mul_mem_graded (kappa_mem F) hb; rwa [zero_add] at this
  rw [← mul_assoc (S.pp e'), h1.eq, mul_assoc (S.L e h0 r a),
    ← S.swapφ hφ (S.HL e h0 r ha) (S.Hmul0 hpp (S.HL e' h0' s hb)), mul_assoc (S.pp e'),
    S.half2 e' e hφ he' he (fun i j => (hd j i).symm) h0' h0 hb ha,
    ← S.swapφ hφ (S.HL e h0 r ha) (S.HL e' h0' (s + 2) hb),
    ← S.swapφ hφ (S.HL e h0 r ha) (S.HL e' h0' s hkb)]
  ring
end blocks
end AW
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

section strandsl
variable {m n : ℕ}
/-- the four blocks -/
def sL (m n : ℕ) : Fin m ↪ Fin (m + n) := strands (m + n) n m (by omega)
def sR (m n : ℕ) : Fin n ↪ Fin (m + n) := strands (m + n) 0 n (by omega)
def sL' (m n : ℕ) : Fin n ↪ Fin (m + n) := strands (m + n) m n (by omega)
def sR' (m n : ℕ) : Fin m ↪ Fin (m + n) := strands (m + n) 0 m (by omega)
def sA (m n : ℕ) : Fin (m + n) ↪ Fin (m + n) := strands (m + n) 0 (m + n) (by omega)

theorem strands_val (N o l : ℕ) (h : o + l ≤ N) (i : Fin l) : (strands N o l h i).val = o + i.val := rfl
theorem sL_val (i : Fin m) : (sL m n i).val = n + i.val := rfl
theorem sR_val (i : Fin n) : (sR m n i).val = 0 + i.val := rfl
theorem sL'_val (i : Fin n) : (sL' m n i).val = m + i.val := rfl
theorem sR'_val (i : Fin m) : (sR' m n i).val = 0 + i.val := rfl
theorem sA_val (i : Fin (m + n)) : (sA m n i).val = 0 + i.val := rfl
theorem sA_apply (i : Fin (m + n)) : sA m n i = i := Fin.ext (by rw [sA_val]; omega)

theorem adj_strands (N o l : ℕ) (h : o + l ≤ N) : Adj (strands N o l h) := by
  intro i j hij; rw [strands_val, strands_val]; omega

theorem dLR (i : Fin m) (j : Fin n) : sL m n i ≠ sR m n j := by
  intro h; have := congrArg Fin.val h; rw [sL_val, sR_val] at this; omega
theorem dLR' (i : Fin n) (j : Fin m) : sL' m n i ≠ sR' m n j := by
  intro h; have := congrArg Fin.val h; rw [sL'_val, sR'_val] at this; omega

/-- the block permutation -/
def ww (m n : ℕ) : Perm (Fin (m + n)) := (finAddFlip (m := m) (n := n)).trans (finCongr (Nat.add_comm n m))

theorem ww1 (i : Fin m) : ww m n (sR' m n i) = sL m n i := by
  have : sR' m n i = Fin.castAdd n i := Fin.ext (by rw [sR'_val]; simp)
  rw [this]; apply Fin.ext; simp [ww, sL_val]; omega
theorem ww2 (i : Fin n) : ww m n (sL' m n i) = sR m n i := by
  have : sL' m n i = Fin.natAdd m i := Fin.ext (by rw [sL'_val]; simp)
  rw [this]; apply Fin.ext; simp [ww, sR_val]

theorem SS2 {M : Type*} [AddCommMonoid M] (f : Fin (m + n) → M) :
    ∑ i, f i = ∑ i, f (sL' m n i) + ∑ i, f (sR' m n i) := by
  rw [Fin.sum_univ_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; apply Fin.ext; rw [sR'_val]; simp

theorem SS1 {M : Type*} [AddCommMonoid M] (f : Fin (m + n) → M) :
    ∑ i, f i = ∑ i, f (sL m n i) + ∑ i, f (sR m n i) := by
  rw [← Equiv.sum_comp (ww m n), SS2, add_comm]
  simp only [ww1, ww2]
end strandsl

namespace AW
variable {F : SymFrob k 𝒜 ι} {m n : ℕ} {R : Type*} [Ring R] [Algebra k R]

theorem conjφ {N : ℕ} (S : AW F N R) {φ : R →ₗ[k] k} (hφ : S.IsTr φ) (w : Perm (Fin N)) {Y Y' : R} {q : ZMod 2}
    (hY : Y ∈ S.H q) (h : S.g w * Y = Y' * S.g w) : φ Y = φ Y' := by
  have e1 : Y' = S.g w * (Y * S.g w⁻¹) := by
    rw [← mul_assoc, h, mul_assoc, ← S.g_mul, mul_inv_cancel, S.g_one, mul_one]
  rw [e1, S.tr0 hφ (S.Hg _) (S.Hmul1 hY (S.Hg _)), mul_assoc, ← S.g_mul, inv_mul_cancel, S.g_one, mul_one]

theorem move4 {N : ℕ} (S : AW F N R) {φ : R →ₗ[k] k}
    (hφ : S.IsTr φ) {w : R} (hw : S.Gd w) {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q)
    (σ : Perm (Fin N)) {i j l : Fin N} (h : ¬ σ.SameCycle i j) (hjl : σ.SameCycle i l) :
    φ (w * (S.t i a * S.t j b) * S.g σ) = φ (w * (S.t l a * S.t j b) * S.g σ) := by
  have hij : i ≠ j := by rintro rfl; exact h (Perm.SameCycle.refl _ _)
  have hlj : l ≠ j := by rintro rfl; exact h hjl
  rw [S.t_comm i j hij _ _ _ _ ha hb, S.t_comm l j hlj _ _ _ _ ha hb, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, S.move3 hφ hw hb ha σ (fun h' => h h'.symm) hjl]

variable (S : AW F (m + n) R)

theorem PP_split : S.P = S.PP (sL m n) + S.PP (sR m n) := SS1 _
theorem PP_split' : S.P = S.PP (sL' m n) + S.PP (sR' m n) := SS2 _
theorem pp_split : S.p2 = S.pp (sL m n) + S.pp (sR m n) := SS1 (fun i => S.x i * S.x i)
theorem pp_split' : S.p2 = S.pp (sL' m n) + S.pp (sR' m n) := SS2 (fun i => S.x i * S.x i)

/-- the sum of the T between the two blocks -/
noncomputable def TT : R := ∑ i, ∑ j, S.T (sR m n j) (sL m n i)

theorem wPP : S.g (ww m n) * S.PP (sR' m n) = (S.PP (sL m n) - S.TT) * S.g (ww m n) := by
  have hx : ∀ i, S.x i = S.z i + S.J i := fun i => by rw [z]; abel
  have hJ : ∀ i, S.g (ww m n) * S.J (sR' m n i) =
      (S.J (sL m n i) - ∑ j, S.T (sR m n j) (sL m n i)) * S.g (ww m n) := by
    intro i
    rw [S.g_J, ww1]
    congr 1
    rw [eq_sub_iff_add_eq, J, SS1, SS1 (fun a => if a < sL m n i then S.T a (sL m n i) else 0), add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i' _ => ?_
      have : (ww m n)⁻¹ (sL m n i') = sR' m n i' := by rw [Perm.inv_eq_iff_eq, ww1]
      rw [this]
      congr 1
      rw [Fin.lt_def, Fin.lt_def, sR'_val, sR'_val, sL_val, sL_val]
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (ww m n)⁻¹ (sR m n j) = sL' m n j := by rw [Perm.inv_eq_iff_eq, ww2]
      rw [this, if_neg, if_pos, zero_add]
      · rw [Fin.lt_def, sR_val, sL_val]; omega
      · rw [Fin.lt_def, sL'_val, sR'_val]; omega
  rw [PP, PP, TT, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, mul_add, S.g_z, ww1, hJ, hx (sL m n i)]
  simp only [add_mul, sub_mul]
  abel

theorem wL (hm : 0 < m) (hn : 0 < n) (b : A) :
    S.g (ww m n) * S.L (sL' m n) hn 0 b = S.L (sR m n) hn 0 b * S.g (ww m n) := by
  rw [L, L, pow_zero, pow_zero, mul_one, mul_one, ← mul_assoc, S.g_t, ww2, mul_assoc, mul_assoc]
  congr 1
  rw [rr, rr, ← S.g_mul, ← S.g_mul, via_conj _ _ _ _ ww2]

theorem wL0 (hm : 0 < m) (a : A) :
    S.g (ww m n) * S.L (sR' m n) hm 0 a = S.L (sL m n) hm 0 a * S.g (ww m n) := by
  rw [L, L, pow_zero, pow_zero, mul_one, mul_one, ← mul_assoc, S.g_t, ww1, mul_assoc, mul_assoc]
  congr 1
  rw [rr, rr, ← S.g_mul, ← S.g_mul, via_conj _ _ _ _ ww1]

theorem wL1 (hm : 0 < m) (a : A) :
    S.g (ww m n) * S.L (sR' m n) hm 1 a =
      (S.L (sL m n) hm 1 a - (m : k)⁻¹ • (S.t (sL m n ⟨0, hm⟩) a * S.TT * S.rr (sL m n))) * S.g (ww m n) := by
  have e1 : S.g (ww m n) * S.rr (sR' m n) = S.rr (sL m n) * S.g (ww m n) := by
    rw [rr, rr, ← S.g_mul, ← S.g_mul, via_conj _ _ _ _ ww1]
  have e2 := S.wPP
  rw [L, L, pow_one, pow_one, Av, Av]
  calc _ = (m : k)⁻¹ • (S.g (ww m n) * S.t (sR' m n ⟨0, hm⟩) a * S.PP (sR' m n) * S.rr (sR' m n)) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (m : k)⁻¹ • (S.t (sL m n ⟨0, hm⟩) a * (S.g (ww m n) * S.PP (sR' m n)) * S.rr (sR' m n)) := by
        rw [S.g_t, ww1]; simp only [mul_assoc]
    _ = (m : k)⁻¹ • (S.t (sL m n ⟨0, hm⟩) a * (S.PP (sL m n) - S.TT) * (S.g (ww m n) * S.rr (sR' m n))) := by
        rw [e2]; simp only [mul_assoc]
    _ = _ := by
        rw [e1]; simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- cycles of ρ_L ρ_R -/
theorem sig_L (i i' : Fin m) : ((finRotate m).viaEmbedding (sL m n) * (finRotate n).viaEmbedding (sR m n)).SameCycle
    (sL m n i) (sL m n i') := by
  refine pow_iter (finRotate m) (fun i' => Perm.SameCycle _ (sL m n i) (sL m n i')) ?_ (rot_same i i')
    (Perm.SameCycle.refl _ _)
  intro l hl
  have h := same_apply ((finRotate m).viaEmbedding (sL m n) * (finRotate n).viaEmbedding (sR m n)) (sL m n l)
  rw [Perm.mul_apply, Perm.viaEmbedding_apply_of_notMem _ (sR m n) _ (by
    rintro ⟨j, hj⟩; exact dLR l j hj.symm), Perm.viaEmbedding_apply] at h
  exact hl.trans h
theorem sig_R (i i' : Fin n) : ((finRotate m).viaEmbedding (sL m n) * (finRotate n).viaEmbedding (sR m n)).SameCycle
    (sR m n i) (sR m n i') := by
  refine pow_iter (finRotate n) (fun i' => Perm.SameCycle _ (sR m n i) (sR m n i')) ?_ (rot_same i i')
    (Perm.SameCycle.refl _ _)
  intro l hl
  have h := same_apply ((finRotate m).viaEmbedding (sL m n) * (finRotate n).viaEmbedding (sR m n)) (sR m n l)
  rw [Perm.mul_apply, Perm.viaEmbedding_apply, Perm.viaEmbedding_apply_of_notMem _ (sL m n) _ (by
    rintro ⟨j, hj⟩; exact dLR j _ hj)] at h
  exact hl.trans h
theorem sig_not (i : Fin m) (j : Fin n) :
    ¬ ((finRotate m).viaEmbedding (sL m n) * (finRotate n).viaEmbedding (sR m n)).SameCycle (sL m n i) (sR m n j) := by
  intro h
  have := pow_iter _ (fun x => ∃ i, x = sL m n i) ?_ h ⟨i, rfl⟩
  · obtain ⟨i', hi'⟩ := this
    exact dLR i' j hi'.symm
  · rintro _ ⟨l, rfl⟩
    refine ⟨finRotate m l, ?_⟩
    rw [Perm.mul_apply, Perm.viaEmbedding_apply_of_notMem _ (sR m n) _ (by
      rintro ⟨j, hj⟩; exact dLR l j hj.symm), Perm.viaEmbedding_apply]
theorem sig_all (i : Fin m) (j : Fin n) (l : Fin (m + n)) :
    ((finRotate m).viaEmbedding (sL m n) * (finRotate n).viaEmbedding (sR m n)).SameCycle l (sL m n i) ∨
    ((finRotate m).viaEmbedding (sL m n) * (finRotate n).viaEmbedding (sR m n)).SameCycle l (sR m n j) := by
  by_cases h : l.val < n
  · right
    have : l = sR m n ⟨l.val, h⟩ := Fin.ext (by rw [sR_val]; simp)
    rw [this]; exact sig_R _ _
  · left
    have : l = sL m n ⟨l.val - n, by omega⟩ := Fin.ext (by rw [sL_val]; simp; omega)
    rw [this]; exact sig_L _ _

variable {φ : R →ₗ[k] k} (hφ : S.IsTr φ) (hm : 0 < m) (hn : 0 < n)
include hφ hm hn

theorem base0 {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    φ (S.L (sL m n) hm 0 a * S.L (sR m n) hn 0 b) -
      sgn k p q * φ (S.L (sL' m n) hn 0 b * S.L (sR' m n) hm 0 a) = 0 := by
  have h : φ (S.L (sL' m n) hn 0 b * S.L (sR' m n) hm 0 a) =
      φ (S.L (sR m n) hn 0 b * S.L (sL m n) hm 0 a) := by
    refine S.conjφ hφ (ww m n) (S.Hmul _ _ _ _ (S.HL _ hn 0 hb) (S.HL _ hm 0 ha)) ?_
    rw [← mul_assoc, S.wL hm hn, mul_assoc, S.wL0 hm, ← mul_assoc]
  rw [h, S.swapφ hφ (S.HL _ hm 0 ha) (S.HL _ hn 0 hb), sub_self]

theorem base1 [CharZero k] {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    φ (S.L (sL m n) hm 1 a * S.L (sR m n) hn 0 b) -
      sgn k p q * φ (S.L (sL' m n) hn 0 b * S.L (sR' m n) hm 1 a) =
      n * φ (S.L (sA m n) (by omega) 0 (diamond F q a b)) := by
  have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hT : ∀ i j, S.Gd (S.T (sR m n j) (sL m n i)) := fun i j => S.GdT (dLR i j).symm
  have hTT : S.Gd S.TT := Gd.sum fun i _ => Gd.sum fun j _ => hT i j
  have hX : S.t (sL m n ⟨0, hm⟩) a * S.TT * S.rr (sL m n) ∈ S.H p :=
    S.Hmul1 (S.Hmul1 (S.Ht _ _ _ ha) hTT.h) (S.Hg _)
  have h : φ (S.L (sL' m n) hn 0 b * S.L (sR' m n) hm 1 a) =
      φ (S.L (sR m n) hn 0 b * (S.L (sL m n) hm 1 a -
        (m : k)⁻¹ • (S.t (sL m n ⟨0, hm⟩) a * S.TT * S.rr (sL m n)))) := by
    refine S.conjφ hφ (ww m n) (S.Hmul _ _ _ _ (S.HL _ hn 0 hb) (S.HL _ hm 1 ha)) ?_
    rw [← mul_assoc, S.wL hm hn, mul_assoc, S.wL1 hm, ← mul_assoc]
  rw [h, S.swapφ hφ (Submodule.sub_mem _ (S.HL _ hm 1 ha) (Submodule.smul_mem _ _ hX)) (S.HL _ hn 0 hb),
    sub_mul, map_sub, sub_sub_cancel, smul_mul_assoc, map_smul, smul_eq_mul]
  have hA : S.L (sA m n) (by omega) 0 (diamond F q a b) =
      S.t ⟨0, by omega⟩ (diamond F q a b) * S.g (finRotate (m + n)) := by
    have e1 : (finRotate (m + n)).viaEmbedding (sA m n) = finRotate (m + n) := by
      ext x
      have := Perm.viaEmbedding_apply (finRotate (m + n)) (sA m n) x
      rw [sA_apply, sA_apply] at this
      rw [this]
    rw [L, pow_zero, mul_one, rr, e1, sA_apply]
  have key : ∀ i j, φ (S.t (sL m n ⟨0, hm⟩) a * S.T (sR m n j) (sL m n i) * S.rr (sL m n) * S.L (sR m n) hn 0 b) =
      φ (S.L (sA m n) (by omega) 0 (diamond F q a b)) := by
    intro i j
    rw [hA, ← S.merge hφ ha hb _ (sig_not i j) (sig_all i j), ← S.move4 hφ (S.GdT (dLR i j)) ha hb _
      (sig_not ⟨0, hm⟩ j) (sig_L ⟨0, hm⟩ i), ← S.move3 hφ (S.GdT (dLR i j)) ha hb _
      (sig_not ⟨0, hm⟩ ⟨0, hn⟩) (sig_R ⟨0, hn⟩ j)]
    congr 1
    have e1 : S.rr (sL m n) * S.t (sR m n ⟨0, hn⟩) b = S.t (sR m n ⟨0, hn⟩) b * S.rr (sL m n) :=
      S.g_t_via _ _ _ (fun i => dLR i _) b
    rw [L, pow_zero, mul_one, ← (hT i j).c, S.T_symm (dLR i j).symm, S.g_mul]
    calc _ = S.T (sL m n i) (sR m n j) * S.t (sL m n ⟨0, hm⟩) a * (S.rr (sL m n) * S.t (sR m n ⟨0, hn⟩) b) *
          S.rr (sR m n) := by simp only [mul_assoc]
      _ = _ := by rw [e1]; simp only [mul_assoc]; rfl
  have e3 : S.t (sL m n ⟨0, hm⟩) a * S.TT * S.rr (sL m n) * S.L (sR m n) hn 0 b =
      ∑ i, ∑ j, S.t (sL m n ⟨0, hm⟩) a * S.T (sR m n j) (sL m n i) * S.rr (sL m n) * S.L (sR m n) hn 0 b := by
    simp only [TT, Finset.mul_sum, Finset.sum_mul]
  rw [e3, map_sum]
  simp only [map_sum, key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hmk]
end AW
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

section polys
/-- E ↦ (E / Y) as a polynomial in Y² -/
noncomputable def hh (E : k[X][X]) : k[X][X] := contract 2 (divX E)

theorem hh_coeff (E : k[X][X]) (j : ℕ) : (hh E).coeff j = E.coeff (2 * j + 1) := by
  rw [hh, coeff_contract (by norm_num), coeff_divX, mul_comm]
theorem hh_add (E E' : k[X][X]) : hh (E + E') = hh E + hh E' := by
  ext1 j; simp only [coeff_add, hh_coeff]
theorem hh_C_mul (q : k[X]) (E : k[X][X]) : hh (C q * E) = C q * hh E := by
  ext1 j; simp only [coeff_C_mul, hh_coeff]
theorem hh_sq (E : k[X][X]) : hh (X ^ 2 * E) = X * hh E := by
  ext1 j
  rw [hh_coeff]
  rcases j with _ | j
  · rw [coeff_X_pow_mul', if_neg (by norm_num), coeff_X_mul_zero]
  · rw [coeff_X_mul, hh_coeff, coeff_X_pow_mul', if_pos (by omega)]
    congr 1

theorem shift_mono (c x : k) (r : ℕ) : shift c (monomial r x) = C (C x) * (C X + C (C c) * X) ^ r := by
  rw [shift, aeval_monomial]; rfl
theorem shift_add (c : k) (f g : k[X]) : shift c (f + g) = shift c f + shift c g := by
  simp [shift]

/-- the odd part for monomials -/
noncomputable def OP (k : Type*) [Field k] (m n r s : ℕ) : k[X][X] :=
  (C X + C (C ((n : k) / 2)) * X) ^ r * (C X + C (C (-((m : k) / 2))) * X) ^ s -
    (C X + C (C (-((n : k) / 2))) * X) ^ r * (C X + C (C ((m : k) / 2)) * X) ^ s

theorem oddPart_mono (m n r s : ℕ) (x y : k) :
    oddPart (monomial r x) (monomial s y) m n = C (C (x * y)) * OP k m n r s := by
  rw [oddPart, shift_mono, shift_mono, shift_mono, shift_mono, OP, C_mul, C_mul]; ring

theorem oddPart_add_left (f f' g : k[X]) (m n : ℕ) :
    oddPart (f + f') g m n = oddPart f g m n + oddPart f' g m n := by
  simp only [oddPart, shift_add]; ring
theorem oddPart_add_right (f g g' : k[X]) (m n : ℕ) :
    oddPart f (g + g') m n = oddPart f g m n + oddPart f g' m n := by
  simp only [oddPart, shift_add]; ring

variable [CharZero k]
theorem half_id (c : k) : C (C c) = (2 : k[X][X]) * C (C (c / 2)) := by
  have : (2 : k[X][X]) = C (C 2) := by
    rw [show (2 : k) = 1 + 1 by norm_num]; simp only [C_add, C_1]; norm_num
  rw [this, ← C_mul, ← C_mul, mul_div_cancel₀ _ two_ne_zero]

theorem H1 (m n r s : ℕ) : C (C (m : k)) * hh (OP k m n (r + 1) s) + C (C (n : k)) * hh (OP k m n r (s + 1)) =
    C (C ((m + n : ℕ) : k)) * (C X * hh (OP k m n r s)) := by
  rw [← hh_C_mul, ← hh_C_mul, ← hh_C_mul, ← hh_C_mul, ← hh_add]
  congr 1
  have e : C (C ((m + n : ℕ) : k)) = C (C (m : k)) + C (C (n : k)) := by rw [Nat.cast_add, C_add, C_add]
  rw [e, half_id (m : k), half_id (n : k)]
  simp only [OP, C_neg]
  ring

theorem gen2 {B : Type*} [CommRing B] (x y μ ν : B) (r s : ℕ) :
    2 * μ * ((x + ν * y) ^ (r + 2) * (x + -μ * y) ^ s - (x + -ν * y) ^ (r + 2) * (x + μ * y) ^ s) +
    2 * ν * ((x + ν * y) ^ r * (x + -μ * y) ^ (s + 2) - (x + -ν * y) ^ r * (x + μ * y) ^ (s + 2)) =
    (2 * μ + 2 * ν) * (x * (x * ((x + ν * y) ^ r * (x + -μ * y) ^ s - (x + -ν * y) ^ r * (x + μ * y) ^ s))) +
    μ * ν * (2 * μ + 2 * ν) * (y ^ 2 * ((x + ν * y) ^ r * (x + -μ * y) ^ s - (x + -ν * y) ^ r * (x + μ * y) ^ s)) := by
  rw [pow_add, pow_add, pow_add, pow_add]
  generalize (x + ν * y) ^ r = a
  generalize (x + -μ * y) ^ s = b
  generalize (x + -ν * y) ^ r = c
  generalize (x + μ * y) ^ s = d
  ring

set_option maxHeartbeats 1000000 in
theorem H2 (m n r s : ℕ) : C (C (m : k)) * hh (OP k m n (r + 2) s) + C (C (n : k)) * hh (OP k m n r (s + 2)) +
    C (C ((((m : k) ^ 3 - m) + ((n : k) ^ 3 - n)) / 12)) * (X * hh (OP k m n r s)) =
    C (C ((m + n : ℕ) : k)) * (C X * (C X * hh (OP k m n r s))) +
      C (C ((((m + n : ℕ) : k) ^ 3 - (m + n : ℕ)) / 12)) * (X * hh (OP k m n r s)) := by
  have e : C (C ((m + n : ℕ) : k)) = C (C (m : k)) + C (C (n : k)) := by rw [Nat.cast_add, C_add, C_add]
  have e2 : C (C ((((m + n : ℕ) : k) ^ 3 - (m + n : ℕ)) / 12)) =
      C (C ((((m : k) ^ 3 - m) + ((n : k) ^ 3 - n)) / 12)) +
      C (C ((m : k) / 2)) * C (C ((n : k) / 2)) * (C (C (m : k)) + C (C (n : k))) := by
    simp only [← C_mul, ← C_add]
    congr 2
    push_cast; ring
  have key : C (C (m : k)) * hh (OP k m n (r + 2) s) + C (C (n : k)) * hh (OP k m n r (s + 2)) =
      C (C ((m + n : ℕ) : k)) * (C X * (C X * hh (OP k m n r s))) +
      C (C ((m : k) / 2) * C ((n : k) / 2) * (C (m : k) + C (n : k))) * (X * hh (OP k m n r s)) := by
    rw [← hh_sq]
    simp only [← hh_C_mul, ← hh_add]
    congr 1
    simp only [C_mul, C_add]
    rw [e, half_id (m : k), half_id (n : k)]
    simp only [OP, C_neg]
    exact gen2 _ _ _ _ _ _
  rw [key, e2]
  simp only [C_mul, C_add]
  generalize hh (OP k m n r s) = h
  generalize C (C ((m : k) / 2)) = μ
  generalize C (C ((n : k) / 2)) = ν
  generalize C (C ((m + n : ℕ) : k)) = t
  generalize C (C (m : k)) = m'
  generalize C (C (n : k)) = n'
  generalize (C (C ((((m : k) ^ 3 - m) + ((n : k) ^ 3 - n)) / 12)) : k[X][X]) = w
  ring

theorem H00 (m n : ℕ) : hh (OP k m n 0 0) = 0 := by
  ext1 j; rw [hh_coeff]; simp [OP]
theorem H10 (m n : ℕ) : hh (OP k m n 1 0) = monomial 0 (monomial 0 (n : k)) := by
  have : OP k m n 1 0 = C (C (n : k)) * X := by
    rw [half_id (n : k)]; simp only [OP, C_neg]; ring
  rw [this, hh_C_mul]
  have : hh (X : k[X][X]) = 1 := by
    ext1 j; rw [hh_coeff, coeff_X, coeff_one]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [this, mul_one]; rfl
end polys

namespace AW
section cyl
variable {F : SymFrob k 𝒜 ι} {N l : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F N R)
  (e : Fin l ↪ Fin N) (h0 : 0 < l)

theorem L_add (r : ℕ) (a b : A) : S.L e h0 r (a + b) = S.L e h0 r a + S.L e h0 r b := by
  simp only [L, map_add, add_mul]
theorem L_smul (r : ℕ) (c : k) (a : A) : S.L e h0 r (c • a) = c • S.L e h0 r a := by
  simp only [L, map_smul, smul_mul_assoc]
theorem L_zero (r : ℕ) : S.L e h0 r 0 = 0 := by simp [L]

/-- the element attached to a polynomial -/
noncomputable def Cy (P : A[X]) : R := P.sum fun r a => S.L e h0 r a

theorem Cy_add (P Q : A[X]) : S.Cy e h0 (P + Q) = S.Cy e h0 P + S.Cy e h0 Q :=
  sum_add_index _ _ _ (fun r => S.L_zero e h0 r) (fun r a b => S.L_add e h0 r a b)
theorem Cy_mono (r : ℕ) (a : A) : S.Cy e h0 (monomial r a) = S.L e h0 r a :=
  sum_monomial_index _ _ (S.L_zero e h0 r)

variable (φ : R →ₗ[k] k)
/-- the target functional -/
noncomputable def Th (c : A) (h : k[X][X]) : k :=
  φ (S.Cy e h0 (C c * h.eval₂ (mapRingHom (algebraMap k A)) (C (kappa F))))

theorem Th_add (c : A) (h h' : k[X][X]) : S.Th e h0 φ c (h + h') = S.Th e h0 φ c h + S.Th e h0 φ c h' := by
  rw [Th, eval₂_add, mul_add, Cy_add, map_add]; rfl
theorem Th_mono (c : A) (j i : ℕ) (x : k) : S.Th e h0 φ c (monomial j (monomial i x)) =
    x * φ (S.L e h0 i (c * kappa F ^ j)) := by
  rw [Th, eval₂_monomial, coe_mapRingHom, map_monomial, ← C_pow, monomial_mul_C, C_mul_monomial, Cy_mono,
    ← Algebra.smul_def, mul_smul_comm, L_smul, map_smul, smul_eq_mul]

theorem poly2_induct {P : k[X][X] → Prop} (ha : ∀ f g, P f → P g → P (f + g))
    (hm : ∀ j i x, P (monomial j (monomial i x))) (h : k[X][X]) : P h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => exact ha _ _ hp hq
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
    | monomial i x => exact hm _ _ _

theorem Th_smul (c : A) (q : k) (h : k[X][X]) : S.Th e h0 φ c (C (C q) * h) = q * S.Th e h0 φ c h := by
  induction h using poly2_induct with
  | ha f g hf hg => rw [mul_add, Th_add, Th_add, hf, hg, mul_add]
  | hm j i x => rw [C_mul_monomial, C_mul_monomial, Th_mono, Th_mono, mul_assoc]

theorem Th_kappa (c : A) (h : k[X][X]) : S.Th e h0 φ (kappa F * c) h = S.Th e h0 φ c (X * h) := by
  induction h using poly2_induct with
  | ha f g hf hg => rw [mul_add, Th_add, Th_add, hf, hg]
  | hm j i x =>
    rw [X_mul_monomial, Th_mono, Th_mono, ← kappa_center', mul_assoc, ← pow_succ']

theorem Th_zero (c : A) : S.Th e h0 φ c 0 = 0 := by
  have := S.Th_add e h0 φ c 0 0
  rw [add_zero] at this
  linear_combination -this

variable {φ} (hφ : S.IsTr φ) [CharZero k]
include hφ

theorem Th_P (he : Adj e) (hP : S.P = S.PP e) (c : A) (h : k[X][X]) :
    S.Th e h0 (φ.comp (LinearMap.mulLeft k S.P)) c h = l * S.Th e h0 φ c (C X * h) := by
  induction h using poly2_induct with
  | ha f g hf hg => rw [mul_add, Th_add, Th_add, hf, hg, mul_add]
  | hm j i x =>
    rw [C_mul_monomial, X_mul_monomial, Th_mono, Th_mono]
    have := S.half1 e hφ he h0 1 i (c * kappa F ^ j)
    rw [mul_one, mul_one] at this
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hP, this]; ring

theorem half3 (he : Adj e) {p : ZMod 2} {c : A} (hc : c ∈ 𝒜 p) (i : ℕ) :
    φ (S.pp e * S.L e h0 i c) = l * φ (S.L e h0 (i + 2) c) +
      ((l : k) ^ 3 - l) / 12 * φ (S.L e h0 i (kappa F * c)) := by
  have hr : ∀ i, Commute (S.rr e) (S.Av e ^ i) := fun i =>
    (show Commute (S.rr e) (S.Av e) from S.g_Av e he _).pow_right i
  have key := S.half e hφ he h0 hc (S.Av e ^ i) (zp := 0)
    (fun j => (show Commute (S.x (e j)) (S.Av e) from S.x_Av e _).pow_right i)
    (fun π => (show Commute (S.g (π.viaEmbedding e)) (S.Av e) from S.g_Av e he π).pow_right i)
    (fun j p' a' _ => by
      rw [sgn_zero_right, one_smul]
      exact (show Commute (S.t (e j) a') (S.Av e) from (S.Av_t e _ _).symm).pow_right i)
    (S.Hpow (S.HAv e) i)
  have e1 : ∀ c : A, S.L e h0 i c = S.t (e ⟨0, h0⟩) c * S.rr e * S.Av e ^ i := by
    intro c; rw [L, mul_assoc, ← (hr i).eq, mul_assoc]
  have e2 : S.L e h0 (i + 2) c = S.Av e ^ 2 * (S.t (e ⟨0, h0⟩) c * S.rr e) * S.Av e ^ i := by
    have h2 : Commute (S.Av e ^ 2) (S.t (e ⟨0, h0⟩) c) :=
      (show Commute (S.Av e) _ from S.Av_t e _ _).pow_left 2
    rw [← mul_assoc, h2.eq, L, add_comm i 2, pow_add, mul_assoc, mul_assoc, ← (hr i).eq]
    simp only [mul_assoc]
  rw [e1, e1, e2, ← mul_assoc]
  exact key

theorem kpow_mem {p : ZMod 2} {c : A} (hc : c ∈ 𝒜 p) (j : ℕ) : c * kappa F ^ j ∈ 𝒜 p := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    have := SetLike.mul_mem_graded ih (kappa_mem F)
    rwa [add_zero] at this

theorem Th_p2 (he : Adj e) (hP : S.p2 = S.pp e) {p : ZMod 2} {c : A} (hc : c ∈ 𝒜 p) (h : k[X][X]) :
    S.Th e h0 (φ.comp (LinearMap.mulLeft k S.p2)) c h = l * S.Th e h0 φ c (C X * (C X * h)) +
      ((l : k) ^ 3 - l) / 12 * S.Th e h0 φ c (X * h) := by
  induction h using poly2_induct with
  | ha f g hf hg => simp only [mul_add, Th_add, hf, hg]; ring
  | hm j i x =>
    rw [C_mul_monomial, X_mul_monomial, C_mul_monomial, X_mul_monomial, X_mul_monomial, Th_mono, Th_mono, Th_mono]
    have := S.half3 e h0 hφ he (S.kpow_mem hφ hc j) i
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hP, this, ← kappa_center', mul_assoc c, ← pow_succ]; ring
end cyl

section rec
variable {F : SymFrob k 𝒜 ι} {m n : ℕ} {R : Type*} [Ring R] [Algebra k R] (S : AW F (m + n) R)
  (hm : 0 < m) (hn : 0 < n)

/-- defect of the conjectured relation -/
noncomputable def vv (φ : R →ₗ[k] k) (p q : ZMod 2) (r s : ℕ) (a b : A) : k :=
  φ (S.L (sL m n) hm r a * S.L (sR m n) hn s b) -
      sgn k p q * φ (S.L (sL' m n) hn s b * S.L (sR' m n) hm r a) -
      S.Th (sA m n) (by omega) φ (diamond F q a b) (hh (OP k m n r s))

variable [CharZero k] (hcen : ∀ p, ∀ u ∈ S.H p, S.P * u = u * S.P ∧ S.p2 * u = u * S.p2)
include hcen

theorem trP {φ : R →ₗ[k] k} (hφ : S.IsTr φ) : S.IsTr (φ.comp (LinearMap.mulLeft k S.P)) := by
  intro p q u v hu hv
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [← mul_assoc, (hcen p u hu).1, mul_assoc, hφ _ _ _ _ hu (S.Hmul0 S.HP hv), mul_assoc]
theorem trp2 {φ : R →ₗ[k] k} (hφ : S.IsTr φ) : S.IsTr (φ.comp (LinearMap.mulLeft k S.p2)) := by
  intro p q u v hu hv
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [← mul_assoc, (hcen p u hu).2, mul_assoc, hφ _ _ _ _ hu (S.Hmul0 S.Hp2 hv), mul_assoc]

theorem vv1 {φ : R →ₗ[k] k} (hφ : S.IsTr φ) {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (r s : ℕ) :
    S.vv hm hn (φ.comp (LinearMap.mulLeft k S.P)) p q r s a b =
      m * S.vv hm hn φ p q (r + 1) s a b + n * S.vv hm hn φ p q r (s + 1) a b := by
  have h1 := S.two1 (sL m n) (sR m n) hφ (adj_strands _ _ _ _) (adj_strands _ _ _ _) hm hn dLR ha hb r s S.PP_split
  have h2 := S.two1 (sL' m n) (sR' m n) hφ (adj_strands _ _ _ _) (adj_strands _ _ _ _) hn hm dLR' hb ha s r
    S.PP_split'
  have h3 := S.Th_P (sA m n) (by omega) hφ (adj_strands _ _ _ _) (by
    rw [P, PP]; exact Finset.sum_congr rfl fun i _ => by rw [sA_apply]) (diamond F q a b) (hh (OP k m n r s))
  have h4 := congrArg (S.Th (sA m n) (by omega) φ (diamond F q a b)) (H1 (k := k) m n r s)
  rw [Th_add, Th_smul, Th_smul, Th_smul] at h4
  simp only [vv]
  rw [h3, ← h4, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    h1, h2]
  ring

theorem vv2 {φ : R →ₗ[k] k} (hφ : S.IsTr φ) {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (r s : ℕ) :
    S.vv hm hn (φ.comp (LinearMap.mulLeft k S.p2)) p q r s a b =
      m * S.vv hm hn φ p q (r + 2) s a b + n * S.vv hm hn φ p q r (s + 2) a b +
      ((m : k) ^ 3 - m) / 12 * S.vv hm hn φ p q r s (kappa F * a) b +
      ((n : k) ^ 3 - n) / 12 * S.vv hm hn φ p q r s a (kappa F * b) := by
  have h1 := S.two2 (sL m n) (sR m n) hφ (adj_strands _ _ _ _) (adj_strands _ _ _ _) hm hn dLR ha hb r s S.pp_split
  have h2 := S.two2 (sL' m n) (sR' m n) hφ (adj_strands _ _ _ _) (adj_strands _ _ _ _) hn hm dLR' hb ha s r
    S.pp_split'
  have h3 := S.Th_p2 (sA m n) (by omega) hφ (adj_strands _ _ _ _) (by
    rw [p2, pp]; exact Finset.sum_congr rfl fun i _ => by rw [sA_apply]) (diamond_mem F ha hb) (hh (OP k m n r s))
  have h4 := congrArg (S.Th (sA m n) (by omega) φ (diamond F q a b)) (H2 (k := k) m n r s)
  rw [Th_add, Th_add, Th_add, Th_smul, Th_smul, Th_smul, Th_smul, Th_smul] at h4
  simp only [vv]
  rw [h3, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    h1, h2, diamond_kappa, kappa_diamond, Th_kappa]
  linear_combination h4

theorem vv_zero : ∀ K : ℕ, ∀ r s : ℕ, r + s = K → ∀ φ : R →ₗ[k] k, S.IsTr φ → ∀ (p q : ZMod 2) (a b : A),
    a ∈ 𝒜 p → b ∈ 𝒜 q → S.vv hm hn φ p q r s a b = 0 := by
  have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnk : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmn : (m : k) + n ≠ 0 := by
    have : ((m + n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast at this; exact this
  have b0 : ∀ φ : R →ₗ[k] k, S.IsTr φ → ∀ (p q : ZMod 2) (a b : A),
      a ∈ 𝒜 p → b ∈ 𝒜 q → S.vv hm hn φ p q 0 0 a b = 0 := by
    intro φ hφ p q a b ha hb
    rw [vv, H00, Th_zero, S.base0 hφ hm hn ha hb, sub_zero]
  have b1 : ∀ φ : R →ₗ[k] k, S.IsTr φ → ∀ (p q : ZMod 2) (a b : A),
      a ∈ 𝒜 p → b ∈ 𝒜 q → S.vv hm hn φ p q 1 0 a b = 0 := by
    intro φ hφ p q a b ha hb
    rw [vv, H10, Th_mono, S.base1 hφ hm hn ha hb, pow_zero, mul_one, sub_self]
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro r s hrs φ hφ p q a b ha hb
    rcases K with _ | _ | K
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      exact b0 φ hφ p q a b ha hb
    · have h1 := S.vv1 hm hn hcen hφ ha hb 0 0
      rw [b0 _ (S.trP hcen hφ) p q a b ha hb, zero_add, b1 φ hφ p q a b ha hb, mul_zero, zero_add] at h1
      have h2 : S.vv hm hn φ p q 0 1 a b = 0 := by
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact absurd h hnk
        · exact h
      rcases r with _ | r
      · obtain rfl : s = 1 := by omega
        exact h2
      · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
        exact b1 φ hφ p q a b ha hb
    · have hka : kappa F * a ∈ 𝒜 p := by
        have := SetLike.mul_mem_graded (kappa_mem F) ha; rwa [zero_add] at this
      have hkb : kappa F * b ∈ 𝒜 q := by
        have := SetLike.mul_mem_graded (kappa_mem F) hb; rwa [zero_add] at this
      have main : ∀ r' s', r' + s' = K → S.vv hm hn φ p q (r' + 2) s' a b = 0 ∧
          S.vv hm hn φ p q (r' + 1) (s' + 1) a b = 0 ∧ S.vv hm hn φ p q r' (s' + 2) a b = 0 := by
        intro r' s' h'
        have h1 := S.vv1 hm hn hcen hφ ha hb (r' + 1) s'
        have h2 := S.vv1 hm hn hcen hφ ha hb r' (s' + 1)
        have h3 := S.vv2 hm hn hcen hφ ha hb r' s'
        rw [ih (K + 1) (by omega) _ _ (by omega) _ (S.trP hcen hφ) p q a b ha hb] at h1 h2
        rw [ih K (by omega) _ _ h' _ (S.trp2 hcen hφ) p q a b ha hb,
          ih K (by omega) _ _ h' _ hφ p q _ b hka hb, ih K (by omega) _ _ h' _ hφ p q a _ ha hkb] at h3
        have e1 : (m : k) * (m + n) * S.vv hm hn φ p q (r' + 2) s' a b = 0 := by
          linear_combination (-(m : k)) * h1 + (n : k) * h2 - (n : k) * h3
        have g1 : S.vv hm hn φ p q (r' + 2) s' a b = 0 := by
          rcases mul_eq_zero.1 e1 with h | h
          · exact absurd h (mul_ne_zero hmk hmn)
          · exact h
        have g2 : S.vv hm hn φ p q (r' + 1) (s' + 1) a b = 0 := by
          have : (n : k) * S.vv hm hn φ p q (r' + 1) (s' + 1) a b = 0 := by
            have h1' := h1; rw [show r' + 1 + 1 = r' + 2 from rfl, g1] at h1'; linear_combination -h1'
          exact (mul_eq_zero.1 this).resolve_left hnk
        have g3 : S.vv hm hn φ p q r' (s' + 2) a b = 0 := by
          have : (n : k) * S.vv hm hn φ p q r' (s' + 2) a b = 0 := by
            have h2' := h2; rw [show s' + 1 + 1 = s' + 2 from rfl, g2] at h2'; linear_combination -h2'
          exact (mul_eq_zero.1 this).resolve_left hnk
        exact ⟨g1, g2, g3⟩
      rcases r with _ | _ | r
      · obtain rfl : s = K + 2 := by omega
        exact (main 0 K (by omega)).2.2
      · obtain rfl : s = K + 1 := by omega
        exact (main 0 K (by omega)).2.1
      · exact (main r s (by omega)).1
end rec
end AW
end OMA.Pf

namespace OMA.Pf
open OMA.S_arxiv_2007_02732_c2 Polynomial Equiv

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (F : SymFrob k 𝒜 ι)

theorem rel {N : ℕ} {x y : FreeAlgebra k (Gen A N)} (h : Rel F N x y) :
    RingQuot.mkAlgHom k (Rel F N) x = RingQuot.mkAlgHom k (Rel F N) y := RingQuot.mkAlgHom_rel k h

/-- AWA_N(A) satisfies the relations. -/
noncomputable def SS (N : ℕ) : AW F N (AWA F N) where
  x := dot F
  g := perm F
  t i :=
    { toFun := tok F i
      map_add' := fun a b => by
        have := rel F (Rel.tok_add (F := F) i a b); rwa [map_add] at this
      map_smul' := fun c a => by
        have := rel F (Rel.tok_smul (F := F) i c a); rwa [map_smul] at this }
  H p :=
    { carrier := {u | Homog F N p u}
      add_mem' := fun ha hb => Homog.add _ _ _ ha hb
      zero_mem' := Homog.zero _
      smul_mem' := fun c _ ha => Homog.smul _ c _ ha }
  g_one := by have := rel F (Rel.perm_one (F := F) (N := N)); rwa [map_one] at this
  g_mul π σ := by have := rel F (Rel.perm_mul (F := F) π σ); rwa [map_mul] at this
  t_one i := by have := rel F (Rel.tok_one (F := F) i); rwa [map_one] at this
  t_mul i a b := by have := rel F (Rel.tok_mul (F := F) i a b); rwa [map_mul] at this
  t_comm i j hij p q a b ha hb := by
    have := rel F (Rel.tok_comm (F := F) i j hij p q a b ha hb)
    rwa [map_mul, map_smul, map_mul] at this
  x_comm i j := by have := rel F (Rel.dot_comm (F := F) i j); rwa [map_mul, map_mul] at this
  x_t i j a := by have := rel F (Rel.dot_tok (F := F) i j a); rwa [map_mul, map_mul] at this
  g_t π i a := by have := rel F (Rel.perm_tok (F := F) π i a); rwa [map_mul, map_mul] at this
  far i j l h h1 h2 := by
    have := rel F (Rel.swap_far (F := F) i j l h h1 h2); rwa [map_mul, map_mul] at this
  left i j h := by
    have := rel F (Rel.swap_left (F := F) i j h)
    simp only [map_mul, map_sub, map_sum] at this; exact this
  right i j h := by
    have := rel F (Rel.swap_right (F := F) i j h)
    simp only [map_mul, map_add, map_sum] at this; exact this
  Hx i := Homog.dot i
  Hg π := Homog.perm π
  Ht i p a ha := Homog.tok i p a ha
  Hmul p q u v hu hv := Homog.mul p q u v hu hv

theorem SS_cen (N : ℕ) : ∀ p, ∀ u ∈ (SS F N).H p, (SS F N).P * u = u * (SS F N).P ∧
    (SS F N).p2 * u = u * (SS F N).p2 := by
  intro p u hu
  replace hu : Homog F N p u := hu
  induction hu with
  | dot i => exact ⟨(SS F N).P_x i, (SS F N).p2_x i⟩
  | perm π => exact ⟨((SS F N).g_P π).symm, ((SS F N).g_p2 π).symm⟩
  | tok i p a _ => exact ⟨(SS F N).P_tok i a, (SS F N).p2_tok i a⟩
  | mul p q u v _ _ hu hv =>
    exact ⟨by rw [← mul_assoc, hu.1, mul_assoc, hv.1, mul_assoc], by rw [← mul_assoc, hu.2, mul_assoc, hv.2, mul_assoc]⟩
  | zero p => exact ⟨by simp, by simp⟩
  | add p u v _ _ hu hv =>
    exact ⟨by rw [mul_add, hu.1, hv.1, add_mul], by rw [mul_add, hu.2, hv.2, add_mul]⟩
  | smul p c u _ hu =>
    exact ⟨by rw [mul_smul_comm, hu.1, smul_mul_assoc], by rw [mul_smul_comm, hu.2, smul_mul_assoc]⟩

theorem cls_tr (N : ℕ) (ψ : Cocenter F N →ₗ[k] k) : (SS F N).IsTr (ψ.comp (cls F N)) := by
  intro p q u v hu hv
  have : cls F N (u * v) = sgn k p q • cls F N (v * u) := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨p, q, u, v, hu, hv, rfl⟩)
  rw [LinearMap.comp_apply, this, map_smul]; rfl

theorem cyc_eq (N o l : ℕ) (hl : 0 < l) (h : o + l ≤ N) (P : A[X]) :
    cyc F N o l hl h P = (SS F N).Cy (strands N o l h) hl P := rfl

theorem star_eq (f g : k[X]) (m n : ℕ) :
    star F f g m n = (hh (oddPart f g m n)).eval₂ (mapRingHom (algebraMap k A)) (C (kappa F)) := rfl

theorem Cy_f {N l : ℕ} (e : Fin l ↪ Fin N) (h0 : 0 < l) (a : A) (r : ℕ) (x : k) :
    (SS F N).Cy e h0 (C a * (monomial r x).map (algebraMap k A)) = x • (SS F N).L e h0 r a := by
  rw [map_monomial, C_mul_monomial, AW.Cy_mono, ← AW.L_smul, Algebra.smul_def, Algebra.commutes]

theorem main_aux [CharZero k] (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (p q : ZMod 2)
    (a b : A) (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (φ : AWA F (m + n) →ₗ[k] k) (hφ : (SS F (m + n)).IsTr φ)
    (f g : k[X]) :
    φ ((SS F (m + n)).Cy (sL m n) hm (C a * f.map (algebraMap k A)) *
      (SS F (m + n)).Cy (sR m n) hn (C b * g.map (algebraMap k A))) -
    sgn k p q * φ ((SS F (m + n)).Cy (sL' m n) hn (C b * g.map (algebraMap k A)) *
      (SS F (m + n)).Cy (sR' m n) hm (C a * f.map (algebraMap k A))) =
    (SS F (m + n)).Th (sA m n) (by omega) φ (diamond F q a b) (hh (oddPart f g m n)) := by
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' =>
    rw [oddPart_add_left, hh_add, AW.Th_add, ← hf, ← hf', Polynomial.map_add, mul_add, AW.Cy_add, AW.Cy_add,
      add_mul, mul_add, map_add, map_add]
    ring
  | monomial r x =>
    induction g using Polynomial.induction_on' with
    | add g g' hg hg' =>
      rw [oddPart_add_right, hh_add, AW.Th_add, ← hg, ← hg', Polynomial.map_add, mul_add, AW.Cy_add, AW.Cy_add,
        add_mul, mul_add, map_add, map_add]
      ring
    | monomial s y =>
      have h := (SS F (m + n)).vv_zero hm hn (SS_cen F _) (r + s) r s rfl φ hφ p q a b ha hb
      rw [AW.vv] at h
      rw [oddPart_mono, hh_C_mul, AW.Th_smul, Cy_f, Cy_f, Cy_f, Cy_f]
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
      linear_combination (x * y) * h

end OMA.Pf

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02732_c2.main := by
  intro k _ _ A _ _ 𝒜 _ ι _ _ F m n hm hn p q a b ha hb f g
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ψ
  have h := OMA.Pf.main_aux F m n hm hn p q a b ha hb (ψ.comp (OMA.S_arxiv_2007_02732_c2.cls F (m + n))) (OMA.Pf.cls_tr F _ ψ) f g
  rw [map_sub, map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  exact h

