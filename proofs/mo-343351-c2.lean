import OMAStatements.S_mo_343351_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-343351-c2.lean (declaration OMA.S_mo_343351_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Put R = r in ZMod p. From r^q ≡ 1 (mod p), R^q = 1, so R is a unit; let u = R⁻¹. Send a to
-- the permutation A : x ↦ x + 1 of ZMod p and b to B : x ↦ u·x. Then A^p = 1 (p = 0 in ZMod p),
-- B^(q^m) = 1 (u^q = 1 and m ≥ 1), and B⁻¹AB = A^r because A(Bx) = ux + 1 = u(x + R) = B(A^r x).
-- So a ↦ A, b ↦ B defines a homomorphism from the presented group. A cyclic group is commutative,
-- so AB = BA; at 0 this gives 1 = u, hence R = 1, i.e. r ≡ 1 (mod p), contradicting r % p ≠ 1.

namespace W74mo343351

open OMA.S_mo_343351_c2

variable {p : ℕ} (u : (ZMod p)ˣ)

/-- `x ↦ x + 1`. -/
def A : Equiv.Perm (ZMod p) := Equiv.addRight 1

/-- `x ↦ u * x`. -/
def B : Equiv.Perm (ZMod p) := MulAction.toPermHom (ZMod p)ˣ (ZMod p) u

theorem A_apply (x : ZMod p) : (A : Equiv.Perm (ZMod p)) x = x + 1 := rfl

theorem B_apply (x : ZMod p) : B u x = (u : ZMod p) * x := rfl

theorem A_pow_apply (n : ℕ) (x : ZMod p) : ((A : Equiv.Perm (ZMod p)) ^ n) x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, A_apply]
    push_cast
    ring

theorem B_pow (n : ℕ) : B u ^ n = B (u ^ n) := by
  unfold B
  rw [map_pow]

end W74mo343351

open W74mo343351 OMA.S_mo_343351_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_343351_c2.main := by
  intro p q m r hp hq _ hm hr hrq
  haveI : Fact p.Prime := ⟨hp⟩
  set R : ZMod p := (r : ZMod p) with hRdef
  have hRq : R ^ q = 1 := by
    have h : ((r ^ q : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hrq, Nat.cast_one]
    rw [hRdef]
    exact_mod_cast h
  have hR0 : R ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero] at hRq
    exact zero_ne_one hRq
  have hR1 : R ≠ 1 := by
    intro h
    apply hr
    have h2 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [Nat.cast_one]; exact h
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rw [h2]
    exact Nat.mod_eq_of_lt hp.one_lt
  set v : (ZMod p)ˣ := Units.mk0 R hR0 with hv
  have hvR : (v : ZMod p) = R := Units.val_mk0 hR0
  have hvq : v ^ q = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hvR, hRq, Units.val_one]
  set u : (ZMod p)ˣ := v⁻¹ with hu
  have huR : (u : ZMod p) * R = 1 := by
    rw [← hvR, hu, Units.inv_mul]
  have huqm : u ^ (q ^ m) = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hu, inv_pow, pow_succ', pow_mul, hvq, one_pow, inv_one]
  let f : Fin 2 → Equiv.Perm (ZMod p) := ![A, B u]
  have hf : ∀ x ∈ rels p q m r, FreeGroup.lift f x = 1 := by
    intro x hx
    unfold rels at hx
    rcases hx with rfl | rfl | hx
    · rw [map_pow, FreeGroup.lift_apply_of]
      ext y
      show ((A : Equiv.Perm (ZMod p)) ^ p) y = y
      rw [A_pow_apply, ZMod.natCast_self, add_zero]
    · rw [map_pow, FreeGroup.lift_apply_of]
      show B u ^ (q ^ m) = 1
      rw [B_pow, huqm]
      unfold B
      exact map_one _
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      show (B u)⁻¹ * A * B u * (A ^ r)⁻¹ = 1
      rw [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul]
      ext y
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, A_apply, B_apply, A_pow_apply, B_apply,
        ← hRdef, mul_add, huR]
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := PresentedGroup (rels p q m r))
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg (PresentedGroup.of 0))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg (PresentedGroup.of 1))
  have hc : (PresentedGroup.of 0 : PresentedGroup (rels p q m r)) * PresentedGroup.of 1 =
      PresentedGroup.of 1 * PresentedGroup.of 0 := by
    rw [← hi, ← hj, zpow_mul_comm]
  have hc2 := congrArg (fun σ => (PresentedGroup.toGroup hf σ) 0) hc
  simp only [map_mul, PresentedGroup.toGroup.of] at hc2
  change (A : Equiv.Perm (ZMod p)) (B u 0) = B u (A 0) at hc2
  rw [A_apply, B_apply, A_apply, B_apply, mul_zero, zero_add, mul_one] at hc2
  apply hR1
  have hu1 : u = 1 := Units.ext (by rw [← hc2, Units.val_one])
  have hv1 : v = 1 := by rw [← inv_inv v, ← hu, hu1, inv_one]
  rw [← hvR, hv1, Units.val_one]
