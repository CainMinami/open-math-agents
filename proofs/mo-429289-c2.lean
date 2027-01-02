import OMAStatements.S_mo_429289_c2
import Mathlib

open Polynomial OMA.S_mo_429289_c2

namespace P429289

theorem cyc4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  rw [h]
  ring

theorem zz : ζ 4 * ζ 4 = -1 := by
  have h : AdjoinRoot.mk (cyclotomic 4 ℤ) (X ^ 2 + 1) = 0 := by
    rw [← cyc4]; exact AdjoinRoot.mk_self
  have h2 : AdjoinRoot.mk (cyclotomic 4 ℤ) (X ^ 2 + 1) = ζ 4 * ζ 4 + 1 := by
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one, sq]
  rw [h2] at h
  exact eq_neg_of_add_eq_zero_left h

abbrev G := ℤ√(-1)

noncomputable def φ : CycloInt 4 →+* G :=
  AdjoinRoot.lift (Int.castRingHom G) Zsqrtd.sqrtd (by
    rw [cyc4]; simp [eval₂_add, eval₂_pow]; ext <;> simp [sq])

noncomputable def ψ : G →+* CycloInt 4 :=
  Zsqrtd.lift ⟨ζ 4, by rw [zz]; simp⟩

theorem φζ : φ (ζ 4) = Zsqrtd.sqrtd := AdjoinRoot.lift_root _

theorem ψs : ψ Zsqrtd.sqrtd = ζ 4 := by simp [ψ]

theorem ψφ (x : CycloInt 4) : ψ (φ x) = x := by
  have : ψ.comp φ = RingHom.id _ :=
    AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) (by simp [φζ, ψs])
  exact congrArg (fun f => f x) this

theorem φψ (z : G) : φ (ψ z) = z := by
  have : φ.comp ψ = RingHom.id _ := Zsqrtd.hom_ext _ _ (by simp [φζ, ψs])
  exact congrArg (fun f => f z) this

theorem φab (a b : ℤ) : φ ((a : CycloInt 4) + (b : CycloInt 4) * ζ 4) = ⟨a, b⟩ := by
  rw [map_add, map_mul, map_intCast, map_intCast, φζ, Zsqrtd.decompose, mul_comm]

theorem units (u : G) (hu : IsUnit u) : u = 1 ∨ u = -1 ∨ u = Zsqrtd.sqrtd ∨ u = -Zsqrtd.sqrtd := by
  have h := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).2 hu
  rw [Zsqrtd.norm_def] at h
  have h1 : u.re * u.re + u.im * u.im = 1 := by linarith
  have hr : u.re ≤ 1 ∧ -1 ≤ u.re := by constructor <;> nlinarith [mul_self_nonneg u.im]
  have hi : u.im ≤ 1 ∧ -1 ≤ u.im := by constructor <;> nlinarith [mul_self_nonneg u.re]
  have : (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨ (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
    obtain ⟨r1, r2⟩ := hr
    obtain ⟨i1, i2⟩ := hi
    interval_cases hre : u.re <;> interval_cases him : u.im <;> simp_all
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · left; ext <;> simp [a, b]
  · right; left; ext <;> simp [a, b]
  · right; right; left; ext <;> simp [a, b]
  · right; right; right; ext <;> simp [a, b]

theorem ζunit (n : ℕ) : IsUnit (ζ n) := by
  obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
  have h : AdjoinRoot.mk (cyclotomic n ℤ) (X ^ n - 1) = 0 := by
    rw [hg, map_mul, AdjoinRoot.mk_self, zero_mul]
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (1 : CycloInt 0) = 0 := by
      have := AdjoinRoot.mk_self (f := cyclotomic 0 ℤ)
      rwa [cyclotomic_zero, map_one] at this
    have : Subsingleton (CycloInt 0) := subsingleton_of_zero_eq_one h0.symm
    exact isUnit_of_subsingleton _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ'] at h
    exact IsUnit.of_mul_eq_one _ h

end P429289

open P429289 in
theorem OMA.solution : type_of% @OMA.S_mo_429289_c2.main := by
  refine ⟨fun n p k => ?_, fun x => ?_, fun a b c d => ?_⟩
  · have hu : IsUnit (ζ n ^ k) := (ζunit n).pow k
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := hu
      exact ⟨u, by rw [hu, mul_comm]⟩
    · obtain ⟨u, hu⟩ := hu.neg
      exact ⟨u, by rw [hu, mul_neg, mul_comm]⟩
  · refine ⟨((φ x).re, (φ x).im), ?_, ?_⟩
    · apply_fun φ using (Function.LeftInverse.injective ψφ)
      dsimp only
      rw [φab]
    · rintro ⟨a', b'⟩ h
      have := congrArg φ h
      rw [φab] at this
      rw [this]
  · have key : ∀ p q : CycloInt 4, φ p = φ q → p = q := fun p q h => by rw [← ψφ p, h, ψφ]
    constructor
    · rintro ⟨u, hu⟩
      have hu' := units (φ u) (u.isUnit.map φ)
      have hq := congrArg φ hu
      rw [map_mul, φab, φab] at hq
      rcases hu' with h | h | h | h <;> rw [h] at hq
      · left; simp [Zsqrtd.ext_iff] at hq; omega
      · right; left; simp [Zsqrtd.ext_iff] at hq; omega
      · right; right; left; simp [Zsqrtd.ext_iff] at hq; omega
      · right; right; right; simp [Zsqrtd.ext_iff] at hq; omega
    · have hz : IsUnit (ζ 4) := ζunit 4
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · refine ⟨-1, ?_⟩
        push_cast; ring
      · obtain ⟨u, hu⟩ := hz
        refine ⟨u, key _ _ ?_⟩
        rw [map_mul, φab, φab, hu, φζ]
        ext <;> simp
      · obtain ⟨u, hu⟩ := hz.neg
        refine ⟨u, key _ _ ?_⟩
        rw [map_mul, φab, φab, hu, map_neg, φζ]
        ext <;> simp
