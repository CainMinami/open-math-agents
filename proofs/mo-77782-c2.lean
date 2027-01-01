import OMAStatements.S_mo_77782_c2
import Mathlib

open OMA.S_mo_77782_c2

namespace W16Dual

variable {k : Type} [Field k]

lemma unit_of_fst {x : DualNumber k} (h : x.fst ≠ 0) : IsUnit x :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

lemma idem_eq {X : Ideal (DualNumber k)} (hX : X * X = X) (hne : X ≠ ⊤) : X = ⊥ := by
  have hfst : ∀ x ∈ X, x.fst = 0 := by
    intro x hx
    by_contra h
    exact hne (Ideal.eq_top_of_isUnit_mem X hx (unit_of_fst h))
  rw [← hX, eq_bot_iff]
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  rw [Ideal.mem_bot]
  ext
  · simp [hfst x hx]
  · simp [hfst x hx, hfst y hy]

lemma eps_ne : (DualNumber.eps : DualNumber k) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

end W16Dual

open W16Dual in
theorem OMA.solution : type_of% @OMA.S_mo_77782_c2.main := by
  intro k _ ⟨n, I, ts, h0, hn, hchain⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [h0] at hn
    exact top_ne_bot hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  obtain ⟨hlt, hH⟩ := hchain m (Nat.lt_succ_self m)
  let _ := ts (m + 1)
  set B := I (m + 1) with hB
  set f := Ideal.Quotient.mk B
  have hcm : ∀ X : Ideal (DualNumber k), Ideal.comap f (Ideal.map f X) = X := by
    intro X
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, hn, sup_bot_eq]
  have hidem : I m * I m = I m := by
    have h2 := hH.2.1
    have hm2 := Ideal.map_mul f (I m) (I m)
    erw [← hm2] at h2
    rw [← hcm (I m * I m), h2, hcm]
  have htop : I m = ⊤ := by
    by_contra hne
    have := idem_eq hidem hne
    rw [this, hn] at hlt
    exact lt_irrefl _ hlt
  have hm : m = 0 := by
    by_contra hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have := (hchain j (by omega)).1
    rw [htop] at this
    exact not_top_lt this
  subst hm
  have h3 := hH.2.2.2
  rw [htop, Ideal.map_top] at h3
  have hj : f DualNumber.eps ∈ Ring.jacobson (DualNumber k ⧸ B) := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, hu⟩ := unit_of_fst (x := w * DualNumber.eps + 1) (by simp)
    set v : DualNumber k := ((u⁻¹ : (DualNumber k)ˣ) : DualNumber k) with hv
    refine ⟨f v, ?_⟩
    rw [Ideal.mem_bot]
    change f v * f w * f DualNumber.eps + f v - 1 = 0
    rw [← map_mul, ← map_mul, ← map_add, ← map_one f, ← map_sub]
    have : v * w * DualNumber.eps + v - 1 = 0 := by
      have h1 : v * w * DualNumber.eps + v = v * (u : DualNumber k) := by
        rw [hu]; ring
      rw [h1, hv, Units.inv_mul, sub_self]
    rw [this, map_zero]
  have hmem : f DualNumber.eps ∈ (⊤ : Ideal (DualNumber k ⧸ B)) * Ring.jacobson (DualNumber k ⧸ B) * ⊤ := by
    have := Ideal.mul_mem_mul (Ideal.mul_mem_mul (Submodule.mem_top (x := (1 : DualNumber k ⧸ B))) hj)
      (Submodule.mem_top (x := (1 : DualNumber k ⧸ B)))
    simpa using this
  rw [h3, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hn, Ideal.mem_bot] at hmem
  exact eps_ne hmem
