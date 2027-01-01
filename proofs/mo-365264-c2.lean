import OMAStatements.S_mo_365264_c2
import Mathlib

open Matrix OMA.S_mo_365264_c2

namespace W4b365264

theorem nofix (n : ℕ) (F : Type) [Field F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (hn : 2 ≤ n)
    (f : GL (Fin n) F → ℂ) (hf : f ∈ indU n F ψ) (hx : ∀ g x, f (g * x) = f g) : f = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h
    push_neg at h
    exact hψ (by ext t; simpa using h t)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let u : GL (Fin n) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (transvection i j t)
    (by rw [det_transvection_of_ne i j hij]; exact one_ne_zero)
  have hu (a b : Fin n) : (u : Matrix (Fin n) (Fin n) F) a b
      = (if a = b then 1 else 0) + if i = a ∧ j = b then t else 0 := by
    change transvection i j t a b = _
    simp [transvection, Matrix.one_apply, Matrix.single_apply]
  have uu : IsUnip n F u := by
    constructor
    · intro a
      rw [hu, if_pos rfl, if_neg, add_zero]
      rintro ⟨h1, h2⟩
      exact hij (h1.trans h2.symm)
    · intro a b hab
      rw [hu, if_neg hab.ne', if_neg, add_zero]
      rintro ⟨rfl, rfl⟩
      simp [i, j, Fin.lt_def] at hab
  have th : theta n F ψ u = ψ t := by
    unfold theta
    congr 1
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [if_pos (by simp [i, j]), hu, if_neg hij, if_pos ⟨rfl, rfl⟩, zero_add]
    · intro b _ hb
      split_ifs with h
      · exact absurd (Fin.ext (by simpa [i, j] using h)) hb
      · rfl
    · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      split_ifs with h
      · rw [hu, if_neg, if_neg, add_zero]
        · exact fun h' => ha h'.1.symm
        · rintro rfl
          omega
      · rfl
    · simp
  funext g
  have h1 := hf u uu g
  have h2 : f (u * g) = f g := by
    have := hx g (g⁻¹ * (u * g))
    rwa [mul_inv_cancel_left] at this
  rw [h2, th] at h1
  have : (1 - ψ t) * f g = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm ht))

end W4b365264

theorem OMA.solution : type_of% @OMA.S_mo_365264_c2.main := by
  refine ⟨?_, fun n F _ ψ hψ hn f hf hx => W4b365264.nofix n F ψ hψ hn f hf hx⟩
  intro n F _ _ ψ hψ
  constructor
  · rintro ⟨T, inj, eqv⟩
    by_contra hn
    let c : indN n F := ⟨fun _ => 1, fun _ _ _ => rfl⟩
    have h0 : (T c).1 = 0 := W4b365264.nofix n F ψ hψ (by omega) _ (T c).2
      fun g x => (eqv c c x (fun _ => rfl) g).symm
    have : T c = T 0 := by rw [map_zero]; exact Subtype.ext h0
    have := congrFun (congrArg Subtype.val (inj this)) 1
    simp [c] at this
  · intro hn
    have sub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
    have hle : indN n F ≤ indU n F ψ := by
      intro f _ u hu g
      have h1 : u = 1 := by
        ext i j
        rw [Subsingleton.elim j i, hu.1 i]
        simp
      subst h1
      have : theta n F ψ 1 = 1 := by
        unfold theta
        rw [Finset.sum_eq_zero, AddChar.map_zero_eq_one]
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        have := congrArg Fin.val (Subsingleton.elim i j)
        omega
      rw [this, one_mul, one_mul]
    exact ⟨Submodule.inclusion hle, Submodule.inclusion_injective hle, fun a b x h g => h g⟩
