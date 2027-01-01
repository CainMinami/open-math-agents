import OMAStatements.S_mo_272637_c2
import Mathlib

namespace Mo272637Aux

open OMA.S_mo_272637_c2

/-- The `(c,d)` coordinates of a rectangle point are recovered from the point. -/
theorem coord {q m c d : ℤ} (hq : q ≠ 0) (p : ℤ × ℤ) (h : point q m c d = p) :
    d = p.2 ∧ c = (p.1 - m * p.2) / q := by
  subst h
  refine ⟨rfl, ?_⟩
  show c = (c * q + d * m - m * d) / q
  rw [show c * q + d * m - m * d = c * q by ring, Int.mul_ediv_cancel _ hq]

/-- Every lattice point is `c V₁ + d V₂` for the coordinates read off from it. -/
theorem point_coord {q m : ℤ} (hq : q ≠ 0) {p : ℤ × ℤ} (hp : p ∈ specialQ q m) :
    point q m ((p.1 - m * p.2) / q) p.2 = p := by
  have hdvd : q ∣ p.1 - m * p.2 := hp
  have : (p.1 - m * p.2) / q * q = p.1 - m * p.2 := Int.ediv_mul_cancel hdvd
  refine Prod.ext ?_ rfl
  show (p.1 - m * p.2) / q * q + p.2 * m = p.1
  rw [this]; ring

theorem mem_specialQ {q m : ℤ} (c d : ℤ) : point q m c d ∈ specialQ q m :=
  ⟨c, by show c * q + d * m - m * d = q * c; ring⟩

end Mo272637Aux

open Mo272637Aux OMA.S_mo_272637_c2

theorem OMA.solution : type_of% @OMA.S_mo_272637_c2.main := by
  intro q m hq
  refine ⟨fun c d => mem_specialQ c d, ?_, ?_, ?_⟩
  · -- unique coordinates
    intro p hp
    refine ⟨((p.1 - m * p.2) / q, p.2), point_coord hq hp, ?_⟩
    rintro ⟨c, d⟩ h
    obtain ⟨hd, hc⟩ := coord hq p h
    exact Prod.ext hc hd
  · -- the rectangle is exactly a coordinate test
    intro C D p
    constructor
    · rintro ⟨c, d, hc1, hc2, hd1, hd2, heq⟩
      obtain ⟨hd, hc⟩ := coord hq p heq
      refine ⟨heq ▸ mem_specialQ c d, ?_, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨hmem, h1, h2, h3, h4⟩
      exact ⟨(p.1 - m * p.2) / q, p.2, h1, h2, h3, h4, point_coord hq hmem⟩
  · -- infinitely many primitive lattice points are outside any rectangle
    intro C D
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => point q m (C + 1 + (k : ℤ)) 1) ?_ ?_
    · intro a b hab
      have h1 : (C + 1 + (a : ℤ)) * q + 1 * m = (C + 1 + (b : ℤ)) * q + 1 * m :=
        congrArg Prod.fst hab
      have h2 : (C + 1 + (a : ℤ)) * q = (C + 1 + (b : ℤ)) * q := by linarith
      have h3 : (C + 1 + (a : ℤ)) = C + 1 + (b : ℤ) := mul_right_cancel₀ hq h2
      have h4 : (a : ℤ) = (b : ℤ) := by linarith
      exact_mod_cast h4
    · intro k
      refine ⟨mem_specialQ _ _, ?_, ?_⟩
      · rintro ⟨c, d, hc1, hc2, hd1, hd2, heq⟩
        obtain ⟨hd, hc⟩ := coord hq _ heq
        have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
        have hc' : c = C + 1 + (k : ℤ) := by
          rw [hc]
          show ((C + 1 + (k : ℤ)) * q + 1 * m - m * 1) / q = C + 1 + (k : ℤ)
          rw [show (C + 1 + (k : ℤ)) * q + 1 * m - m * 1 = (C + 1 + (k : ℤ)) * q by ring,
            Int.mul_ediv_cancel _ hq]
        omega
      · exact isCoprime_one_right

