import OMAStatements.S_mo_339869_c2
import Mathlib

open OMA.S_mo_339869_c2 MvPolynomial

namespace W339869

variable {k : Type} [CommRing k]

abbrev A (k : Type) [CommRing k] := DualNumber k
abbrev R (k : Type) [CommRing k] := MvPolynomial (Fin 3) (DualNumber k)

noncomputable abbrev ι : MvPolynomial (Fin 3) k →+* R k := map (algebraMap k (DualNumber k))

lemma ee : (C DualNumber.eps : R k) * C DualNumber.eps = 0 := by
  rw [← C_mul, DualNumber.eps_mul_eps, C_0]

lemma congr_eps (g : MvPolynomial (Fin 2) (DualNumber k)) (v w : Fin 2 → R k)
    (h : ∀ i, ∃ r, v i - w i = C DualNumber.eps * r) :
    ∃ r, aeval v g - aeval w g = C DualNumber.eps * r := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp; obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, by simp only [map_add]; linear_combination hr + hs⟩
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp; obtain ⟨s, hs⟩ := h i
    refine ⟨r * v i + aeval w p * s, ?_⟩
    simp only [map_mul, aeval_X]
    linear_combination v i * hr + aeval w p * hs

lemma kill (g : MvPolynomial (Fin 2) (DualNumber k)) (v w : Fin 2 → R k)
    (h : ∀ i, ∃ r, v i - w i = C DualNumber.eps * r) :
    C DualNumber.eps * aeval v g = C DualNumber.eps * aeval w g := by
  obtain ⟨r, hr⟩ := congr_eps g v w h
  linear_combination C DualNumber.eps * hr + r * (ee (k := k))

lemma ev_ι (f : MvPolynomial (Fin 2) k) (a b : MvPolynomial (Fin 3) k) :
    aeval ![ι a, ι b] (map (algebraMap k (DualNumber k)) f) = ι (evk f a b) := by
  rw [evk, aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext x <;> simp
  · funext i; fin_cases i <;> rfl

lemma eps_inj (s : MvPolynomial (Fin 3) k) (h : (C DualNumber.eps : R k) * ι s = 0) : s = 0 := by
  ext m
  have := congrArg (coeff m) h
  rw [coeff_C_mul, coeff_map, coeff_zero] at this
  have := congrArg TrivSqZeroExt.snd this
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

lemma eps_iff (s t : MvPolynomial (Fin 3) k) :
    (C DualNumber.eps : R k) * ι s = C DualNumber.eps * ι t ↔ s = t := by
  constructor
  · intro h; exact sub_eq_zero.1 (eps_inj _ (by rw [map_sub, mul_sub, h, sub_self]))
  · rintro rfl; rfl

lemma ιX (i : Fin 3) : ι (X i : MvPolynomial (Fin 3) k) = X i := by simp

end W339869

open W339869 in
theorem OMA.solution : type_of% @OMA.S_mo_339869_c2.main := by
  intro k _ f
  set e : R k := C DualNumber.eps with he
  have L : ∀ a b : MvPolynomial (Fin 3) k, law f (ι a) (ι b) = ι a + ι b + e * ι (evk f a b) := by
    intro a b; rw [law, ev_ι]
  have x0 := ιX (k := k) 0
  have x1 := ιX (k := k) 1
  have x2 := ιX (k := k) 2
  -- associativity
  have l1 : law f (law f (X 0) (X 1)) (X 2) =
      X 0 + X 1 + X 2 + e * ι (evk f (X 0) (X 1)) + e * ι (evk f (X 0 + X 1) (X 2)) := by
    rw [← x0, ← x1, ← x2, L, law]
    have := kill (map (algebraMap k (DualNumber k)) f)
      ![ι (X 0) + ι (X 1) + e * ι (evk f (X 0) (X 1)), ι (X 2)] ![ι (X 0 + X 1), ι (X 2)]
      (by intro i; fin_cases i
          · exact ⟨ι (evk f (X 0) (X 1)), by simp [he]⟩
          · exact ⟨0, by simp⟩)
    rw [this, ev_ι]; ring
  have l2 : law f (X 0) (law f (X 1) (X 2)) =
      X 0 + X 1 + X 2 + e * ι (evk f (X 1) (X 2)) + e * ι (evk f (X 0) (X 1 + X 2)) := by
    rw [← x0, ← x1, ← x2, L, law]
    have := kill (map (algebraMap k (DualNumber k)) f)
      ![ι (X 0), ι (X 1) + ι (X 2) + e * ι (evk f (X 1) (X 2))] ![ι (X 0), ι (X 1 + X 2)]
      (by intro i; fin_cases i
          · exact ⟨0, by simp⟩
          · exact ⟨ι (evk f (X 1) (X 2)), by simp [he]⟩)
    rw [this, ev_ι]; ring
  have l3 : law f (X 0) 0 = X 0 + e * ι (evk f (X 0) 0) := by
    rw [← x0, ← map_zero ι, L]; simp
  have l4 : law f 0 (X 0) = X 0 + e * ι (evk f 0 (X 0)) := by
    rw [← x0, ← map_zero ι, L]; simp
  have l5 : law f (X 0) (X 1) = X 0 + X 1 + e * ι (evk f (X 0) (X 1)) := by
    rw [← x0, ← x1, L]
  have l6 : law f (X 1) (X 0) = X 0 + X 1 + e * ι (evk f (X 1) (X 0)) := by
    rw [← x0, ← x1, L]; ring
  have e0 : e * ι (0 : MvPolynomial (Fin 3) k) = 0 := by simp
  refine ⟨?_, ?_⟩
  · rw [l1, l2, l3, l4]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(eps_iff _ _).1 ?_, (eps_iff _ _).1 ?_, (eps_iff _ _).1 ?_⟩
      · simp only [map_add, mul_add]; linear_combination h1
      · rw [e0]; linear_combination h2
      · rw [e0]; linear_combination h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, by rw [h2, e0, add_zero], by rw [h3, e0, add_zero]⟩
      have := (eps_iff (k := k) _ _).2 h1
      simp only [map_add, mul_add] at this
      linear_combination this
  · rw [l5, l6]
    constructor
    · intro h; exact (eps_iff _ _).1 (by linear_combination h)
    · intro h; rw [h]
