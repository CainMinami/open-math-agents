import OMAStatements.S_mo_341856_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_341856_c2.main := by
  intro R _ _ hB
  constructor
  · intro x hx
    obtain ⟨e, he, hS⟩ := hB {star x}
    have hxe : ∃ y, x = e * y := (hS x).1 (by simpa using hx)
    have he0 : star x * e = 0 := by
      have := (hS e).2 ⟨e, he.isIdempotentElem.eq.symm⟩
      simpa using this
    obtain ⟨y, rfl⟩ := hxe
    have hstar : star (e * y) = star y * e := by
      rw [star_mul, he.isSelfAdjoint.star_eq]
    have h1 : star (e * y) * e = star (e * y) := by
      rw [hstar, mul_assoc, he.isIdempotentElem.eq]
    have h2 : star (e * y) = 0 := by rw [← h1, he0]
    have := congrArg star h2
    simpa using this
  · intro S e f he hf hSe hSf
    obtain ⟨y1, hy1⟩ := (hSf e).1 ((hSe e).2 ⟨e, he.isIdempotentElem.eq.symm⟩)
    obtain ⟨y2, hy2⟩ := (hSe f).1 ((hSf f).2 ⟨f, hf.isIdempotentElem.eq.symm⟩)
    -- f * e = e and e * f = f
    have hfe : f * e = e := by rw [hy1, ← mul_assoc, hf.isIdempotentElem.eq]
    have hef : e * f = f := by rw [hy2, ← mul_assoc, he.isIdempotentElem.eq]
    have : e = star e := he.isSelfAdjoint.star_eq.symm
    calc e = star e := this
      _ = star (f * e) := by rw [hfe]
      _ = star e * star f := star_mul f e
      _ = e * f := by rw [he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq]
      _ = f := hef
