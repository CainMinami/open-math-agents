import OMAStatements.S_mo_372590_c2

open OMA.S_mo_372590_c2

namespace HyperbolicCriterion

variable {R : Type} [CommRing R] {n : ℕ}

private def hyp (R : Type) [CommRing R] (n : ℕ) : H R n →ₗ[R] Module.Dual R (H R n) :=
  let a : H R n →ₗ[R] Module.Dual R (H R n) :=
    (LinearMap.fst R (Fin n → R) (Module.Dual R (Fin n → R))).dualMap.comp
      (LinearMap.snd R _ _)
  a + a.flip

private theorem hyp_apply (z w : H R n) : hyp R n z w = pairing z w := rfl

private theorem swapPair (z w : H R n) : pairing z w = pairing w z := add_comm _ _

private theorem hyp_surj : Function.Surjective (hyp R n) := by
  intro f
  let a := f.comp (LinearMap.inl R (Fin n → R) (Module.Dual R (Fin n → R)))
  let b := f.comp (LinearMap.inr R (Fin n → R) (Module.Dual R (Fin n → R)))
  refine ⟨((Module.evalEquiv R (Fin n → R)).symm b, a), ?_⟩
  apply LinearMap.ext
  rintro ⟨x, g⟩
  change a x + g ((Module.evalEquiv R (Fin n → R)).symm b) = f (x, g)
  rw [Module.apply_evalEquiv_symm_apply]
  change f (x, 0) + f (0, g) = _
  rw [← map_add]
  simp

end HyperbolicCriterion

open HyperbolicCriterion

theorem OMA.solution : type_of% @OMA.S_mo_372590_c2.main := by
  intro R M _ _ _ _ _ h2
  constructor
  · rintro ⟨B, hs, hb⟩
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
    obtain ⟨s, h⟩ := Module.projective_lifting_property p LinearMap.id hp
    have ps (x : M) : p (s x) = x := DFunLike.congr_fun h x
    obtain ⟨t, ht⟩ := h2.exists_right_inv
    let i : M →ₗ[R] H R n := s.prod (t • (p.dualMap.comp B))
    have iso (x y : M) : pairing (i x) (i y) = B x y := by
      change t * B x (p (s y)) + t * B y (p (s x)) = _
      rw [ps, ps, hs y x, ← two_mul, ← mul_assoc, ht, one_mul]
    let e := LinearEquiv.ofBijective B hb
    let r := e.symm.toLinearMap.comp (i.dualMap.comp (hyp R n))
    have adj (z : H R n) (x : M) : B (r z) x = pairing z (i x) := by
      have he : B (r z) = i.dualMap (hyp R n z) :=
        e.apply_symm_apply (i.dualMap (hyp R n z))
      rw [he]
      rfl
    refine ⟨n, i, r, ?_, ?_⟩
    · intro x
      apply hb.1
      apply LinearMap.ext
      intro y
      rw [adj, iso]
    · intro z w
      rw [swapPair, ← adj, ← adj, hs]
  · rintro ⟨n, i, r, hi, ha⟩
    let B := i.dualMap.comp ((hyp R n).comp i)
    have adj (z : H R n) (x : M) : B (r z) x = pairing z (i x) := by
      change pairing (i (r z)) (i x) = _
      rw [ha, hi]
    have symmB (x y : M) : B x y = B y x := swapPair (i x) (i y)
    have surj : Function.Surjective B := by
      intro f
      obtain ⟨z, hz⟩ := hyp_surj (f.comp r)
      refine ⟨r z, ?_⟩
      apply LinearMap.ext
      intro x
      rw [adj, ← hyp_apply, hz, LinearMap.comp_apply, hi]
    refine ⟨B, symmB, ⟨?_, surj⟩⟩
    intro x y hxy
    apply (Module.evalEquiv R M).injective
    apply LinearMap.ext
    intro f
    obtain ⟨z, rfl⟩ := surj f
    change B z x = B z y
    rw [symmB z x, symmB z y, hxy]
