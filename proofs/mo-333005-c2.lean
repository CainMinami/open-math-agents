import OMAStatements.S_mo_333005_c2

open OMA.S_mo_333005_c2
open scoped IsMulCommutative

private theorem transfer_one {G A : Type} [Group G] [CommGroup A]
    {H : Subgroup G} [H.FiniteIndex] (s : H →* A) (g : G)
    (h : ∀ (a : G) (n : ℕ) (hm : a⁻¹ * g ^ n * a ∈ H),
      s ⟨a⁻¹ * g ^ n * a, hm⟩ = 1) : s.transfer g = 1 := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact Finset.prod_eq_one fun _ _ => h _ _ _

private theorem descend {G A B : Type} [Group G] [Group A] [Group B]
    (r : G →* A) (t : G →* B) (hr : Function.Surjective r) (h : r.ker ≤ t.ker) :
    ∃! T : A →* B, ∀ g, T (r g) = t g := by
  let e := MonoidHom.liftOfSurjective (G₃ := B) r hr
  let T := e ⟨t, h⟩
  have he : T.comp r = t := congrArg Subtype.val (e.symm_apply_apply ⟨t, h⟩)
  have ht (g : G) : T (r g) = t g := DFunLike.congr_fun he g
  refine ⟨T, ht, ?_⟩
  intro U hu
  ext x
  obtain ⟨g, rfl⟩ := hr x
  exact (hu g).trans (ht g).symm

theorem OMA.solution : type_of% @OMA.S_mo_333005_c2.main := by
  intro k Ω _ _ _ _ _ K _ _ Hk HK _ _ _ _ _ _ _ _ _ _ _ _ r s hr hs
  apply descend r s.transfer hr.2.1
  apply hr.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hs.2.2.1.1
    refine ⟨S, ?_⟩
    intro g hg
    apply transfer_one
    intro a n hm
    apply hS
    intro b x hx
    change (a⁻¹ * g ^ n * a) (b x) = b x
    have fix : g (a (b x)) = a (b x) := hg (a * b) x hx
    have fp : (g ^ n) (a (b x)) = a (b x) := by
      clear hm
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, fix, ih]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, fp]
    exact a.symm_apply_apply _
  · intro g hg
    obtain ⟨D, b, hD, hb⟩ := hg
    change b * g * b⁻¹ ∈ D at hb
    apply transfer_one
    intro a n hm
    apply hs.2.2.1.2.1
    refine ⟨D, b * a, hD, ?_⟩
    change b * a * (a⁻¹ * g ^ n * a) * (b * a)⁻¹ ∈ D
    have hp := D.pow_mem hb n
    rw [conj_pow] at hp
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using hp
  · intro g h
    change s.transfer (g * h * g⁻¹ * h⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (s.transfer g), mul_assoc (s.transfer h), mul_inv_cancel, mul_one, mul_inv_cancel]
