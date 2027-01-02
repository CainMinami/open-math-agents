import OMAStatements.S_mo_368086_c2

open OMA.S_mo_368086_c2 Abelianization

namespace Reconstruction

variable {H : Type} [Group H]

private lemma coord {x y : H} (h : of x = of y) :
    ∃ d : D H, x = d.val * y := by
  refine ⟨⟨x * y⁻¹, show of (x * y⁻¹) = 1 by rw [map_mul, map_inv, h, mul_inv_cancel]⟩, ?_⟩
  exact (inv_mul_cancel_right x y).symm

private lemma proj (d : D H) (x : H) : of (d.val * x) = of x := by
  rw [map_mul, show of d.val = 1 from d.property, one_mul]

private lemma build (s t : Abelianization H → H) (r : MulAut (Abelianization H))
    (u : MulAut (D H)) (hs : ∀ a, of (s a) = a) (ht : ∀ a, of (t a) = r a)
    (hc : ∀ a (d e : D H), s a * d.val = e.val * s a →
      t a * (u d).val = (u e).val * t a)
    (hf : ∀ a b (d : D H), s a * s b = d.val * s (a * b) →
      t a * t b = (u d).val * t (a * b)) :
    ∃ F : MulAut H, abelianized H F = r ∧ (∀ d : D H, F d.val = (u d).val) ∧
      ∀ a, F (s a) = t a := by
  choose k hk using fun x : H => coord (hs (of x)).symm
  let f (x : H) := (u (k x)).val * t (of x)
  have form (d : D H) (a : Abelianization H) : f (d.val * s a) = (u d).val * t a := by
    have ha := (proj d (s a)).trans (hs a)
    have he := hk (d.val * s a)
    rw [ha] at he
    have hd : d = k (d.val * s a) := Subtype.ext (mul_right_cancel he)
    unfold f
    rw [ha, ← hd]
  have fp (x : H) : of (f x) = r (of x) := (proj _ _).trans (ht _)
  have fm (x y : H) : f (x * y) = f x * f y := by
    obtain ⟨e, he⟩ := coord (show of (s (of x) * (k y).val) = of (s (of x)) by
      rw [map_mul, show of (k y).val = 1 from (k y).property, mul_one])
    obtain ⟨w, hw⟩ := coord (show of (s (of x) * s (of y)) = of (s (of x * of y)) by
      rw [map_mul, hs, hs, hs])
    have prod : x * y = (k x * e * w).val * s (of x * of y) := by
      calc
        _ = ((k x).val * s (of x)) * ((k y).val * s (of y)) := congrArg₂ (· * ·) (hk x) (hk y)
        _ = _ := by
          rw [mul_assoc, ← mul_assoc (s (of x)), he, mul_assoc e.val, hw]
          simp only [Subgroup.coe_mul, mul_assoc]
    rw [prod, form, map_mul, map_mul]
    unfold f
    rw [mul_assoc (u (k x)).val, ← mul_assoc (t (of x)), hc _ _ _ he,
      mul_assoc (u e).val, hf _ _ _ hw]
    simp only [Subgroup.coe_mul, mul_assoc]
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have ha := r.injective ((fp x).symm.trans ((congrArg of he).trans (fp y)))
      unfold f at he
      rw [ha] at he
      have hd : k x = k y := u.injective (Subtype.ext (mul_right_cancel he))
      exact (hk x).trans (by rw [hd, ha]; exact (hk y).symm)
    · intro y
      obtain ⟨a, ha⟩ := r.surjective (of y)
      obtain ⟨e, he⟩ := coord (ha.symm.trans (ht a).symm)
      obtain ⟨d, rfl⟩ := u.surjective e
      exact ⟨d.val * s a, (form d a).trans he.symm⟩
  let F : MulAut H := MulEquiv.ofBijective (MonoidHom.mk' f fm) bij
  have fs (a) : F (s a) = t a := by
    have h := form 1 a
    change f (s a) = t a
    simpa using h
  refine ⟨F, ?_, ?_, fs⟩
  · apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro y
    exact fp y
  · intro d
    apply mul_right_cancel (b := t 1)
    rw [← fs, ← map_mul]
    exact (form d 1).trans (congrArg ((u d).val * ·) (fs 1).symm)

private lemma stable (F : MulAut H) (d : D H) : F d.val ∈ D H := by
  change abelianized H F (of d.val) = 1
  rw [show of d.val = 1 from d.property, map_one]

private def restrictD (F : MulAut H) : MulAut (D H) where
  toFun d := ⟨F d.val, stable F d⟩
  invFun d := ⟨F.symm d.val, stable F.symm d⟩
  left_inv d := Subtype.ext (F.symm_apply_apply d.val)
  right_inv d := Subtype.ext (F.apply_symm_apply d.val)
  map_mul' d e := Subtype.ext (map_mul F d.val e.val)

end Reconstruction

open Reconstruction

theorem OMA.solution : type_of% @OMA.S_mo_368086_c2.main := by
  intro G H _ _ _ ρ s hs
  let q := QuotientGroup.mk' (OMA.S_mo_368086_c2.Inner H)
  constructor
  · rintro ⟨φ, hφ⟩
    choose F hF using fun g => QuotientGroup.mk'_surjective (OMA.S_mo_368086_c2.Inner H) (φ g)
    have act (g : G) : abelianized H (F g) = ρ g := by
      change outerAction H (q (F g)) = ρ g
      rw [show q (F g) = φ g from hF g]
      exact DFunLike.congr_fun hφ g
    refine ⟨fun g => restrictD (F g), fun g a => F g (s a), ?_, ?_, ?_, ?_⟩
    · intro g a
      change abelianized H (F g) (of (s a)) = ρ g a
      rw [act, hs]
    · intro g a d e he
      exact (map_mul (F g) _ _).symm.trans
        ((congrArg (F g) he).trans (map_mul (F g) _ _))
    · intro g a b d hd
      exact (map_mul (F g) _ _).symm.trans
        ((congrArg (F g) hd).trans (map_mul (F g) _ _))
    · intro g h
      have mem : F g * F h * (F (g * h))⁻¹ ∈ OMA.S_mo_368086_c2.Inner H := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q (_ * _ * _⁻¹) = 1
        have eq (i) : q (F i) = φ i := hF i
        rw [map_mul, map_mul, map_inv, eq, eq, eq, map_mul, mul_inv_cancel]
      obtain ⟨z, hz⟩ := mem
      have eq := (mul_inv_eq_iff_eq_mul.mp hz.symm)
      have ev (x : H) : F g (F h x) = z * F (g * h) x * z⁻¹ :=
        DFunLike.congr_fun eq x
      refine ⟨z, fun d => ev d.val, ?_⟩
      intro a d hd
      change F g d.val * F g (s (ρ h a)) = z * F (g * h) (s a) * z⁻¹
      rw [← map_mul, ← hd, ev]
  · rintro ⟨u, t, ht, hc, hf, hz⟩
    choose F ha hu hsF using fun g => build s (t g) (ρ g) (u g) hs (ht g) (hc g) (hf g)
    have mult (g h : G) : q (F (g * h)) = q (F g) * q (F h) := by
      obtain ⟨z, hd, ht'⟩ := hz g h
      have eq : F g * F h = MulAut.conj z * F (g * h) := by
        have onS (a) : F g (F h (s a)) = z * F (g * h) (s a) * z⁻¹ := by
          obtain ⟨d, he⟩ := coord ((ht h a).trans (hs (ρ h a)).symm)
          rw [hsF, he, map_mul, hu, hsF, hsF, ht' a d he]
        apply MulEquiv.ext
        intro x
        obtain ⟨d, he⟩ := coord (hs (of x)).symm
        change F g (F h x) = z * F (g * h) x * z⁻¹
        rw [he, map_mul, map_mul, map_mul, hu, hu, hu, onS, hd]
        group
      have hq : q (MulAut.conj z) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
      rw [← map_mul, eq, map_mul, hq, one_mul]
    refine ⟨MonoidHom.mk' (fun g => q (F g)) mult, ?_⟩
    exact MonoidHom.ext ha
