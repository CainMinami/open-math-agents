import OMAStatements.S_mo_235646_c2

open OMA.S_mo_235646_c2

namespace LiftingProof

variable {G : Type} [Group G] (N : Subgroup G) [N.Characteristic]

private theorem kernel (x : G) : QuotientGroup.mk' N x = 1 ↔ x ∈ N :=
  QuotientGroup.eq_one_iff x

private theorem diff (x y : G) (h : QuotientGroup.mk' N x = QuotientGroup.mk' N y) :
    ∃ n : N, x = n.val * y := by
  have hx : x * y⁻¹ ∈ N := (kernel N _).mp (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨⟨_, hx⟩, (inv_mul_cancel_right x y).symm⟩

variable [Finite G] (φ : (G ⧸ N) ≃* (G ⧸ N)) (s : (G ⧸ N) → G)

private theorem criterion (hs : ∀ q, QuotientGroup.mk' N (s q) = q) :
    Lifts N φ ↔ ∃ (β : N ≃* N) (t : (G ⧸ N) → G),
      (∀ q, QuotientGroup.mk' N (t q) = φ q) ∧ Compatible N s t β ∧ SameFactors N s t β := by
  have hn (n : N) : QuotientGroup.mk' N n.val = 1 := (kernel N _).mpr n.property
  constructor
  · rintro ⟨F, hF⟩
    let b : N →* N := {
      toFun := fun n => ⟨F n.val, (kernel N _).mp (by rw [hF, hn, map_one])⟩
      map_one' := Subtype.ext (map_one F)
      map_mul' := fun n m => Subtype.ext (map_mul F n.val m.val) }
    have hi : Function.Injective b :=
      fun _ _ h => Subtype.ext (F.injective (congrArg Subtype.val h))
    let β := MulEquiv.ofBijective b ⟨hi, Finite.surjective_of_injective hi⟩
    refine ⟨β, fun q => F (s q), fun q => by rw [hF, hs], ?_, ?_⟩
    · intro q n m h
      change F (s q) * F n.val = F m.val * F (s q)
      rw [← map_mul, h, map_mul]
    · intro q r n h
      change F (s q) * F (s r) = F n.val * F (s (q * r))
      rw [← map_mul, h, map_mul]
  · rintro ⟨β, t, ht, ha, hc⟩
    choose d hd using fun x : G => diff N x (s (QuotientGroup.mk' N x)) (hs _).symm
    let f := fun x : G => (β (d x)).val * t (QuotientGroup.mk' N x)
    have proj (x : G) : QuotientGroup.mk' N (f x) = φ (QuotientGroup.mk' N x) := by
      unfold f
      rw [map_mul, hn, one_mul, ht]
    have spec (n : N) (q : G ⧸ N) : f (n.val * s q) = (β n).val * t q := by
      have hq : QuotientGroup.mk' N (n.val * s q) = q := by rw [map_mul, hn, one_mul, hs]
      have h := hd (n.val * s q)
      rw [hq] at h
      have he : d (n.val * s q) = n := Subtype.ext (mul_right_cancel h.symm)
      unfold f
      rw [he, hq]
    have mul (x y : G) : f (x * y) = f x * f y := by
      obtain ⟨a, ea⟩ := diff N x (s (QuotientGroup.mk' N x)) (hs _).symm
      obtain ⟨b, eb⟩ := diff N y (s (QuotientGroup.mk' N y)) (hs _).symm
      generalize QuotientGroup.mk' N x = q at ea
      generalize QuotientGroup.mk' N y = r at eb
      obtain ⟨m, hm⟩ := diff N (s q * b.val) (s q) (by rw [map_mul, hn, mul_one])
      obtain ⟨c, ec⟩ := diff N (s q * s r) (s (q * r)) (by rw [map_mul, hs, hs, hs])
      have prod : x * y = (a * m * c).val * s (q * r) := by
        rw [ea, eb, mul_assoc, ← mul_assoc (s q), hm, mul_assoc m.val, ec]
        simp only [Subgroup.coe_mul, mul_assoc]
      rw [prod, spec, ea, eb, spec, spec, map_mul, map_mul]
      rw [mul_assoc (β a).val (t q), ← mul_assoc (t q), ha q b m hm,
        mul_assoc (β m).val, hc q r c ec]
      simp only [Subgroup.coe_mul, mul_assoc]
    have hi : Function.Injective f := by
      intro x y h
      have he := φ.injective ((proj x).symm.trans ((congrArg (QuotientGroup.mk' N) h).trans (proj y)))
      unfold f at h
      rw [he] at h
      have e : d x = d y := β.injective (Subtype.ext (mul_right_cancel h))
      exact (hd x).trans (by rw [e, he]; exact (hd y).symm)
    exact ⟨{ toEquiv := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
             map_mul' := mul }, proj⟩

end LiftingProof

open LiftingProof

theorem OMA.solution : type_of% @OMA.S_mo_235646_c2.main := by
  intro G _ _ N _ φ s hs
  have h := criterion N φ s hs
  refine ⟨h, ?_⟩
  intro comm split
  rw [h]
  constructor
  · rintro ⟨β, t, ht, ha, _⟩
    refine ⟨β, ?_⟩
    intro q n m e
    obtain ⟨u, hu⟩ := diff N (t q) (s (φ q)) ((ht q).trans (hs _).symm)
    have eq := ha q n m e
    have hc : (β m).val * u.val = u.val * (β m).val :=
      congrArg Subtype.val (comm (β m) u)
    rw [hu, mul_assoc, ← mul_assoc (β m).val, hc, mul_assoc] at eq
    exact mul_left_cancel eq
  · rintro ⟨β, ha⟩
    refine ⟨β, s ∘ φ, fun q => hs _, ha, ?_⟩
    intro q r n e
    rw [← split] at e
    have en : n = 1 := Subtype.ext (mul_right_cancel (e.symm.trans (one_mul _).symm))
    simp only [Function.comp_apply, en, map_one, Subgroup.coe_one, one_mul, map_mul, split]
