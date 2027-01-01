import OMAStatements.S_mo_179540_c2

namespace OMA.S_mo_179540_c2

variable {n p r s t u : ℕ}

private theorem adapted (T : V n ≃ₗ[ℤ] V n) :
    ∃ (r s : ℕ) (e : (V r × V s) ≃ₗ[ℤ] V n),
      ∀ x y, T (e (x,y)) = e (x,y) ↔ y = 0 := by
  let f : Module.End ℤ (V n) := T.toLinearMap - 1
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have inv : Function.LeftInverse f.rangeRestrict g := LinearMap.congr_fun hg
  let K := f.ker
  let proj : V n →ₗ[ℤ] K := (LinearMap.id - g.comp f.rangeRestrict).codRestrict K (by
    intro x
    change f (x - g (f.rangeRestrict x)) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (inv (f.rangeRestrict x))).symm)
  have hc : IsCompl K proj.ker := by
    apply LinearMap.isCompl_of_proj
    intro x
    have hx : f.rangeRestrict x = 0 := Subtype.ext x.property
    apply Subtype.ext
    change (x : V n) - g (f.rangeRestrict x) = x
    rw [hx, map_zero, sub_zero]
  let a := (Module.finBasis ℤ K).equivFun.symm
  let b := (Module.finBasis ℤ proj.ker).equivFun.symm
  let c := K.prodEquivOfIsCompl proj.ker hc
  refine ⟨_, _, (a.prodCongr b).trans c, ?_⟩
  intro x y
  change T (c (a x,b y)) = c (a x,b y) ↔ y = 0
  have mem (v : V n) : T v = v ↔ v ∈ K := sub_eq_zero.symm
  rw [mem, ← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero K proj.ker hc]
  simp [c]

variable {A A' : GL (Fin n) ℤ} {B : Module.End ℤ (V s)} {D : V s →ₗ[ℤ] V r}
  {C : Module.End ℤ (V u)} {E : V u →ₗ[ℤ] V t}

private theorem powers {e : (V r × V s) ≃ₗ[ℤ] V n}
    (h : ∀ x y, act n A (e (x,y)) = e (x + D y,B y))
    (k : ℕ) (x : V r) (y : V s) :
    (act n A ^ k) (e (x,y)) =
      e (x + D ((∑ i ∈ Finset.range k, B ^ i) y), (B ^ k) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, h, Finset.sum_range_succ,
      LinearMap.add_apply, map_add D, add_assoc, pow_succ' B]
    rfl

private theorem noFixed (hp : p.Prime) (h : (∑ i ∈ Finset.range p, B ^ i) = 0)
    {y : V s} (hy : B y = y) : y = 0 := by
  have hi (i : ℕ) : (B ^ i) y = y := by
    rw [Module.End.pow_apply, Function.iterate_fixed hy]
  have hz := LinearMap.congr_fun h y
  simp only [LinearMap.sum_apply, hi, Finset.sum_const, Finset.card_range,
    LinearMap.zero_apply] at hz
  funext j
  have hj := congrFun hz j
  simpa [nsmul_eq_mul, hp.ne_zero] using hj

private theorem existence (hp : p.Prime) (ha : orderOf A = p) :
    ∃ (r s : ℕ) (B : Module.End ℤ (V s)) (D : V s →ₗ[ℤ] V r), Presents p A B D := by
  obtain ⟨r,s,e,he⟩ := adapted (act n A)
  let L := e.symm.toLinearMap.comp ((act n A).toLinearMap.comp
    (e.toLinearMap.comp (LinearMap.inr ℤ (V r) (V s))))
  let B := (LinearMap.snd ℤ (V r) (V s)).comp L
  let D := (LinearMap.fst ℤ (V r) (V s)).comp L
  have block (x : V r) (y : V s) : act n A (e (x,y)) = e (x + D y,B y) := by
    have hy : act n A (e (0,y)) = e (D y,B y) :=
      (e.apply_symm_apply (act n A (e (0,y)))).symm
    calc
      _ = act n A (e (x,0)) + act n A (e (0,y)) := by rw [← map_add, ← map_add]; simp
      _ = _ := by rw [(he x 0).mpr rfl, hy, ← map_add]; simp
  refine ⟨r,s,B,D,?_,?_,e,block⟩
  · by_contra! hs
    have hs0 : s = 0 := by omega
    have h1 : A = 1 := by
      apply (act n).injective
      rw [map_one]
      apply LinearEquiv.ext
      intro v
      obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
      apply (he x y).mpr
      funext j
      exact False.elim (by have := j.isLt; omega)
    rw [h1, orderOf_one] at ha
    have := hp.one_lt
    omega
  · let N := ∑ i ∈ Finset.range p, B ^ i
    have hpow : act n A ^ p = 1 := by rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
    have hxy (y : V s) : D (N y) = 0 ∧ (B ^ p) y = y := by
      have h := powers block p 0 y
      rw [hpow, zero_add] at h
      exact Prod.mk.inj (e.injective h.symm)
    have hb : B ^ p = 1 := LinearMap.ext fun y => (hxy y).2
    have hn : (B - 1) * N = 0 := (mul_geom_sum B p).trans (sub_eq_zero.mpr hb)
    apply LinearMap.ext
    intro y
    have hb' : B (N y) = N y := sub_eq_zero.mp (LinearMap.congr_fun hn y)
    exact (he 0 (N y)).mp (by rw [block, (hxy y).1, hb', add_zero])

private theorem exactOrder (hp : p.Prime) (ha : Presents p A B D) : orderOf A = p := by
  obtain ⟨hs,hN,e,h⟩ := ha
  have hb : B ^ p = 1 := by
    apply sub_eq_zero.mp
    rw [← mul_geom_sum, hN, mul_zero]
  let : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime
  · apply (act n).injective
    rw [map_pow, map_one]
    apply LinearEquiv.ext
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
    rw [powers h, hb, hN]
    simp
  · intro h1
    rw [h1, map_one] at h
    let y : V s := fun _ => 1
    have hy : B y = y := (Prod.mk.inj (e.injective (h 0 y).symm)).2
    have := congrFun (noFixed hp hN hy) ⟨0,hs⟩
    exact one_ne_zero (α := ℤ) this

private theorem triangular (F : (V r × V s) ≃ₗ[ℤ] (V t × V u))
    (hf : ∀ x y, (F (x,y)).2 = 0 ↔ y = 0) :
    ∃ (P : V r ≃ₗ[ℤ] V t) (Q : V s ≃ₗ[ℤ] V u) (H : V s →ₗ[ℤ] V t),
      ∀ x y, F (x,y) = (P x + H y,Q y) := by
  let L := F.toLinearMap.comp (LinearMap.inl ℤ (V r) (V s))
  let R := F.toLinearMap.comp (LinearMap.inr ℤ (V r) (V s))
  let P := (LinearMap.fst ℤ (V t) (V u)).comp L
  let Q := (LinearMap.snd ℤ (V t) (V u)).comp R
  let H := (LinearMap.fst ℤ (V t) (V u)).comp R
  have first (x : V r) : F (x,0) = (P x,0) := Prod.ext rfl ((hf x 0).mpr rfl)
  have split (x : V r) (y : V s) : F (x,y) = (P x + H y,Q y) := by
    calc
      _ = F (x,0) + F (0,y) := by rw [← map_add]; simp
      _ = _ := by rw [first]; exact Prod.ext rfl (zero_add _)
  have bp : Function.Bijective P := by
    constructor
    · intro x z h
      have eq : F (x,0) = F (z,0) := by rw [first, first, h]
      exact (Prod.mk.inj (F.injective eq)).1
    · intro z
      obtain ⟨⟨x,y⟩,h⟩ := F.surjective (z,0)
      have hy := (hf x y).mp (by rw [h])
      subst y
      rw [first] at h
      exact ⟨x,(Prod.mk.inj h).1⟩
  have bq : Function.Bijective Q := by
    constructor
    · intro y z h
      exact sub_eq_zero.mp ((hf 0 (y - z)).mp (show Q (y - z) = 0 by rw [map_sub,h,sub_self]))
    · intro z
      obtain ⟨⟨x,y⟩,h⟩ := F.surjective (0,z)
      rw [split] at h
      exact ⟨y,(Prod.mk.inj h).2⟩
  exact ⟨LinearEquiv.ofBijective P bp,LinearEquiv.ofBijective Q bq,H,split⟩

private theorem classify (hp : p.Prime) (ha : Presents p A B D) (ha' : Presents p A' C E) :
    IsConj A A' ↔ EquivalentBlocks B D C E := by
  obtain ⟨_,hB,e,he⟩ := ha
  obtain ⟨_,hC,f,hf⟩ := ha'
  rw [isConj_iff]
  constructor
  · rintro ⟨g,hg⟩
    have eq : g * A = A' * g := mul_inv_eq_iff_eq_mul.mp hg
    have comm (v : V n) : act n g (act n A v) = act n A' (act n g v) := by
      have h := congrArg (act n) eq
      rw [map_mul,map_mul] at h
      exact DFunLike.congr_fun h v
    let F := (e.trans (act n g)).trans f.symm
    have intertwine (x : V r) (y : V s) :
        F (x + D y,B y) = ((F (x,y)).1 + E (F (x,y)).2,C (F (x,y)).2) := by
      apply f.injective
      rw [← hf]
      change f (F (x + D y,B y)) = act n A' (f (F (x,y)))
      simp only [F, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, ← he, comm]
    have fix (x : V r) (y : V s) : (F (x,y)).2 = 0 ↔ y = 0 := by
      constructor
      · intro h
        have h' := intertwine x y
        rw [h,map_zero,map_zero,add_zero] at h'
        have eq' : F (x + D y,B y) = F (x,y) := h'.trans (Prod.ext rfl h.symm)
        exact noFixed hp hB (Prod.mk.inj (F.injective eq')).2
      · rintro rfl
        have h' := intertwine x 0
        rw [map_zero,map_zero,add_zero] at h'
        exact noFixed hp hC (congrArg Prod.snd h'.symm)
    obtain ⟨P,Q,H,h⟩ := triangular F fix
    refine ⟨P,Q,H,fun y => ?_⟩
    have w := intertwine 0 y
    simp only [h, map_zero, zero_add] at w
    exact ⟨(Prod.mk.inj w).2,(Prod.mk.inj w).1⟩
  · rintro ⟨P,Q,H,h⟩
    let F : (V r × V s) ≃ₗ[ℤ] (V t × V u) :=
      { toFun := fun z => (P z.1 + H z.2, Q z.2)
        invFun := fun z => (P.symm (z.1 - H (Q.symm z.2)), Q.symm z.2)
        left_inv := by intro z; simp
        right_inv := by intro z; simp
        map_add' := by intro x y; simp; abel
        map_smul' := by
          intro a x
          change (P (a • x.1) + H (a • x.2), Q (a • x.2)) =
            (a • (P x.1 + H x.2), a • Q x.2)
          rw [map_smul, map_smul, map_smul, smul_add] }
    obtain ⟨g,hg⟩ := (act n).surjective ((e.symm.trans F).trans f)
    refine ⟨g,mul_inv_eq_iff_eq_mul.mpr ?_⟩
    apply (act n).injective
    rw [map_mul,map_mul,hg]
    apply LinearEquiv.ext
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
    simp only [LinearEquiv.mul_apply, LinearEquiv.trans_apply, he,
      LinearEquiv.symm_apply_apply]
    change f (P (x + D y) + H (B y),Q (B y)) = act n A' (f (P x + H y,Q y))
    rw [hf,map_add,add_assoc,(h y).2,(h y).1,add_assoc]

end OMA.S_mo_179540_c2

open OMA.S_mo_179540_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_179540_c2.main := by
  intro n p hp
  constructor
  · intro A
    refine ⟨existence hp, ?_⟩
    rintro ⟨r,s,B,D,h⟩
    exact exactOrder hp h
  · intro A A' r s t u B D C E h h'
    exact classify hp h h'
