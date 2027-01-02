import OMAStatements.S_mo_250089_c2
open NumberField NumberField.Units
namespace OMA.S_mo_250089_c2
variable {L : Type} [Field L] [NumberField L]

lemma decomp (x : U L) : ∃ z : torsion L, x = build z (coord x) :=
  ⟨(exist_unique_eq_mul_prod L x).exists.choose.1,
    (exist_unique_eq_mul_prod L x).exists.choose_spec⟩

lemma built (z : torsion L) (v : I L → ℤ) : coord (build z v) = v := by
  have h := exist_unique_eq_mul_prod L (build z v)
  have e : h.exists.choose = (z,v) := h.unique h.exists.choose_spec rfl
  exact congrArg Prod.snd e

lemma cmul (x y : U L) (i : I L) :
    coord (x*y) i = coord x i + coord y i := by
  obtain ⟨a, ha⟩ := decomp x
  obtain ⟨b, hb⟩ := decomp y
  have h : x*y = build (a*b) (coord x + coord y) := by
    calc
      _ = build a (coord x) * build b (coord y) := congrArg₂ (· * ·) ha hb
      _ = _ := by
        simp only [build, Subgroup.coe_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
        ac_rfl
  exact (congrArg (fun u => coord u i) h).trans (congrFun (built _ _) i)

lemma cpow (x : U L) (n : ℕ) (i : I L) :
    coord (x^n) i = n * coord x i := by
  induction n with
  | zero =>
    have h := cmul (1 : U L) 1 i
    simp only [one_mul] at h
    rw [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ n ih => rw [pow_succ, cmul, ih, Nat.cast_succ, add_mul, one_mul]

lemma czero (x : U L) : (∀ i, coord x i = 0) ↔ x ∈ torsion L := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := decomp x
    simp [build, h] at hz
    exact hz.symm ▸ z.property
  · intro h i
    have e : x = build ⟨x,h⟩ (fun _ => 0) := by simp [build]
    exact (congrArg (fun u => coord u i) e).trans (congrFun (built _ _) i)

variable (ε : G ≃* (L ≃ₐ[ℚ] L))

variable [gal : IsGalois ℚ L]
include gal

include ε in
lemma sizeG (hd : Module.finrank ℚ L = 6) : Fintype.card G = 6 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr ε.toEquiv,
    IsGalois.card_aut_eq_finrank, hd]

lemma normT (u : U L) : (∏ g, act ε g u) ∈ torsion L := by
  rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine ⟨2, by decide, ?_⟩
  let c : U L →* L := (algebraMap (𝓞 L) L).toMonoidHom.comp (Units.coeHom _)
  have h : c (∏ g, act ε g u) = algebraMap ℚ L (Algebra.norm ℚ (u : L)) := by
    rw [map_prod, Algebra.norm_eq_prod_automorphisms]
    exact Fintype.prod_equiv ε.toEquiv _ _ (fun _ => rfl)
  apply NumberField.Units.coe_injective L
  change c ((∏ g, act ε g u)^2) = c 1
  rw [map_pow, h, map_one]
  have hn := NumberField.Units.norm L u
  rw [← abs_one (α := ℚ), abs_eq_abs] at hn
  rcases hn with h' | h' <;> simp [h']

lemma translate (hd : Module.finrank ℚ L = 6) (f : cocycles ε) (u : U L) (i : I L) :
    coord (total (f * delta ε u).val) i = coord (total f.val) i - 6 * coord u i := by
  have h : total (f * delta ε u).val * u^6 = total f.val * ∏ g, act ε g u := by
    change (∏ g, f.val g * (act ε g u / u)) * u^6 = (∏ g, f.val g) * _
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, sizeG ε hd, mul_assoc, div_mul_cancel]
  have e := congrArg (fun x => coord x i) h
  rw [cmul, cmul, cpow, (czero _).mpr (normT ε u) i] at e
  rw [eq_sub_iff_add_eq]
  simpa only [Nat.cast_ofNat, add_zero] using e

lemma six (hd : Module.finrank ℚ L = 6) (f : cocycles ε) (g : G) :
    f.val g ^ 6 = total f.val / act ε g (total f.val) := by
  apply (eq_div_iff_mul_eq').mpr
  unfold total
  rw [map_prod, ← sizeG ε hd, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  exact (Finset.prod_congr rfl (fun h _ => (f.property g h).symm)).trans
    (Equiv.prod_comp (Equiv.mulLeft g) f.val)

lemma membership (hd : Module.finrank ℚ L = 6) (f : G → U L) :
    f ∈ table ε ↔ f ∈ cocycles ε ∧ reduced f := by
  classical
  unfold table
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨z,hz⟩ := decomp (total f)
  let v : I L → Fin 6 := fun i => ⟨(coord (total f) i).toNat, by
    have := h.2 i
    omega⟩
  have hv : (fun i => ((v i).val : ℤ)) = coord (total f) := by
    funext i
    exact Int.toNat_of_nonneg (h.2 i).1
  choose a ha using fun g => decomp (f g)
  refine ⟨(z,v,a), ?_⟩
  funext g
  have e : f g ^ 6 = total f / act ε g (total f) := six ε hd ⟨f,h.1⟩ g
  change build (a g) (fun i => coord (build z (fun j => ((v j).val : ℤ)) /
    act ε g (build z (fun j => ((v j).val : ℤ)))) i / 6) = f g
  rw [hv, ← hz, ← e]
  refine Eq.trans ?_ (ha g).symm
  apply congrArg (build (a g))
  funext i
  rw [cpow]
  norm_num

lemma normalize (hd : Module.finrank ℚ L = 6) (f : cocycles ε) :
    ∃ u : U L, (f * delta ε u).val ∈ table ε := by
  refine ⟨build (1 : torsion L) (fun i => coord (total f.val) i / 6),
    (membership ε hd _).mpr ⟨(f * delta ε _).property, ?_⟩⟩
  intro i
  rw [translate ε hd, built]
  omega

omit gal in
lemma shift_mem (b : cocycles ε) :
    b ∈ shifts ε ↔ ∃ z : torsion L, delta ε z.val = b := by
  classical
  simp [shifts]

lemma same (hd : Module.finrank ℚ L = 6) (f k : cocycles ε)
    (hf : f.val ∈ table ε) (hk : k.val ∈ table ε) :
    (QuotientGroup.mk f : H1 ε) = QuotientGroup.mk k ↔ f⁻¹ * k ∈ shifts ε := by
  rw [QuotientGroup.eq, shift_mem]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨⟨u, (czero u).mp ?_⟩, hu⟩
    intro i
    have a := ((membership ε hd _).mp hf).2 i
    have b := ((membership ε hd _).mp hk).2 i
    have e := translate ε hd f u i
    rw [hu, mul_inv_cancel_left] at e
    omega
  · rintro ⟨z,hz⟩
    exact ⟨z.val,hz⟩

lemma closedShift (hd : Module.finrank ℚ L = 6) (f b : cocycles ε)
    (hf : f.val ∈ table ε) (hb : b ∈ shifts ε) : (f*b).val ∈ table ε := by
  obtain ⟨z,rfl⟩ := (shift_mem ε b).mp hb
  refine (membership ε hd _).mpr ⟨(f * delta ε z.val).property, fun i => ?_⟩
  rw [translate ε hd, (czero _).mpr z.property i, mul_zero, sub_zero]
  exact ((membership ε hd _).mp hf).2 i

lemma reps (hd : Module.finrank ℚ L = 6) (q : H1 ε) :
    ∃ f : cocycles ε, f.val ∈ table ε ∧ (QuotientGroup.mk f : H1 ε) = q := by
  obtain ⟨f,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨u,hu⟩ := normalize ε hd f
  refine ⟨_, hu, Eq.symm (QuotientGroup.eq.mpr ?_)⟩
  rw [inv_mul_cancel_left]
  exact ⟨u,rfl⟩

lemma count (hd : Module.finrank ℚ L = 6) :
    Finite (H1 ε) ∧ Nat.card (H1 ε) = (table ε).card / (shifts ε).card := by
  classical
  choose r hr hq using reps ε hd
  let F : H1 ε × ↥(shifts ε) → ↥(table ε) := fun p =>
    ⟨(r p.1 * p.2.val).val, closedShift ε hd _ _ (hr _) p.2.property⟩
  have cls (q : H1 ε) (b : ↥(shifts ε)) :
      (QuotientGroup.mk (r q * b.val) : H1 ε) = q := by
    refine Eq.trans (Eq.symm (QuotientGroup.eq.mpr ?_)) (hq q)
    rw [inv_mul_cancel_left]
    obtain ⟨z,hz⟩ := (shift_mem ε _).mp b.property
    exact ⟨z.val,hz⟩
  have inj : Function.Injective F := by
    rintro ⟨q,b⟩ ⟨p,c⟩ he
    have e : r q * b.val = r p * c.val := Subtype.ext (congrArg (fun t : ↥(table ε) => t.val) he)
    have eq : q = p := (cls q b).symm.trans ((congrArg
      (fun f : cocycles ε => (QuotientGroup.mk f : H1 ε)) e).trans (cls p c))
    subst p
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  have sur : Function.Surjective F := by
    rintro ⟨f,hf⟩
    let k : cocycles ε := ⟨f, ((membership ε hd _).mp hf).1⟩
    let q : H1 ε := QuotientGroup.mk k
    have hb := (same ε hd (r q) k (hr q) hf).mp (hq q)
    refine ⟨(q, ⟨_,hb⟩), Subtype.ext ?_⟩
    change (r q * ((r q)⁻¹ * k)).val = k.val
    rw [mul_inv_cancel_left]
  have pos : (shifts ε).Nonempty :=
    ⟨_, (shift_mem ε _).mpr ⟨1,rfl⟩⟩
  obtain ⟨b,hb⟩ := pos
  refine ⟨Finite.of_injective (fun q : H1 ε => F (q,⟨b,hb⟩))
    (fun _ _ h => congrArg Prod.fst (inj h)), ?_⟩
  have e := Nat.card_congr (Equiv.ofBijective F ⟨inj,sur⟩)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥(table ε)),
    Nat.card_eq_fintype_card (α := ↥(shifts ε)), Fintype.card_coe, Fintype.card_coe] at e
  exact (Nat.div_eq_of_eq_mul_left (Finset.card_pos.mpr ⟨b,hb⟩) e.symm).symm

end OMA.S_mo_250089_c2

open OMA.S_mo_250089_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_250089_c2.main := by
  intro L _ _ _ hd ε
  exact ⟨membership ε hd, normalize ε hd, same ε hd, count ε hd⟩
