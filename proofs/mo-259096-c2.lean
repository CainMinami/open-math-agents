import OMAStatements.S_mo_259096_c2

open Module
namespace SelfExt
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
variable {V E : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup E] [Module (ZMod p) E]

private lemma nextVector (hp : IsPGroup p G) (A : Representation (ZMod p) G V)
    (S : Submodule (ZMod p) V) (hs : ∀ g, S ≤ S.comap (A g)) (hn : S ≠ ⊤) :
    ∃ x : V, x ∉ S ∧ ∀ g, A g x - x ∈ S := by
  let : MulAction G (V ⧸ S) := {
    smul := fun g => S.mapQ S (A g) (hs g)
    one_smul := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S z
      change S.mkQ (A 1 x) = S.mkQ x
      simp
    mul_smul := by
      intro g h z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S z
      change S.mkQ (A (g*h) x) = S.mkQ (A g (A h x))
      rw [map_mul]; rfl }
  have : Finite (V ⧸ S) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective S)
  have : Nontrivial (V ⧸ S) := by
    by_contra! h
    apply hn
    exact top_unique fun x _ => (Submodule.Quotient.mk_eq_zero S).mp (Subsingleton.elim _ _)
  have hd : p ∣ Nat.card (V ⧸ S) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos.ne')
  obtain ⟨z, hz, hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (V ⧸ S) hd (a := 0) (fun g => map_zero (S.mapQ S (A g) (hs g)))
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S z
  refine ⟨x, fun hx => hne ((Submodule.Quotient.mk_eq_zero S).mpr hx).symm, fun g => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (A g x - x) = 0
  rw [map_sub, sub_eq_zero]
  exact hz g

-- Extend along a flag of the regular representation. At each step the
-- obstruction to assigning a value on the next vector is a 1-cocycle.
private lemma extendFixed (hp : IsPGroup p G) (A : Representation (ZMod p) G V)
    (B : Representation (ZMod p) G E)
    (van : ∀ c : G → E, (∀ g h, c (g*h) = B g (c h) + c g) →
      ∃ e, ∀ g, c g = B g e - e)
    (v : V) (hv : v ≠ 0) (av : ∀ g, A g v = v)
    (e : E) (be : ∀ g, B g e = e) :
    ∃ f : V →ₗ[ZMod p] E, f v = e ∧ ∀ g x, f (A g x) = B g (f x) := by
  classical
  let good : Set (Submodule (ZMod p) V) := {S | v ∈ S ∧ (∀ g, S ≤ S.comap (A g)) ∧
    ∃ f : V →ₗ[ZMod p] E, f v = e ∧ ∀ g x, x ∈ S → f (A g x) = B g (f x)}
  have init : good.Nonempty := by
    obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one (ZMod p) hv
    refine ⟨(ZMod p) ∙ v, Submodule.mem_span_singleton_self v, ?_, l.smulRight e,
      by simp [hl], ?_⟩
    · intro g x hx
      change A g x ∈ (ZMod p) ∙ v
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, av]
      exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
    · intro g x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [av, be]
  have fin : good.Finite := Set.toFinite _
  obtain ⟨S, ⟨vs, hs, f, fv, hf⟩, hmax⟩ := fin.exists_maximal init
  by_cases ht : S = ⊤
  · exact ⟨f, fv, fun g x => hf g x (by rw [ht]; trivial)⟩
  obtain ⟨x, hx, dx⟩ := nextVector hp A S hs ht
  let d := fun g => A g x - x
  have dd (g h : G) : d (g*h) = A g (d h) + d g := by
    simp only [d, map_mul, End.mul_apply, map_sub]
    abel
  obtain ⟨y, hy⟩ := van (fun g => f (d g)) (by
    intro g h
    rw [dd, map_add, hf g _ (dx h)])
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one (ZMod p)
    (show S.mkQ x ≠ 0 from mt (Submodule.Quotient.mk_eq_zero S).mp hx)
  let F := f + (l.comp S.mkQ).smulRight (y - f x)
  have same (z) (hz : z ∈ S) : F z = f z := by
    have h : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hz
    simp [F, h]
  have Fx : F x = y := by
    change f x + l (S.mkQ x) • (y - f x) = y
    rw [hl, one_smul, add_sub_cancel]
  have ax (g) : A g x = d g + x := (sub_add_cancel _ _).symm
  let T := S ⊔ (ZMod p) ∙ x
  have st : S ≤ T := le_sup_left
  have xt : x ∈ T := (show (ZMod p) ∙ x ≤ T from le_sup_right) (Submodule.mem_span_singleton_self x)
  have gt : T ∈ good := by
    refine ⟨st vs, ?_, F, (same v vs).trans fv, ?_⟩
    · intro g z hz
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change A g (u + a • x) ∈ T
      rw [map_add, map_smul, ax]
      exact T.add_mem (st (hs g hu)) (T.smul_mem _ (T.add_mem (st (dx g)) xt))
    · intro g z hz
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have step : F (A g x) = B g (F x) := by
        rw [ax, map_add, same _ (dx g), hy, Fx, sub_add_cancel]
      simp only [map_add, map_smul, step, same u hu, same (A g u) (hs g hu), hf g u hu]
  exact (hx (hmax gt st xt)).elim

private lemma normSurj [Fintype G] (hp : IsPGroup p G) (B : Representation (ZMod p) G E)
    (van : ∀ c : G → E, (∀ g h, c (g*h) = B g (c h) + c g) →
      ∃ e, ∀ g, c g = B g e - e)
    (e : E) (be : ∀ g, B g e = e) : ∃ t, ∑ g : G, B g⁻¹ t = e := by
  classical
  let A : Representation (ZMod p) G (G → ZMod p) := {
    toFun := fun g => {
      toFun := fun u x => u (x*g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    map_one' := by apply LinearMap.ext; intro u; funext x; change u (x*1) = u x; rw [mul_one]
    map_mul' := by
      intro g h
      apply LinearMap.ext; intro u; funext x
      change u (x*(g*h)) = u (x*g*h)
      rw [mul_assoc] }
  obtain ⟨f, h1, hf⟩ := extendFixed hp A B van 1 one_ne_zero (fun _ => rfl) e be
  let δ : G → ZMod p := fun x => if x = 1 then 1 else 0
  have hsum : ∑ g : G, A g⁻¹ δ = 1 := by
    funext x
    rw [Finset.sum_apply]
    change (∑ g : G, if x*g⁻¹ = 1 then (1 : ZMod p) else 0) = 1
    simp [mul_inv_eq_one]
  exact ⟨f δ, by simp_rw [← hf]; rw [← map_sum, hsum, h1]⟩

variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]

-- A trace-one endomorphism turns a vector-space section of the free
-- presentation into a section over the group algebra by summing conjugates.
private lemma traceProjective [Fintype G] (ρ : Representation k G M)
    (t : End k M) (ht : ∑ g : G, ρ.linHom ρ g⁻¹ t = LinearMap.id) :
    Projective (MonoidAlgebra k G) ρ.asModule := by
  let q := Finsupp.linearCombination (MonoidAlgebra k G) (id : ρ.asModule → ρ.asModule)
  have sur : Function.Surjective q := Finsupp.linearCombination_surjective _ Function.surjective_id
  obtain ⟨s, hs⟩ := (q.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  have sec (x : ρ.asModule) : q (s x) = x := LinearMap.congr_fun hs x
  let T := ρ.asModuleEquiv.symm.toLinearMap.comp (t.comp ρ.asModuleEquiv.toLinearMap)
  refine ⟨(s.comp T).sumOfConjugatesEquivariant G, ?_⟩
  intro x
  change q _ = x
  rw [LinearMap.sumOfConjugatesEquivariant_apply, map_sum]
  apply ρ.asModuleEquiv.injective
  rw [map_sum]
  have h := LinearMap.congr_fun ht (ρ.asModuleEquiv x)
  rw [LinearMap.sum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro g _
  rw [LinearMap.conjugate_apply, map_smul, LinearMap.comp_apply, sec]
  simp [T]
  rfl

private lemma obstruction [Finite G] [CharP k p] (hp : IsPGroup p G)
    (ρ : Representation k G M) (hn : ¬ Projective (MonoidAlgebra k G) ρ.asModule) :
    ∃ c : G → End k M, (∀ g h, c (g*h) = ρ.linHom ρ g (c h) + c g) ∧
      ¬ ∃ e, ∀ g, c g = ρ.linHom ρ g e - e := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Module (ZMod p) (End k M) :=
    Module.compHom (End k M) (ZMod.castHom (dvd_refl p) k)
  let B : Representation (ZMod p) G (End k M) := {
    toFun := fun g => (ρ.linHom ρ g).toAddMonoidHom.toZModLinearMap p
    map_one' := by
      apply LinearMap.ext
      intro t
      change ρ.linHom ρ 1 t = t
      rw [map_one]; rfl
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro t
      change ρ.linHom ρ (g*h) t = ρ.linHom ρ g (ρ.linHom ρ h t)
      rw [map_mul]; rfl }
  by_contra bad
  have van : ∀ c : G → End k M, (∀ g h, c (g*h) = B g (c h) + c g) →
      ∃ e, ∀ g, c g = B g e - e := by
    intro c hc
    by_contra he
    exact bad ⟨c, hc, he⟩
  have fixed (g : G) : B g LinearMap.id = LinearMap.id := by
    change ρ.linHom ρ g LinearMap.id = LinearMap.id
    rw [Representation.linHom_apply, LinearMap.id_comp, ← End.mul_eq_comp,
      ← map_mul, mul_inv_cancel, map_one]
    rfl
  obtain ⟨t, ht⟩ := normSurj hp B van LinearMap.id fixed
  exact hn (traceProjective ρ t ht)

end SelfExt

theorem OMA.solution : type_of% @OMA.S_mo_259096_c2.main := by
  intro p hp k hk hchar G hG hfin hpg M hM hmod hfd ρ hn
  obtain ⟨c, hc, nontriv⟩ := SelfExt.obstruction hpg ρ hn
  have c1 : c 1 = 0 := by
    have h := hc 1 1
    rw [one_mul, map_one, End.one_apply] at h
    exact add_left_cancel (by rw [add_zero]; exact h.symm : c 1 + c 1 = c 1 + 0)
  have cancel (g : G) (y : M) : ρ g⁻¹ (ρ g y) = y := by
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply]
  let W : Representation k G (M × M) := {
    toFun := fun g => {
      toFun := fun z => (ρ g z.1 + c g (ρ g z.2), ρ g z.2)
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add] }
    map_one' := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change (ρ 1 x + c 1 (ρ 1 y), ρ 1 y) = (x,y)
      simp [c1]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change (ρ (g*h) x + c (g*h) (ρ (g*h) y), ρ (g*h) y) =
        (ρ g (ρ h x + c h (ρ h y)) + c g (ρ g (ρ h y)), ρ g (ρ h y))
      simp [hc, End.mul_apply, cancel, add_assoc] }
  refine ⟨c, W, fun _ _ _ => rfl, ?_, fun _ _ => rfl, ?_, LinearMap.range_inl k M M,
    fun y => ⟨(0,y), rfl⟩, ?_⟩
  · intro g x
    change (ρ g x + c g (ρ g 0), ρ g 0) = _
    simp
  · exact fun x y h => congrArg Prod.fst h
  rintro ⟨s, hs, equiv⟩
  apply nontriv
  refine ⟨-((LinearMap.fst k M M).comp s), fun g => ?_⟩
  apply LinearMap.ext
  intro y
  have h := congrArg Prod.fst (equiv g (ρ g⁻¹ y))
  change ρ g (s (ρ g⁻¹ y)).1 + c g (ρ g (s (ρ g⁻¹ y)).2) = (s (ρ g (ρ g⁻¹ y))).1 at h
  have inv : ρ g (ρ g⁻¹ y) = y := by
    rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply]
  rw [hs, inv] at h
  simp only [Representation.linHom_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, LinearMap.fst_apply, map_neg]
  rw [← h]
  abel
