import OMAStatements.S_mo_224190_c2
open OMA.S_mo_224190_c2

private lemma rel : a ^ 2 = b ^ 3 := by
  apply mul_inv_eq_one.mp
  change (PresentedGroup.mk braidRels genA)^2 * ((PresentedGroup.mk braidRels genB)^3)⁻¹ = 1
  rw [← map_pow, ← map_pow, ← map_inv, ← map_mul]
  exact PresentedGroup.one_of_mem (by simp [braidRels])

private lemma pa : project a = s := by simp [project, a]
private lemma pb : project b = t := by simp [project, b]
private lemma ss : s ^ 2 = 1 := by
  change (PresentedGroup.mk modRels genA)^2 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by simp [modRels])
private lemma tt : t ^ 3 = 1 := by
  change (PresentedGroup.mk modRels genB)^3 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by simp [modRels])

private lemma modMap {G : Type} [Group G] (x y : G) (hx : x^2 = 1) (hy : y^3 = 1) :
    ∃ f : Modular →* G, f s = x ∧ f t = y := by
  refine ⟨PresentedGroup.toGroup (rels := modRels) (f := fun k : Bool => if k then y else x) ?_, ?_, ?_⟩
  · intro r hr
    simp only [modRels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> simp [genA, genB, hx, hy]
  · simp [s]
  · simp [t]

private lemma braidMap {G : Type} [Group G] (x y : G) (h : x^2 = y^3) :
    ∃ f : Braid3 →* G, f a = x ∧ f b = y := by
  refine ⟨PresentedGroup.toGroup (rels := braidRels) (f := fun k : Bool => if k then y else x) ?_, ?_, ?_⟩
  · intro r hr
    have e : r = genA ^ 2 * (genB ^ 3)⁻¹ := hr
    subst r
    simp [genA, genB, h]
  · simp [a]
  · simp [b]

private lemma surj : Function.Surjective project := by
  let x : project.range := ⟨s, a, pa⟩
  let y : project.range := ⟨t, b, pb⟩
  obtain ⟨f,h,k⟩ := modMap x y (Subtype.ext ss) (Subtype.ext tt)
  have e : project.range.subtype.comp f = MonoidHom.id Modular := by
    apply PresentedGroup.ext
    rintro (_|_)
    · change (f s).val = s
      rw [h]
    · change (f t).val = t
      rw [k]
  intro w
  have ew : (f w).val = w := DFunLike.congr_fun e w
  exact ew ▸ (f w).property

private lemma cent : ∀ w, Commute z w := by
  have e : (MulAut.conj z).toMonoidHom = MonoidHom.id Braid3 := by
    apply PresentedGroup.ext
    rintro (_|_)
    · change z * a * z⁻¹ = a
      rw [((Commute.refl a).pow_left 2).eq, mul_assoc, mul_inv_cancel, mul_one]
    · change a^2 * b * (a^2)⁻¹ = b
      rw [rel, ((Commute.refl b).pow_left 3).eq, mul_assoc, mul_inv_cancel, mul_one]
  intro w
  have h : z * w * z⁻¹ = w := DFunLike.congr_fun e w
  exact mul_inv_eq_iff_eq_mul.mp h

private lemma kerEq : project.ker = Subgroup.zpowers z := by
  let N := Subgroup.zpowers z
  have cn (x : Braid3) (hx : x ∈ N) (w : Braid3) : Commute x w := by
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact (cent w).zpow_left n
  let : N.Normal := ⟨by
    intro x hx w
    rw [← (cn x hx w).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact hx⟩
  let m := QuotientGroup.mk' N
  have hz : m (a^2) = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers z)
  obtain ⟨f,h,k⟩ := modMap (m a) (m b) (by rw [← map_pow, hz]) (by rw [← map_pow, ← rel, hz])
  have e : f.comp project = m := by
    apply PresentedGroup.ext
    rintro (_|_)
    · change f (project a) = m a
      rw [pa,h]
    · change f (project b) = m b
      rw [pb,k]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · intro x hx
    change project x = 1 at hx
    apply (QuotientGroup.eq_one_iff (N := N) x).mp
    change m x = 1
    rw [← e, MonoidHom.comp_apply, hx, map_one]
  · change project (a^2) = 1
    rw [map_pow, pa, ss]

private lemma infiniteZ : Function.Injective (fun n : ℤ => z ^ n) := by
  obtain ⟨f,h,_⟩ := braidMap (Multiplicative.ofAdd (3 : ℤ)) (Multiplicative.ofAdd (2 : ℤ)) (by decide)
  intro i j hij
  have e := congrArg (fun x => (f x).toAdd) hij
  simp [z, h] at e
  omega

private lemma overMap {E : Type} [Group E] (q : E →* Modular) (x y : E)
    (hx : q x = s) (hy : q y = t) (r : x^2 = y^3) :
    ∃ f : Braid3 →* E, q.comp f = project ∧ f z = x^2 := by
  obtain ⟨f,h,k⟩ := braidMap x y r
  refine ⟨f, ?_, by rw [show z = a^2 from rfl, map_pow,h]⟩
  apply PresentedGroup.ext
  rintro (_|_)
  · change q (f a) = project a
    rw [h,hx,pa]
  · change q (f b) = project b
    rw [k,hy,pb]

private lemma weak {E : Type} [Group E] (q : E →* Modular)
    (sq : Function.Surjective q) (cq : CentralKernel q) :
    ∃ f : Braid3 →* E, q.comp f = project := by
  obtain ⟨x,hx⟩ := sq s
  obtain ⟨y,hy⟩ := sq t
  let d := x^2 * (y^3)⁻¹
  have hd : q d = 1 := by simp [d,hx,hy,ss,tt]
  have r : (d*x)^2 = (d*y)^3 := by
    rw [(cq d hd x).mul_pow, (cq d hd y).mul_pow, pow_succ d 2, mul_assoc]
    simp [d,mul_assoc]
  obtain ⟨f,h,_⟩ := overMap q (d*x) (d*y) (by rw [map_mul,hd,hx,one_mul]) (by rw [map_mul,hd,hy,one_mul]) r
  exact ⟨f,h⟩

private lemma coset {E : Type} [Group E] (q : E →* Modular) (cq : CentralKernel q)
    (f : Braid3 →* E) (hf : q.comp f = project) (u : E) :
    (∃ g : Braid3 →* E, q.comp g = project ∧ g z = u) ↔
    ∃ c : E, q c = 1 ∧ u = c ^ 6 * f z := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    let A := g a * (f a)⁻¹
    let B := g b * (f b)⁻¹
    have he (w : Braid3) : q (g w * (f w)⁻¹) = 1 := by
      rw [map_mul,map_inv,← MonoidHom.comp_apply,← MonoidHom.comp_apply,hf,hg,mul_inv_cancel]
    have ha : q A = 1 := he a
    have hb : q B = 1 := he b
    have ea : g z = A^2 * f z := by
      change g (a^2) = A^2 * f (a^2)
      rw [map_pow,map_pow,← (cq A ha (f a)).mul_pow]
      simp [A]
    have eb : g z = B^3 * f z := by
      change g (a^2) = B^3 * f (a^2)
      rw [rel,map_pow,map_pow,← (cq B hb (f b)).mul_pow]
      simp [B]
    have eq : A^2 = B^3 := mul_right_cancel (ea.symm.trans eb)
    refine ⟨A * B⁻¹, by simp [ha,hb], ?_⟩
    have hc : (A * B⁻¹)^3 = A := by
      rw [(cq A ha B⁻¹).mul_pow,inv_pow,← eq]
      group
    rw [show 6 = 3 * 2 from rfl, pow_mul,hc,ea]
  · rintro ⟨c,hc,rfl⟩
    have ea : (c^3 * f a)^2 = c^6 * f z := by
      rw [((cq c hc (f a)).pow_left 3).mul_pow, ← pow_mul, ← map_pow]
    have eb : (c^2 * f b)^3 = c^6 * f z := by
      rw [((cq c hc (f b)).pow_left 2).mul_pow, ← pow_mul, ← map_pow, ← rel]
    obtain ⟨g,h,k⟩ := overMap q (c^3 * f a) (c^2 * f b)
      (by rw [map_mul,map_pow,hc,one_pow,one_mul,← MonoidHom.comp_apply,hf,pa])
      (by rw [map_mul,map_pow,hc,one_pow,one_mul,← MonoidHom.comp_apply,hf,pb])
      (ea.trans eb.symm)
    exact ⟨g,h,k.trans ea⟩

theorem OMA.solution : type_of% @OMA.S_mo_224190_c2.main := by
  refine ⟨surj, ?_, kerEq, infiniteZ, ?_, ?_⟩
  · intro x hx w
    have h : x ∈ project.ker := hx
    rw [kerEq] at h
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    exact (cent w).zpow_left n
  · intro E _ q sq cq
    obtain ⟨f,h⟩ := weak q sq cq
    exact ⟨f,h,coset q cq f h⟩
  · rintro ⟨U,inst,p,sp,_,univ⟩
    let C := Multiplicative (ZMod 2)
    let v : C := Multiplicative.ofAdd 1
    obtain ⟨χ,h,_⟩ := modMap v 1 (by decide) (one_pow 3)
    let q := MonoidHom.fst Modular C
    have sq : Function.Surjective q := fun x => ⟨(x,1),rfl⟩
    have cq : CentralKernel q := by
      rintro ⟨x,y⟩ hx ⟨w,u⟩
      change x = 1 at hx
      subst x
      exact Prod.ext (show 1*w = w*1 by simp) (mul_comm y u)
    obtain ⟨f,_,uniq⟩ := univ _ q sq cq
    have e := (uniq (p.prod (χ.comp p)) rfl).trans (uniq (p.prod (1 : U →* C)) rfl).symm
    obtain ⟨x,hx⟩ := sp s
    have ex : χ (p x) = 1 := congrArg Prod.snd (DFunLike.congr_fun e x)
    rw [hx,h] at ex
    exact (show v ≠ 1 by decide) ex
