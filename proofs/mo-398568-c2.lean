import OMAStatements.S_mo_398568_c2
open Matrix MatrixGroups ModularGroup OMA.S_mo_398568_c2

private theorem generated (H : Subgroup D) (hs : sGen ∈ H) (ht : tGen ∈ H)
    (hr : reflGen ∈ H) (A : D) : A ∈ H := by
  have h : Subgroup.closure {S, T} ≤ H.comap SpecialLinearGroup.toGL := by
    rw [Subgroup.closure_le]
    rintro B (rfl | hB)
    · exact hs
    · change B = T at hB
      subst B
      exact ht
  rw [SpecialLinearGroup.SL2Z_generators] at h
  have aux (B : D) (hb : B.val.det = 1) : B ∈ H := by
    have hm := h (show (⟨B.val, hb⟩ : SL(2, ℤ)) ∈ ⊤ from trivial)
    change SpecialLinearGroup.toGL _ ∈ H at hm
    exact (show SpecialLinearGroup.toGL (⟨B.val, hb⟩ : SL(2, ℤ)) = B from
      Units.ext rfl) ▸ hm
  rcases Int.isUnit_iff.mp (GeneralLinearGroup.det A).isUnit with ha | ha
  · exact aux A ha
  · change A.val.det = -1 at ha
    have hm : A * reflGen ∈ H := by
      apply aux
      rw [Units.val_mul, det_mul, ha, show reflGen.val.det = -1 by
        simp [reflGen, det_fin_two_of]]
      norm_num
    simpa using H.mul_mem hm (H.inv_mem hr)

private theorem hopf (q : D →* D) (hq : Function.Surjective q) :
    Function.Injective q := by
  have aux (K : Type) [Group K] [Finite K] (π : D →* K) :
      ∃ r : D →* K, r.comp q = π := by
    let : Finite (D →* K) := Finite.of_injective
      (fun f : D →* K => (f sGen, f tGen, f reflGen)) (by
        intro f g he
        simp only [Prod.mk.injEq] at he
        exact MonoidHom.ext (generated (f.eqLocus g) he.1 he.2.1 he.2.2))
    apply Finite.surjective_of_injective (f := fun r : D →* K => r.comp q) _ π
    intro f g he
    ext A
    obtain ⟨B, rfl⟩ := hq A
    exact DFunLike.congr_fun he B
  intro A B he
  apply GeneralLinearGroup.ext
  intro i j
  let n := (B.val i j - A.val i j).natAbs + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let π : D →* GL (Fin 2) (ZMod n) := GeneralLinearGroup.map (Int.castRingHom _)
  obtain ⟨r, hr⟩ := aux _ π
  have eq : π A = π B := by rw [← hr, MonoidHom.comp_apply, MonoidHom.comp_apply, he]
  have eq' : (A.val i j : ZMod n) = (B.val i j : ZMod n) :=
    congrArg (fun C : GL (Fin 2) (ZMod n) => C.val i j) eq
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp eq') (by unfold n; omega))).symm

private theorem onBasis (b : FreeBasis) {H : Type} [Group H] (f g : G →* H)
    (hx : f x = g x) (hy : f y = g y) : f = g :=
  (b H (g x) (g y)).unique ⟨hx, hy⟩ ⟨rfl, rfl⟩

private theorem liftPair (b : FreeBasis) (a c d e : G)
    (left : ∀ f : G →* G, f x = d → f y = e → f a = x ∧ f c = y)
    (right : ∀ f : G →* G, f x = a → f y = c → f d = x ∧ f e = y) :
    ∃ f : MulAut G, f x = a ∧ f y = c := by
  obtain ⟨f, ⟨fa, fc⟩, _⟩ := b G a c
  obtain ⟨g, ⟨gd, ge⟩, _⟩ := b G d e
  have l := left g gd ge
  have r := right f fa fc
  have h1 : g.comp f = MonoidHom.id G := onBasis b _ _
    (by simpa only [MonoidHom.id_apply, MonoidHom.comp_apply, fa] using l.1)
    (by simpa only [MonoidHom.id_apply, MonoidHom.comp_apply, fc] using l.2)
  have h2 : f.comp g = MonoidHom.id G := onBasis b _ _
    (by simpa only [MonoidHom.id_apply, MonoidHom.comp_apply, gd] using r.1)
    (by simpa only [MonoidHom.id_apply, MonoidHom.comp_apply, ge] using r.2)
  exact ⟨{ toFun := f, invFun := g, map_mul' := f.map_mul,
           left_inv := DFunLike.congr_fun h1, right_inv := DFunLike.congr_fun h2 }, fa, fc⟩

private theorem covers (b : FreeBasis) (A : D) : ∃ f : MulAut G, (A, f) ∈ words := by
  let H := words.map (MonoidHom.fst D (MulAut G))
  have h : A ∈ H := by
    apply generated
    · obtain ⟨f, hx, hy⟩ := liftPair b y x⁻¹ y⁻¹ x
        (by intros; simp [*]) (by intros; simp [*])
      exact ⟨(sGen, f), Subgroup.subset_closure (Or.inl ⟨rfl, hx, hy⟩), rfl⟩
    · obtain ⟨f, hx, hy⟩ := liftPair b x (x * y) x (x⁻¹ * y)
        (by intros; simp [*]) (by intros; simp [*])
      exact ⟨(tGen, f), Subgroup.subset_closure (Or.inr (Or.inl ⟨rfl, hx, hy⟩)), rfl⟩
    · obtain ⟨f, hx, hy⟩ := liftPair b x⁻¹ y x⁻¹ y
        (by intros; simp [*]) (by intros; simp [*])
      exact ⟨(reflGen, f), Subgroup.subset_closure (Or.inr (Or.inr ⟨rfl, hx, hy⟩)), rfl⟩
  obtain ⟨⟨B, f⟩, hf, he⟩ := h
  change B = A at he
  subst B
  exact ⟨f, hf⟩

private abbrev V := Multiplicative (Fin 2 → ℤ)
private abbrev M := Matrix (Fin 2) (Fin 2) ℤ

private theorem linearize (b : FreeBasis) (v : G →* V)
    (vx : (v x).toAdd = ![1, 0]) (vy : (v y).toAdd = ![0, 1]) :
    ∃ L : MulAut G →* D, (∀ f : MulAut G, ∀ i j, (L f).val i j = ![(v (f x)).toAdd i, (v (f y)).toAdd i] j) ∧ ∀ (f : MulAut G) (A : D), L f = A ↔
      ∀ g : G, (v (f g)).toAdd = A.val *ᵥ (v g).toAdd := by
  let m (f : MulAut G) : M := Matrix.of fun i j =>
    ![(v (f x)).toAdd i, (v (f y)).toAdd i] j
  have acts (f : MulAut G) (g : G) :
      (v (f g)).toAdd = m f *ᵥ (v g).toAdd := by
    let w : G →* V := {
      toFun := fun a => Multiplicative.ofAdd (m f *ᵥ (v a).toAdd)
      map_one' := by simp
      map_mul' := by
        intro a c
        rw [map_mul]
        exact congrArg Multiplicative.ofAdd (mulVec_add (m f) (v a).toAdd (v c).toAdd) }
    have hw : v.comp f.toMonoidHom = w := by
      apply onBasis b
      · apply Multiplicative.toAdd.injective
        change (v (f x)).toAdd = m f *ᵥ (v x).toAdd
        rw [vx]
        funext i
        simp [mulVec, dotProduct, Fin.sum_univ_two, m]
      · apply Multiplicative.toAdd.injective
        change (v (f y)).toAdd = m f *ᵥ (v y).toAdd
        rw [vy]
        funext i
        simp [mulVec, dotProduct, Fin.sum_univ_two, m]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hw g)
  have uniq (f : MulAut G) (A : M)
      (h : ∀ g : G, (v (f g)).toAdd = A *ᵥ (v g).toAdd) : m f = A := by
    have hx := h x
    have hy := h y
    rw [vx] at hx
    rw [vy] at hy
    ext i j
    fin_cases j <;> simp [m, hx, hy, mulVec, dotProduct, Fin.sum_univ_two]
  let r : MulAut G →* M := {
    toFun := m
    map_one' := uniq 1 1 (by simp)
    map_mul' := fun f k => uniq (f * k) (m f * m k) (by
      intro g
      change (v (f (k g))).toAdd = _
      rw [acts f, acts k, mulVec_mulVec]) }
  refine ⟨r.toHomUnits, fun _ _ _ => rfl, fun f A => ⟨?_, fun h => Units.ext (uniq f A.val h)⟩⟩
  rintro rfl
  exact acts f

theorem OMA.solution : type_of% @OMA.S_mo_398568_c2.main := by
  intro b p hp hk
  obtain ⟨v, ⟨hx, hy⟩, _⟩ := b V (Multiplicative.ofAdd ![1, 0]) (Multiplicative.ofAdd ![0, 1])
  have vx : (v x).toAdd = ![1, 0] := congrArg Multiplicative.toAdd hx
  have vy : (v y).toAdd = ![0, 1] := congrArg Multiplicative.toAdd hy
  obtain ⟨L, cols, acts⟩ := linearize b v vx vy
  have hw : words ≤ (L.comp (MonoidHom.snd D (MulAut G))).eqLocus
      (MonoidHom.fst D (MulAut G)) := by
    unfold words
    rw [Subgroup.closure_le]
    rintro ⟨A, f⟩ hm
    change L f = A
    change (A = sGen ∧ f x = y ∧ f y = x⁻¹) ∨
      (A = tGen ∧ f x = x ∧ f y = x * y) ∨
      (A = reflGen ∧ f x = x⁻¹ ∧ f y = y) at hm
    rcases hm with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    all_goals
      apply GeneralLinearGroup.ext
      intro i j
      rw [cols, h1, h2]
      fin_cases i <;> fin_cases j <;>
        norm_num [sGen, tGen, reflGen, SpecialLinearGroup.coe_GL_coe_matrix, vx, vy]
  have evalWord (A : D) (f : MulAut G) (h : (A, f) ∈ words) : L f = A := hw h
  have hker : p.ker ≤ L.ker := by
    intro f hf
    obtain ⟨g, rfl⟩ := (hk f).mp hf
    apply (acts _ 1).mpr
    intro a
    simp [MulAut.conj_apply, mul_assoc]
  let q : D →* D := p.liftOfSurjective hp ⟨L, hker⟩
  have hq (f : MulAut G) : q (p f) = L f :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨L, hker⟩ f
  have sur : Function.Surjective q := by
    intro A
    obtain ⟨f, hf⟩ := covers b A
    exact ⟨p f, (hq f).trans (evalWord A f hf)⟩
  let u : D ≃* D := MulEquiv.ofBijective q ⟨hopf q sur, sur⟩
  have key (A : D) (f : MulAut G) : p f = u.symm A ↔ L f = A := by
    rw [← hq]
    exact u.toEquiv.eq_symm_apply
  refine ⟨v, u.symm, vx, vy, covers b, fun A f h => (key A f).mpr (evalWord A f h),
    fun A f => (key A f).trans (acts f A), ?_, ?_⟩
  · rw [(hk _).mpr ⟨x, rfl⟩, ← map_one u.symm]
    intro h
    have he := u.symm.injective h
    have : (0 : ℤ) = 2 := congrArg (fun A : D => A.val 0 1) he
    contradiction
  · intro f hf B he
    obtain ⟨k, kx, ky⟩ := liftPair b x (x * y) x (x⁻¹ * y)
      (by intros; simp [*]) (by intros; simp [*])
    have hword : (tGen, k) ∈ words :=
      Subgroup.subset_closure (Or.inr (Or.inl ⟨rfl, kx, ky⟩))
    have hpk := (key tGen k).mpr (evalWord _ _ hword)
    obtain ⟨g, hg⟩ := (hk (f * k⁻¹)).mp (by rw [map_mul, map_inv, hf, hpk, mul_inv_cancel])
    have hfk : f = MulAut.conj g * k := by rw [hg, inv_mul_cancel_right]
    rw [hfk, MulAut.mul_apply, ky, MulAut.conj_apply] at he
    change g.val * (X * Y) * g.val⁻¹ = B * Y * B⁻¹ at he
    have ht := congrArg (fun C : D => C.val.trace) he
    simp only [Units.val_mul, trace_units_conj] at ht
    have h6 : (tGen.val * tGen.val * Y.val).trace = 6 := by decide
    have h2 : Y.val.trace = 2 := by decide
    rw [h6, h2] at ht
    contradiction
