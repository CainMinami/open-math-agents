import OMAStatements.S_mo_153645_c2

open OMA.S_mo_153645_c2

private theorem sylowLoc {G : Type} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (f : G →* P) (hf : Function.Surjective f) : Localization p f := by
  refine ⟨fun n hn => (P.isPGroup'.powEquiv hn).bijective, ?_⟩
  intro T _ ht h
  have hc : Nat.card f.ker = P.index := by
    have he := f.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top] at he
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (he.trans P.index_mul_card.symm)
  have hk : f.ker ≤ h.ker := by
    intro a ha
    apply MonoidHom.mem_ker.mpr
    apply (ht P.index (hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index)).1
    have he : a ^ P.index = 1 := by
      rw [← hc]
      exact congrArg (fun b : f.ker => (b : G)) (pow_card_eq_one' (x := (⟨a, ha⟩ : f.ker)))
    simp [← map_pow, he]
  let e := f.liftOfSurjective (G₃ := T) hf
  have he : (e ⟨h, hk⟩).comp f = h := congrArg Subtype.val (e.symm_apply_apply ⟨h, hk⟩)
  refine ⟨_, he, fun k hq => ?_⟩
  ext b
  obtain ⟨a, rfl⟩ := hf b
  exact DFunLike.congr_fun (hq.trans he.symm) a

theorem OMA.solution : type_of% @OMA.S_mo_153645_c2.main := by
  classical
  intro G _ _ _ x y
  constructor
  · rintro ⟨g, hg⟩ p hp L _ f _
    exact ⟨f g, by simpa using congrArg f hg⟩
  intro h
  let e := Sylow.directProductOfNormal (G := G) (fun P => inferInstance)
  have aux (p : (Nat.card G).primeFactors) (P : Sylow p G) :
      ∃ a : P, a * e.symm x p P = e.symm y p P * a := by
    have hp : Fact (Nat.Prime p.val) := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
    let f : G →* P := {
      toFun := fun z => e.symm z p P
      map_one' := by simp
      map_mul' := by intros; simp }
    apply h p hp.out P f
    apply sylowLoc
    intro a
    refine ⟨e (Pi.mulSingle p (Pi.mulSingle P a)), ?_⟩
    simp [f]
  choose g hg using aux
  refine ⟨e g, e.symm.injective ?_⟩
  rw [map_mul, map_mul, e.symm_apply_apply]
  funext p P
  exact hg p P
