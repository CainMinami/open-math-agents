import OMAStatements.S_mo_379341_c2

namespace OMA.S_mo_379341_c2

variable {R : Type} [CommRing R] {p q : PrimeSpectrum R}

private theorem ofPath (g : Path p q) : Certificate p.asIdeal q.asIdeal := by
  let f : ℝ → PrimeSpectrum R := fun x => g (Set.projIcc 0 1 zero_le_one x)
  have hf : Continuous f := g.continuous.comp continuous_projIcc
  have h0 : f 0 = p := by
    unfold f
    rw [Set.projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    exact g.source
  have h1 : f 1 = q := by
    unfold f
    rw [Set.projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    exact g.target
  let S : ℚ → ℚ → Submonoid R := fun l u =>
    { carrier := {a | ∀ x ∈ Set.Icc (l : ℝ) (u : ℝ), a ∉ (f x).asIdeal}
      one_mem' := fun x _ => (Ideal.ne_top_iff_one _).mp (f x).isPrime.ne_top
      mul_mem' := fun ha hb x hx h =>
        ((f x).isPrime.mul_mem_iff_mem_or_mem.mp h).elim (ha x hx) (hb x hx) }
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l u hlu h
    exact h l ⟨le_rfl, by exact_mod_cast hlu.le⟩ (Ideal.zero_mem _)
  · intro l u a b h
    exact ⟨fun x hx ha => h x hx (Ideal.mul_mem_right _ _ ha),
      fun x hx hb => h x hx (Ideal.mul_mem_left _ _ hb)⟩
  · intro l u i j hli hju a ha x hx
    exact ha x ⟨le_trans (by exact_mod_cast hli) hx.1, le_trans hx.2 (by exact_mod_cast hju)⟩
  · intro l u _ a b hab
    let c : {r : R // r = a ∨ r = b} → Set ℝ :=
      fun r => f ⁻¹' (↑(PrimeSpectrum.basicOpen r.val) : Set (PrimeSpectrum R))
    have cover : Set.Icc (l : ℝ) (u : ℝ) ⊆ ⋃ r, c r := by
      intro x hx
      apply Set.mem_iUnion.mpr
      by_cases ha : a ∈ (f x).asIdeal
      · exact ⟨⟨b, Or.inr rfl⟩, fun hb => hab x hx (Ideal.add_mem _ ha hb)⟩
      · exact ⟨⟨a, Or.inl rfl⟩, ha⟩
    obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := c) isCompact_Icc
      (fun _ => PrimeSpectrum.isOpen_basicOpen.preimage hf) cover
    obtain ⟨d, hd, hdδ⟩ := exists_rat_btwn hδ
    refine ⟨d, by exact_mod_cast hd, ?_⟩
    intro i j hli hij hju hsmall
    obtain ⟨r, hr⟩ := h i ⟨by exact_mod_cast hli, by exact_mod_cast hij.le.trans hju⟩
    have hm : r.val ∈ S i j := by
      intro x hx
      apply hr
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact lt_trans (lt_of_le_of_lt (sub_le_sub hx.2 le_rfl) (by exact_mod_cast hsmall : (j : ℝ) - i < d)) hdδ
    rcases r.property with e | e
    · exact Or.inl (e ▸ hm)
    · exact Or.inr (e ▸ hm)
  · intro l u hl hu a ha h
    exact h 0 ⟨by exact_mod_cast hl.le, by exact_mod_cast hu.le⟩ (by rwa [h0])
  · intro l u hl hu a ha h
    exact h 1 ⟨by exact_mod_cast hl.le, by exact_mod_cast hu.le⟩ (by rwa [h1])


private theorem toPath (hp : p.asIdeal.IsMaximal) (hq : q.asIdeal.IsMaximal)
    (cert : Certificate p.asIdeal q.asIdeal) : Nonempty (Path p q) := by
  obtain ⟨S, hz, hs, hm, href, hleft, hright⟩ := cert
  let U (x : ℝ) (a : R) := ∃ l u : ℚ, (l : ℝ) < x ∧ x < (u : ℝ) ∧ a ∈ S l u
  have add (x : ℝ) (a b : R) : U x (a + b) → U x a ∨ U x b := by
    rintro ⟨l, u, hl, hu, hab⟩
    obtain ⟨d, hd, h⟩ := href l u (by exact_mod_cast hl.trans hu) a b hab
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    obtain ⟨i, hi, hix⟩ := exists_rat_btwn (max_lt hl (show x - d < x by linarith))
    obtain ⟨hli, hdi⟩ := max_lt_iff.mp hi
    obtain ⟨j, hxj, hj⟩ := exists_rat_btwn (lt_min hu (show x < (i : ℝ) + d by linarith))
    obtain ⟨hju, hdj⟩ := lt_min_iff.mp hj
    have hji : (j : ℝ) - i < d := by linarith
    rcases h i j (by exact_mod_cast hli.le) (by exact_mod_cast hix.trans hxj)
      (by exact_mod_cast hju.le) (by exact_mod_cast hji) with ha | hb
    · exact Or.inl ⟨i, j, hix, hxj, ha⟩
    · exact Or.inr ⟨i, j, hix, hxj, hb⟩
  let I (x : ℝ) : Ideal R :=
    { carrier := {a | ¬ U x a}
      zero_mem' := by
        rintro ⟨l, u, hl, hu, h⟩
        exact hz l u (by exact_mod_cast hl.trans hu) h
      add_mem' := fun {a b} ha hb h => (add x a b h).elim ha hb
      smul_mem' := by
        rintro a b hb ⟨l, u, hl, hu, h⟩
        exact hb ⟨l, u, hl, hu, (hs l u a b h).2⟩ }
  have prime (x : ℝ) : (I x).IsPrime := by
    constructor
    · apply (Ideal.ne_top_iff_one _).mpr
      obtain ⟨l, _, hl⟩ := exists_rat_btwn (show x - 1 < x by linarith)
      obtain ⟨u, hu, _⟩ := exists_rat_btwn (show x < x + 1 by linarith)
      exact fun h => h ⟨l, u, hl, hu, (S l u).one_mem⟩
    · intro a b hab
      change (¬ U x a) ∨ (¬ U x b)
      by_contra! h
      obtain ⟨⟨l, u, hl, hu, ha⟩, ⟨i, j, hi, hj, hb⟩⟩ := h
      exact hab ⟨max l i, min u j, by simpa using max_lt hl hi,
        by simpa using lt_min hu hj,
        (S _ _).mul_mem (hm l u _ _ (le_max_left _ _) (min_le_left _ _) ha)
          (hm i j _ _ (le_max_right _ _) (min_le_right _ _) hb)⟩
  let f : ℝ → PrimeSpectrum R := fun x => ⟨I x, prime x⟩
  have hf : Continuous f := by
    apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
    rintro _ ⟨a, rfl⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    change ¬ ¬ U x a at hx
    obtain ⟨l, u, hl, hu, ha⟩ := not_not.mp hx
    exact ⟨Set.Ioo (l : ℝ) (u : ℝ), fun y hy h => h ⟨l, u, hy.1, hy.2, ha⟩,
      isOpen_Ioo, hl, hu⟩
  refine ⟨{ toFun := fun t => f t
            continuous_toFun := hf.comp continuous_subtype_val
            source' := ?_
            target' := ?_ }⟩
  · change f 0 = p
    apply PrimeSpectrum.ext
    symm
    apply hp.eq_of_le (prime 0).ne_top
    rintro a ha ⟨l, u, hl, hu, h⟩
    exact hleft l u (by exact_mod_cast hl) (by exact_mod_cast hu) a ha h
  · change f 1 = q
    apply PrimeSpectrum.ext
    symm
    apply hq.eq_of_le (prime 1).ne_top
    rintro a ha ⟨l, u, hl, hu, h⟩
    exact hright l u (by exact_mod_cast hl) (by exact_mod_cast hu) a ha h

end OMA.S_mo_379341_c2

open OMA.S_mo_379341_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_379341_c2.main := by
  intro R _ p q hp hq
  exact ⟨fun ⟨g⟩ => ofPath g, toPath hp hq⟩
