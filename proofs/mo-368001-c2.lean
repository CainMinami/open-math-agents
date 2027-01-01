import OMAStatements.S_mo_368001_c2

open OMA.S_mo_368001_c2 SemidirectProduct

namespace RealActionCriterion

private def Spans (u : ℚ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ q, a < u q ∧ u q < b

private theorem ratSpans : Spans (fun q => q) :=
  fun _ _ h => exists_rat_btwn h

private theorem cutUnique {u : ℚ → ℝ} (hu : Spans u) {a b : ℝ}
    (h : ∀ q, a < u q ↔ b < u q) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · obtain ⟨q, hq, hq'⟩ := hu _ _ hab
    exact absurd ((h q).mp hq) (not_lt.mpr hq'.le)
  · exact hab
  · obtain ⟨q, hq, hq'⟩ := hu _ _ hab
    exact absurd ((h q).mpr hq) (not_lt.mpr hq'.le)

private theorem transfer {u v : ℚ → ℝ} (hu : Spans u)
    (ord : ∀ q r, u q < u r ↔ v q < v r) (a : ℝ) :
    ∃ b : ℝ, ∀ q, a < u q ↔ b < v q := by
  let S := {z : ℝ | ∃ q, a < u q ∧ v q = z}
  obtain ⟨i, hi, _⟩ := hu a (a + 1) (by linarith)
  have ne : S.Nonempty := ⟨v i, i, hi, rfl⟩
  refine ⟨sInf S, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨j, hj, hjq⟩ := hu _ _ h
    obtain ⟨k, _, hk⟩ := hu (a - 1) a (by linarith)
    have lb : BddBelow S := by
      refine ⟨v k, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact ((ord k r).mp (hk.trans hr)).le
    exact lt_of_le_of_lt (csInf_le lb (show v j ∈ S from ⟨j, hj, rfl⟩)) ((ord j q).mp hjq)
  · by_contra! hn
    apply (not_le.mpr h)
    apply le_csInf ne
    rintro _ ⟨r, hr, rfl⟩
    exact ((ord q r).mp (hn.trans_lt hr)).le

private theorem completeMarks {y : ℚ → ℝ} (hy : Spans y)
    (ord : ∀ q r : ℚ, (q : ℝ) < r ↔ y q < y r) :
    ∃ h : ℝ ≃o ℝ, ∀ q : ℚ, h q = y q := by
  choose f hf using transfer ratSpans ord
  have mono : StrictMono f := by
    intro a b hab
    obtain ⟨q, ha, hb⟩ := exists_rat_btwn hab
    exact lt_of_lt_of_le ((hf a q).mp ha) (le_of_not_gt fun h => hb.asymm ((hf b q).mpr h))
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := transfer hy (fun q r => (ord q r).symm) b
    exact ⟨a, cutUnique hy fun q => (hf a q).symm.trans (ha q).symm⟩
  refine ⟨mono.orderIsoOfSurjective f onto, fun q => ?_⟩
  exact cutUnique hy fun r => (hf q r).symm.trans (ord q r)

private theorem agree (f g : ℝ ≃o ℝ) (h : ∀ q : ℚ, f q = g q) : f = g := by
  apply OrderIso.ext
  funext a
  apply cutUnique (u := fun q => f q) (by
    intro x z hxz
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (f.symm.strictMono hxz)
    exact ⟨q, f.symm_apply_lt.mp hq, f.lt_symm_apply.mp hq'⟩)
  intro q
  rw [f.lt_iff_lt, h q, g.lt_iff_lt]

private theorem powers {G H : Type} [Group G] [Group H] (ρ : G →* H)
    (φ : MulAut G) (h : H) (hc : ∀ g, ρ (φ g) = MulAut.conj h (ρ g))
    (k : ℤ) (g : G) : ρ ((φ ^ k) g) = MulAut.conj (h ^ k) (ρ g) := by
  have pos (m : ℕ) (x : G) : ρ ((φ ^ m) x) = MulAut.conj (h ^ m) (ρ x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', map_mul MulAut.conj, MulAut.mul_apply, MulAut.mul_apply, hc, ih]
  cases k with
  | ofNat m => simpa using pos m g
  | negSucc m =>
    rw [Int.negSucc_eq, zpow_neg, zpow_neg, map_inv, ← Nat.cast_succ, zpow_natCast, zpow_natCast]
    apply (MulAut.conj (h ^ (m + 1))).injective
    rw [← pos]
    simp

end RealActionCriterion

open RealActionCriterion

theorem OMA.solution : type_of% @OMA.S_mo_368001_c2.main := by
  intro n φ ρ hρ
  constructor
  · rintro ⟨σ, hσ⟩
    let t := Multiplicative.ofAdd (1 : ℤ)
    let h := σ (inr t)
    have ht : cyclicAction φ t = φ := by
      change φ ^ (1 : ℤ) = φ
      exact zpow_one _
    have res (g) : σ (inl g) = ρ g :=
      DFunLike.congr_fun hσ g
    have intertwine (g) : ρ (φ g) * h = h * ρ g := by
      rw [← res, ← res, ← DFunLike.congr_fun ht g, inl_aut, map_mul, map_mul, map_inv]
      simp [h, mul_assoc]
    have cmp (g) (q r : ℚ) : ρ g q < (r : ℝ) ↔ ρ (φ g) (h q) < h r := by
      have he : ρ (φ g) (h q) = h (ρ g q) := DFunLike.congr_fun (intertwine g) (q : ℝ)
      rw [he, h.lt_iff_lt]
    refine ⟨fun q => h q, ?_, cmp, ?_⟩
    · intro a b hab
      obtain ⟨q, ha, hb⟩ := exists_rat_btwn (h.symm.strictMono hab)
      exact ⟨q, h.symm_apply_lt.mp ha, h.lt_symm_apply.mp hb⟩
    · have down : ∃ g x, ρ g x < x := by
        by_contra! hu
        apply hρ
        apply MonoidHom.ext
        intro g
        apply OrderIso.ext
        funext x
        change ρ g x = x
        have hx := hu g⁻¹ (ρ g x)
        rw [map_inv] at hx
        exact le_antisymm (hx.trans_eq ((ρ g).symm_apply_apply x)) (hu g x)
      obtain ⟨g, x, hx⟩ := down
      obtain ⟨r, hr, hrx⟩ := exists_rat_btwn hx
      obtain ⟨q, hrq, hqx⟩ := exists_rat_btwn hrx
      exact ⟨g, q, r, Rat.cast_lt.mp hrq, (cmp g q r).mp (((ρ g).strictMono hqx).trans hr)⟩
  · rintro ⟨y, hy, cmp, _⟩
    have ord (q r : ℚ) : (q : ℝ) < r ↔ y q < y r := by
      have h := cmp 1 q r
      rw [map_one, map_one, map_one] at h
      exact h
    obtain ⟨h, marks⟩ := completeMarks hy ord
    have hc (g) : ρ (φ g) = MulAut.conj h (ρ g) := by
      change ρ (φ g) = h * ρ g * h⁻¹
      apply (eq_mul_inv_iff_mul_eq).mpr
      apply agree
      intro q
      change ρ (φ g) (h q) = h (ρ g q)
      apply cutUnique (u := y) hy
      intro r
      rw [marks q, ← cmp g q r, ← marks r, h.lt_iff_lt]
    have compat (k : Multiplicative ℤ) :
        ρ.comp (cyclicAction φ k).toMonoidHom =
          (MulAut.conj (zpowersHom _ h k)).toMonoidHom.comp ρ := by
      apply MonoidHom.ext
      exact powers ρ φ h hc k.toAdd
    exact ⟨SemidirectProduct.lift ρ (zpowersHom _ h) compat,
      MonoidHom.ext (SemidirectProduct.lift_inl ρ _ compat)⟩
