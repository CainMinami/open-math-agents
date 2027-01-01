import OMAStatements.S_mo_371292_c2

open CategoryTheory OMA.S_mo_371292_c2

namespace QuantaleObstruction

variable {C : Type*} [Category* C] {X : C}

lemma mk_le_iff_factors {T : C} (g : T ⟶ X) [Mono g] (p : Subobject X) :
    Subobject.mk g ≤ p ↔ p.Factors g := by
  exact ⟨fun h => Subobject.factors_of_le g h (Subobject.mk_factors_self g),
    fun h => Subobject.mk_le_of_comm (p.factorThru g h) (p.factorThru_arrow g h)⟩

/-- The right adjoint evaluated at the restriction of b gives a ⇒ b. -/
lemma implication (a b : Subobject X)
    (p : Subobject X → Subobject (a : C))
    (hp : ∀ (s : Subobject X) {T : C} (g : T ⟶ (a : C)),
      (p s).Factors g ↔ s.Factors (g ≫ a.arrow))
    (complete : ∀ S : Set (Subobject X), ∃ u, IsLUB S u)
    (joins : ∀ S u, IsLUB S u → IsLUB (p '' S) (p u)) :
    HasImplication a b := by
  let S := {x | p x ≤ p b}
  obtain ⟨r, hr⟩ := complete S
  have hrest : p r ≤ p b := by
    apply (joins S r hr).2
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  refine ⟨r, fun x => ⟨?_, ?_⟩⟩
  · intro hx z hza hzx
    apply Subobject.le_of_factors
    let g := Subobject.ofLE z a hza
    have hg : g ≫ a.arrow = z.arrow := by simp [g]
    have h : (p r).Factors g := by
      rw [hp, hg]
      exact Subobject.factors_of_le _ (hzx.trans hx) (Subobject.factors_self z)
    have hb := (hp b g).mp (Subobject.factors_of_le g hrest h)
    rwa [hg] at hb
  · intro h
    apply hr.1
    change p x ≤ p b
    apply Subobject.le_of_factors
    rw [hp, ← mk_le_iff_factors]
    apply h
    · exact Subobject.mk_le_of_comm (p x).arrow rfl
    · exact (mk_le_iff_factors _ _).mpr ((hp x _).mp (Subobject.factors_self _))

end QuantaleObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371292_c2.main) := by
  rintro ⟨C, cat, Ω, χ, pull, mul, quant, pb, _, _, joins, X, a, b, bad⟩
  exact bad (QuantaleObstruction.implication a b (pull a.arrow)
    (fun s _ g => pb a.arrow s g) (quant X).1 (joins a.arrow))
