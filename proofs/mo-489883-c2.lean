import OMAStatements.S_mo_489883_c2

lemma OMA.key {R H ι : Type} [Ring R] [AddCommGroup H] [Module R H] [Infinite ι] {p : Prop}
    (u : ι → H) (L : (ι → H) → R) (gen : ∀ x i, L x • u i = x i)
    (ext : ∀ a b : R, (∀ i, a • u i = b • u i) → a = b) (hu : ∀ i, u i = 0 → p) :
    (∃ ρ : R →+* AddMonoid.End H, Function.Injective ρ ∧ (∀ a t, ρ a t = a • t) ∧
      ∀ F, F ∈ Set.range ρ ↔ ∀ t x, F (L x • t) = L (fun i => F (x i)) • t) ∧
    (¬p → ∃ a b : R, a * b = 1 ∧ b * a ≠ 1) := by
  refine ⟨⟨Module.toAddMonoidEnd R H, fun a b h => ext a b fun i => congr($h (u i)),
    fun _ _ => rfl, fun F => ⟨?_, fun h => ⟨L fun i => F (u i), DFunLike.ext _ _ fun t =>
      (h t u).symm.trans congr(F $(by simp [ext (L u) 1 (by simp [gen])]))⟩⟩⟩, fun hn => ?_⟩
  · rintro ⟨a, rfl⟩ t x
    exact (smul_smul a _ t).trans congr($(ext _ _ fun i => by simp [mul_smul, gen]; rfl) • t)
  · obtain ⟨e⟩ :=
      Cardinal.eq.1 (Cardinal.mk_option.trans (Cardinal.mk_add_one_eq (α := ι)))
    refine ⟨L fun i => u ((e.symm i).getD i), L (u ∘ e ∘ some),
      ext _ _ fun i => by simp [mul_smul, gen], fun h => hn (hu (e none) ?_)⟩
    simpa [mul_smul, gen] using
      congrArg (L (e.symm · |>.elim (u (e none)) 0) • · • u (e none)) h.symm

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_489883_c2.main := by
  intro C _ _ ι _ M
  constructor <;> intro _
  · exact key (Sigma.ι fun _ => M) (fun x => End.of (Sigma.desc x)) Sigma.ι_desc Sigma.hom_ext
      fun _ h => (IsZero.of_mono_eq_zero _ h).eq_of_src _ _
  · refine (key (Pi.π _) (fun x => MulOpposite.op (End.of (Pi.lift x))) Pi.lift_π
      (fun _ _ h => MulOpposite.unop_injective (Pi.hom_ext _ _ h))
      fun _ h => (IsZero.of_epi_eq_zero _ h).eq_of_src (𝟙 M) 0).imp_right fun h2 hn => ?_
    obtain ⟨a, b, h, h'⟩ := h2 hn
    exact ⟨b.unop, a.unop, congrArg (·.unop) h, (h' <| MulOpposite.unop_injective ·)⟩
