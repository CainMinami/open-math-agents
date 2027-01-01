import OMAStatements.S_mo_448551_c2
import Mathlib

namespace W4_448551

lemma eta_iso : Nonempty ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ ≃o ℚ) := by
  have : Nonempty ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) := ⟨toLex (Sum.inr 0)⟩
  have : Countable ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) := inferInstanceAs (Countable ((ℚ ⊕ Unit) ⊕ ℚ))
  exact Order.iso_of_countable_dense _ _

lemma neg_iso : Nonempty (ℚ ≃o Set.Iio (0 : ℚ)) := by
  have : Nonempty (Set.Iio (0 : ℚ)) := ⟨⟨-1, by norm_num⟩⟩
  exact Order.iso_of_countable_dense _ _

lemma not_iso : ¬ Nonempty (WithTop (WithBot ℚ) ≃o WithBot ℚ) := by
  rintro ⟨e⟩
  obtain ⟨y, hy⟩ := exists_gt (e ⊤)
  have h1 : e.symm (e ⊤) < e.symm y := e.symm.strictMono hy
  rw [OrderIso.symm_apply_apply] at h1
  exact not_top_lt h1

/-- `1 + η + 1 → 1 + η`: `⊥ ↦ ⊥`, `η` onto the negative rationals, `⊤ ↦ 0`. -/
noncomputable def g (e : ℚ ≃o Set.Iio (0 : ℚ)) : WithTop (WithBot ℚ) → WithBot ℚ := fun x =>
  WithTop.recTopCoe ((0 : ℚ) : WithBot ℚ)
    (fun a => WithBot.recBotCoe ⊥ (fun q => (((e q : ℚ)) : WithBot ℚ)) a) x

lemma g_strictMono (e : ℚ ≃o Set.Iio (0 : ℚ)) : StrictMono (g e) := by
  intro x y hxy
  induction x using WithTop.recTopCoe with
  | top => exact absurd hxy not_top_lt
  | coe a =>
    induction y using WithTop.recTopCoe with
    | top =>
      induction a using WithBot.recBotCoe with
      | bot => exact WithBot.bot_lt_coe _
      | coe q => exact WithBot.coe_lt_coe.mpr (e q).2
    | coe b =>
      have hab : a < b := WithTop.coe_lt_coe.mp hxy
      induction b using WithBot.recBotCoe with
      | bot => exact absurd hab not_lt_bot
      | coe r =>
        induction a using WithBot.recBotCoe with
        | bot => exact WithBot.bot_lt_coe _
        | coe q =>
          have hqr : q < r := WithBot.coe_lt_coe.mp hab
          exact WithBot.coe_lt_coe.mpr (Subtype.coe_lt_coe.mpr (e.strictMono hqr))

lemma g_le_zero (e : ℚ ≃o Set.Iio (0 : ℚ)) (x : WithTop (WithBot ℚ)) :
    g e x ≤ ((0 : ℚ) : WithBot ℚ) := by
  induction x using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe a =>
    induction a using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe q => exact WithBot.coe_le_coe.mpr (e q).2.le

lemma mem_range (e : ℚ ≃o Set.Iio (0 : ℚ)) (y : WithBot ℚ) (hy : y ≤ ((0 : ℚ) : WithBot ℚ)) :
    y ∈ Set.range (g e) := by
  induction y using WithBot.recBotCoe with
  | bot => exact ⟨((⊥ : WithBot ℚ) : WithTop (WithBot ℚ)), rfl⟩
  | coe r =>
    have hr : r ≤ 0 := WithBot.coe_le_coe.mp hy
    rcases hr.lt_or_eq with hr | hr
    · refine ⟨(((e.symm ⟨r, hr⟩ : ℚ) : WithBot ℚ) : WithTop (WithBot ℚ)), ?_⟩
      change (((e (e.symm ⟨r, hr⟩) : ℚ)) : WithBot ℚ) = r
      rw [OrderIso.apply_symm_apply]
    · exact ⟨⊤, by rw [hr]; rfl⟩

lemma product_embedding (α : Type) [LinearOrder α] :
    ∃ f : (WithTop (WithBot ℚ)) ×ₗ α ↪o (WithBot ℚ) ×ₗ α, IsLowerSet (Set.range f) := by
  obtain ⟨e⟩ := neg_iso
  let F : (WithTop (WithBot ℚ)) ×ₗ α → (WithBot ℚ) ×ₗ α :=
    fun p => toLex (g e (ofLex p).1, (ofLex p).2)
  have hF : StrictMono F := by
    intro p q hpq
    rw [Prod.Lex.lt_iff] at hpq ⊢
    rcases hpq with h | ⟨h1, h2⟩
    · exact Or.inl (g_strictMono e h)
    · exact Or.inr ⟨congrArg (g e) h1, h2⟩
  refine ⟨OrderEmbedding.ofStrictMono F hF, ?_⟩
  intro z y hyz hz
  obtain ⟨p, rfl⟩ := hz
  have hle : (ofLex y).1 ≤ g e (ofLex p).1 := by
    rw [Prod.Lex.le_iff] at hyz
    rcases hyz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  obtain ⟨x, hx⟩ := mem_range e (ofLex y).1 (hle.trans (g_le_zero e _))
  refine ⟨toLex (x, (ofLex y).2), ?_⟩
  change toLex (g e x, (ofLex y).2) = y
  rw [hx]
  rfl

end W4_448551

theorem OMA.solution : type_of% @OMA.S_mo_448551_c2.main :=
  ⟨W4_448551.eta_iso, W4_448551.not_iso, fun α _ => W4_448551.product_embedding α⟩
