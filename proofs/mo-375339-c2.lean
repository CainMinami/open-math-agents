import OMAStatements.S_mo_375339_c2

namespace OMA.S_mo_375339_c2

private def S₀ : Set (ℝ × ℝ) := {p | p.2 = 0 ∨ p = (0, 1)}

private lemma S₀_affinelySelfSimilar : IsAffinelySelfSimilar S₀ := by
  intro a b c d e f hdet
  have hac : a ^ 2 + c ^ 2 ≠ 0 := fun h => hdet (by
    rw [show a = 0 by nlinarith, show c = 0 by nlinarith]; ring)
  obtain ⟨x, l, hl, rfl, rfl⟩ : ∃ x l : ℝ, l ≠ 0 ∧ b = a * x - l * c ∧ d = c * x + l * a :=
    ⟨(a * b + c * d) / (a ^ 2 + c ^ 2), (a * d - b * c) / (a ^ 2 + c ^ 2), div_ne_zero hdet hac,
      by field_simp; ring, by field_simp; ring⟩
  have hS : ∀ k m : ℝ, ∀ p ∈ S₀, (k * p.1 + m * (1 - p.2), p.2) ∈ S₀ :=
    fun k m p h => h.imp id (by rintro rfl; simp)
  refine ⟨aff a (a * x - l * c) c (c * x + l * a) e f ∘ fun p => (l * p.1 + x * (1 - p.2), p.2),
    ⟨Function.bijective_iff_has_inverse.2 ⟨fun q =>
        ((a * (q.1 - a * x - e) + c * (q.2 - c * x - f)) / (l * (a ^ 2 + c ^ 2)),
          (a * (q.2 - c * x - f) - c * (q.1 - a * x - e)) / (l * (a ^ 2 + c ^ 2))), ?_, ?_⟩,
      Real.sqrt (l ^ 2 * (a ^ 2 + c ^ 2)), by positivity, fun p q => ?_⟩, ?_⟩
  iterate 2
    intro p
    ext <;> dsimp [aff] <;> field_simp <;> ring
  · rw [Real.sq_sqrt (by positivity)]
    dsimp [distSq, aff]
    ring
  · rw [Set.image_comp]
    refine congrArg _ ((Set.MapsTo.image_subset (hS l x)).antisymm fun q h =>
      ⟨_, hS l⁻¹ (-x / l) q h, ?_⟩)
    ext <;> dsimp <;> field_simp <;> ring

private lemma key {a b c d e f s : ℝ} (H : ∀ x : ℝ, aff a b c d e f (x, x ^ 2 + s) ∈ S₀) :
    c = 0 ∧ d = 0 := by
  have h := fun x => Or.imp id (congrArg Prod.snd) (H x)
  dsimp [aff] at h
  rcases h 0, h 1, h 2, h 3, h 4 with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> constructor <;> linarith

private lemma S₀_not_degenerate : ¬ IsDegenerate S₀ := by
  have key2 : ∀ α β γ : ℝ, α ≠ 0 ∨ β ≠ 0 → ¬ OpenHalfPlane α β γ ⊆ S₀ := fun α β γ hne h => by
    have hn : 0 < α ^ 2 + β ^ 2 := by rcases hne with h | h <;> positivity
    obtain ⟨s, -, hs⟩ := exists_pos_lt_mul hn γ
    have := @key (-β) α α β 0 0 s fun x => h (by
      dsimp [OpenHalfPlane, aff]
      nlinarith [mul_nonneg hn.le (sq_nonneg x)])
    exact hne.elim (· this.1) (· this.2)
  rintro (⟨α, β, γ, hne, hsub⟩ | ⟨α, β, γ, hne, hsup⟩ | ⟨α, β, γ, hne, hopen, -⟩ | ⟨v, hv, htrans⟩)
  · have H : ∀ x y : ℝ, (x, y) ∈ S₀ → α * x + β * y = γ := fun x y h => hsub h
    have := H 0 0 (Or.inl rfl)
    have := H 1 0 (Or.inl rfl)
    have := H 0 1 (Or.inr rfl)
    exact hne.elim (· (by linarith)) (· (by linarith))
  · exact key2 α β γ hne fun p hp => hsup (ne_of_gt hp)
  · exact key2 α β γ hne hopen
  · have h := htrans (0, 1) (Or.inr rfl)
    have h1 := h 1
    have h2 := h 2
    simp [S₀, Prod.ext_iff] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | ⟨-, h2⟩ <;> linarith
    · exact hv (Prod.ext h1.1 h1.2)

private lemma S₀_not_parabola : ¬ IsParabolaExample S₀ := by
  rintro ⟨a, b, c, d, e, f, hdet, h⟩
  obtain ⟨P, s, h, hP⟩ : ∃ P s, S₀ = aff a b c d e f '' P ∧ ∀ x : ℝ, (x, x ^ 2 + s) ∈ P := by
    rcases h with h | h | h | h
    exacts [⟨_, 0, h, by simp⟩, ⟨_, 1, h, by simp⟩, ⟨_, 1, h, by simp⟩, ⟨_, -1, h, by simp⟩]
  obtain ⟨rfl, rfl⟩ := key fun x => h.ge (Set.mem_image_of_mem _ (hP x))
  exact hdet (by ring)

end OMA.S_mo_375339_c2

theorem OMA.solution : type_of% @OMA.S_mo_375339_c2.main :=
  ⟨OMA.S_mo_375339_c2.S₀,
   OMA.S_mo_375339_c2.S₀_affinelySelfSimilar,
   OMA.S_mo_375339_c2.S₀_not_degenerate,
   OMA.S_mo_375339_c2.S₀_not_parabola⟩
