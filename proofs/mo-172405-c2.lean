import OMAStatements.S_mo_172405_c2

open scoped Pointwise
open OMA.S_mo_172405_c2

namespace OMA.S_mo_172405_c2
variable {A G : Type} [Group G]

private def interpret (w : A → A → G) (p : A → A → G → G) : Term A → G
  | .seed x y => w x y
  | .prod s t => interpret w p s * interpret w p t
  | .rev t => (interpret w p t)⁻¹
  | .left x y t => p x y (interpret w p t)

private theorem evaluate (w : A → A → G) (p : A → A → G → G) (t : Term A) :
    FreeGroup.lift (interpret w p) (word t) = interpret w p t := by
  induction t <;> simp [word, FreeGroup.lift_apply_of, *] <;> rfl

end OMA.S_mo_172405_c2

theorem OMA.solution : type_of% @OMA.S_mo_172405_c2.main := by
  classical
  intro A _ _ hinv _
  constructor
  · rintro ⟨G, inst, f, inj, mul, inv⟩
    let D := fun x y => ¬ f x ⊆ f y
    have hw : ∀ x y, ∃ g : G, D x y → g ∈ f x ∧ g ∉ f y := by
      intro x y
      by_cases h : D x y
      · obtain ⟨g, hg⟩ := Set.not_subset.mp h
        exact ⟨g, fun _ => hg⟩
      · exact ⟨1, fun d => (h d).elim⟩
    choose w hw using hw
    have hp : ∀ x y (g : G), ∃ a : G, g ∈ f (x*y) → a ∈ f x ∧ a⁻¹*g ∈ f y := by
      intro x y g
      by_cases h : g ∈ f (x*y)
      · rw [mul, Set.mem_mul] at h
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        exact ⟨a, fun _ => ⟨ha, by simpa using hb⟩⟩
      · exact ⟨1, fun hg => (h hg).elim⟩
    choose p hp using hp
    have sound : ∀ {x t}, Label D x t → interpret w p t ∈ f x := by
      intro x t h
      induction h with
      | start d => exact (hw _ _ d).1
      | mul _ _ hs ht =>
        rw [mul, Set.mem_mul]
        exact ⟨_, hs, _, ht, rfl⟩
      | inv _ hs => simpa [inv, interpret, Set.mem_inv] using hs
      | fst _ ht => exact (hp _ _ _ ht).1
      | snd _ ht => exact (hp _ _ _ ht).2
      | eq _ e hs => rwa [← evaluate w p, ← e, evaluate]
    refine ⟨D, ?_, fun x y d h => (hw x y d).2 (sound h)⟩
    intro x y ne
    by_contra! h
    exact ne (inj (Set.Subset.antisymm (not_not.mp h.1) (not_not.mp h.2)))
  · rintro ⟨D, sep, ban⟩
    let f : A → Set (FreeGroup (Term A)) := fun x => {g | ∃ t, Label D x t ∧ word t = g}
    have diff : ∀ x y, D x y → f x ≠ f y := by
      intro x y d e
      have h : word (.seed x y) ∈ f x := ⟨_, .start d, rfl⟩
      rw [e] at h
      obtain ⟨t, ht, he⟩ := h
      exact ban x y d (.eq ht he)
    refine ⟨_, inferInstanceAs (Group (FreeGroup (Term A))), f, ?_, ?_, ?_⟩
    · intro x y e
      by_contra ne
      exact (sep x y ne).elim (fun d => diff x y d e) (fun d => diff y x d e.symm)
    · intro x y
      ext g
      rw [Set.mem_mul]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨_, ⟨_, .fst ht, rfl⟩, _, ⟨_, .snd ht, rfl⟩, ?_⟩
        simp [word]
      · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨_, .mul hs ht, rfl⟩
    · intro x
      ext g
      rw [Set.mem_inv]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h := Label.inv ht
        rw [hinv] at h
        exact ⟨_, h, rfl⟩
      · rintro ⟨t, ht, e⟩
        exact ⟨_, .inv ht, by simp [word, e]⟩
