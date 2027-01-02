import OMAStatements.S_mo_247852_c2

namespace OMA.S_mo_247852_c2
open Finset
variable {n m k : ℕ} {g : Fin m → Finset (Fin n)} {f : Fin n → Fin n}
  {S T : Edges m} {A B : Graph m}

private def SubOn (S : Edges m) (A B : Graph m) :=
  ∀ i ∈ S, ∀ j ∈ S, A i j → B i j

/- A cluster can discard several edges simultaneously. Eliminate those
vertices in any order inside the clique D created by contraction. -/
private lemma batch {D : Edges m} (cost : D.card ≤ k)
    (clique : ∀ i ∈ D, ∀ j ∈ D, B i j)
    (tail : ∀ P, SubOn T P B → Elim k P T)
    (sub : T ⊆ S)
    (row : ∀ e ∈ S, e ∉ T → e ∈ D ∧ ∀ j ∈ S, B e j → j ∈ D)
    (le : SubOn S A B) : Elim k A S := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : S ⊆ T
    · have eq := Subset.antisymm h sub
      subst S
      exact tail A le
    obtain ⟨e, he, ht⟩ := Finset.not_subset.mp h
    obtain ⟨hd, hn⟩ := row e he ht
    refine Elim.pivot he (le_trans (card_le_card ?_) cost) ?_
    · intro j hj
      obtain ⟨hj, rfl | a⟩ := mem_filter.mp hj
      · exact hd
      · exact hn j hj (le e he j hj a)
    · refine ih (S.erase e) (erase_ssubset he) ?_ ?_ ?_
      · intro i hi
        exact mem_erase.mpr ⟨fun eq => ht (eq ▸ hi), sub hi⟩
      · intro i hi hit
        obtain ⟨d, b⟩ := row i (mem_of_mem_erase hi) hit
        exact ⟨d, fun j hj => b j (mem_of_mem_erase hj)⟩
      · intro i hi j hj a
        have hi' := mem_of_mem_erase hi
        have hj' := mem_of_mem_erase hj
        rcases a with a | ⟨u, v⟩
        · exact le i hi' j hj' a
        exact clique i (hn i hi' (le e he i hi' u)) j (hn j hj' (le e he j hj' v))

private lemma forward (h : Red g k f S) :
    (∀ i ∈ S, (g i).Nonempty) ∧
    ∀ P, SubOn S P (line g f) → Elim k P S := by
  classical
  induction h with
  | point => exact ⟨by simp, fun _ _ => .empty⟩
  | @step f S C r hr _ cost _ ih =>
    have removed (i) (hi : i ∈ S) (ht : i ∉ remain g f C S) :
        (g i).Nonempty ∧ ∀ x ∈ g i, f x ∈ C := by
      by_contra bad
      exact ht (mem_filter.mpr ⟨hi, bad⟩)
    constructor
    · intro i hi
      by_cases ht : i ∈ remain g f C S
      · exact ih.1 i ht
      exact (removed i hi ht).1
    intro P le
    refine batch cost ?_ ih.2 (filter_subset _ _) ?_ ?_
    · intro i hi j hj
      obtain ⟨_, x, hx, hxc⟩ := mem_filter.mp hi
      obtain ⟨_, y, hy, hyc⟩ := mem_filter.mp hj
      exact ⟨x, hx, y, hy, by simp [merge, hxc, hyc]⟩
    · intro e he ht
      obtain ⟨⟨x, hx⟩, allC⟩ := removed e he ht
      refine ⟨mem_filter.mpr ⟨he, x, hx, allC x hx⟩, ?_⟩
      rintro j hj ⟨u, hu, v, hv, eq⟩
      refine mem_filter.mpr ⟨hj, v, hv, ?_⟩
      by_contra out
      simp [merge, allC u hu, out] at eq
      exact out (eq ▸ hr)
    · intro i hi j hj a
      obtain ⟨x, hx, y, hy, eq⟩ := le i hi j hj a
      exact ⟨x, hx, y, hy, by simp [merge, eq]⟩

private lemma backward (hn : 0 < n) (hg : ∀ i, (g i).Nonempty)
    (h : Elim k A T) (sub : S ⊆ T) (le : SubOn S (line g f) A) :
    Red g k f S := by
  classical
  induction h generalizing S f with
  | empty =>
    have eq : S = ∅ := Subset.antisymm sub (empty_subset _)
    subst S
    let C := univ.image f
    have inside (x) : f x ∈ C := mem_image_of_mem f (mem_univ x)
    refine Red.step (inside ⟨0, hn⟩) (Subset.refl C) (by simp [incident]) ?_
    simp only [remain, filter_empty]
    exact Red.point (fun x y => by simp [merge, inside])
  | @pivot A T e he cost _ ih =>
    by_cases live : e ∈ S
    · let C := (g e).image f
      obtain ⟨z, hz⟩ := hg e
      have inc (x) (hx : x ∈ g e) : f x ∈ C := mem_image_of_mem f hx
      have adj (j) (hj : j ∈ S) (x) (hx : x ∈ g j) (hc : f x ∈ C) : A e j := by
        obtain ⟨y, hy, eq⟩ := mem_image.mp hc
        exact le e live j hj ⟨y, hy, x, hx, eq⟩
      refine Red.step (inc z hz) (image_mono f (subset_univ _)) ?_ ?_
      · refine le_trans (card_le_card ?_) cost
        intro j hj
        obtain ⟨a, x, hx, hc⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨sub a, Or.inr (adj j a x hx hc)⟩
      · apply ih
        · intro i hi
          obtain ⟨a, b⟩ := mem_filter.mp hi
          refine mem_erase.mpr ⟨?_, sub a⟩
          rintro rfl
          exact b ⟨hg _, inc⟩
        · rintro i hi j hj ⟨x, hx, y, hy, eq⟩
          have si := (mem_filter.mp hi).1
          have sj := (mem_filter.mp hj).1
          by_cases cx : f x ∈ C <;> by_cases cy : f y ∈ C
          · exact Or.inr ⟨adj i si x hx cx, adj j sj y hy cy⟩
          · simp [merge, cx, cy] at eq
            exact False.elim (cy (eq ▸ inc z hz))
          · simp [merge, cx, cy] at eq
            exact False.elim (cx (eq.symm ▸ inc z hz))
          · simp [merge, cx, cy] at eq
            exact Or.inl (le i si j sj ⟨x, hx, y, hy, eq⟩)
    · apply ih
      · intro i hi
        exact mem_erase.mpr ⟨fun eq => live (eq ▸ hi), sub hi⟩
      · exact fun i hi j hj a => Or.inl (le i hi j hj a)

end OMA.S_mo_247852_c2

open OMA.S_mo_247852_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_247852_c2.main := by
  intro n m hn g k
  constructor
  · intro h
    obtain ⟨hg, elim⟩ := forward h
    exact ⟨fun i => hg i (Finset.mem_univ _), elim _ (fun _ _ _ _ a => a)⟩
  · rintro ⟨hg, h⟩
    exact backward hn hg h (fun _ a => a) (fun _ _ _ _ a => a)
