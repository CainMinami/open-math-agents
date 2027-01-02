import OMAStatements.S_mo_508368_c2

section
open Finset Function OMA.S_mo_508368_c2

namespace LayerCount

variable {X : Type} [DecidableEq X] [Fintype X] {U T : Finset X}

-- Outside U the map is frozen. Edges leaving U must land in A.
def Forest (k : ℕ) (U A : Finset X) : Finset (X → X) :=
  {f | (∀ x ∉ U, f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ A) ∧ ∀ x, f^[k] x ∉ U}

omit [Fintype X] in
private theorem shorten (f : X → X) (hf : ∀ x ∉ U, f x = x) (step : ∀ x, f x ∈ U ↔ x ∈ U \ T)
    (i : ℕ) (x : X) : f^[i+1] x ∈ U ↔ (T.piecewise id f)^[i] x ∈ U \ T := by
  induction i generalizing x with
  | zero => exact step x
  | succ i ih =>
    by_cases h : x ∈ T
    · have ho : f x ∉ U := by simp [step, h]
      rw [iterate_succ_apply, iterate_fixed (hf _ ho),
        iterate_fixed (show T.piecewise id f x = x by simp [h])]
      simp [ho, h]
    · rw [iterate_succ_apply, ih, iterate_succ_apply (T.piecewise id f), T.piecewise_eq_of_notMem _ _ h]

private theorem count (k : ℕ) (U A : Finset X) (ha : Disjoint U A) :
    (Forest k U A).card = layers k U.card A.card := by
  induction k generalizing U A with
  | zero =>
    rw [layers]
    split_ifs with h
    · rw [card_eq_zero.mp h]
      exact card_eq_one.mpr ⟨id, by ext; simp [Forest, funext_iff]⟩
    · simp [Forest, ← eq_empty_iff_forall_notMem, card_eq_zero.not.mp h]
  | succ k ih =>
    rw [layers, card_eq_sum_card_fiberwise (f := fun f => {x ∈ U | f x ∉ U}) (t := U.powerset)
      fun _ _ => by simp [-coe_powerset]]
    trans ∑ T ∈ U.powerset, A.card ^ T.card * layers k (U.card - T.card) T.card
    · refine sum_congr rfl fun T hT => ?_
      rw [mem_powerset] at hT
      rw [← card_sdiff_of_subset hT, ← ih _ _ sdiff_disjoint,
        show A.card ^ T.card = (Fintype.piFinset fun x => if x ∈ T then A else {x}).card by
          simp [apply_ite card, prod_ite_mem], ← card_product]
      refine card_bij (fun f _ => (T.piecewise f id, T.piecewise id f)) (fun f h => ?_)
        (fun a _ b _ h => ?_) (fun z h => ?_)
      · obtain ⟨h, e⟩ := mem_filter.mp h
        obtain ⟨hf, hp, hi⟩ := (mem_filter.mp h).2
        have step : ∀ x, f x ∈ U ↔ x ∈ U \ T := fun x => by
          rw [← e]
          by_cases h : x ∈ U <;> simp [h, hf]
        refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, mem_filter.mpr
          ⟨mem_univ _, fun x hx => ?_, fun x hx => ?_, fun x => (shorten f hf step k x).not.mp (hi x)⟩⟩
        · by_cases h : x ∈ T
          · simp [h]
            rw [← e, mem_filter] at h
            exact (mem_union.mp (hp x h.1)).resolve_left h.2
          · simp [h]
        · by_cases h : x ∈ T <;> simp [h]
          exact hf x fun a => hx (mem_sdiff.mpr ⟨a, h⟩)
        · rw [mem_sdiff] at hx
          simp [sdiff_union_of_subset hT, step, hx]
      · rw [Prod.ext_iff] at h
        ext x
        by_cases hx : x ∈ T
        · simpa [hx] using congr_fun h.1 x
        · simpa [hx] using congr_fun h.2 x
      · obtain ⟨hp, h⟩ := mem_product.mp h
        obtain ⟨hf, hg, hi⟩ := (mem_filter.mp h).2
        rw [Fintype.mem_piFinset] at hp
        have hA : ∀ x ∈ T, z.1 x ∈ A := fun x h => by simpa [h] using hp x
        have hf' : ∀ x ∉ U, T.piecewise z.1 z.2 x = x := fun x hx => by
          simp [mt (@hT x) hx, hf x (by simp [hx])]
        have step : ∀ x, T.piecewise z.1 z.2 x ∈ U ↔ x ∈ U \ T := fun x => by
          by_cases h : x ∈ T
          · simp [h, disjoint_right.mp ha (hA x h)]
          by_cases hu : x ∈ U
          · have := hg x (by simp [h, hu])
            rw [sdiff_union_of_subset hT] at this
            simp [h, hu, this]
          · simp [hf' x hu, hu]
        have e : T.piecewise id (T.piecewise z.1 z.2) = z.2 := by
          ext x
          by_cases h : x ∈ T <;> simp [h, hf]
        refine ⟨T.piecewise z.1 z.2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf',
          fun x hx => ?_, fun x => ?_⟩, ?_⟩, Prod.ext (funext fun x => ?_) e⟩
        · by_cases h : x ∈ T
          · simp [h, hA x h]
          · exact mem_union_left _ ((step x).mpr (mem_sdiff.mpr ⟨hx, h⟩))
        · rw [shorten _ hf' step, e]
          exact hi x
        · simp [step, -mem_sdiff, filter_notMem_eq_sdiff, hT]
        · by_cases h : x ∈ T
          · simp [h]
          · have := hp x
            simp [h] at this ⊢
            exact this.symm
    · rw [sum_powerset_apply_card fun j => A.card ^ j * layers k (U.card - j) j]
      simp [mul_assoc]

end LayerCount

open LayerCount

theorem OMA.solution : type_of% @OMA.S_mo_508368_c2.main := by
  intro n k _ _
  rw [Nat.subtype_card (univ.biUnion fun r => Forest k {r}ᶜ {r}) fun f => ?_, card_biUnion]
  · simp [count, card_compl]
  · exact fun r _ s _ h => disjoint_left.mpr fun f a b => h <| by
      simp [Forest] at a b
      rw [← a.2 r, b.2 r]
  · rw [Set.encard_eq_one, mem_biUnion]
    refine exists_congr fun r => ?_
    have := Nonempty.intro r
    simp [Forest, Set.range_eq_singleton_iff]
    exact fun h => by simpa [h] using Function.Commute.self_iterate f k r

end
