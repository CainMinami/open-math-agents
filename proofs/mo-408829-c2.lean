import OMAStatements.S_mo_408829_c2

open Finset OMA.S_mo_408829_c2
namespace Examples408829

private theorem build {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {k D : ℕ} (R : I → V → Prop) [∀ i, DecidablePred (R i)]
    [∀ v, DecidablePred (fun i => R i v)]
    (size : Fintype.card I = k * (D - 1) + 1)
    (row : ∀ i, #{v | R i v} = k)
    (col : ∀ v, #{i | R i v} = D)
    (sep : ∀ i j, (∀ v, R i v ↔ R j v) → i = j)
    (meet : ∀ i j, ∃ v, R i v ∧ R j v) : Sharp k D := by
  classical
  let E := fun i => univ.filter (R i)
  have mem (i) (v) : v ∈ E i ↔ R i v := by simp [E]
  have inj : Function.Injective E := by
    intro i j h
    apply sep i j
    intro v
    rw [← mem, ← mem, h]
  let H := univ.image E
  have num : H.card = k * (D - 1) + 1 := by
    unfold H
    rw [card_image_of_injective _ inj, card_univ, size]
  refine ⟨V, inferInstance, inferInstance, H, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact row i
  · intro v
    have eq : H.filter (fun e => v ∈ e) = (univ.filter (fun i => R i v)).image E := by
      ext e
      simp only [H, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨i,rfl⟩, h⟩
        exact ⟨i, (mem i v).mp h, rfl⟩
      · rintro ⟨i,h,rfl⟩
        exact ⟨⟨i,rfl⟩, (mem i v).mpr h⟩
    rw [eq, card_image_of_injective _ inj, col]
  · intro n
    rw [← num]
    constructor
    · rintro ⟨c,h⟩
      have hi : Set.InjOn c H := by
        intro e he f hf hc
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        obtain ⟨j,_,rfl⟩ := mem_image.mp hf
        obtain ⟨v,a,b⟩ := meet i j
        exact Classical.byContradiction fun ne => h _ he _ hf ne
          ⟨v, mem_inter.mpr ⟨(mem i v).mpr a, (mem j v).mpr b⟩⟩ hc
      simpa [card_image_iff.mpr hi] using card_le_univ (H.image c)
    · intro hn
      have pos : 0 < n := by omega
      let f : H → Fin n := fun e =>
        Fin.castLE (by simpa using hn) (Fintype.equivFin ↥H e)
      refine ⟨fun e => if h : e ∈ H then f ⟨e,h⟩ else ⟨0,pos⟩, ?_⟩
      intro e he g hg ne _ eq
      simp only [dif_pos he, dif_pos hg] at eq
      apply ne
      have vals := congrArg (fun t : Fin n => t.val) eq
      have same : (⟨e,he⟩ : ↥H) = ⟨g,hg⟩ :=
        (Fintype.equivFin ↥H).injective (Fin.ext vals)
      exact congrArg Subtype.val same

-- Stars of the complete graph on k+1 points, with its pairs as vertices.
private theorem stars (k : ℕ) (hk : 2 ≤ k) : Sharp k 2 := by
  classical
  let I := Fin (k+1)
  let V := {s : Finset I // s.card = 2}
  let R := fun (i : I) (v : V) => i ∈ v.val
  have pair (i j : I) (h : j ≠ i) : ( {i,j} : Finset I).card = 2 := by
    simp [Ne.symm h]
  have extra (i j : I) : ∃ l : I, l ≠ i ∧ l ≠ j := by
    by_contra! h
    have sub : (univ : Finset I) ⊆ {i,j} := by
      intro x _
      simp only [mem_insert, mem_singleton]
      exact or_iff_not_imp_left.mpr (h x)
    have le := (card_le_card sub).trans (card_insert_le i {j})
    simp [I] at le
    omega
  refine build (k := k) (D := 2) R (by simp [I]) ?_ ?_ ?_ ?_
  · intro i
    have count : (univ.erase i).card = k := by simp [card_erase_of_mem, I]
    refine Eq.trans ?_ count
    symm
    refine card_bij (fun j hj => (⟨{i,j}, pair i j (mem_erase.mp hj).1⟩ : V)) ?_ ?_ ?_
    · intro j hj
      simp [R]
    · intro j hj l hl eq
      have hj' := (mem_erase.mp hj).1
      have e : ({i,j} : Finset I) = {i,l} := congrArg Subtype.val eq
      have m : j ∈ ({i,l} : Finset I) := e ▸ (by simp : j ∈ ({i,j} : Finset I))
      simpa [hj'] using m
    · intro v hv
      have hi : i ∈ v.val := (mem_filter.mp hv).2
      have one : (v.val.erase i).card = 1 := by rw [card_erase_of_mem hi, v.property]
      obtain ⟨j,hj⟩ := card_eq_one.mp one
      have ne : j ≠ i := (mem_erase.mp (show j ∈ v.val.erase i by simp [hj])).1
      refine ⟨j, by simp [ne], Subtype.ext ?_⟩
      change ({i,j} : Finset I) = v.val
      rw [← hj, insert_erase hi]
  · intro v
    change (univ.filter (fun i => i ∈ v.val)).card = 2
    simpa using v.property
  · intro i j h
    by_contra ne
    obtain ⟨l,li,lj⟩ := extra i j
    have m := (h ⟨{i,l}, pair i l li⟩).mp (by simp [R])
    simp [R, Ne.symm ne, Ne.symm lj] at m
  · intro i j
    by_cases e : j = i
    · obtain ⟨l,li,_⟩ := extra i j
      exact ⟨⟨{i,l}, pair i l li⟩, by simp [R,e]⟩
    exact ⟨⟨{i,j}, pair i j e⟩, by simp [R]⟩

-- Symmetric incidence in homogeneous coordinates, with two charts at infinity.
private abbrev P (F : Type) := Option (F ⊕ F × F)
private def infPt {F : Type} (a : F) : P F := some (.inl a)
private def pt {F : Type} (a b : F) : P F := some (.inr (a,b))

section Plane
variable {F : Type} [Field F]

private def inc : P F → P F → Prop
  | none, none => True
  | none, some (.inl _) => True
  | none, some (.inr _) => False
  | some (.inl _), none => True
  | some (.inl _), some (.inl _) => False
  | some (.inl a), some (.inr (x,_)) => a = x
  | some (.inr _), none => False
  | some (.inr (x,_)), some (.inl a) => a = x
  | some (.inr (a,b)), some (.inr (x,y)) => b + y = a * x

private theorem sym (i j : P F) : inc i j ↔ inc j i := by
  rcases i with _ | (a | ⟨a,b⟩) <;> rcases j with _ | (x | ⟨x,y⟩) <;>
    simp [inc, add_comm, mul_comm]

private theorem separate (i j : P F) (h : ∀ v, inc i v ↔ inc j v) : i = j := by
  have t := h none
  rcases i with _ | (a | ⟨a,b⟩) <;> rcases j with _ | (x | ⟨x,y⟩) <;>
    simp [inc] at t ⊢
  · simpa [inc, infPt] using h (infPt 0)
  · simpa [inc, infPt] using h (infPt 0)
  · simpa [pt, inc, eq_comm] using h (pt a 0)
  · have e : a = x := by simpa [infPt, inc] using h (infPt a)
    subst x
    have s := h (pt 0 (-b))
    simp [pt, inc] at s
    exact ⟨rfl, by linear_combination -s⟩

private theorem common (i j : P F) : ∃ v, inc i v ∧ inc j v := by
  rcases i with _ | (a | ⟨a,b⟩) <;> rcases j with _ | (x | ⟨x,y⟩)
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨infPt x, trivial, rfl⟩
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨pt a (x*a-y), rfl, by simp [pt, inc]⟩
  · exact ⟨infPt a, rfl, trivial⟩
  · exact ⟨pt x (a*x-b), by simp [pt, inc], rfl⟩
  · by_cases e : a = x
    · exact ⟨infPt a, rfl, e⟩
    let z := (b-y)/(a-x)
    have hz : z*(a-x) = b-y := div_mul_cancel₀ _ (sub_ne_zero.mpr e)
    refine ⟨pt z (a*z-b), by simp [pt,inc], ?_⟩
    change y + (a*z-b) = x*z
    linear_combination hz

private theorem rows [Fintype F] (i : P F) [DecidablePred (inc i)] :
    (univ.filter (inc i)).card = Fintype.card F + 1 := by
  classical
  have count (s : Finset (P F)) (v : P F) (f : F → P F)
      (hf : Function.Injective f) (hv : ∀ x, f x ≠ v)
      (he : s = insert v (univ.image f)) : s.card = Fintype.card F + 1 := by
    rw [he, card_insert_of_notMem (by simp [hv]), card_image_of_injective _ hf, card_univ]
  rcases i with _ | (a | ⟨a,b⟩)
  · apply count _ none infPt
    · intro x y h
      simpa [infPt] using h
    · simp [infPt]
    · ext v
      rcases v with _ | (x | ⟨x,y⟩) <;> simp [inc, infPt]
  · apply count _ none (pt a)
    · intro x y h
      simpa [pt] using h
    · simp [pt]
    · ext v
      rcases v with _ | (x | ⟨x,y⟩) <;> simp [inc, pt]
  · apply count _ (infPt a) (fun x => pt x (a*x-b))
    · intro x y h
      exact (show x = y ∧ a*x-b = a*y-b by simpa [pt] using h).1
    · simp [pt, infPt]
    · ext v
      rcases v with _ | (x | ⟨x,y⟩) <;> simp [inc, pt, infPt]
      constructor <;> intro h <;> linear_combination -h

private theorem plane (p : ℕ) (hp : p.Prime) : Sharp (p+1) (p+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  refine build (k := p+1) (D := p+1) (@inc (ZMod p) _) ?_ ?_ ?_ separate common
  · simp [P, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, ZMod.card]
    ring
  · intro i
    simpa [ZMod.card] using rows i
  · intro v
    have eq : (univ.filter (fun i => inc i v)) = univ.filter (inc v) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, sym i v]
    rw [eq, rows, ZMod.card]
end Plane
end Examples408829

theorem OMA.solution : type_of% @OMA.S_mo_408829_c2.main :=
  ⟨Examples408829.stars, Examples408829.plane⟩
