import OMAStatements.S_mo_371744_c2

namespace OMA.S_mo_371744_c2

variable {Q P : Type} [PartialOrder Q] [PartialOrder P] {k w : ℕ}

private theorem encode (h : Represents Q P k) (hw : w ≠ 0 → Width P w) :
    MatrixTest Q k w := by
  classical
  obtain ⟨a, ha, hall, hle⟩ := h
  have aux : ∃ c : Fin w → P, Independent (· ≤ ·) c := by
    by_cases hz : w = 0
    · subst w
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    exact (hw hz).1
  obtain ⟨c, hc⟩ := aux
  let f : Names Q k w → P := Sum.elim (fun p => a p.1 p.2) c
  refine ⟨fun x y => f x ≤ f y, fun _ => le_rfl, fun _ _ _ => le_trans, ha, hle, ?_, ?_⟩
  · intro b hb
    obtain ⟨q, hq⟩ := hall (f ∘ b) hb
    refine ⟨q, fun x => ?_⟩
    change (∃ i, f x ≤ f (b i) ∧ f (b i) ≤ f x) ↔
      (∃ j, f x ≤ a q j ∧ a q j ≤ f x)
    simpa only [Set.mem_range, Function.comp_apply, le_antisymm_iff, and_comm] using
      (Set.ext_iff.mp hq (f x))
  · intro hpos
    exact ⟨hc, fun ⟨b, hb⟩ => (hw hpos).2 ⟨f ∘ b, hb⟩⟩

private theorem decode [Finite Q] (h : MatrixTest Q k w) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P),
      Represents Q P k ∧ (w ≠ 0 → Width P w) := by
  classical
  obtain ⟨r, hr, ht, ha, hle, hall, hw⟩ := h
  let D : Names Q k w → Set (Names Q k w) := fun x => {y | r y x}
  let T := Set.range D
  let f : Names Q k w → T := Set.rangeFactorization D
  have sur : Function.Surjective f := Set.rangeFactorization_surjective
  have hf (x y) : f x ≤ f y ↔ r x y := by
    change D x ⊆ D y ↔ _
    exact ⟨fun hxy => hxy (show x ∈ D x from hr x), fun hxy z hz => ht z x y hz hxy⟩
  have liftTuple {n : ℕ} (b : Fin n → T) (hb : Independent (· ≤ ·) b) :
      ∃ u : Fin n → Names Q k w, Independent r u ∧ f ∘ u = b := by
    choose u hu using fun i => sur (b i)
    refine ⟨u, ?_, funext hu⟩
    intro i j hij
    apply hb
    simpa only [hu] using (hf _ _).mpr hij
  refine ⟨T, inferInstance, inferInstance, ⟨fun q => f ∘ row q, ?_, ?_, ?_⟩, ?_⟩
  · intro q i j hij
    exact ha q i j ((hf _ _).mp hij)
  · intro b hb
    obtain ⟨u, hu, rfl⟩ := liftTuple b hb
    obtain ⟨q, hq⟩ := hall u hu
    refine ⟨q, ?_⟩
    ext1 y
    obtain ⟨x, rfl⟩ := sur y
    simp only [Set.mem_range, Function.comp_apply, le_antisymm_iff, hf]
    simpa only [and_comm] using hq x
  · intro q t
    simpa only [Function.comp_apply, hf] using (hle q t)
  · intro hp
    obtain ⟨hc, hmax⟩ := hw hp
    refine ⟨⟨f ∘ Sum.inr, fun i j hij => hc i j ((hf _ _).mp hij)⟩, ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨u, hu, _⟩ := liftTuple b hb
    exact hmax ⟨u, hu⟩

private theorem deletion_bound [Finite Q] (h : Represents Q P k) (hw : Width P (k + 1)) :
    k + 1 ≤ Nat.card Q := by
  obtain ⟨a, _, hall, _⟩ := h
  obtain ⟨b, hb⟩ := hw.1
  have deletions (i : Fin (k + 1)) : Independent (· ≤ ·) (b ∘ i.succAbove) :=
    fun _ _ hle => Fin.succAbove_right_injective (hb _ _ hle)
  choose q hq using fun i => hall _ (deletions i)
  have hinj : Function.Injective q := by
    intro i j heq
    by_contra hij
    obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hij
    have hm : b i ∈ Set.range (b ∘ j.succAbove) := ⟨s, congrArg b hs⟩
    rw [hq j, ← heq, ← hq i] at hm
    obtain ⟨t, ht⟩ := hm
    exact i.succAbove_ne t (hb _ _ (le_of_eq ht))
  simpa using Nat.card_le_card_of_injective q hinj

end OMA.S_mo_371744_c2

open OMA.S_mo_371744_c2

theorem OMA.solution : type_of% @OMA.S_mo_371744_c2.main := by
  intro Q _ _
  constructor
  · intro k
    constructor
    · rintro ⟨P, inst, fin, h⟩
      exact encode h (fun hn => (hn rfl).elim)
    · intro h
      obtain ⟨P, inst, fin, hp, _⟩ := decode h
      exact ⟨P, inst, fin, hp⟩
  · constructor
    · rintro ⟨P, inst, fin, k, hw, h⟩
      exact ⟨k, deletion_bound h hw, encode h (fun _ => hw)⟩
    · rintro ⟨k, _, h⟩
      obtain ⟨P, inst, fin, hp, hw⟩ := decode h
      exact ⟨P, inst, fin, k, hw (Nat.succ_ne_zero k), hp⟩
