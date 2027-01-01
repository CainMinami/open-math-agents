import OMAStatements.S_mo_254454_c2

open FirstOrder FirstOrder.Language SimpleGraph OMA.S_mo_254454_c2

namespace PathExample

def two : Unary :=
  let x : Language.graph.Term (Unit ⊕ Fin 2) := .var (.inl ())
  let y : Language.graph.Term (Unit ⊕ Fin 2) := .var (.inr 0)
  let z : Language.graph.Term (Unit ⊕ Fin 2) := .var (.inr 1)
  BoundedFormula.ex (BoundedFormula.ex
    (adj.boundedFormula₂ x y ⊓ adj.boundedFormula₂ x z ⊓ (y.bdEqual z).not))

theorem meaning {V : Type} (G : SimpleGraph V) (x : V) :
    holds two G x ↔ ∃ y z, (G.Adj x y ∧ G.Adj x z) ∧ y ≠ z := by
  simp [holds, two, Formula.Realize, Structure.RelMap,
    Fin.snoc]

theorem locality (A : Rooted) : localAt two 1 A := by
  intro x
  rw [meaning, meaning]
  have mem (y : A.V) (h : A.G.Adj x y) : y ∈ disk A.G x 1 := by
    simp [disk, one_add_one_eq_two, h]
  constructor
  · rintro ⟨y, z, ⟨hy, hz⟩, hne⟩
    exact ⟨⟨y, mem y hy⟩, ⟨z, mem z hz⟩, ⟨hy, hz⟩,
      fun e => hne (congrArg Subtype.val e)⟩
  · rintro ⟨y, z, ⟨hy, hz⟩, hne⟩
    exact ⟨y.val, z.val, ⟨hy, hz⟩, fun e => hne (Subtype.ext e)⟩

def mid : Rooted := ⟨Fin 5, pathGraph 5, 2⟩

theorem interior : ∀ y ∈ disk (pathGraph 5) 2 1, holds two (pathGraph 5) y := by
  simp only [disk, Nat.cast_one, one_add_one_eq_two, ball_two,
    Set.mem_insert_iff, mem_neighborSet, meaning, pathGraph_adj]
  decide

theorem endpoint : ¬ holds two (pathGraph 5) 0 := by
  rw [meaning]
  simp only [pathGraph_adj]
  decide

end PathExample

open PathExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254454_c2.main) := by
  intro transfer
  have bound : boundedBy 5 mid := by
    intro x
    change ((pathGraph 5).neighborSet x).encard ≤ (↑(5 : ℕ) : ℕ∞)
    apply Set.encard_le_card.trans
    simp [ENat.card_eq_coe_fintype_card]
  have limit : converges (fun _ => mid) mid :=
    fun _ => ⟨0, fun _ _ => ⟨SimpleGraph.Iso.refl, rfl⟩⟩
  exact endpoint (transfer (fun _ => mid) mid (fun _ => two)
    ⟨5, fun _ => bound⟩ limit ⟨fun _ => 1, fun _ _ => locality mid⟩
    ⟨fun _ => 1, fun _ _ _ => interior⟩ (0 : Fin 5) 0)
