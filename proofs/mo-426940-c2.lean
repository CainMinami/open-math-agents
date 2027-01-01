import OMAStatements.S_mo_426940_c2

open OMA.S_mo_426940_c2

namespace RowGraph

variable {P : Type} [PartialOrder P] {A : Set P}

lemma antiPlus : Anti (plus A) := by
  intro x hx y hy h
  exact le_antisymm h (hy.2 hx.1 h)

lemma antiDual (h : Anti A) : Anti (P := Pᵒᵈ) A := by
  intro x hx y hy hxy
  exact (h y hy x hx hxy).symm

variable [Finite P]

lemma boundary (x : P) :
    (¬ ∃ y ∈ plus A, y ≤ x) ↔ ∃ z ∈ A, x ≤ z := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y, hy, hm⟩ := exists_minimal_le_of_wellFoundedLT
      (fun t => ¬ ∃ z ∈ A, t ≤ z) x hn
    exact h ⟨y, hm, hy⟩
  · rintro ⟨z,hz,hxz⟩ ⟨y,hy,hyx⟩
    exact hy.1 ⟨z,hz,hyx.trans hxz⟩

lemma cancel (h : Anti A) : plus (P := Pᵒᵈ) (plus (P := P) A) = A := by
  apply Set.ext
  intro (x : P)
  constructor
  · intro hx
    obtain ⟨z,hz,hxz⟩ := (boundary (P := P) (A := A) x).mp hx.1
    have hzx : z ≤ x := hx.2 ((boundary (P := P) (A := A) z).mpr ⟨z,hz,le_rfl⟩) hxz
    exact (le_antisymm hzx hxz) ▸ hz
  · intro hx
    refine ⟨(boundary (P := P) (A := A) x).mpr ⟨x,hx,le_rfl⟩, ?_⟩
    intro y hy hxy
    obtain ⟨z,hz,hyz⟩ := (boundary (P := P) (A := A) y).mp hy
    have he := h x hx z hz (le_trans (show x ≤ y from hxy) hyz)
    exact hyz.trans he.ge

omit [Finite P] in
lemma antiIter (h : Anti A) (d : ℕ) : Anti (plus^[d] A) := by
  cases d with
  | zero => exact h
  | succ d => rw [Function.iterate_succ_apply']; exact antiPlus

lemma undo (h : Anti A) (d : ℕ) :
    (plus (P := Pᵒᵈ))^[d] ((plus (P := P))^[d] A) = A := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [Function.iterate_succ_apply, Function.iterate_succ_apply' (plus (P := P)),
      cancel (antiIter h d), ih]

lemma kernel (d : ℕ) (test : Set P → Prop) :
    KernelTest d A test ↔ test (plus^[d] A) := by
  have localRule (B C : Set P) :
      (∀ x, x ∈ C ↔ (∀ y, y < x → y ∉ C) ∧ (∀ y, x ≤ y → y ∉ B)) ↔
        C = plus B := by
    constructor
    · intro H
      ext x
      constructor
      · intro hx
        obtain ⟨hs,hb⟩ := (H x).mp hx
        refine ⟨fun ⟨y,hy,hxy⟩ => hb y hxy hy, ?_⟩
        intro y hy hyx
        by_contra hn
        have lt : y < x := lt_of_le_not_ge hyx hn
        exact hs y lt ((H y).mpr ⟨fun z hz => hs z (hz.trans lt),
          fun z hz hzb => hy ⟨z,hzb,hz⟩⟩)
      · intro hx
        apply (H x).mpr
        exact ⟨fun y hy hcy => hy.not_ge (hx.2
          (fun ⟨z,hz,hyz⟩ => ((H y).mp hcy).2 z hyz hz) hy.le),
          fun y hy hby => hx.1 ⟨y,hby,hy⟩⟩
    · rintro rfl x
      constructor
      · intro hx
        exact ⟨fun y hy hcy => hy.not_ge (hx.2 hcy.1 hy.le),
          fun y hy hby => hx.1 ⟨y,hby,hy⟩⟩
      · rintro ⟨hs,hb⟩
        refine ⟨fun ⟨y,hy,hxy⟩ => hb y hxy hy, ?_⟩
        intro y hy hyx
        by_contra hn
        obtain ⟨z,hz,hm⟩ := exists_minimal_le_of_wellFoundedLT
          (fun t => ¬ ∃ w ∈ B, t ≤ w) y hy
        exact hs z (lt_of_le_of_lt hz (lt_of_le_not_ge hyx hn)) hm
  constructor
  · rintro ⟨K,h0,ht,hK⟩
    have eq : ∀ i ≤ d, K i = plus^[i] A := by
      intro i
      induction i with
      | zero => exact fun _ => h0
      | succ i ih =>
        intro hi
        rw [(localRule _ _).mp (hK i hi), ih (Nat.le_of_succ_le hi),
          Function.iterate_succ_apply']
    rwa [eq d le_rfl] at ht
  · intro ht
    refine ⟨fun i => plus^[i] A,rfl,ht,fun i _ => (localRule _ _).mpr ?_⟩
    exact Function.iterate_succ_apply' plus i A

end RowGraph

open RowGraph

theorem OMA.solution : type_of% @OMA.S_mo_426940_c2.main := by
  intro X inst n A
  unfold NMatroid GraphCriterion
  split
  · erw [kernel (P := (Set X)ᵒᵈ) (A := A) n.natAbs (Bases (X := X))]
    constructor
    · rintro ⟨ha,B,hb,ht,rfl⟩
      exact ⟨ha, by erw [undo hb]; exact ht⟩
    · rintro ⟨ha,ht⟩
      exact ⟨ha, _, antiDual (P := (Set X)ᵒᵈ) (antiIter (antiDual ha) n.natAbs),
        ht, undo (P := (Set X)ᵒᵈ) (antiDual ha) n.natAbs⟩
  · rw [kernel]
