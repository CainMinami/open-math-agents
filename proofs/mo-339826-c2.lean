import OMAStatements.S_mo_339826_c2

open OMA.S_mo_339826_c2

namespace ShiftConstruction

abbrev Vertex (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := u.val.2 = v.val.1 ∨ v.val.2 = u.val.1
  symm := by constructor; intro u v h; exact Or.symm h
  loopless := by
    constructor
    intro u h
    exact (ne_of_lt u.property) (h.elim Eq.symm Eq.symm)

theorem high (k : ℕ) : ¬ Nonempty ((graph (2^k + 1)).Coloring (Fin k)) := by
  classical
  rintro ⟨c⟩
  let n := 2^k + 1
  let S : Fin n → Set (Fin k) := fun i => {d | ∃ j : Fin n, ∃ h : i < j, c ⟨(i,j), h⟩ = d}
  have sep (i j : Fin n) (h : i < j) : S i ≠ S j := by
    intro eq
    have mem : c ⟨(i,j), h⟩ ∈ S i := ⟨j, h, rfl⟩
    rw [eq] at mem
    obtain ⟨l, hl, he⟩ := mem
    exact c.valid (show (graph n).Adj ⟨(j,l), hl⟩ ⟨(i,j), h⟩ from Or.inr rfl) he
  have inj : Function.Injective S := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => sep j i h eq.symm)
      (le_of_not_gt fun h => sep i j h eq)
  have card := Fintype.card_le_of_injective S inj
  simp [n, Fintype.card_set] at card

end ShiftConstruction

open ShiftConstruction

theorem OMA.solution : type_of% @OMA.S_mo_339826_c2.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V inst G _ labels
    obtain ⟨a, b, diff, link⟩ := labels
    let _ := Fintype.ofFinite V
    let e := Fintype.equivFin V
    -- 两种顺序都可行时，按顶点编号定向。
    let O := fun u v => G.Adj u v ∧ b u = a v ∧ (b v ≠ a u ∨ e u < e v)
    refine ⟨O, ⟨fun _ _ h => h.1, ?_⟩, ?_⟩
    · intro u v h
      have hv := h.symm
      have hl := link u v h
      have ne : e u ≠ e v := e.injective.ne h.ne
      unfold O
      rcases lt_or_gt_of_ne ne with lt | gt
      · have nlt := not_lt_of_ge lt.le
        tauto
      · have nlt := not_lt_of_ge gt.le
        tauto
    · rintro ⟨p, x, _, _, _, close, sinks⟩
      -- 指向同一顶点的两条边使两个偶数位置的终点标号相等。
      have even (i : ℕ) (hi : i ≤ p) : b (x (2*i)) = b (x 0) := by
        induction i with
        | zero => rfl
        | succ i ih =>
          obtain ⟨h₁, h₂⟩ := sinks i hi
          rw [Nat.mul_succ]
          exact h₂.2.1.trans (h₁.2.1.symm.trans (ih (by omega)))
      have eq := even p le_rfl
      rcases link _ _ close with h | h
      · exact diff (x 0) (h.symm.trans eq)
      · exact diff (x (2*p)) (h.symm.trans eq.symm)
  · rintro V G ⟨c⟩
    refine ⟨fun u => (c u).val, fun u => ((c u).val + 1) % 3, ?_, ?_⟩
    · intro u
      dsimp
      omega
    · intro u v h
      have ne := c.valid h
      dsimp
      omega
  · intro k
    let n := 2^k + 1
    refine ⟨Vertex n, inferInstance, graph n, ?_, ?_, high k⟩
    · intro u v w h₁ h₂ h₃
      have hu := u.property
      have hv := v.property
      have hw := w.property
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        rcases h₃ with h₃ | h₃ <;> omega
    · refine ⟨fun u => u.val.1.val, fun u => u.val.2.val, fun u => ne_of_lt u.property, ?_⟩
      intro u v h
      exact Or.imp (congrArg Fin.val) (congrArg Fin.val) h
