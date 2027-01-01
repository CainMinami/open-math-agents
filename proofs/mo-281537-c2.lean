import OMAStatements.S_mo_281537_c2

namespace Mo281537c2Pf

open OMA.S_mo_281537_c2

def cell : Fin 6 → ℕ × ℕ × ℕ := ![(0,0,0), (0,1,0), (1,0,0), (0,0,1), (1,0,1), (0,0,2)]

def IsFilling (σ : Equiv.Perm (Fin 6)) : Prop :=
  ∀ i j : Fin 6, i ≠ j → cell i ≤ cell j → σ i < σ j

instance : DecidablePred IsFilling := fun σ => by unfold IsFilling; infer_instance

set_option maxRecDepth 100000 in
theorem count_perm : Fintype.card {σ : Equiv.Perm (Fin 6) // IsFilling σ} = 25 := by
  rw [Fintype.card_subtype]; decide

theorem cell_mem (i : Fin 6) : cell i ∈ S := by
  fin_cases i <;> decide

theorem card_S : S.card = 6 := by decide

theorem cell_bij : Function.Bijective (fun i : Fin 6 => (⟨cell i, cell_mem i⟩ : ↥S)) := by
  decide

noncomputable def e : Fin 6 ≃ ↥S := Equiv.ofBijective _ cell_bij

theorem e_apply (i : Fin 6) : ((e i : ↥S) : ℕ × ℕ × ℕ) = cell i := rfl

theorem cell_inj : Function.Injective cell := by decide

theorem lt_iff (i j : Fin 6) : e i < e j ↔ (i ≠ j ∧ cell i ≤ cell j) := by
  rw [lt_iff_le_and_ne]
  have hle : e i ≤ e j ↔ cell i ≤ cell j := Iff.rfl
  rw [hle]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h2 (by rw [h]), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => h1 (e.injective h)⟩

noncomputable def toPerm : Fill S ≃ {σ : Equiv.Perm (Fin 6) // IsFilling σ} where
  toFun f := ⟨(e.trans f.1).trans (finCongr card_S), fun i j hij hle => by
    have := f.2 ((lt_iff i j).2 ⟨hij, hle⟩)
    exact this⟩
  invFun σ := ⟨(e.symm.trans σ.1).trans (finCongr card_S.symm), fun x y hxy => by
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    have h := (lt_iff i j).1 hxy
    have := σ.2 i j h.1 h.2
    have h3 : σ.1 (e.symm (e i)) < σ.1 (e.symm (e j)) := by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact this
    exact h3⟩
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Fin.ext
    show ((f.1 (e (e.symm x))) : ℕ) = ((f.1 x : Fin S.card) : ℕ)
    rw [Equiv.apply_symm_apply]
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Fin.ext
    show ((σ.1 (e.symm (e i))) : ℕ) = ((σ.1 i : Fin 6) : ℕ)
    rw [Equiv.symm_apply_apply]

theorem count : Nat.card (Fill S) = 25 := by
  rw [Nat.card_congr toPerm, Nat.card_eq_fintype_card, count_perm]

theorem downset : ∀ x ∈ S, ∀ y : ℕ × ℕ × ℕ, y ≤ x → y ∈ S := by
  intro x hx y hy
  obtain ⟨a, b, c⟩ := y
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk_le_mk] at hy <;>
    obtain ⟨ha, hb, hc⟩ := hy <;>
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp [S]

end Mo281537c2Pf

theorem OMA.solution : type_of% @OMA.S_mo_281537_c2.main :=
  ⟨Mo281537c2Pf.downset, Mo281537c2Pf.count, by
    rintro ⟨h, hh⟩
    rw [Mo281537c2Pf.count, Mo281537c2Pf.card_S] at hh
    norm_num [Nat.factorial] at hh
    omega⟩
