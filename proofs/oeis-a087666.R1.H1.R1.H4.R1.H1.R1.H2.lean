import OMAReductions.R_oeis_a087666_R1_H1_R1_H4_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro f d W hc hw
  classical
  induction d with
  | zero =>
    have := Finset.card_pos.mpr (show W.Nonempty from ⟨_,hw 0⟩)
    omega
  | succ d ih =>
    let cut := fun w : Fin (d+1) → ℕ => fun t : Fin d => w t.castSucc
    let block := fun i : ℕ => fun t : Fin (d+1) => f (i+t.val)
    by_cases hs : (W.image cut).card ≤ d
    · exact ih (W.image cut) hs (fun i =>
        Finset.mem_image.mpr ⟨block i, hw i, rfl⟩)
    have hinj : Set.InjOn cut W :=
      Finset.card_image_iff.mp (le_antisymm Finset.card_image_le (by omega))
    obtain ⟨i,_,j,_,hne,he⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (show W.card < (Finset.range (d+2)).card by rw [Finset.card_range]; omega)
        (show Set.MapsTo block (Finset.range (d+2)) W from fun k _ => hw k)
    have hall (t : ℕ) : block (i+t) = block (j+t) := by
      induction t with
      | zero => exact he
      | succ t ht =>
        apply hinj (hw _) (hw _)
        funext a
        have h := congrFun ht a.succ
        dsimp [block,cut] at h ⊢
        rw [show i+t.succ+a.val = i+t+(a.val+1) by omega,
            show j+t.succ+a.val = j+t+(a.val+1) by omega]
        exact h
    exact ⟨i,j,hne,fun t => congrFun (hall t) 0⟩
