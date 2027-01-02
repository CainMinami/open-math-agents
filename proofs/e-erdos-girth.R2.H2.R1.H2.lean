import OMAReductions.R_e_erdos_girth_R2_H2_R1
import Mathlib.Data.Fintype.Pi

open Finset

theorem OMA.solution : OMA.R_e_erdos_girth_R2_H2_R1.H2 := by
  classical
  intro α inst T ht r hr
  let : NeZero r := ⟨hr.ne'⟩
  let C := (univ : Finset (α → Fin r))
  let mono (c : α → Fin r) (F : Finset α) := ∃ j, ∀ e ∈ F, c e = j
  have bound (F : Finset α) (hF : F ∈ T) :
      r * (C.filter fun c => mono c F).card ≤ C.card := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (ht F hF)
    let D := C.filter fun c => mono c F
    let write (p : Fin r × (α → Fin r)) := Function.update p.2 a p.1
    have read (c : α → Fin r) (hc : c ∈ D) : c a = c b := by
      obtain ⟨j,hj⟩ := (mem_filter.mp hc).2
      exact (hj a ha).trans (hj b hb).symm
    have inj : Set.InjOn write (↑((univ : Finset (Fin r)) ×ˢ D)) := by
      rintro ⟨i,c⟩ hc ⟨j,d⟩ hd eq
      change Function.update c a i = Function.update d a j at eq
      have off (x : α) (hx : x ≠ a) : c x = d x := by
        simpa [Function.update_of_ne hx] using congrFun eq x
      apply Prod.ext
      · simpa using congrFun eq a
      · change c = d
        funext x
        by_cases hx : x = a
        · subst x
          rw [read c (mem_product.mp hc).2, read d (mem_product.mp hd).2]
          exact off b hab.symm
        exact off x hx
    have h := card_le_card (show ((univ : Finset (Fin r)) ×ˢ D).image write ⊆ C from
      fun _ _ => mem_univ _)
    rw [card_image_of_injOn inj, card_product, card_univ, Fintype.card_fin] at h
    exact h
  let cost := fun c => r * (T.filter (mono c)).card
  have total : ∑ c ∈ C, cost c ≤ ∑ _c ∈ C, T.card := by
    calc
      _ = ∑ F ∈ T, r * (C.filter fun c => mono c F).card := by
        simp only [cost, Finset.card_filter, Finset.mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _F ∈ T, C.card := sum_le_sum bound
      _ = _ := by simp [Nat.mul_comm]
  have nc : C.Nonempty := ⟨fun _ => ⟨0,hr⟩,mem_univ _⟩
  obtain ⟨c,_,best⟩ := exists_min_image C cost nc
  refine ⟨c, ?_⟩
  change r * {F ∈ (T : Set (Finset α)) | mono c F}.ncard ≤ T.card
  have same : {F ∈ (T : Set (Finset α)) | mono c F} = (↑(T.filter (mono c)) : Set (Finset α)) := by
    ext F
    simp
  rw [same, Set.ncard_coe_finset]
  change cost c ≤ T.card
  by_contra! h
  exact (not_lt_of_ge total) (sum_lt_sum_of_nonempty nc (fun d hd => h.trans_le (best d hd)))
