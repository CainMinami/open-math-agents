import OMAReductions.R_oeis_a199307_R2_H1_R1
import Mathlib
open Finset

namespace LowerSieve

lemma pairing (N : ℕ) (T : Finset (Finset ℕ))
    (small : ∀ s ∈ T, ∀ q ∈ s, Nat.Prime q ∧ q^7 ≤ N^3)
    (closed : ∀ s ∈ T, Even s.card → ∀ p : ℕ, p.Prime → p^7 ≤ N^3 →
      (∀ q ∈ s, p ≤ q) → (if p ∈ s then s.erase p else insert p s) ∈ T)
    (n : ℕ) (hn : 1 < n) :
    ((T.filter (fun s => Even s.card)).filter (fun s => (∏ p ∈ s, p) ∣ n)).card ≤
      ((T.filter (fun s => ¬Even s.card)).filter (fun s => (∏ p ∈ s, p) ∣ n)).card +
        if N^3 < n.minFac^7 then 1 else 0 := by
  by_cases h : N^3 < n.minFac^7
  · rw [if_pos h]
    refine le_trans (b := (1:ℕ)) ?_ (by omega)
    rw [← card_singleton (∅ : Finset ℕ)]
    apply card_le_card
    intro s hs
    obtain ⟨hs,dv⟩ := mem_filter.mp hs
    obtain ⟨hs,_⟩ := mem_filter.mp hs
    apply mem_singleton.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨pr,sz⟩ := small s hs q hq
    have le := Nat.minFac_le_of_dvd pr.two_le ((dvd_prod_of_mem (fun x => x) hq).trans dv)
    exact h.not_ge ((Nat.pow_le_pow_left le 7).trans sz)
  rw [if_neg h,add_zero]
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd _
  let flip := fun s : Finset ℕ => if p ∈ s then s.erase p else insert p s
  have inv : Function.Involutive flip := by
    intro s
    by_cases ps : p ∈ s
    · simp [flip,ps]
    · simp [flip,ps]
  apply card_le_card_of_injOn flip _ inv.injective.injOn
  intro s hs
  obtain ⟨hs,dv⟩ := mem_filter.mp hs
  obtain ⟨hs,even⟩ := mem_filter.mp hs
  have lower (q : ℕ) (hq : q ∈ s) : p ≤ q :=
    Nat.minFac_le_of_dvd (small s hs q hq).1.two_le
      ((dvd_prod_of_mem (fun x => x) hq).trans dv)
  have inc : flip s ∈ T := closed s hs even p pr (le_of_not_gt h) lower
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨inc,?_⟩,?_⟩
  · rw [Nat.even_iff] at even ⊢
    by_cases ps : p ∈ s
    · have pos := card_pos.mpr (show s.Nonempty from ⟨p,ps⟩)
      rw [show flip s = s.erase p by simp [flip,ps],card_erase_of_mem ps]
      omega
    · rw [show flip s = insert p s by simp [flip,ps],card_insert_of_notMem ps]
      omega
  · by_cases ps : p ∈ s
    · rw [show flip s = s.erase p by simp [flip,ps]]
      exact (prod_dvd_prod_of_subset _ _ (fun x => x) (erase_subset _ _)).trans dv
    · rw [show flip s = insert p s by simp [flip,ps],prod_insert ps]
      have cop : p.Coprime (∏ q ∈ s, q) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact pr.coprime_iff_not_dvd.mpr fun d =>
          ps (((Nat.prime_dvd_prime_iff_eq pr (small s hs q hq).1).mp d).symm ▸ hq)
      exact cop.mul_dvd_of_dvd_of_dvd pd dv

end LowerSieve

theorem OMA.solution : OMA.R_oeis_a199307_R2_H1_R1.H1 := by
  exact LowerSieve.pairing
