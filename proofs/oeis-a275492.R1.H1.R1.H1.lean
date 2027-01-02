import OMAReductions.R_oeis_a275492_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a275492_R1_H1_R1.H1 := by
  intro L w S hw sub
  classical
  let K := Icc 2 (Nat.log 2 (L+w))
  let F := fun k : ℕ => S.filter fun x => ∃ p : ℕ, p.Prime ∧ x=p^k
  have cover : (S.filter fun x => IsPrimePow x ∧ ¬ x.Prime) ⊆ K.biUnion F := by
    intro x hx
    obtain ⟨hs,hp,hn⟩ := mem_filter.mp hx
    obtain ⟨p,k,pr,hk,rfl⟩ := (isPrimePow_nat_iff x).mp hp
    have ge : 2 ≤ k := by
      by_contra! h
      rw [show k=1 by omega,pow_one] at hn
      exact hn pr
    have le := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left pr.two_le k).trans (mem_Ico.mp (sub hs)).2.le)
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨ge,le⟩,mem_filter.mpr ⟨hs,p,pr,rfl⟩⟩
  have one (k) (h : k ∈ K) : (F k).card ≤ 1 := by
    have hk := (mem_Icc.mp h).1
    have gap (p q : ℕ) (hp : 1 ≤ p) (hs : p^k ∈ S) (lt : p < q) : q^k ∉ S := by
      have lo := (mem_Ico.mp (sub hs)).1
      have h : w ≤ p^(k-1) := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        rw [← pow_mul]
        exact (hw.trans lo).trans (Nat.pow_le_pow_right hp (by omega))
      have le : p^k+w ≤ q^k := by
        calc
          _ ≤ p^k+p^(k-1) := Nat.add_le_add_left h _
          _ = p^(k-1)*(p+1) := by
            rw [mul_add,mul_one,← pow_succ,Nat.sub_add_cancel (by omega)]
          _ ≤ q^(k-1)*q := Nat.mul_le_mul (Nat.pow_le_pow_left lt.le _) lt
          _ = _ := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      intro hq
      have := (mem_Ico.mp (sub hq)).2
      omega
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hs,p,hp,rfl⟩ := mem_filter.mp hx
    obtain ⟨ht,q,hq,rfl⟩ := mem_filter.mp hy
    rcases lt_trichotomy p q with h|h|h
    · exact (gap p q hp.pos hs h ht).elim
    · rw [h]
    · exact (gap q p hq.pos ht h hs).elim
  calc
    _ ≤ (K.biUnion F).card := card_le_card cover
    _ ≤ ∑ k ∈ K, (F k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ K, 1 := sum_le_sum one
    _ ≤ _ := by simp [K,Nat.card_Icc]
