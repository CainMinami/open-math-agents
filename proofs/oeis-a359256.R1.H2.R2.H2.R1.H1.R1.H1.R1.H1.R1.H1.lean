import OMAReductions.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a359256 OMA.R_oeis_a359256_R1

theorem OMA.solution : OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  have fresh (k : ℕ) (hk : 1 < (terms k).getLastD 0) :
      0 < next (terms k) ∧ next (terms k) ∉ terms k := by
    let x := (terms k).getLastD 0
    let b := (terms k).toFinset.sup id
    have hx : 1 < x := hk
    let y := x ^ (b+x+1) - x
    have hy : b < y := by
      have := Nat.lt_pow_self hx (n := b+x+1)
      unfold y
      omega
    have hne : y ∉ terms k := by
      intro h
      exact hy.not_ge (show id y ≤ b from le_sup (f:=id) (List.mem_toFinset.mpr h))
    have e : x + y = x ^ (b+x+1) := Nat.add_sub_of_le
      (by have := Nat.lt_pow_self hx (n := b+x+1); omega)
    have h : y ∈ {m : ℕ | 0 < m ∧ m ∉ terms k ∧
         ∀ p : ℕ, p.Prime → p ∣ (terms k).getLastD 0 + m → p ∣ m} := by
      refine ⟨by omega,hne,?_⟩
      intro p hp hd
      change p ∣ x + y at hd
      have hpx := hp.dvd_of_dvd_pow (e ▸ hd : p ∣ x ^ (b+x+1))
      exact (Nat.dvd_add_right hpx).mp hd
    exact ⟨(Nat.sInf_mem (Set.nonempty_of_mem h)).1,(Nat.sInf_mem (Set.nonempty_of_mem h)).2.1⟩
  have one (k : ℕ) : 1 ∈ terms k := a_one ▸ mem_terms k 1 le_rfl (by omega)
  suffices all : ∀ k, (terms k).Nodup ∧ (∀ x ∈ terms k, 0 < x) ∧ 1 < (terms k).getLastD 0 from
    fun k => ⟨(all k).1,(all k).2.1⟩
  intro k
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨pos,nmem⟩ := fresh k ih.2.2
    have ne : next (terms k) ≠ 1 := fun he => nmem (he.symm ▸ one k)
    rw [terms_succ]
    refine ⟨List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨nmem,ih.1⟩), ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ih.2.1 x h
      · exact (List.mem_singleton.mp h).symm ▸ pos
    · simpa using (show 1 < next (terms k) by omega)
