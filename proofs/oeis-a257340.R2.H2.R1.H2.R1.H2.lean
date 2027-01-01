import OMAReductions.R_oeis_a257340_R2_H2_R1_H2_R1

open Finset OMA.S_oeis_a257340 OMA.R_oeis_a257340_R2_H2_R1
open scoped Classical

private theorem corner (k : ℤ) (hk : 0 ≤ k) :
    ∃ i : ℕ, position i = (k,k) ∧
      ∀ j < i+1, Adjacent (position j) (position (i+1)) → j = i := by
  let B := Set.Icc (-k) k ×ˢ Set.Icc (-k) k
  have fin : B.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have leave : ∃ n, position n ∉ B := by
    by_contra! inside
    apply Set.infinite_range_of_injective pos_inj
    exact fin.subset (by rintro _ ⟨n,rfl⟩; exact inside n)
  let n := Nat.find leave
  have out : position n ∉ B := Nat.find_spec leave
  have prev (j : ℕ) (h : j < n) : position j ∈ B := of_not_not (Nat.find_min leave h)
  obtain ⟨i,e⟩ : ∃ i, n = i+1 := by
    cases eq : n with
    | zero =>
      rw [eq] at out
      exact False.elim (out (by simp [position,B,hk]))
    | succ i => exact ⟨i,rfl⟩
  rw [e] at out
  have inside := prev i (by omega)
  have cornerpos : position i = (k,k) := by
    change nextPosition (position i).1 (position i).2 ∉ B at out
    simp only [B,Set.mem_prod,Set.mem_Icc] at inside
    apply Prod.ext
    · unfold nextPosition at out
      split_ifs at out <;> simp only [B,Set.mem_prod,Set.mem_Icc] at out <;> omega
    · unfold nextPosition at out
      split_ifs at out <;> simp only [B,Set.mem_prod,Set.mem_Icc] at out <;> omega
  have step : position (i+1) = (k+1,k) := by
    rw [position,cornerpos]
    simp [nextPosition,not_lt.mpr hk]
  refine ⟨i,cornerpos,fun j hj adj => pos_inj ?_⟩
  rw [cornerpos]
  rw [step] at adj
  have jloc := prev j (by omega)
  simp only [B,Set.mem_prod,Set.mem_Icc] at jloc
  simp only [Adjacent] at adj
  apply Prod.ext <;> simp only <;> omega

theorem OMA.solution : OMA.R_oeis_a257340_R2_H2_R1_H2_R1.H2 := by
  intro a a0 g m hm miss F clear
  choose I pos only using fun k : ℕ => corner k (by omega)
  have inj : Function.Injective (fun k => a (I k + 1)) := by
    intro x y e
    have eq : I x + 1 = I y + 1 := OMA.R_oeis_a257340_R2.greedy_injective a g e
    have h := pos x
    rw [Nat.add_right_cancel eq,pos y] at h
    simpa using h.symm
  have lim : F.card ≤ (m-1)/1 := by
    apply mult_count (s := F) inj
    intro k hk
    have le : a (I k + 1) ≤ m := by
      apply (g _ (Nat.succ_pos (I k))).2
      refine ⟨hm,fun j _ => miss j,fun j lt adj => ?_⟩
      rw [only k j lt adj]
      exact clear k hk _ (pos k)
    have ne := miss (I k + 1)
    exact ⟨positive a0 g _,by omega,one_dvd _⟩
  omega

