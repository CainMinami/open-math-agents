import OMAStatements.S_mo_75039_c2
open OMA.S_mo_75039_c2

private lemma realize {N a b m : ℕ} (hN : 2 ≤ N) (hs : a+b ≤ N)
    (hm : a*b+1 = m*N) :
    inversePair N (N-a) (N-b) := by
  have hp : 0 < m := by
    by_contra! h
    simp [show m = 0 by omega] at hm
  have hab : 0 < a*b := by nlinarith
  have ha : 0 < a := Nat.pos_of_mul_pos_right hab
  have hb : 0 < b := Nat.pos_of_mul_pos_left hab
  have hc : Nat.Coprime (N-a) N := by
    apply Nat.coprime_of_dvd
    intro p hprime hi hn
    have hd : p ∣ a := by
      simpa [Nat.sub_sub_self (show a ≤ N by omega)] using Nat.dvd_sub hn hi
    have hd' := Nat.dvd_sub (dvd_mul_of_dvd_right hn m) (dvd_mul_of_dvd_left hd b)
    rw [← hm, Nat.add_sub_cancel_left] at hd'
    exact hprime.not_dvd_one hd'
  refine ⟨by omega, by omega, hc, by omega, by omega, ?_⟩
  rw [Nat.sub_sub_self (show a ≤ N by omega)]
  have he : a*(N-b) + m*N = 1 + a*N := by
    rw [← hm]
    nlinarith [congrArg (a * ·) (Nat.sub_add_cancel (show b ≤ N by omega))]
  simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show 1 < N by omega)]
    using congrArg (· % N) he

theorem OMA.solution : type_of% @OMA.S_mo_75039_c2.main := by
  constructor
  · rintro ⟨i,k,hi,hlt,_⟩
    omega
  intro N hN
  let d := (sums N).min' ⟨N, by simp [sums]⟩
  have hd : d ≤ N := Finset.min'_le _ _ (by simp [sums])
  change IsGreatest _ (2*N-d)
  constructor
  · have hmem : d ∈ sums N := Finset.min'_mem _ _
    rw [sums, Finset.mem_insert, Finset.mem_biUnion] at hmem
    rcases hmem with h | ⟨m,_,hp⟩
    · exact ⟨_,_,realize (a:=1) (b:=N-1) (m:=1) hN (by omega) (by simp; omega), by omega⟩
    obtain ⟨⟨a,b⟩,hf,he⟩ := Finset.mem_image.mp hp
    rw [Nat.mem_divisorsAntidiagonal] at hf
    change a*b = m*N-1 ∧ m*N-1 ≠ 0 at hf
    change a+b = d at he
    exact ⟨_,_,realize (a:=a) (b:=b) (m:=m) hN (by omega) (by omega), by omega⟩
  · rintro s ⟨i,k,⟨hi,hiN,_,hk,hkN,hinv⟩,rfl⟩
    let a := N-i
    let b := N-k
    suffices d ≤ a+b by unfold a b at *; omega
    by_cases hs : a+b ≤ N
    · have hv : N ∣ a*b+1 := by
        have hx := Nat.mod_add_div (a*k) N
        change a*k % N = 1 at hinv
        rw [hinv] at hx
        have hy : a*b+1 = a*N - N*(a*k/N) := by
          have hz : a*b + a*k = a*N := by
            rw [← Nat.mul_add, show b+k=N by unfold b; omega]
          omega
        rw [hy]
        exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
      obtain ⟨m,hm⟩ := hv
      rw [Nat.mul_comm N m] at hm
      apply Finset.min'_le
      rw [sums, Finset.mem_insert, Finset.mem_biUnion]
      right
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_image.mpr ⟨(a,b), ?_, rfl⟩⟩
      · by_contra! h
        simp [show m = 0 by omega] at hm
      · apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*N)).mpr
        rcases le_total a b with h|h <;> nlinarith [Nat.pow_le_pow_left hs 2, Nat.mul_le_mul_left a h, Nat.mul_le_mul_left b h]
      · apply Nat.mem_divisorsAntidiagonal.mpr
        have hab : 0 < a*b := Nat.mul_pos (by unfold a; omega) (by unfold b; omega)
        change a*b = m*N-1 ∧ m*N-1 ≠ 0
        omega
    · omega
