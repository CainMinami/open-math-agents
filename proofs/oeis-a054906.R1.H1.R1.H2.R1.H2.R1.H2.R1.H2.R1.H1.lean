import OMAReductions.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hx hp
  have hpf := Nat.minFac_prime (by omega : x ≠ 1)
  have hd : x.minFac ∈ x.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.minFac_dvd x,(Nat.not_prime_iff_minFac_lt hx).mp hp⟩
  have hs : (∑ d ∈ x.properDivisors, d.totient) < ∑ d ∈ x.properDivisors, d :=
    Finset.sum_lt_sum (fun d _ => Nat.totient_le d)
      ⟨x.minFac,hd,Nat.totient_lt _ hpf.one_lt⟩
  have he := Nat.sum_totient x
  rw [← Nat.insert_self_properDivisors (by omega : x ≠ 0),
    Finset.sum_insert Nat.self_notMem_properDivisors] at he
  omega
