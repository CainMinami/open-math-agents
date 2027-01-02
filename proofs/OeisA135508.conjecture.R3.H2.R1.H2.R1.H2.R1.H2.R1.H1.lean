import OMAReductions.R_OeisA135508_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Idea: let q = m.minFac.  q is prime, q ∣ m and q² ≤ m ≤ 2440, so q ≤ 47; q ≠ 2 because
m + 2 is an odd prime (m even would make m + 2 even), and q = 3 or 5 would give
m < q^4 ≤ 625 < 1220.  Hence q is one of 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47;
for each, the listed prime s < 1220 satisfies q ∣ s + 2 and s - 2 composite.
-/

theorem OMA.solution :
    OMA.R_OeisA135508_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h1220 h2440 hnp hp2 hlen hq4
  have hm0 : 0 < m := by omega
  have hm1 : m ≠ 1 := by omega
  have hqprime : (m.minFac).Prime := Nat.minFac_prime hm1
  have hqdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hnp
  have hle : m.minFac ≤ 47 := by
    have h49 : m.minFac ≤ 49 := by nlinarith
    by_contra h
    have hc : m.minFac = 48 ∨ m.minFac = 49 := by omega
    rcases hc with hh | hh
    · rw [hh] at hqprime; norm_num at hqprime
    · rw [hh] at hqprime; norm_num at hqprime
  have hne2 : m.minFac ≠ 2 := by
    intro h2
    have hdm : 2 ∣ m := h2 ▸ hqdvd
    have hd2 : 2 ∣ m + 2 := dvd_add hdm (dvd_refl 2)
    rcases hp2.eq_one_or_self_of_dvd 2 hd2 with h1 | h1
    · omega
    · omega
  have hne3 : m.minFac ≠ 3 := by
    intro h3
    have : m < (3 : ℕ) ^ 4 := h3 ▸ hq4
    norm_num at this
    omega
  have hne5 : m.minFac ≠ 5 := by
    intro h5
    have : m < (5 : ℕ) ^ 4 := h5 ▸ hq4
    norm_num at this
    omega
  have hlist : (List.range 48).filter Nat.Prime = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] := by
    decide +kernel
  have hmem : m.minFac ∈ (List.range 48).filter Nat.Prime := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega), decide_eq_true hqprime⟩
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd h hne2
  · exact absurd h hne3
  · exact absurd h hne5
  · exact ⟨7, 47, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨11, 53, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨13, 11, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨17, 83, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨19, 17, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨23, 67, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨29, 317, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨31, 29, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨37, 257, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨41, 367, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨43, 41, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨47, 233, h ▸ hqprime, h ▸ hqdvd, by norm_num, by omega, by norm_num, ⟨5, by norm_num⟩⟩
