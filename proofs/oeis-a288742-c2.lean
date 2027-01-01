import OMAStatements.S_oeis_a288742_c2

namespace OMA.S_oeis_a288742_c2

private theorem splitScan (u v : List Bool) :
    scan (u ++ true :: v) = scan u ++ scan (true :: v) := by
  induction u using scan.induct <;> simp_all [scan]

private theorem extend (m : ℕ) :
    ∃ u v : List Bool, word (m+3) = u ++ [true,false,false,false] ∧
      word (m+3+4) = word (m+3) ++ v := by
  induction m with
  | zero =>
    exact ⟨[false,true,false,true], (word 7).drop 8, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    change ∃ a b : List Bool, scan (word (m+3)) = a ++ [true,false,false,false] ∧
      scan (word (m+3+4)) = scan (word (m+3)) ++ b
    refine ⟨scan u ++ [false,true], scan v, ?_, ?_⟩
    · rw [hu, splitScan, List.append_assoc]
      rfl
    · rw [hv, hu, List.append_assoc, splitScan]
      simp only [List.cons_append, List.nil_append]
      rw [splitScan, List.append_assoc]
      rfl

private theorem stable (k : ℕ) (hk : 2 ≤ k) :
    ∃ t, word (4*k+3) = word 11 ++ t := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨[], by rw [List.append_nil]⟩
  | succ k _ ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨_,v,_,hv⟩ := extend (4*k)
    exact ⟨t ++ v, by rw [show 4*(k+1)+3 = 4*k+3+4 by omega, hv, ht, List.append_assoc]⟩

private theorem witness : occurrence 24 48 := by
  refine ⟨2, fun k hk => ?_⟩
  obtain ⟨t,ht⟩ := stable k hk
  refine ⟨(word 11).take 47, (word 11).drop 48 ++ t, ?_, by decide, by decide⟩
  rw [ht]
  conv => lhs; lhs; rw [show word 11 = (word 11).take 47 ++ false :: (word 11).drop 48 by decide]
  rw [
    List.append_assoc, List.cons_append]

end OMA.S_oeis_a288742_c2

open OMA.S_oeis_a288742_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288742_c2.main) := by
  intro h
  have bad := (h.2.2.2 24 48 (by decide) witness).1
  norm_num at bad
