import OMAStatements.S_oeis_a173526_c2

namespace OMA.S_oeis_a173526_c2

private theorem block (i j : ℕ) (hj : j < 6) : a (6 * i + j) = a i + j := by
  unfold a
  by_cases h : 6 * i + j = 0
  · have hi : i = 0 := by omega
    have hz : j = 0 := by omega
    simp [hi, hz]
  rw [Nat.digits_def' (by decide : 1 < 6) (by omega : 0 < 6 * i + j)]
  have hm : (6 * i + j) % 6 = j := by omega
  have hd : (6 * i + j) / 6 = i := by omega
  rw [hm, hd, List.sum_cons]
  omega

private theorem fixed (k : ℕ) : morphism (prefixWord a k) = prefixWord a (6 * k) := by
  induction k with
  | zero => simp [prefixWord, morphism]
  | succ k ih =>
    have hb : (List.range 6).map (a k + ·) =
        (List.range 6).map (fun j => a (6 * k + j)) := by
      apply List.map_congr_left
      intro j hj
      exact (block k j (List.mem_range.mp hj)).symm
    unfold prefixWord morphism at *
    have hr : List.range (k + 1) = List.range k ++ [k] := by rw [List.range_succ]
    rw [hr, List.map_append, List.flatMap_append, ih, Nat.mul_succ,
      List.range_add, List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Function.comp_def, hb]

private theorem agree {u : ℕ → ℕ} (h : u 0 = 1)
    (hf : ∀ k, morphism (prefixWord u k) = prefixWord u (6 * k)) (n : ℕ) :
    u n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, h, a]
    have hp : prefixWord u n = prefixWord a n := by
      apply List.map_congr_left
      intro j hj
      exact ih j (List.mem_range.mp hj)
    have he := (hf n).symm.trans ((congrArg morphism hp).trans (fixed n))
    have hl : n < 6 * n := by omega
    have e := congrArg (fun w : List ℕ => w[n]?) he
    simpa [prefixWord, List.getElem?_eq_getElem, hl] using e

end OMA.S_oeis_a173526_c2

open OMA.S_oeis_a173526_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a173526_c2.main := by
  intro u
  constructor
  · rintro ⟨h, hf⟩
    exact funext (agree h hf)
  · rintro rfl
    exact ⟨by simp [a], fixed⟩
