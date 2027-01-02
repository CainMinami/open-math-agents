import OMAStatements.S_oeis_a289151_c2

open Filter Topology OMA.S_oeis_a289151_c2

namespace GapProof

def Good (l : List Bool) : Prop :=
  ∀ i : ℕ, l[i]? = some true → l[i+1]? ≠ some true

lemma zero {l} (h : Good l) : Good (false :: l) := by
  rintro (_ | i)
  · simp
  · exact h i

lemma block {l} (h : Good l) : Good (true :: false :: l) := by
  rintro (_ | i)
  · simp
  · exact zero h i

lemma preserve (l : List Bool) (h : Good l) : Good (step l) := by
  match l with
  | [] => exact h
  | [x] => cases x <;> exact h
  | true :: true :: _ => exact (h 0 rfl rfl).elim
  | false :: false :: t => exact zero (zero (block (preserve t (fun i => h (i+2)))))
  | false :: true :: t => exact block (zero (preserve t (fun i => h (i+2))))
  | true :: false :: t => exact zero (zero (zero (preserve t (fun i => h (i+2)))))

lemma goodIter (k : ℕ) : Good (iter k) := by
  induction k with
  | zero => exact zero (zero (by simp [Good]))
  | succ k ih => exact preserve _ ih

lemma gap (i : ℕ) (hi : isOne i) (hj : isOne (i+1)) : False := by
  obtain ⟨k, hk, hk'⟩ := (Filter.Eventually.and hi hj).exists
  exact goodIter k i hk hk'

lemma lower (h : (Set.ofPred isOne).Infinite) (k : ℕ) :
    2*k ≤ Nat.nth isOne k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lt := Nat.nth_strictMono h (Nat.lt_succ_self k)
    have ne : Nat.nth isOne k.succ ≠ Nat.nth isOne k + 1 := by
      intro e
      exact gap _ (Nat.nth_mem_of_infinite h k) (e ▸ Nat.nth_mem_of_infinite h k.succ)
    change 2 * k.succ ≤ Nat.nth isOne k.succ
    omega

lemma noLimit (m : ℝ) (hm : 1.56 ≤ m ∧ m < 1.57)
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m)) : False := by
  have ev := ht.eventually (Ioo_mem_nhds (show (1:ℝ) < m by linarith [hm.1])
    (show m < (1.8:ℝ) by linarith [hm.2]))
  by_cases h : (Set.ofPred isOne).Infinite
  · obtain ⟨n, hn, hn'⟩ := (ev.and (eventually_ge_atTop 6)).exists
    have b : 2*n ≤ a n + 1 := by
      unfold a
      have := lower h (n-1)
      omega
    have br : 2*(n:ℝ) ≤ (a n : ℝ) + 1 := by exact_mod_cast b
    have nr : (6:ℝ) ≤ n := by exact_mod_cast hn'
    have u := (div_lt_iff₀ (show (0:ℝ) < n by linarith)).mp hn.2
    linarith
  · have hf : (Set.ofPred isOne).Finite := not_not.mp h
    obtain ⟨n, hn, hn'⟩ := (ev.and (eventually_ge_atTop (hf.toFinset.card+1))).exists
    have eq : a n = 1 := by
      unfold a
      rw [Nat.nth_of_card_le hf (show hf.toFinset.card ≤ n-1 by omega)]
    have nr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have u := (lt_div_iff₀ (show (0:ℝ) < n by linarith)).mp hn.1
    rw [eq, Nat.cast_one] at u
    linarith

end GapProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289151_c2.main) := by
  rintro ⟨m, hm, ht, _⟩
  exact GapProof.noLimit m hm ht
