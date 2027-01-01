import OMAStatements.S_oeis_a385970

namespace OMA.S_oeis_a385970

open Finset

private def selfSum (s : Finset ℕ) := ∑ i ∈ s, (i+2)^(i+2)

private theorem selfBound {s : Finset ℕ} {m : ℕ} (hs : s ⊆ range m) :
    selfSum s ≤ m*(m+1)^(m+1) := by
  refine (sum_le_card_nsmul _ _ ((m+1)^(m+1)) ?_).trans (by simpa using card_le_card hs)
  intro i hi
  have := mem_range.mp (hs hi)
  exact (Nat.pow_le_pow_left (by omega : i+2 ≤ m+1) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- Each self-power exceeds the sum of all smaller self-powers, so all
their finite subset sums are distinct. -/
private theorem selfInj : Function.Injective selfSum := by
  suffices hmono : StrictMono (fun s : Colex (Finset ℕ) => selfSum (ofColex s)) from
    hmono.injective
  intro s t hst
  obtain ⟨i, hit, his, hmax⟩ := Finset.Colex.lt_iff_exists_forall_lt.mp hst
  unfold selfSum
  rw [← sum_sdiff_lt_sum_sdiff]
  calc
    _ ≤ i*(i+1)^(i+1) := selfBound fun j hj =>
      mem_range.mpr (hmax j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2)
    _ < (i+2)^(i+2) := by
      rw [pow_succ' (i+2) (i+1)]
      gcongr <;> omega
    _ ≤ _ := single_le_sum (f := fun j : ℕ => (j+2)^(j+2))
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hit,his⟩)

private theorem selfRep {s : Finset ℕ} (hs : s.Nonempty) : ∃ xs, Represents (selfSum s) xs := by
  classical
  let xs := s.toList.map (fun i => (i+2,i+2))
  refine ⟨xs, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [xs, powerSum, selfSum, Function.comp_def, hs.ne_empty]
  exact s.nodup_toList.map (by intro a b h; exact Nat.add_right_cancel h)

-- Pad to exactly k slots using 0^1. Each slot then has just B² choices.
private def decode {B k : ℕ} (f : Fin k → Fin B × Fin B) :=
  ∑ i, (f i).1.val ^ (f i).2.val

private theorem listShort {B k : ℕ} (hB : 1 < B) {xs : List (ℕ × ℕ)} (hk : xs.length ≤ k)
    (hb : ∀ p ∈ xs, p.1 < B ∧ p.2 < B) :
    powerSum xs ∈ univ.image (@decode B k) := by
  induction xs generalizing k with
  | nil =>
    exact mem_image.mpr ⟨fun _ => (⟨0, by omega⟩, ⟨1, hB⟩), mem_univ _, by simp [decode, powerSum]⟩
  | cons p xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hp := hb p (by simp)
      obtain ⟨f, _, hf⟩ := mem_image.mp (ih (by simpa using hk) (fun q hq => hb q (by simp [hq])))
      refine mem_image.mpr ⟨Fin.cons (⟨p.1,hp.1⟩, ⟨p.2,hp.2⟩) f, mem_univ _, ?_⟩
      simp [decode, Fin.sum_univ_succ, powerSum] at hf ⊢
      exact hf

/-- Every base occurs somewhere as an exponent. A representation of a
number below `2^B` therefore uses only pairs of numbers below `B`. -/
private theorem repShort {N B k : ℕ} {xs : List (ℕ × ℕ)} (hB : 1 < B) (hN : N < 2^B)
    (hr : Represents N xs) (hk : xs.length ≤ k) : N ∈ univ.image (@decode B k) := by
  have he (p : ℕ × ℕ) (hp : p ∈ xs) : p.2 < B := by
    have hterm : p.1^p.2 ≤ powerSum xs := List.le_sum_of_mem (List.mem_map_of_mem hp)
    rw [hr.total] at hterm
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (hr.bases p hp) _).trans_lt (hterm.trans_lt hN))
  rw [← hr.total]
  apply listShort hB hk
  intro p hp
  have hm : p.1 ∈ xs.map Prod.snd := hr.exponents.mem_iff.mp (List.mem_map_of_mem hp)
  obtain ⟨q,hq,hqp⟩ := List.mem_map.mp hm
  exact ⟨hqp ▸ he q hq, he p hp⟩

private theorem selfSize {m : ℕ} {s : Finset ℕ} (hm : 3 ≤ m) (hs : s ⊆ range m) :
    selfSum s < 2^(m^3) := by
  calc
    _ ≤ m*(m+1)^(m+1) := selfBound hs
    _ ≤ 2^m*(2^(m+1))^(m+1) := by
      gcongr <;> exact (Nat.lt_pow_self (by decide)).le
    _ = 2^(m+(m+1)*(m+1)) := by rw [← pow_mul, ← pow_add]
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by
      nlinarith [Nat.mul_le_mul_left (m*m) hm, Nat.mul_le_mul_left m hm])

private theorem enoughSubsets (k : ℕ) : ∃ m : ℕ, 3 ≤ m ∧ ((m^3)^2)^k < 2^m := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (6*k) (by norm_num : (1:ℝ) < 2)
  obtain ⟨m, hm, h⟩ := ((Filter.eventually_ge_atTop 3).and
    (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  have hR : (m:ℝ)^(6*k) < 2^m := (div_lt_one (by positivity)).mp h
  refine ⟨m, hm, ?_⟩
  rw [← pow_mul, ← pow_mul, ← mul_assoc]
  exact_mod_cast hR

end OMA.S_oeis_a385970

open OMA.S_oeis_a385970 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a385970.main := by
  classical
  intro k
  by_contra! h
  obtain ⟨m, hm, hcount⟩ := enoughSubsets k
  have hB : 1 < m^3 := one_lt_pow₀ (by omega) (by decide)
  have cover : (range m).powerset.image selfSum ⊆ univ.image (@decode (m^3) k) := by
    intro N hN
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hN
    by_cases hse : s.Nonempty
    · obtain ⟨xs,hr,hk⟩ := h (selfSum s) (selfRep hse)
      exact repShort hB (selfSize hm (mem_powerset.mp hs)) hr hk
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hse, selfSum, powerSum] using (listShort (k := k) (xs := []) hB (by simp) (by simp))
  have hc := card_le_card cover
  rw [card_image_of_injective _ selfInj, card_powerset, card_range] at hc
  apply hcount.not_ge
  simpa [sq] using hc.trans card_image_le

