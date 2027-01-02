import OMAStatements.S_oeis_a007949_c2

open OMA.S_oeis_a007949_c2

namespace A007949

/-!
先处理 A286940 的预测。第 27 至 36 组对应的赋值依次为
3, 0, 0, 1, 0, 0, 1, 0, 0, 2。第 27 组末尾的三个长度与
第 30、33 组末尾的三个长度相同。以这三个长度为起点重新分段，
得到三个首尾相接的相同块，每块展开后有 5301 位。
-/

private def segment : List ℕ :=
  [35,7,28] ++ group 0 ++ group 0 ++ C.take 61

private lemma lengths_cube :
    lengths 36 = (lengths 26 ++ C.take 57) ++ segment ++ segment ++ segment ++ [28] := by
  have h3 : group 3 = C.take 57 ++ [35,7,28] := by decide +kernel
  have h1 : group 1 = C.take 61 ++ [35,7,28] := by decide +kernel
  have h2 : group 2 = C.take 61 ++ [28] := by decide +kernel
  rw [lengths, lengths, lengths, lengths, lengths, lengths, lengths, lengths, lengths, lengths]
  rw [show ruler 26 = 3 by decide +kernel, show ruler 27 = 0 by decide +kernel,
      show ruler 28 = 0 by decide +kernel, show ruler 29 = 1 by decide +kernel,
      show ruler 30 = 0 by decide +kernel, show ruler 31 = 0 by decide +kernel,
      show ruler 32 = 1 by decide +kernel, show ruler 33 = 0 by decide +kernel,
      show ruler 34 = 0 by decide +kernel, show ruler 35 = 2 by decide +kernel]
  rw [h3, h1, h2]
  simp only [segment, List.append_assoc]

private lemma read_block {w : Word} {u x t : List Bool}
    (h : HasPrefix w (u ++ x ++ t)) (i : ℕ) (hi : i < x.length) :
    w (u.length + i) = x[i] := by
  have small : u.length + i < (u ++ x).length := by simp [hi]
  rw [h _ (by rw [List.length_append]; omega), List.getElem_append_left small,
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private lemma excludes_cube {w : Word} {u x t : List Bool}
    (h : HasPrefix w (u ++ x ++ x ++ x ++ t)) (hx : 0 < x.length) : ¬ CubeFree w := by
  have h₁ : HasPrefix w (u ++ (x ++ x) ++ (x ++ t)) := by
    simpa only [List.append_assoc] using h
  have h₂ : HasPrefix w ((u ++ x) ++ (x ++ x) ++ t) := by
    simpa only [List.append_assoc] using h
  intro free
  apply free u.length x.length hx
  intro i hi
  have hix : i < (x ++ x).length := by rw [List.length_append]; omega
  rw [read_block h₁ i hix, show u.length + i + x.length = (u ++ x).length + i by
    rw [List.length_append]; omega]
  exact (read_block h₂ i hix).symm

/-- 第 36 组已经迫使立方出现，与以后的分组规则及字典序最小性无关。 -/
theorem impossible_prefix (w : Word) (h : HasPrefix w (prediction w 36)) : ¬ CubeFree w := by
  let f := chunk w
  have pos : 0 < (segment.flatMap f).length := by
    change 0 < ((35 :: ([7,28] ++ group 0 ++ group 0 ++ C.take 61)).flatMap f).length
    rw [List.flatMap_cons, List.length_append]
    have hpos : 0 < (f 35).length := by simp [f, chunk]
    omega
  apply excludes_cube (u := [false,false] ++ (lengths 26 ++ C.take 57).flatMap f)
    (x := segment.flatMap f) (t := [28].flatMap f) _ pos
  unfold prediction at h
  rw [lengths_cube] at h
  simpa only [f, List.flatMap_append, List.append_assoc] using h

/-!
再证明 A007949 在自然数字母表上确实是字典序最小的无立方词。
若周期为 p，则长 3p 的区间中一定有 3^(v₃(p)+1) 的倍数，
而它相距 p 的相邻副本不可能还是这个数的倍数。
-/

private lemma val_dvd {i k : ℕ} : 3 ^ k ∣ i + 1 ↔ k ≤ ruler i :=
  padicValNat_dvd_iff_le (Nat.succ_ne_zero i)

private lemma ruler_free : CubeFree ruler := by
  intro s p hp rep
  let d := 3 ^ (padicValNat 3 p + 1)
  have hd : 0 < d := by unfold d; positivity
  have hnd : ¬d ∣ p := pow_succ_padicValNat_not_dvd hp.ne'
  have bound : d ≤ 3 * p := by
    unfold d
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 3 (Nat.le_of_dvd hp pow_padicValNat_dvd)
  have pair (j : ℕ) (hj : j < 2 * p) :
      (¬d ∣ s + j + 1) ∧ (¬d ∣ s + j + p + 1) := by
    have eq : d ∣ s + j + 1 ↔ d ∣ s + j + p + 1 := by
      unfold d
      rw [val_dvd, val_dvd, rep j hj]
    have no : ¬d ∣ s + j + 1 := by
      intro h
      have h' := eq.mp h
      rw [show s + j + p + 1 = s + j + 1 + p by omega] at h'
      exact hnd ((Nat.dvd_add_right h).mp h')
    exact ⟨no, fun h => no (eq.mpr h)⟩
  let i := d - s % d - 1
  have hm := Nat.mod_lt s hd
  have hi : i < 3 * p := by unfold i; omega
  have hit : d ∣ s + i + 1 := by
    refine ⟨s / d + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div s d
    unfold i
    omega
  by_cases h : i < 2 * p
  · exact (pair i h).1 hit
  · apply (pair (i - p) (by omega)).2
    rwa [show s + (i - p) + p + 1 = s + i + 1 by omega]

/-- 若在首次不同的位置 n 选用更小的 k，末尾就会出现周期为 3^k 的立方。 -/
private lemma cannot_lower {v : ℕ → ℕ} (free : CubeFree v) {n : ℕ}
    (same : ∀ i < n, ruler i = v i) (lower : v n < ruler n) : False := by
  let k := v n
  let p := 3 ^ k
  have hp : 0 < p := by unfold p; positivity
  have scale : 3 * p = 3 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  have hd : 3 * p ∣ n + 1 := by rw [scale, val_dvd]; exact lower
  have fit := Nat.le_of_dvd (Nat.succ_pos n) hd
  let s := n + 1 - 3 * p
  have stop : s + 3 * p = n + 1 := Nat.sub_add_cancel fit
  have capped (j : ℕ) (hjs : s ≤ j) (hjn : j ≤ n) :
      v j = min k (ruler j) := by
    by_cases he : j = n
    · subst j
      exact (min_eq_left (le_of_lt lower)).symm
    have upper : ruler j ≤ k := by
      by_contra! bigger
      have hdj : 3 * p ∣ j + 1 := by rw [scale, val_dvd]; exact bigger
      have := Nat.le_of_dvd (show 0 < n + 1 - (j + 1) by omega) (Nat.dvd_sub hd hdj)
      omega
    rw [min_eq_right upper, same j (by omega)]
  apply free s p hp
  intro i hi
  rw [capped (s + i) (by omega) (by omega), capped (s + i + p) (by omega) (by omega)]
  have equiv (t : ℕ) : t ≤ min k (ruler (s + i)) ↔ t ≤ min k (ruler (s + i + p)) := by
    rw [le_min_iff, le_min_iff, ← val_dvd, ← val_dvd]
    by_cases ht : t ≤ k
    · have htp : 3 ^ t ∣ p := pow_dvd_pow 3 ht
      rw [show s + i + p + 1 = s + i + 1 + p by omega, Nat.dvd_add_left htp]
    · simp [ht]
  exact le_antisymm ((equiv _).mp le_rfl) ((equiv _).mpr le_rfl)

theorem ruler_earliest : Earliest ruler := by
  refine ⟨ruler_free, ?_⟩
  intro v free
  by_cases he : ruler = v
  · exact Or.inl he
  have diff : ∃ i, ruler i ≠ v i := Function.ne_iff.mp he
  have same : ∀ i < Nat.find diff, ruler i = v i :=
    fun i hi => not_not.mp (Nat.find_min diff hi)
  exact Or.inr ⟨Nat.find diff, same,
    lt_of_le_of_ne (le_of_not_gt (cannot_lower free same)) (Nat.find_spec diff)⟩

end A007949

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007949_c2.main) := by
  rintro ⟨_, w, ⟨free, _⟩, predicts⟩
  exact A007949.impossible_prefix w (predicts 36) free
