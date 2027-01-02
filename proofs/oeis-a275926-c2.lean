import OMAStatements.S_oeis_a275926_c2

open OMA.S_oeis_a275926_c2
open Letter

namespace TribonacciQueens

/- 先证明迭代词严格延长，因而任何一次迭代中的前缀都可以用 pref 表示。 -/
private theorem grows (n : ℕ) :
    ∃ r, word (n+1) = word n ++ r ∧ 0 < r.length := by
  induction n with
  | zero => exact ⟨[b], rfl, by decide⟩
  | succ n ih =>
    obtain ⟨r, hr, hp⟩ := ih
    refine ⟨r.flatMap substLetter, ?_, ?_⟩
    · calc
        word (n+2) = (word (n+1)).flatMap substLetter := rfl
        _ = (word n ++ r).flatMap substLetter := by rw [hr]
        _ = word (n+1) ++ r.flatMap substLetter := by rw [List.flatMap_append]; rfl
    · cases r with
      | nil => simp at hp
      | cons q r => cases q <;> simp [substLetter]

private theorem long (n : ℕ) : n < (word n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨r, hr, hp⟩ := grows n
    rw [hr, List.length_append]
    omega

private theorem nested {i j : ℕ} (h : i ≤ j) : word i <+: word j := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step j h ih =>
    obtain ⟨r, hr, _⟩ := grows j
    exact ih.trans ⟨r, hr.symm⟩

private theorem plen (i : ℕ) : (pref i).length = i := by
  simp [pref, min_eq_left (long i).le]

private theorem canonical {l : List Letter} {j i : ℕ} (h : l <+: word j)
    (hl : l.length = i) : pref i = l := by
  have hp : pref i <+: word (max i j) :=
    (List.take_prefix i (word i)).trans (nested (le_max_left i j))
  have hq := h.trans (nested (le_max_right i j))
  have e := List.prefix_iff_eq_take.mp hp
  have f := List.prefix_iff_eq_take.mp hq
  rw [plen] at e
  rw [hl] at f
  exact e.trans f.symm

private def letter (n : ℕ) : Letter :=
  (word (n+1))[n]'(by have := long (n+1); omega)

private theorem extend (n : ℕ) : pref (n+1) = pref n ++ [letter n] := by
  have hn : n < (word (n+1)).length := by have := long (n+1); omega
  have e := canonical (List.take_prefix n (word (n+1)))
    (by simp [min_eq_left hn.le] : ((word (n+1)).take n).length = n)
  rw [e]
  exact List.take_succ_eq_append_getElem hn

private def num (q : Letter) (n : ℕ) := (pref n).count q

private theorem countStep (q : Letter) (n : ℕ) :
    num q (n+1) = num q n + if letter n = q then 1 else 0 := by
  unfold num
  rw [extend, List.count_append]
  cases letter n <;> cases q <;> simp

private theorem countMono (q : Letter) : Monotone (num q) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [countStep]
  omega

private theorem countBound (q : Letter) (n : ℕ) : num q n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [countStep]; split <;> omega

private theorem expanded (l : List Letter) :
    (l.flatMap substLetter).length = l.length + l.count a + l.count b ∧
    (l.flatMap substLetter).count a = l.length ∧
    (l.flatMap substLetter).count b = l.count a := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨h, ha, hb⟩ := ih
    cases q <;> simp [substLetter, h, ha, hb] <;> omega

/- 从零开始计数。A k 是第 k 个替换块的起点，B k 是由第 k 个 a 生成的 b。 -/
private def A (k : ℕ) := (pref k).flatMap substLetter |>.length
private def B (k : ℕ) := A (A k) + 1

private theorem lenA (k : ℕ) : A k = k + num a k + num b k := by
  simpa only [A, plen, num] using (expanded (pref k)).1

private theorem block (k : ℕ) :
    pref (A k) = (pref k).flatMap substLetter ∧
    pref (A k+1) = (pref k).flatMap substLetter ++ [a] ∧
    (letter k = a → pref (A k+2) = (pref k).flatMap substLetter ++ [a,b]) := by
  have h : (pref k).flatMap substLetter ++ substLetter (letter k) <+: word (k+2) := by
    have g := (List.take_prefix (k+1) (word (k+1))).flatMap substLetter
    change (pref (k+1)).flatMap substLetter <+: word (k+2) at g
    rw [extend, List.flatMap_append] at g
    simpa using g
  refine ⟨canonical ((List.prefix_append _ _).trans h) rfl, ?_, ?_⟩
  · apply canonical (j := k+2) _ (by simp [A])
    apply List.IsPrefix.trans _ h
    cases letter k with
    | a => exact ⟨[b], by simp [substLetter]⟩
    | b => exact ⟨[c], by simp [substLetter]⟩
    | c => exact List.prefix_rfl
  · intro he
    rw [he] at h
    exact canonical h (by simp [substLetter, A])

private def Hits (q : Letter) (p : ℕ → ℕ) : Prop :=
  ∀ k, num q (p k) = k ∧ num q (p k + 1) = k + 1

private theorem hitsA : Hits a A := by
  intro k
  obtain ⟨h, ha, _⟩ := block k
  simp [num, h, ha, List.count_append, (expanded (pref k)).2.1, plen]

private theorem hitsB : Hits b B := by
  intro k
  have he : letter (A k) = a := by
    have g := (hitsA k).2
    rw [countStep, (hitsA k).1] at g
    split at g <;> first | assumption | omega
  obtain ⟨_, h, hb⟩ := block (A k)
  have eq : (pref (A k)).count a = k := (hitsA k).1
  simp [B, num, h, hb he, List.count_append, (expanded (pref (A k))).2.2, eq]

private theorem nthA (k : ℕ) : A003144 (k+1) = A k + 1 := by
  apply IsLeast.csInf_eq
  refine ⟨(hitsA k).2.ge, ?_⟩
  intro m hm
  change k + 1 ≤ num a m at hm
  by_contra! h
  have := countMono a (show m ≤ A k by omega)
  have := (hitsA k).1
  omega

/- 每读到 q 就跳过一个数。若 p 枚举 q 的位置，g 列出所有跳过的数，
   则第 n 步未出现过的最小正数恰为 jump q n。 -/
private def jump (q : Letter) (n : ℕ) := 1 + n + num q n

private def past (f g : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {z | ∃ j, j < n ∧ (z = f j ∨ z = g j)}

private theorem pastStep (f g : ℕ → ℕ) (n : ℕ) :
    past f g (n+1) = insert (f n) (insert (g n) (past f g n)) := by
  ext z
  simp only [past, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, hz⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact Or.inr (Or.inr ⟨j, h, hz⟩)
    · tauto
  · rintro (h | h | ⟨j, hj, hz⟩)
    · exact ⟨n, Nat.lt_succ_self n, Or.inl h⟩
    · exact ⟨n, Nat.lt_succ_self n, Or.inr h⟩
    · exact ⟨j, by omega, hz⟩

private theorem inc (q : Letter) : StrictMono (jump q) := by
  intro i j hij
  have := countMono q hij.le
  unfold jump
  omega

private theorem jumpPos (q : Letter) (n : ℕ) : 0 < jump q n := by
  unfold jump
  omega

private theorem fresh {q : Letter} {p g : ℕ → ℕ} (hp : Hits q p)
    (hg : ∀ k, g k = jump q (p k) + 1) (n : ℕ) :
    jump q n ∉ past (jump q) g n := by
  rintro ⟨j, hj, h | h⟩
  · exact (inc q hj).ne h.symm
  · rw [hg] at h
    rcases le_or_gt n (p j) with he | he
    · have := (inc q).monotone he
      omega
    · have hle := (inc q).monotone (show p j + 1 ≤ n from he)
      obtain ⟨h₁, h₂⟩ := hp j
      unfold jump at h hle
      omega

private theorem leastUnused {q : Letter} {p g : ℕ → ℕ} (hp : Hits q p)
    (hg : ∀ k, g k = jump q (p k) + 1) (n z : ℕ) (hz : 0 < z)
    (hu : z ∉ past (jump q) g n) : jump q n ≤ z := by
  induction n with
  | zero =>
    change 1 ≤ z
    exact hz
  | succ n ih =>
    rw [pastStep, Set.mem_insert_iff, Set.mem_insert_iff] at hu
    have hle := ih (fun h => hu (Or.inr (Or.inr h)))
    have hne : z ≠ jump q n := fun h => hu (Or.inl h)
    have hlt : jump q n < z := by omega
    by_cases he : letter n = q
    · let k := num q n
      have hk : k ≤ n := countBound q n
      have hnext : num q (n+1) = k+1 := by rw [countStep, if_pos he]
      have hnow : num q n = k := rfl
      obtain ⟨h₁, h₂⟩ := hp k
      have hpk : p k = n := by
        rcases lt_trichotomy (p k) n with h | h | h
        · have := countMono q (show p k + 1 ≤ n from h)
          omega
        · exact h
        · have := countMono q (show n + 1 ≤ p k from h)
          omega
      have hgap : z ≠ jump q n + 1 := by
        intro e
        have eg : z = g k := by rw [hg, hpk, e]
        rcases Nat.lt_or_eq_of_le hk with h | hkn
        · exact hu (Or.inr (Or.inr ⟨k, h, Or.inr eg⟩))
        · exact hu (Or.inr (Or.inl (eg.trans (congrArg g hkn))))
      unfold jump at *
      omega
    · have hnext := countStep q n
      rw [if_neg he] at hnext
      unfold jump at *
      omega

/- X 和 D 分别表示横坐标与差，Y 和 S 分别表示纵坐标与和。
   这两个互补关系由替换块的长度和字母计数推出。 -/
private def X := jump a
private def D := jump b
private def Y (k : ℕ) := X k + D k
private def S (k : ℕ) := Y k + X k

private theorem yGap (k : ℕ) : Y k = jump a (A k) + 1 := by
  unfold Y X D jump
  have := lenA k
  have := (hitsA k).1
  omega

private theorem sGap (k : ℕ) : S k = jump b (B k) + 1 := by
  have hB : B k = A (A k) + 1 := rfl
  have hn : num b (A k) = num a k := by
    unfold num
    rw [(block k).1]
    exact (expanded (pref k)).2.2
  have := (hitsA k).1
  have := (hitsB k).1
  have := lenA k
  have := lenA (A k)
  unfold S Y X D jump
  omega

private theorem yInc : StrictMono Y := by
  intro i j h
  exact Nat.add_lt_add (inc a h) (inc b h)

private theorem freshY (n : ℕ) : Y n ∉ past X Y n := by
  rintro ⟨j, hj, h | h⟩
  · have h₁ : X j < X n := inc a hj
    have h₂ : 0 < D n := jumpPos b n
    unfold Y at h
    omega
  · exact (yInc hj).ne h.symm

private def model (n : ℕ) : History := (past X Y n, past D S n)

private theorem chooseX (n : ℕ) : nextX (model n) = X n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨jumpPos a n, fresh hitsA yGap n⟩, ?_⟩
  intro z hz
  exact leastUnused hitsA yGap n z hz.1 hz.2

private theorem chooseY (n : ℕ) : nextY (model n) = Y n := by
  unfold nextY
  rw [chooseX]
  apply IsLeast.csInf_eq
  constructor
  · have hd : 0 < D n := jumpPos b n
    refine ⟨by unfold Y; omega, freshY n, ?_⟩
    rw [show Y n - X n = D n by unfold Y; omega]
    exact fresh hitsB sGap n
  · intro z hz
    obtain ⟨h, _, hsub⟩ := hz
    have hd : D n ≤ z - X n :=
      leastUnused hitsB sGap n (z - X n) (by omega) hsub
    unfold Y
    omega

private theorem matchesModel (n : ℕ) : history n = model n := by
  induction n with
  | zero =>
    have empty (f g : ℕ → ℕ) : past f g 0 = ∅ := by ext; simp [past]
    simp [history, model, empty]
  | succ n ih =>
    simp only [history, ih, chooseX, chooseY]
    have hd : Y n - X n = D n := by unfold Y; omega
    rw [hd]
    simp only [model, pastStep, S]

private theorem greedyIdentity (n : ℕ) : A140101 (n+1) = n+1 + A003144 (n+1) := by
  rw [A140101, matchesModel, chooseY, nthA, yGap]
  unfold jump
  have := (hitsA n).1
  omega

end TribonacciQueens

open TribonacciQueens

theorem OMA.solution : type_of% @OMA.S_oeis_a275926_c2.main := by
  intro t _ _ n hn
  have he : A140101 n = n + A003144 n := by
    cases n with
    | zero => omega
    | succ k => exact greedyIdentity k
  unfold A275926 A140099
  rw [he, Nat.cast_add, mul_add, mul_one, Int.floor_natCast_add]
  ring
