import OMAStatements.S_mo_336383_c2

namespace OMA.S_mo_336383_c2

/- 按添加次序读入正整数，判断最后是否清空全部缺项。这里没有剪枝或项的上界。 -/
private def Clears (n : ℕ) : Finset ℕ → Finset ℕ → List ℕ → Prop
  | _, M, [] => M = ∅
  | P, M, x :: xs => 0 < x ∧ Clears n (row n x P) (M \ row n x P) xs

private lemma row_mem {n x y : ℕ} {P : Finset ℕ} :
    y ∈ row n x P ↔ (y = x ∨ ∃ p ∈ P, x + p = y) ∧ y ≤ n := by
  simp [row]

private lemma row_bound (n x t : ℕ) (P : Finset ℕ) :
    (below t (row n x P)).card ≤ (below t P).card + 1 := by
  have sub : below t (row n x P) ⊆ insert x ((below t P).image (x + ·)) := by
    intro y hy
    obtain ⟨h, ht⟩ := Finset.mem_filter.mp hy
    rcases (row_mem.mp h).1 with rfl | ⟨p, hp, rfl⟩
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hp, by omega⟩, rfl⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))

private lemma cover_bound (t : ℕ) (M Q : Finset ℕ) :
    (below t M).card ≤ (below t (M \ Q)).card + (below t Q).card := by
  have sub : below t M ⊆ below t (M \ Q) ∪ below t Q := by
    intro y hy
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hy
    by_cases h : y ∈ Q
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ht⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,h⟩, ht⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/- 同时对任意截断点 t 计数。新增的块要么完全位于新段中，要么接上一个旧前缀。 -/
private lemma capacity {n : ℕ} {P M : Finset ℕ} {xs : List ℕ}
    (h : Clears n P M xs) (t : ℕ) :
    (below t M).card ≤ tri xs.length + xs.length * (below t P).card := by
  induction xs generalizing P M with
  | nil =>
    rw [Clears] at h
    simp [h, below]
  | cons x xs ih =>
    rw [Clears] at h
    have hi := ih h.2
    have hr := row_bound n x t P
    have hm := Nat.mul_le_mul_left xs.length hr
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hc := cover_bound t M (row n x P)
    rw [List.length_cons, tri, Nat.succ_mul]
    omega

private lemma full_capacity {n : ℕ} {P M : Finset ℕ} {xs : List ℕ}
    (h : Clears n P M xs) : M.card ≤ tri xs.length + xs.length * P.card := by
  let t := M.sup id + 1
  have he : below t M = M := by
    apply Finset.filter_true_of_mem
    intro m hm
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  have hc := capacity h t
  rw [he] at hc
  exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)) _)

private lemma cut {n x : ℕ} {P M : Finset ℕ} {xs : List ℕ}
    (h : Clears n (row n x P) (M \ row n x P) xs) :
    (below x M).card ≤ tri xs.length := by
  have he : below x (row n x P) = ∅ := by
    ext y
    simp only [below, Finset.mem_filter, row_mem, Finset.notMem_empty, iff_false]
    rintro ⟨⟨rfl | ⟨p, _, rfl⟩, _⟩, _⟩ <;> omega
  have h₁ := cover_bound x M (row n x P)
  have h₂ := capacity h x
  simp only [he, Finset.card_empty, Nat.mul_zero, Nat.add_zero] at h₁ h₂
  exact h₁.trans h₂

private lemma search_sound {n k : ℕ} {P M : Finset ℕ} {xs : List ℕ}
    (h : search n k P M = some xs) : xs.length = k ∧ Clears n P M xs := by
  induction k generalizing P M xs with
  | zero =>
    rw [search] at h
    split at h
    · cases h
      exact ⟨rfl, by rwa [Clears]⟩
    · contradiction
  | succ k ih =>
    rw [search] at h
    obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hi
    split at hi
    · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨hl, hc⟩ := ih hy
      rw [List.length_cons, hl, Clears]
      exact ⟨rfl, Nat.succ_pos _, hc⟩
    · contradiction

private lemma oversized {n x : ℕ} (hx : n < x) (P : Finset ℕ) : row n x P = ∅ := by
  ext y
  simp only [row_mem, Finset.notMem_empty, iff_false]
  rintro ⟨rfl | ⟨p, _, rfl⟩, _⟩ <;> omega

private lemma search_complete {n : ℕ} {P M : Finset ℕ} {xs : List ℕ}
    (h : Clears n P M xs) : (search n xs.length P M).isSome = true := by
  induction xs generalizing P M with
  | nil =>
    rw [Clears] at h
    simp [search, h]
  | cons x xs ih =>
    rw [Clears] at h
    let i := min (x - 1) n
    have hi : i < n + 1 := by unfold i; omega
    have he : row n (i + 1) P = row n x P := by
      by_cases hx : x ≤ n
      · rw [show i + 1 = x by unfold i; omega]
      · rw [oversized (show n < i + 1 by unfold i; omega), oversized (by omega : n < x)]
    have hc : Clears n (row n (i + 1) P) (M \ row n (i + 1) P) xs := by
      rw [he]
      exact h.2
    rw [List.length_cons, search, List.findSome?_isSome_iff]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    dsimp only
    rw [if_pos ⟨cut hc, full_capacity hc⟩, Option.isSome_map]
    exact ih hc

/- 将搜索状态与原题的连续块定义联系起来。 -/
private def Starts (m : ℕ) (A : List ℕ) : Prop :=
  ∃ B R : List ℕ, A = B ++ R ∧ B ≠ [] ∧ B.sum = m

private def Hit (m : ℕ) (A : List ℕ) : Prop :=
  ∃ L B R : List ℕ, A = L ++ (B ++ R) ∧ B ≠ [] ∧ B.sum = m

private lemma starts_cons (m x : ℕ) (A : List ℕ) :
    Starts m (x :: A) ↔ m = x ∨ ∃ p, Starts p A ∧ x + p = m := by
  constructor
  · rintro ⟨B, R, he, hb, hs⟩
    cases B with
    | nil => contradiction
    | cons y B =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      by_cases h : B = []
      · left
        simpa [h] using hs.symm
      · exact Or.inr ⟨B.sum, ⟨B, R, rfl, h, rfl⟩, by simpa using hs⟩
  · rintro (rfl | ⟨p, ⟨B, R, rfl, _, rfl⟩, rfl⟩)
    · exact ⟨[m], A, rfl, by simp, by simp⟩
    · exact ⟨x :: B, R, rfl, by simp, by simp⟩

private lemma hit_cons (m x : ℕ) (A : List ℕ) :
    Hit m (x :: A) ↔ Starts m (x :: A) ∨ Hit m A := by
  constructor
  · rintro ⟨L, B, R, he, hb, hs⟩
    cases L with
    | nil => exact Or.inl ⟨B, R, he, hb, hs⟩
    | cons y L => exact Or.inr ⟨L, B, R, (List.cons.inj he).2, hb, hs⟩
  · rintro (⟨B, R, he, hb, hs⟩ | ⟨L, B, R, rfl, hb, hs⟩)
    · exact ⟨[], B, R, he, hb, hs⟩
    · exact ⟨x :: L, B, R, rfl, hb, hs⟩

private def sums (n : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | x :: A => row n x (sums n A)

private def missing (n : ℕ) : List ℕ → Finset ℕ
  | [] => Finset.Icc 1 n
  | x :: A => missing n A \ sums n (x :: A)

private lemma sums_spec (n m : ℕ) (A : List ℕ) :
    m ∈ sums n A ↔ Starts m A ∧ m ≤ n := by
  induction A generalizing m with
  | nil => simp [sums, Starts]
  | cons x A ih =>
    rw [sums, row_mem, starts_cons]
    simp only [ih]
    constructor
    · rintro ⟨h | ⟨p, ⟨hp, _⟩, he⟩, hm⟩
      · exact ⟨Or.inl h, hm⟩
      · exact ⟨Or.inr ⟨p, hp, he⟩, hm⟩
    · rintro ⟨h | ⟨p, hp, he⟩, hm⟩
      · exact ⟨Or.inl h, hm⟩
      · exact ⟨Or.inr ⟨p, ⟨hp, by omega⟩, he⟩, hm⟩

private lemma missing_spec (n m : ℕ) (A : List ℕ) :
    m ∈ missing n A ↔ 1 ≤ m ∧ m ≤ n ∧ ¬ Hit m A := by
  induction A with
  | nil => simp [missing, Hit]
  | cons x A ih =>
    rw [missing, Finset.mem_sdiff, ih, sums_spec, hit_cons]
    tauto

private lemma missing_empty (n : ℕ) (A : List ℕ) :
    missing n A = ∅ ↔ Good n A := by
  constructor
  · intro h m hm hn
    by_contra hbad
    have hh := (missing_spec n m A).mpr ⟨hm, hn, hbad⟩
    simp [h] at hh
  · intro h
    ext m
    simp only [missing_spec, Finset.notMem_empty, iff_false]
    exact fun ⟨hm, hn, hbad⟩ => hbad (h m hm hn)

private lemma clears_spec (n : ℕ) (xs A : List ℕ) :
    Clears n (sums n A) (missing n A) xs ↔
      (∀ a ∈ xs, 0 < a) ∧ Good n (xs.reverse ++ A) := by
  induction xs generalizing A with
  | nil => simp [Clears, missing_empty]
  | cons x xs ih =>
    rw [Clears]
    change (0 < x ∧ Clears n (sums n (x :: A)) (missing n (x :: A)) xs) ↔ _
    rw [ih]
    simp [and_assoc]

private lemma initial (n : ℕ) (xs : List ℕ) :
    Clears n ∅ (Finset.Icc 1 n) xs ↔ Witness xs.length n xs.reverse := by
  simpa [sums, missing, Witness] using clears_spec n xs []

private lemma build_sound {k n : ℕ} {A : List ℕ} (h : build k n = some A) :
    Witness k n A := by
  obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl, hc⟩ := search_sound hxs
  rw [← hl]
  exact (initial n xs).mp hc

private lemma from_witness {k n : ℕ} {A : List ℕ} (h : Witness k n A) :
    Clears n ∅ (Finset.Icc 1 n) A.reverse := by
  rw [initial, List.reverse_reverse, List.length_reverse, h.1]
  exact h

private lemma build_spec (k n : ℕ) : (build k n).isSome = true ↔ Achievable k n := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp h
    exact ⟨A, build_sound hA⟩
  · rintro ⟨A, hA⟩
    have hs := search_complete (from_witness hA)
    rwa [List.length_reverse, hA.1, ← Option.isSome_map (f := List.reverse)] at hs

private lemma upper {k n : ℕ} (h : Achievable k n) : n ≤ tri k := by
  obtain ⟨A, hA⟩ := h
  simpa [Nat.card_Icc, hA.1] using full_capacity (from_witness hA)

private lemma ones {k n : ℕ} (h : n ≤ k) : Witness k n (List.replicate k 1) := by
  refine ⟨List.length_replicate, ?_, ?_⟩
  · intro a ha
    rw [(List.mem_replicate.mp ha).2]
    decide
  · intro m hm hn
    refine ⟨[], List.replicate m 1, List.replicate (k - m) 1, ?_, ?_, ?_⟩
    · rw [List.nil_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : m ≤ k)]
    · intro he
      have ht := congrArg List.length he
      simp at ht
      omega
    · simp

private lemma pad {k n j : ℕ} (h : Achievable k n) (hj : k ≤ j) : Achievable j n := by
  obtain ⟨A, hl, hp, hg⟩ := h
  refine ⟨List.replicate (j - k) 1 ++ A, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, hl]
    omega
  · intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · rw [(List.mem_replicate.mp hm).2]
      decide
    · exact hp a hm
  · intro m hm hn
    obtain ⟨L, B, R, he, hb, hs⟩ := hg m hm hn
    exact ⟨List.replicate (j - k) 1 ++ L, B, R, by rw [he, List.append_assoc], hb, hs⟩

/- 二分循环的不变式是左端点有显式见证，右端点不小于最优参数。
失败的试探排除整个右半区间，成功的试探直接提供新的见证。 -/
private lemma bisect_spec (probe : ℕ → Option (List ℕ)) (W : ℕ → List ℕ → Prop)
    (sound : ∀ i A, probe i = some A → W i A)
    (down : ∀ i j A, i ≤ j → W j A → (probe i).isSome = true)
    (fuel : ℕ) (best : ℕ × List ℕ) (hi : ℕ)
    (hb : W best.1 best.2) (hle : best.1 ≤ hi) (hf : hi - best.1 ≤ fuel) :
    let ans := bisect probe fuel best hi
    W ans.1 ans.2 ∧ ans.1 ≤ hi ∧ ∀ j A, j ≤ hi → W j A → j ≤ ans.1 := by
  induction fuel generalizing best hi with
  | zero =>
    rw [bisect]
    exact ⟨hb, hle, fun j _ hj _ => by omega⟩
  | succ fuel ih =>
    rw [bisect]
    by_cases hlt : best.1 < hi
    · rw [if_pos hlt]
      let mid := (best.1 + hi + 1) / 2
      have h₁ : best.1 < mid := by unfold mid; omega
      have h₂ : mid ≤ hi := by unfold mid; omega
      cases h : probe mid with
      | none =>
        have hrec := ih best (mid - 1) hb (by omega) (by omega)
        dsimp only [mid] at h
        simp only [h]
        refine ⟨hrec.1, hrec.2.1.trans (by omega), ?_⟩
        intro j A _ hw
        apply hrec.2.2 j A _ hw
        by_contra! hj
        have hx := down mid j A (by omega) hw
        simp [mid, h] at hx
      | some A =>
        have hrec := ih (mid, A) hi (sound mid A h) h₂ (by dsimp; omega)
        dsimp only [mid] at h
        simp only [h]
        exact hrec
    · rw [if_neg hlt]
      exact ⟨hb, hle, fun j _ hj _ => by omega⟩

private lemma shortest_spec (n : ℕ) :
    IsLeast {k | Achievable k n} (f n) ∧ Witness (f n) n (savings n).2 := by
  have hs : Witness (n - (savings n).1) n (savings n).2 ∧ (savings n).1 ≤ n ∧
      ∀ j A, j ≤ n → Witness (n - j) n A → j ≤ (savings n).1 := by
    refine bisect_spec (fun d => build (n - d) n) (fun d => Witness (n - d) n)
      (fun _ _ h => build_sound h) ?_ n (0, List.replicate n 1) n
      (ones (le_refl n)) (Nat.zero_le n) (le_refl n)
    intro i j A hij hA
    exact (build_spec _ _).mpr (pad ⟨A, hA⟩ (Nat.sub_le_sub_left hij n))
  refine ⟨⟨⟨_, hs.1⟩, ?_⟩, hs.1⟩
  rintro k ⟨A, hA⟩
  unfold f
  by_cases hk : k ≤ n
  · have h := hs.2.2 (n - k) A (by omega) (by rwa [Nat.sub_sub_self hk])
    omega
  · omega

private lemma longest_spec (k : ℕ) :
    IsGreatest {n | Achievable k n} (g k) ∧ Witness k (g k) (optimal k) := by
  have hs : Witness k (g k) (optimal k) ∧ g k ≤ tri k ∧
      ∀ j A, j ≤ tri k → Witness k j A → j ≤ g k := by
    refine bisect_spec (build k) (Witness k) (fun _ _ h => build_sound h)
      ?_ (tri k) (0, List.replicate k 1) (tri k)
      (ones (Nat.zero_le k)) (Nat.zero_le _) (le_refl _)
    rintro i j A hij ⟨hl, hp, hg⟩
    exact (build_spec _ _).mpr ⟨A, hl, hp, fun m hm hi => hg m hm (hi.trans hij)⟩
  refine ⟨⟨⟨_, hs.1⟩, ?_⟩, hs.1⟩
  rintro n ⟨A, hA⟩
  exact hs.2.2 n A (upper ⟨A, hA⟩) hA

end OMA.S_mo_336383_c2

open OMA.S_mo_336383_c2

theorem OMA.solution : type_of% @OMA.S_mo_336383_c2.main :=
  ⟨build_spec, shortest_spec, longest_spec⟩
