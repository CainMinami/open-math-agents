import OMAStatements.S_mo_211276_c2

open Equiv Equiv.Perm OMA.S_mo_211276_c2

namespace AdditiveGeneration

/-! 用下标表示置换。Good 同时检查置换本身及逐点相加得到的向量。 -/

def Good (l : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ≤ 2*l, f i ≤ 2*l ∧ l ≤ i + f i ∧ i + f i ≤ 3*l) ∧
  (∀ i ≤ 2*l, ∀ j ≤ 2*l, f i = f j → i = j) ∧
  (∀ i ≤ 2*l, ∀ j ≤ 2*l, i + f i = j + f j → i = j)

def flipFirst (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

def Seed (l : ℕ) : Prop :=
  ∃ f g r : ℕ → ℕ, Good l f ∧ Good l g ∧
    ∀ i ≤ 2*l, r i ≤ 2*l ∧ f (r i) = g i ∧ r (r (r i)) = flipFirst i

def entry (a : List ℕ) (i : ℕ) : ℕ := a[i]!

lemma checkGood {l : ℕ} (f : ℕ → ℕ) (u v : List ℕ)
    (h : ∀ i : Fin (2*l+1), f i ≤ 2*l ∧ l ≤ i.val + f i ∧ i.val + f i ≤ 3*l ∧
      entry u (f i) = i.val ∧ entry v (i.val + f i - l) = i.val) :
    Good l f := by
  have H (i : ℕ) (hi : i ≤ 2*l) := h ⟨i, Nat.lt_succ_of_le hi⟩
  refine ⟨fun i hi => ⟨(H i hi).1, (H i hi).2.1, (H i hi).2.2.1⟩, ?_, ?_⟩
  · intro i hi j hj e
    have a : entry u (f i) = i := (H i hi).2.2.2.1
    rw [e] at a
    exact a.symm.trans (H j hj).2.2.2.1
  · intro i hi j hj e
    have a : entry v (i + f i - l) = i := (H i hi).2.2.2.2
    rw [e] at a
    exact a.symm.trans (H j hj).2.2.2.2

lemma checkSeed {l : ℕ} (f g r : ℕ → ℕ) (hf : Good l f) (hg : Good l g)
    (h : ∀ i : Fin (2*l+1), r i ≤ 2*l ∧ f (r i) = g i ∧
      r (r (r i)) = flipFirst i) : Seed l :=
  ⟨f, g, r, hf, hg, fun i hi => h ⟨i, Nat.lt_succ_of_le hi⟩⟩

lemma seed3 : Seed 3 := by
  refine checkSeed (entry [5, 3, 1, 6, 4, 2, 0])
    (entry [3, 5, 2, 6, 4, 0, 1])
    (entry [1, 0, 5, 3, 4, 6, 2]) ?_ ?_ (by decide)
  · exact checkGood _ [6, 2, 5, 1, 4, 0, 3]
      [2, 1, 0, 6, 5, 4, 3] (by decide)
  · exact checkGood _ [5, 6, 2, 0, 4, 1, 3]
      [0, 2, 5, 1, 6, 4, 3] (by decide)

lemma seed4 : Seed 4 := by
  refine checkSeed (entry [6, 4, 8, 5, 0, 7, 1, 2, 3])
    (entry [4, 6, 3, 7, 8, 1, 5, 2, 0])
    (entry [1, 0, 8, 5, 2, 6, 3, 7, 4]) ?_ ?_ (by decide)
  · exact checkGood _ [4, 6, 7, 8, 1, 3, 0, 5, 2]
      [4, 1, 0, 6, 3, 7, 2, 8, 5] (by decide)
  · exact checkGood _ [8, 5, 7, 2, 0, 6, 1, 3, 4]
      [0, 2, 5, 1, 8, 7, 3, 6, 4] (by decide)

lemma seed5 : Seed 5 := by
  refine checkSeed (entry [7, 5, 3, 6, 9, 10, 8, 4, 0, 1, 2])
    (entry [5, 7, 4, 6, 9, 10, 8, 0, 3, 1, 2])
    (entry [1, 0, 7, 3, 4, 5, 6, 8, 2, 9, 10]) ?_ ?_ (by decide)
  · exact checkGood _ [8, 9, 10, 2, 7, 1, 3, 0, 6, 4, 5]
      [2, 1, 0, 8, 3, 9, 7, 10, 4, 6, 5] (by decide)
  · exact checkGood _ [7, 9, 10, 8, 2, 0, 3, 1, 6, 4, 5]
      [0, 2, 7, 1, 3, 9, 8, 10, 4, 6, 5] (by decide)

lemma seed6 : Seed 6 := by
  refine checkSeed (entry [8, 6, 4, 11, 12, 5, 3, 10, 7, 9, 2, 0, 1])
    (entry [6, 8, 5, 11, 12, 3, 4, 10, 7, 9, 2, 0, 1])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12]) ?_ ?_ (by decide)
  · exact checkGood _ [11, 12, 10, 6, 2, 5, 1, 8, 0, 9, 7, 3, 4]
      [2, 1, 0, 6, 5, 11, 10, 12, 3, 8, 4, 7, 9] (by decide)
  · exact checkGood _ [11, 12, 10, 5, 6, 2, 0, 8, 1, 9, 7, 3, 4]
      [0, 2, 5, 1, 6, 11, 10, 12, 3, 8, 4, 7, 9] (by decide)

lemma seed7 : Seed 7 := by
  refine checkSeed (entry [9, 7, 5, 12, 13, 6, 4, 14, 10, 11, 3, 8, 0, 1, 2])
    (entry [7, 9, 6, 12, 13, 4, 5, 14, 10, 11, 3, 8, 0, 1, 2])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14]) ?_ ?_ (by decide)
  · exact checkGood _ [12, 13, 14, 10, 6, 2, 5, 1, 11, 0, 8, 9, 3, 4, 7]
      [2, 1, 0, 6, 5, 12, 10, 13, 3, 14, 4, 8, 11, 9, 7] (by decide)
  · exact checkGood _ [12, 13, 14, 10, 5, 6, 2, 0, 11, 1, 8, 9, 3, 4, 7]
      [0, 2, 5, 1, 6, 12, 10, 13, 3, 14, 4, 8, 11, 9, 7] (by decide)

lemma seed8 : Seed 8 := by
  refine checkSeed (entry [10, 8, 6, 13, 16, 7, 5, 15, 9, 12, 14, 3, 11, 0, 1, 4, 2])
    (entry [8, 10, 7, 13, 16, 5, 6, 15, 9, 12, 14, 3, 11, 0, 1, 4, 2])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) ?_ ?_ (by decide)
  · exact checkGood _ [13, 14, 16, 11, 15, 6, 2, 5, 1, 8, 0, 12, 9, 3, 10, 7, 4]
      [2, 1, 0, 6, 5, 13, 11, 14, 3, 8, 16, 15, 4, 9, 7, 12, 10] (by decide)
  · exact checkGood _ [13, 14, 16, 11, 15, 5, 6, 2, 0, 8, 1, 12, 9, 3, 10, 7, 4]
      [0, 2, 5, 1, 6, 13, 11, 14, 3, 8, 16, 15, 4, 9, 7, 12, 10] (by decide)

lemma seed9 : Seed 9 := by
  refine checkSeed (entry [11, 9, 7, 15, 18, 8, 6, 12, 16, 17, 13, 14, 3, 4, 0, 1, 5, 10, 2])
    (entry [9, 11, 8, 15, 18, 6, 7, 12, 16, 17, 13, 14, 3, 4, 0, 1, 5, 10, 2])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) ?_ ?_ (by decide)
  · exact checkGood _ [14, 15, 18, 12, 13, 16, 6, 2, 5, 1, 17, 0, 7, 10, 11, 3, 8, 9, 4]
      [2, 1, 0, 6, 5, 14, 12, 15, 13, 3, 7, 18, 16, 4, 10, 8, 11, 9, 17] (by decide)
  · exact checkGood _ [14, 15, 18, 12, 13, 16, 5, 6, 2, 0, 17, 1, 7, 10, 11, 3, 8, 9, 4]
      [0, 2, 5, 1, 6, 14, 12, 15, 13, 3, 7, 18, 16, 4, 10, 8, 11, 9, 17] (by decide)

lemma seed10 : Seed 10 := by
  refine checkSeed (entry [12, 10, 8, 16, 17, 9, 7, 13, 18, 20, 14, 19, 15, 3, 4, 0, 1, 11, 5, 6, 2])
    (entry [10, 12, 9, 16, 17, 7, 8, 13, 18, 20, 14, 19, 15, 3, 4, 0, 1, 11, 5, 6, 2])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) ?_ ?_ (by decide)
  · exact checkGood _ [15, 16, 20, 13, 14, 18, 19, 6, 2, 5, 1, 17, 0, 7, 10, 12, 3, 4, 8, 11, 9]
      [2, 1, 0, 6, 5, 15, 13, 16, 14, 3, 7, 4, 20, 18, 10, 19, 8, 12, 17, 9, 11] (by decide)
  · exact checkGood _ [15, 16, 20, 13, 14, 18, 19, 5, 6, 2, 0, 17, 1, 7, 10, 12, 3, 4, 8, 11, 9]
      [0, 2, 5, 1, 6, 15, 13, 16, 14, 3, 7, 4, 20, 18, 10, 19, 8, 12, 17, 9, 11] (by decide)

lemma seed11 : Seed 11 := by
  refine checkSeed (entry [13, 11, 9, 18, 19, 10, 8, 15, 20, 21, 16, 22, 17, 7, 3, 4, 0, 1, 14, 12, 5, 6, 2])
    (entry [11, 13, 10, 18, 19, 8, 9, 15, 20, 21, 16, 22, 17, 7, 3, 4, 0, 1, 14, 12, 5, 6, 2])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) ?_ ?_ (by decide)
  · exact checkGood _ [16, 17, 22, 14, 15, 20, 21, 13, 6, 2, 5, 1, 19, 0, 18, 7, 10, 12, 3, 4, 8, 9, 11]
      [2, 1, 0, 6, 5, 16, 14, 17, 15, 13, 3, 7, 4, 22, 20, 10, 21, 8, 12, 9, 19, 18, 11] (by decide)
  · exact checkGood _ [16, 17, 22, 14, 15, 20, 21, 13, 5, 6, 2, 0, 19, 1, 18, 7, 10, 12, 3, 4, 8, 9, 11]
      [0, 2, 5, 1, 6, 16, 14, 17, 15, 13, 3, 7, 4, 22, 20, 10, 21, 8, 12, 9, 19, 18, 11] (by decide)

lemma seed12 : Seed 12 := by
  refine checkSeed (entry [14, 12, 10, 18, 19, 11, 9, 17, 20, 21, 22, 23, 24, 7, 8, 3, 15, 0, 1, 16, 13, 4, 5, 6, 2])
    (entry [12, 14, 11, 18, 19, 9, 10, 17, 20, 21, 22, 23, 24, 7, 8, 3, 15, 0, 1, 16, 13, 4, 5, 6, 2])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) ?_ ?_ (by decide)
  · exact checkGood _ [17, 18, 24, 15, 21, 22, 23, 13, 14, 6, 2, 5, 1, 20, 0, 16, 19, 7, 3, 4, 8, 9, 10, 11, 12]
      [2, 1, 0, 6, 5, 17, 15, 18, 13, 3, 14, 4, 7, 21, 24, 22, 8, 23, 9, 16, 10, 20, 11, 19, 12] (by decide)
  · exact checkGood _ [17, 18, 24, 15, 21, 22, 23, 13, 14, 5, 6, 2, 0, 20, 1, 16, 19, 7, 3, 4, 8, 9, 10, 11, 12]
      [0, 2, 5, 1, 6, 17, 15, 18, 13, 3, 14, 4, 7, 21, 24, 22, 8, 23, 9, 16, 10, 20, 11, 19, 12] (by decide)

lemma seed13 : Seed 13 := by
  refine checkSeed (entry [15, 13, 11, 22, 19, 12, 10, 17, 26, 18, 23, 21, 9, 25, 8, 24, 3, 20, 0, 1, 16, 14, 4, 7, 5, 6, 2])
    (entry [13, 15, 12, 22, 19, 10, 11, 17, 26, 18, 23, 21, 9, 25, 8, 24, 3, 20, 0, 1, 16, 14, 4, 7, 5, 6, 2])
    (entry [1, 0, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) ?_ ?_ (by decide)
  · exact checkGood _ [18, 19, 26, 16, 22, 24, 25, 23, 14, 12, 6, 2, 5, 1, 21, 0, 20, 7, 9, 4, 17, 11, 3, 10, 15, 13, 8]
      [2, 1, 0, 6, 5, 18, 16, 19, 12, 14, 4, 7, 3, 22, 9, 26, 24, 23, 25, 11, 10, 8, 21, 20, 17, 13, 15] (by decide)
  · exact checkGood _ [18, 19, 26, 16, 22, 24, 25, 23, 14, 12, 5, 6, 2, 0, 21, 1, 20, 7, 9, 4, 17, 11, 3, 10, 15, 13, 8]
      [0, 2, 5, 1, 6, 18, 16, 19, 12, 14, 4, 7, 3, 22, 9, 26, 24, 23, 25, 11, 10, 8, 21, 20, 17, 13, 15] (by decide)


abbrev Pos (l : ℕ) := Fin (2*l+1)

def group (l : ℕ) := Subgroup.closure {p : Perm (Pos l) | IsAdditive l p}

lemma realize {l : ℕ} {f : ℕ → ℕ} (h : Good l f) :
    ∃ p ∈ group l, ∀ i : Pos l, (p i).val = f i.val := by
  let F : Pos l → Pos l := fun i => ⟨f i, Nat.lt_succ_of_le (h.1 i (by omega)).1⟩
  let Q : Pos l → Pos l := fun i => ⟨i.val + f i - l, by
    have := h.1 i (by omega)
    omega⟩
  have hF : Function.Injective F := by
    intro i j e
    exact Fin.ext (h.2.1 i (by omega) j (by omega) (congrArg Fin.val e))
  have hQ : Function.Injective Q := by
    intro i j e
    have ei := h.1 i (by omega)
    have ej := h.1 j (by omega)
    have eq : i.val + f i - l = j.val + f j - l := congrArg Fin.val e
    exact Fin.ext (h.2.2 i (by omega) j (by omega) (by omega))
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hF), ?_, fun i => rfl⟩
  apply Subgroup.subset_closure
  refine ⟨Equiv.ofBijective Q (Finite.injective_iff_bijective.mp hQ), ?_⟩
  intro i
  have := h.1 i (by omega)
  change (i.val : ℤ) - l + ((f i : ℤ) - l) = ((↑(i.val + f i - l) : ℤ) - l)
  omega

lemma firstSwap (l : ℕ) (hl : 3 ≤ l) (hs : Seed l) :
    swap (⟨0, by omega⟩ : Pos l) ⟨1, by omega⟩ ∈ group l := by
  obtain ⟨f, g, r, hf, hg, hr⟩ := hs
  obtain ⟨p, hp, ep⟩ := realize hf
  obtain ⟨q, hq, eq⟩ := realize hg
  let a := p⁻¹ * q
  have ha : a ∈ group l := (group l).mul_mem ((group l).inv_mem hp) hq
  have ea (i : Pos l) : (a i).val = r i := by
    have e : p (a i) = q i := by simp [a]
    have e' := congrArg Fin.val e
    rw [ep, eq] at e'
    exact hf.2.1 _ (by omega) _ (hr i (by omega)).1
      (e'.trans (hr i (by omega)).2.1.symm)
  have e : a * (a * a) = swap (⟨0, by omega⟩ : Pos l) ⟨1, by omega⟩ := by
    ext i : 1
    apply Fin.ext
    change (a (a (a i))).val = _
    rw [ea, ea, ea, (hr i (by omega)).2.2,
      swap_apply_def]
    unfold flipFirst
    simp only [Fin.ext_iff]
    split_ifs <;> rfl
  rw [← e]
  exact (group l).mul_mem ha ((group l).mul_mem ha ha)

/-! 平移 l+1 是加性置换，其平方把每个位置向右移动一格。 -/
lemma shift (l : ℕ) :
    ∃ p ∈ group l, ∀ i : Pos l, i.val < 2*l → (p i).val = i.val + 1 := by
  let f (i : ℕ) := if i < l then i + l + 1 else i - l
  have hf : Good l f := by
    unfold Good f
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> split_ifs at * <;> omega
  obtain ⟨p, hp, ep⟩ := realize hf
  refine ⟨p * p, (group l).mul_mem hp hp, ?_⟩
  intro i hi
  rw [mul_apply, ep, ep]
  unfold f
  split_ifs <;> omega

lemma generate (l : ℕ) (hl : 3 ≤ l) (hs : Seed l) : group l = ⊤ := by
  obtain ⟨p, hp, ep⟩ := shift l
  have allAdj (i : ℕ) (hi : i < 2*l) :
      swap (⟨i, by omega⟩ : Pos l) ⟨i+1, by omega⟩ ∈ group l := by
    induction i with
    | zero => exact firstSwap l hl hs
    | succ i ih =>
      let x : Pos l := ⟨i, by omega⟩
      let y : Pos l := ⟨i+1, by omega⟩
      have h : p * swap x y * p⁻¹ ∈ group l :=
        (group l).mul_mem ((group l).mul_mem hp (ih (by omega))) ((group l).inv_mem hp)
      have hx : p x = y := Fin.ext (ep x (by dsimp [x]; omega))
      have hy : p y = ⟨i+1+1, by omega⟩ := Fin.ext (ep y (by dsimp [y]; omega))
      rw [mul_swap_eq_swap_mul, mul_inv_cancel_right, hx, hy] at h
      exact h
  apply top_unique
  change (⊤ : Submonoid (Perm (Pos l))) ≤ (group l).toSubmonoid
  rw [← mclosure_swap_castSucc_succ (2*l), Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  exact allAdj i i.isLt

/-!
在剩余位置 X 上构造置换 q。其有向位移 q(x)-x 须两两不同，
绝对值落在 D 中。平移这些有向位移就给出了所需的加性置换。
-/

def Pack (X D : Set ℤ) : Prop :=
  ∃ q : ℤ → ℤ, (∀ x ∈ X, q x ∈ X ∧ |q x - x| ∈ D) ∧
    Set.InjOn q X ∧ Set.InjOn (fun x => q x - x) X

lemma Pack.join {X Y D E : Set ℤ} (a : Pack X D) (b : Pack Y E)
    (hx : ∀ x ∈ X, x ∉ Y) (hd : ∀ d ∈ D, d ∉ E) : Pack (X ∪ Y) (D ∪ E) := by
  classical
  obtain ⟨f, hf, fi, fd⟩ := a
  obtain ⟨g, hg, gi, gd⟩ := b
  let q (x : ℤ) := if x ∈ X then f x else g x
  have left (x) (h : x ∈ X) : q x = f x := if_pos h
  have right (x) (h : x ∈ Y) : q x = g x := if_neg (fun e => hx x e h)
  refine ⟨q, ?_, ?_, ?_⟩
  · rintro x (h|h)
    · rw [left x h]
      exact ⟨Or.inl (hf x h).1, Or.inl (hf x h).2⟩
    · rw [right x h]
      exact ⟨Or.inr (hg x h).1, Or.inr (hg x h).2⟩
  · rintro x (u|u) y (v|v) e
    · rw [left x u, left y v] at e
      exact fi u v e
    · rw [left x u, right y v] at e
      exact (hx _ (hf x u).1 (e.symm ▸ (hg y v).1)).elim
    · rw [right x u, left y v] at e
      exact (hx _ (hf y v).1 (e ▸ (hg x u).1)).elim
    · rw [right x u, right y v] at e
      exact gi u v e
  · rintro x (u|u) y (v|v) e <;> change q x - x = q y - y at e
    · rw [left x u, left y v] at e
      exact fd u v e
    · rw [left x u, right y v] at e
      exact (hd _ (hf x u).2 (e.symm ▸ (hg y v).2)).elim
    · rw [right x u, left y v] at e
      exact (hd _ (hf y v).2 (e ▸ (hg x u).2)).elim
    · rw [right x u, right y v] at e
      exact gd u v e

def ends (a b n : ℤ) : Set ℤ :=
  {x | a ≤ x ∧ x < a+n ∨ b-n < x ∧ x ≤ b}

def steps (a b n : ℤ) : Set ℤ :=
  {d | b-a-2*n+2 ≤ d ∧ d ≤ b-a ∧ d % 2 = (b-a) % 2}

lemma block (a b n : ℤ) (h : a + 2*n ≤ b+1) :
    Pack (ends a b n) (steps a b n) := by
  refine ⟨fun x => a+b-x, ?_, ?_, ?_⟩
  · intro x hx
    simp only [ends, steps, Set.mem_ofPred_eq] at *
    rcases hx with hx|hx
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  · intro x _ y _ e
    dsimp at e
    omega
  · intro x _ y _ e
    dsimp at e
    omega

lemma pair (a b : ℤ) (h : a < b) : Pack {a,b} {b-a} := by
  have e : ends a b 1 = {a,b} := by
    ext x
    simp only [ends, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have d : steps a b 1 = {b-a} := by
    ext x
    simp only [steps, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  rw [← e, ← d]
  exact block _ _ _ (by omega)

def Tail (k l : ℕ) : Prop :=
  Pack (Set.Icc (2*(k : ℤ)+1) (2*(l : ℤ))) (Set.Icc ((k : ℤ)+1) (l : ℤ))

lemma finish {k l : ℕ} {X D : Set ℤ} (p : Pack X D)
    (hx : ∀ x : ℤ, x ∈ X ↔ 2*(k : ℤ)+1 ≤ x ∧ x ≤ 2*(l : ℤ))
    (hd : ∀ d ∈ D, (k : ℤ)+1 ≤ d ∧ d ≤ (l : ℤ)) : Tail k l := by
  have e : X = Set.Icc (2*(k : ℤ)+1) (2*(l : ℤ)) := Set.ext hx
  unfold Tail
  rw [← e]
  obtain ⟨q, hq, hi, hj⟩ := p
  exact ⟨q, fun x h => ⟨(hq x h).1, hd _ (hq x h).2⟩, hi, hj⟩

/-! l = 4t+c。每种余数用四对等长区间反向配对，空位逐一配对。
    各块的位置互不相交，位移绝对值用奇偶性及上下界区分。 -/

set_option maxHeartbeats 2000000 in
lemma tail3 (t : ℕ) (ht : 3 ≤ t) : Tail 3 (4*t+3) := by
  refine finish (block 8 (4*t + 7) (t) (by omega)
    |>.join (block (t + 8) (3*t + 6) (t - 2) (by omega)) ?_ ?_
    |>.join (block (4*t + 10) (8*t + 6) (t - 1) (by omega)) ?_ ?_
    |>.join (block (5*t + 9) (7*t + 6) (t - 3) (by omega)) ?_ ?_
    |>.join (pair (4*t + 8) (6*t + 7) (by omega)) ?_ ?_
    |>.join (pair (2*t + 8) (6*t + 6) (by omega)) ?_ ?_
    |>.join (pair (3*t + 7) (7*t + 7) (by omega)) ?_ ?_
    |>.join (pair (2*t + 7) (6*t + 8) (by omega)) ?_ ?_
    |>.join (pair 7 (4*t + 9) (by omega)) ?_ ?_
    |>.join (pair (2*t + 6) (6*t + 9) (by omega)) ?_ ?_
    ) ?_ ?_
  all_goals
    simp only [ends, steps, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    intros
    omega

set_option maxHeartbeats 2000000 in
lemma tail2 (t : ℕ) (ht : 3 ≤ t) : Tail 3 (4*t+2) := by
  refine finish (block 7 (4*t + 2) (t - 2) (by omega)
    |>.join (block (t + 5) (3*t + 3) (t - 2) (by omega)) ?_ ?_
    |>.join (block (4*t + 5) (8*t + 3) (t) (by omega)) ?_ ?_
    |>.join (block (5*t + 5) (7*t + 2) (t - 3) (by omega)) ?_ ?_
    |>.join (pair (4*t + 4) (6*t + 3) (by omega)) ?_ ?_
    |>.join (pair (2*t + 5) (6*t + 2) (by omega)) ?_ ?_
    |>.join (pair (3*t + 4) (7*t + 3) (by omega)) ?_ ?_
    |>.join (pair (2*t + 4) (6*t + 4) (by omega)) ?_ ?_
    |>.join (pair (4*t + 3) (8*t + 4) (by omega)) ?_ ?_
    |>.join (pair (2*t + 3) (6*t + 5) (by omega)) ?_ ?_
    ) ?_ ?_
  all_goals
    simp only [ends, steps, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    intros
    omega

set_option maxHeartbeats 2000000 in
lemma tail4 (t : ℕ) (ht : 3 ≤ t) : Tail 4 (4*t+4) := by
  refine finish (block 10 (4*t + 10) (t + 1) (by omega)
    |>.join (block (t + 11) (3*t + 8) (t - 3) (by omega)) ?_ ?_
    |>.join (block (4*t + 13) (8*t + 8) (t - 2) (by omega)) ?_ ?_
    |>.join (block (5*t + 11) (7*t + 9) (t - 3) (by omega)) ?_ ?_
    |>.join (pair (4*t + 11) (6*t + 10) (by omega)) ?_ ?_
    |>.join (pair (2*t + 11) (6*t + 8) (by omega)) ?_ ?_
    |>.join (pair (2*t + 10) (6*t + 9) (by omega)) ?_ ?_
    |>.join (pair (3*t + 9) (7*t + 10) (by omega)) ?_ ?_
    |>.join (pair (2*t + 9) (6*t + 11) (by omega)) ?_ ?_
    |>.join (pair 9 (4*t + 12) (by omega)) ?_ ?_
    |>.join (pair (2*t + 8) (6*t + 12) (by omega)) ?_ ?_
    ) ?_ ?_
  all_goals
    simp only [ends, steps, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    intros
    omega

set_option maxHeartbeats 2000000 in
lemma tail5 (t : ℕ) (ht : 3 ≤ t) : Tail 4 (4*t+5) := by
  refine finish (block 9 (4*t + 10) (t + 1) (by omega)
    |>.join (block (t + 10) (3*t + 7) (t - 3) (by omega)) ?_ ?_
    |>.join (block (4*t + 12) (8*t + 10) (t - 2) (by omega)) ?_ ?_
    |>.join (block (5*t + 11) (7*t + 11) (t - 2) (by omega)) ?_ ?_
    |>.join (pair (4*t + 11) (6*t + 10) (by omega)) ?_ ?_
    |>.join (pair (3*t + 8) (5*t + 10) (by omega)) ?_ ?_
    |>.join (pair (2*t + 9) (6*t + 9) (by omega)) ?_ ?_
    |>.join (pair (2*t + 10) (6*t + 12) (by omega)) ?_ ?_
    |>.join (pair (3*t + 9) (7*t + 12) (by omega)) ?_ ?_
    |>.join (pair (2*t + 7) (6*t + 11) (by omega)) ?_ ?_
    |>.join (pair (2*t + 8) (6*t + 13) (by omega)) ?_ ?_
    ) ?_ ?_
  all_goals
    simp only [ends, steps, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    intros
    omega


/-! 在前 2k+1 个位置保留小置换的中心化标签，其余位置使用相同的配对。 -/
def extendBy (k l : ℕ) (q : ℤ → ℤ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ 2*k then f i + (l-k) else ((l : ℤ) + q i - i).toNat

lemma extendSeed {k l : ℕ} (hk : 1 ≤ k) (hl : k ≤ l) (s : Seed k)
    (t : Tail k l) : Seed l := by
  obtain ⟨q, hq, hqi, hdi⟩ := t
  have mem (x : ℕ) (a : 2*k < x) (b : x ≤ 2*l) :
      (x : ℤ) ∈ Set.Icc (2*(k : ℤ)+1) (2*(l : ℤ)) := by
    rw [Set.mem_Icc]
    omega
  have bounds (x : ℕ) (a : 2*k < x) (b : x ≤ 2*l) :
      2*(k : ℤ)+1 ≤ q x ∧ q x ≤ 2*(l : ℤ) ∧
      ((k : ℤ)+1 ≤ q x - x ∨ q x - x ≤ -(k : ℤ)-1) ∧
      -(l : ℤ) ≤ q x - x ∧ q x - x ≤ (l : ℤ) := by
    have h := hq x (mem x a b)
    simp only [Set.mem_Icc] at h
    rcases le_total 0 (q x - x) with u|u
    · rw [abs_of_nonneg u] at h
      omega
    · rw [abs_of_nonpos u] at h
      omega
  have good (f : ℕ → ℕ) (hf : Good k f) : Good l (extendBy k l q f) := by
    unfold Good extendBy
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      split
      · next h => have := hf.1 i h; omega
      · next h => have := bounds i (by omega) hi; omega
    · intro i hi j hj e
      split_ifs at e with a b c
      · exact hf.2.1 i a j b (by omega)
      · have := hf.1 i a
        have := bounds j (by omega) hj
        omega
      · have := hf.1 j c
        have := bounds i (by omega) hi
        omega
      · have := bounds i (by omega) hi
        have := bounds j (by omega) hj
        have eq := hdi (mem i (by omega) hi) (mem j (by omega) hj)
        dsimp only at eq
        omega
    · intro i hi j hj e
      split_ifs at e with a b c
      · exact hf.2.2 i a j b (by omega)
      · have := hf.1 i a
        have := bounds j (by omega) hj
        omega
      · have := hf.1 j c
        have := bounds i (by omega) hi
        omega
      · have := bounds i (by omega) hi
        have := bounds j (by omega) hj
        have eq := hqi (mem i (by omega) hi) (mem j (by omega) hj)
        omega
  obtain ⟨f,g,r,hf,hg,hr⟩ := s
  let R (i : ℕ) := if i ≤ 2*k then r i else i
  refine ⟨_, _, R, good f hf, good g hg, ?_⟩
  intro i hi
  by_cases h : i ≤ 2*k
  · have a := hr i h
    have b := hr (r i) a.1
    simp only [R, extendBy, if_pos h, if_pos a.1, if_pos b.1, a.2.1, a.2.2]
    exact ⟨by omega, by trivial, by trivial⟩
  · simp only [R, if_neg h, extendBy, flipFirst, if_neg (show i ≠ 0 by omega),
      if_neg (show i ≠ 1 by omega)]
    exact ⟨hi, by trivial, by trivial⟩

lemma allSeeds (l : ℕ) (hl : 3 ≤ l) : Seed l := by
  by_cases small : l ≤ 13
  · interval_cases l
    · exact seed3
    · exact seed4
    · exact seed5
    · exact seed6
    · exact seed7
    · exact seed8
    · exact seed9
    · exact seed10
    · exact seed11
    · exact seed12
    · exact seed13
  let t := (l-2)/4
  have ht : 3 ≤ t := by unfold t; omega
  have h : l = 4*t+2 ∨ l = 4*t+3 ∨ l = 4*t+4 ∨ l = 4*t+5 := by
    unfold t
    omega
  rcases h with h|h|h|h <;> rw [h]
  · exact extendSeed (by decide) (by omega) seed3 (tail2 t ht)
  · exact extendSeed (by decide) (by omega) seed3 (tail3 t ht)
  · exact extendSeed (by decide) (by omega) seed4 (tail4 t ht)
  · exact extendSeed (by decide) (by omega) seed4 (tail5 t ht)

end AdditiveGeneration

theorem OMA.solution : type_of% @OMA.S_mo_211276_c2.main := by
  intro l hl
  exact AdditiveGeneration.generate l hl (AdditiveGeneration.allSeeds l hl)
