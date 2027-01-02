import OMAStatements.S_mo_348907_c2

open OMA.S_mo_348907_c2 Finset
namespace Narayana

/- 转弯坐标的循环引理。将两组坐标同时平移 i 后，B 与 A 的坐标和之差
增加 i 加上 n 的整数倍。该差取得最小值时恰好满足路径的前缀条件。 -/
section Cut
variable {n k : ℕ} [NeZero n]

def shift (i : Fin n) (s : Layer n k) : Layer n k :=
  ⟨s.val.map (Equiv.addRight i).toEmbedding, by simp [s.property]⟩

def rot (i : Fin n) (p : Raw n k) : Raw n k := (shift i p.1, shift i p.2)

lemma shift_add (i j : Fin n) (s : Layer n k) :
    shift j (shift i s) = shift (i+j) s := by
  apply Subtype.ext
  simp only [shift, map_map]
  congr 1
  ext x : 1
  change x + i + j = x + (i+j)
  rw [add_assoc]

lemma rot_add (i j : Fin n) (p : Raw n k) : rot j (rot i p) = rot (i+j) p := by
  simp only [rot, shift_add]

lemma rot_zero (p : Raw n k) : rot 0 p = p := by
  have e : (Equiv.addRight (0 : Fin n)).toEmbedding = Function.Embedding.refl _ := by
    ext x : 1
    exact add_zero x
  apply Prod.ext <;> apply Subtype.ext <;> simp only [rot, shift, e, map_refl]

def mass (s : Layer n k) : ℤ := ∑ x ∈ s.val, (x.val : ℤ)

def pre (i : Fin n) (s : Layer n k) : ℕ := (s.val.filter fun x => x.val < n-i.val).card

lemma mass_shift (i : Fin n) (s : Layer n k) :
    mass (shift i s) = mass s + (k : ℤ) * (i.val - (n : ℤ)) + (pre i s : ℤ) * n := by
  unfold mass shift pre
  rw [sum_map]
  have aux (x : Fin n) :
      (((Equiv.addRight i).toEmbedding x).val : ℤ) =
      x.val + ((i.val : ℤ) - n) + (if x.val < n-i.val then (1:ℤ) else 0) * n := by
    change ((x+i).val : ℤ) = _
    rw [Fin.val_add_eq_ite]
    split_ifs <;> simp only [zero_mul, one_mul] <;> omega
  simp_rw [aux]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul,
    s.property]

def score (p : Raw n k) : ℤ := mass p.2 - mass p.1

lemma delta (i : Fin n) (p : Raw n k) :
    score (rot i p) - score p =
    i.val + (n : ℤ) * ((pre i p.2 : ℤ) - pre i p.1 - 1) := by
  simp only [score, rot, mass_shift, Nat.cast_add, Nat.cast_one]
  ring

def good (p : Raw n k) := ∀ i : Fin n, pre i p.1 < pre i p.2

lemma good_min (p : Raw n k) (h : ∀ i, score p ≤ score (rot i p)) : good p := by
  intro i
  by_contra! hle
  have hneg : (pre i p.2 : ℤ) - pre i p.1 - 1 ≤ -1 := by omega
  have H := mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg (α := ℤ) n)
  have := delta i p
  have := h i
  omega

lemma cut_unique (p : Raw n k) (i j : Fin n) (hi : good (rot i p)) (hj : good (rot j p)) :
    i = j := by
  have le (a b : Fin n) (ha : good (rot a p)) :
      ((b-a).val : ℤ) ≤ score (rot b p) - score (rot a p) := by
    have he := delta (b-a) (rot a p)
    rw [rot_add, add_sub_cancel] at he
    rw [he]
    have := ha (b-a)
    exact le_add_of_nonneg_right (mul_nonneg (by omega) (by omega))
  have h₁ := le i j hi
  have h₂ := le j i hj
  exact sub_eq_zero.mp (show i - j = 0 from Fin.ext (by simp only [Fin.val_zero]; omega))

lemma has_cut (p : Raw n k) : ∃ i, good (rot i p) := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ (fun i => score (rot i p)) univ_nonempty
  refine ⟨i, good_min _ (fun j => ?_)⟩
  rw [rot_add]
  exact hi _ (mem_univ _)

noncomputable def cut (p : Raw n k) : Fin n := (has_cut p).choose

lemma cut_good (p : Raw n k) : good (rot (cut p) p) := (has_cut p).choose_spec

noncomputable def splitCut (n k : ℕ) [NeZero n] : Raw n k ≃ OMA.S_mo_348907_c2.Path n k × Fin n where
  toFun p := (⟨rot (cut p) p, cut_good p⟩, cut p)
  invFun q := rot (-q.2) q.1.val
  left_inv p := by simp only [rot_add, add_neg_cancel, rot_zero]
  right_inv := by
    rintro ⟨q,i⟩
    have hi : rot i (rot (-i) q.val) = q.val := by rw [rot_add, neg_add_cancel, rot_zero]
    have h := cut_unique (rot (-i) q.val) _ i (cut_good _) (by rw [hi]; exact q.property)
    apply Prod.ext
    · apply Subtype.ext
      change rot (cut _) _ = _
      rw [h, hi]
    · exact h

end Cut

/- 均匀抽样保持任意自然数值函数的平均值。下式消去分母，便于处理有限和。 -/
section Fair
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def Fair (f : A → B) : Prop :=
  ∀ u : B → ℕ, (∑ x, u (f x)) * Fintype.card B = (∑ y, u y) * Fintype.card A

lemma fair_equiv (e : A ≃ B) : Fair e := by
  intro u
  rw [e.sum_comp, Fintype.card_congr e]

lemma fair_fst : Fair (@Prod.fst A B) := by
  intro u
  simp [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.mul_sum]
  ring

lemma fair_snd : Fair (@Prod.snd A B) := by
  intro u
  simp [Fintype.sum_prod_type, Fintype.card_prod]
  ring

lemma Fair.comp {f : A → B} {g : B → C} [Nonempty B] (hg : Fair g) (hf : Fair f) :
    Fair (fun x => g (f x)) := by
  intro u
  apply Nat.mul_right_cancel (Fintype.card_pos (α := B))
  calc
    _ = ((∑ x, u (g (f x))) * Fintype.card B) * Fintype.card C := by ring
    _ = ((∑ y, u (g y)) * Fintype.card A) * Fintype.card C := by rw [hf (fun y => u (g y))]
    _ = ((∑ y, u (g y)) * Fintype.card C) * Fintype.card A := by ring
    _ = _ := by rw [hg u]; ring

lemma Fair.prod {f : A → B} {g : C → D} (hf : Fair f) (hg : Fair g) :
    Fair (fun p : A × C => (f p.1, g p.2)) := by
  intro u
  simp only [Fintype.sum_prod_type, Fintype.card_prod]
  calc
    _ = (∑ x, (∑ y, u (f x, g y)) * Fintype.card D) * Fintype.card B := by
      rw [← sum_mul]; ring
    _ = (∑ x, (∑ z, u (f x, z)) * Fintype.card C) * Fintype.card B := by
      exact congrArg (· * Fintype.card B) (sum_congr rfl fun x _ => hg (fun z => u (f x, z)))
    _ = ((∑ x, ∑ z, u (f x, z)) * Fintype.card B) * Fintype.card C := by
      rw [← sum_mul]; ring
    _ = _ := by rw [hf (fun b => ∑ z, u (b,z))]; ring

lemma fair_fibers (f : A → B)
    (symm : ∀ b c : B, ∃ e : A ≃ A, ∀ x, f x = b ↔ f (e x) = c) :
    Fair f := by
  classical
  let M (b : B) := ∑ x : A, if f x = b then 1 else 0
  have he (b c : B) : M b = M c := by
    obtain ⟨e,h⟩ := symm b c
    exact Fintype.sum_equiv e _ _ (fun x => by simp only [h x])
  have hs (b : B) : M b * Fintype.card B = Fintype.card A := by
    calc
      _ = ∑ c : B, M b := by simp [mul_comm]
      _ = ∑ c : B, M c := sum_congr rfl (fun c _ => he b c)
      _ = _ := by unfold M; rw [sum_comm]; simp
  intro u
  calc
    _ = (∑ x, ∑ b, u b * (if f x = b then 1 else 0)) * Fintype.card B := by simp
    _ = (∑ b, u b * M b) * Fintype.card B := by rw [sum_comm]; simp only [M, mul_sum]
    _ = _ := by simp only [sum_mul, mul_assoc, hs]

end Fair

section Samplers

abbrev Walk := OMA.S_mo_348907_c2.Path
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Seeds (n : ℕ) := Perm n × Perm n

variable {n k : ℕ}

def pick (h : k ≤ n) (σ : Perm n) : Layer n k :=
  ⟨initial σ k, by rw [initial, card_map, Fin.card_filter_val_lt, min_eq_right h]⟩

lemma fair_pick (h : k ≤ n) : Fair (pick h) := by
  apply fair_fibers
  intro b c
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq b.val c.val (b.property.trans c.property.symm)
  refine ⟨Equiv.mulLeft π, fun σ => ?_⟩
  have aux : (pick h ((Equiv.mulLeft π) σ)).val =
      (pick h σ).val.map π.toEmbedding := by
    simp only [pick, initial, map_map]
    rfl
  rw [Subtype.ext_iff, Subtype.ext_iff, aux, ← hπ, (map_injective π.toEmbedding).eq_iff]

def draw (h : k < n) (p : Seeds n) : Raw n k := (pick h.le p.1, pick h p.2)

lemma fair_draw (h : k < n) : Fair (draw h) :=
  (fair_pick h.le).prod (fair_pick h)

abbrev Marked (n k : ℕ) (M : Type) := Raw n k × M

noncomputable def normalize [NeZero n] {M : Type} (p : Marked n k M) : Walk n k × M :=
  ((splitCut n k p.1).1, p.2)

lemma reads_draw [NeZero n] (h : k < n) (p : Seeds n) :
    Reads p.1 p.2 (splitCut n k (draw h p)).1 :=
  ⟨cut (draw h p), rfl, rfl⟩

lemma sum_normalize [NeZero n] {M : Type} [Fintype M] (u : Walk n k × M → ℕ) :
    (∑ p : Marked n k M, u (normalize p)) = (∑ a, u a) * n := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type u]
  have he := (splitCut n k).sum_comp (fun q => ∑ z, u (q.1, z))
  unfold normalize
  rw [he, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul, mul_comm n]

lemma card_marked (n k : ℕ) (M : Type) [Fintype M] :
    Fintype.card (Marked n k M) = (n.choose k * n.choose (k+1)) * Fintype.card M := by
  simp only [Marked, Raw, Layer, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin]

def shrink (p : Seeds (n+1)) : Seeds n :=
  ((Equiv.Perm.decomposeFin p.1).2, (Equiv.Perm.decomposeFin p.2).2)

lemma fair_shrink (n : ℕ) : Fair (@shrink n) := by
  have h : Fair (fun σ : Perm (n+1) => (Equiv.Perm.decomposeFin σ).2) :=
    fair_snd.comp (fair_equiv Equiv.Perm.decomposeFin)
  exact h.prod h

/-- 在同一有限样本空间上比较两个均匀抽样得到的函数值。 -/
lemma transport {A B W : Type} [Fintype A] [Fintype B] [Fintype W] [Nonempty W]
    {f : W → A} {g : W → B} (hf : Fair f) (hg : Fair g)
    (u : A → ℕ) (v : B → ℕ) (h : ∀ w, u (f w) ≤ v (g w)) :
    (∑ x, u x) * Fintype.card B ≤ (∑ y, v y) * Fintype.card A := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := W))
  calc
    _ = (∑ x, u x) * Fintype.card W * Fintype.card B := by ring
    _ = (∑ w, u (f w)) * Fintype.card A * Fintype.card B := by rw [hf u]
    _ ≤ (∑ w, v (g w)) * Fintype.card A * Fintype.card B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_le_sum fun w _ => h w))
    _ = (∑ w, v (g w)) * Fintype.card B * Fintype.card A := by ring
    _ = _ := by rw [hg v]; ring

abbrev Block (m k : ℕ) (h : Fin 3) := Walk m (k - h.val) × Marks m k h.val

abbrev LMark (m : ℕ) := Layer (m+2) 2
abbrev Big (m k : ℕ) := Marked (m+1) k (LMark m)
abbrev Small (m k : ℕ) (h : Fin 3) := Marked m (k-h.val) (Marks m k h.val)

/- 对同一对排列，分别读取长、短两个初始段并选择合法的循环切点。
两边的标记独立选择。以下估计只使用未切开的坐标集合的大小。 -/
lemma compare_block {m : ℕ} [NeZero m] (hk : k ≤ m) (h : Fin 3)
    (u : Left m k → ℕ) (v : Right m k → ℕ) :
    let x := (∑ a, u a) * ((m+1) * Fintype.card (Small m k h))
    let y := (∑ b : Block m k h, v ⟨h,b⟩) * (m * Fintype.card (Big m k))
    ((∀ a b, Linked a b → u a ≤ v b) → x ≤ y) ∧
    ((∀ a b, Linked a b → v b ≤ u a) → y ≤ x) := by
  classical
  dsimp only
  by_cases hb : Nonempty (Small m k h)
  · obtain ⟨p,z⟩ := hb.some
    have hj : k - h.val < m := by
      have hh := p.2.property
      have hi := card_le_univ p.2.val
      rw [Fintype.card_fin] at hi
      omega
    let L := LMark m
    let R := Marks m k h.val
    let : Nonempty L := ⟨pick (show 2 ≤ m+2 by omega) 1⟩
    let : Nonempty R := ⟨z⟩
    have h₁ := (fair_draw (Nat.lt_succ_of_le hk)).prod (fair_fst (A := L) (B := R))
    have h₂ := ((fair_draw hj).comp (fair_shrink m)).prod (fair_snd (A := L) (B := R))
    have link (w : Seeds (m+1) × L × R) :
        Linked (normalize (draw (Nat.lt_succ_of_le hk) w.1, w.2.1))
          ⟨h, normalize (draw hj (shrink w.1), w.2.2)⟩ :=
      ⟨w.1.1, w.1.2, reads_draw _ w.1, reads_draw _ (shrink w.1)⟩
    rw [← mul_assoc, ← mul_assoc (∑ b : Block m k h, v ⟨h,b⟩),
      ← sum_normalize u, ← sum_normalize (fun b => v ⟨h,b⟩)]
    constructor
    · intro huv
      exact transport h₁ h₂ _ _ (fun w => huv _ _ (link w))
    · intro hvu
      exact transport h₂ h₁ _ _ (fun w => hvu _ _ (link w))
  · have : IsEmpty (Small m k h) := not_nonempty_iff.mp hb
    have : IsEmpty (Block m k h) := ⟨fun b => hb ⟨b.1.val,b.2⟩⟩
    have he : (∑ b : Block m k h, v ⟨h,b⟩) = 0 :=
      sum_eq_zero fun b _ => isEmptyElim b
    rw [he, Fintype.card_eq_zero (α := Small m k h), mul_zero, mul_zero, zero_mul]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

end Samplers

/- 三个分支的整数权重之和只与 m 有关。用它们合并各分支的比较不等式，
就能对整个二分图的任意顶点子集验证 Hall 条件。 -/
section Degrees

def degree (m : ℕ) := m * (m+1)^2 * (m+2)

def mult (m k : ℕ) (h : Fin 3) :=
  match h.val with
  | 0 => (m+k+2) * (m+k+1) * (m+1-k) * (m-k)
  | 1 => 2 * (m-k+1) * (m+k+1) * k * (k+1)
  | _ => k * (k-1) * k * (k+1)

lemma total_mult {m k : ℕ} (hk : k ≤ m) : ∑ h, mult m k h = degree m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Fin.sum_univ_three, mult, Fin.val_zero, Fin.val_one, Fin.val_two, degree,
    Nat.add_sub_cancel_left, Nat.add_assoc k t 1]
  cases k with
  | zero => simp; ring
  | succ k =>
    rw [Nat.succ_sub_one]
    ring

lemma two_choose (t : ℕ) : 2 * t.choose 2 = t * (t-1) := by
  rw [mul_comm, Nat.choose_succ_right_eq t 1, Nat.choose_one_right]

lemma cross (m j : ℕ) :
    (m+1) * m.choose j * (m-j) = (m+1).choose (j+2) * (j+2) * (j+1) := by
  rw [Nat.add_one_mul_choose_eq, mul_right_comm, show m-j = m+1-(j+1) by omega,
      ← Nat.choose_succ_right_eq]

lemma local_mult {m k : ℕ} (hk : k ≤ m) (h : Fin 3) :
    2 * (m+1)^2 * weight m k h.val * (m.choose (k-h.val) * m.choose (k-h.val+1)) =
      mult m k h * ((m+1).choose k * (m+1).choose (k+1)) := by
  fin_cases h
  · change 2 * (m+1)^2 * weight m k 0 * (m.choose k * m.choose (k+1)) =
      (m+k+2) * (m+k+1) * (m+1-k) * (m-k) * _
    simp only [weight, Nat.zero_le, if_true, Nat.choose_zero_right, one_mul, Nat.sub_zero]
    calc
      _ = (2 * (m+k+2).choose 2) * (m.choose k * (m+1)) * (m.choose (k+1) * (m+1)) := by ring
      _ = _ := by
        rw [two_choose, Nat.choose_mul_succ_eq m k, Nat.choose_mul_succ_eq m (k+1),
          show m+k+2-1 = m+k+1 by omega, Nat.add_sub_add_right]
        ring
  · change 2 * (m+1)^2 * weight m k 1 * (m.choose (k-1) * m.choose (k-1+1)) =
      2 * (m-k+1) * (m+k+1) * k * (k+1) * _
    cases k with
    | zero => simp [weight]
    | succ j =>
      simp only [weight, if_pos (show 1 ≤ j+1 by omega), Nat.succ_sub_one, Nat.choose_one_right,
        show m+(j+1)+2-1 = m+(j+1)+1 by omega, show 2 - 1 = 1 by rfl]
      calc
        _ = 2 * (m-(j+1)+1) * (m+(j+1)+1) *
            ((m+1) * m.choose j) * ((m+1) * m.choose (j+1)) := by ring
        _ = _ := by rw [Nat.add_one_mul_choose_eq, Nat.add_one_mul_choose_eq]; ring
  · change 2 * (m+1)^2 * weight m k 2 * (m.choose (k-2) * m.choose (k-2+1)) =
      k * (k-1) * k * (k+1) * _
    match k with
    | 0 => simp [weight]
    | 1 => simp [weight]
    | j+2 =>
      have hw : weight m (j+2) 2 = (m-j).choose 2 := by
        simp only [weight, if_pos (show 2 ≤ j+2 by omega), Nat.sub_self, Nat.choose_zero_right,
          mul_one, show m-(j+2)+2 = m-j by omega]
      rw [hw, Nat.add_sub_cancel]
      calc
        _ = (2 * (m-j).choose 2) * ((m+1) * m.choose j) * ((m+1) * m.choose (j+1)) := by ring
        _ = ((m+1) * m.choose j * (m-j)) * ((m+1) * m.choose (j+1) * (m-(j+1))) := by
          rw [two_choose, Nat.sub_sub]; ring
        _ = _ := by rw [cross, cross, show j+2-1 = j+1 by omega]; ring


lemma card_marks (m k h : ℕ) : Fintype.card (Marks m k h) = weight m k h := by
  simp only [Marks, Layer, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, weight]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (show 0 < h by omega), zero_mul]

lemma card_left (m k : ℕ) :
    Fintype.card (Left m k) = (m+2).choose 2 * N (m+1) k := by
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, mul_comm]
  rfl

lemma card_block (m k : ℕ) (h : Fin 3) :
    Fintype.card (Block m k h) = weight m k h.val * N m (k-h.val) := by
  rw [Fintype.card_prod, card_marks, mul_comm]
  rfl

/-- 清除分母后，两种带标记的原始样本各有相同的总权重。 -/
lemma balance {m k : ℕ} (hk : k ≤ m) (h : Fin 3) :
    ((m+1) * Fintype.card (Small m k h)) * degree m =
      mult m k h * (m * Fintype.card (Big m k)) := by
  rw [card_marked, card_marked, card_marks, Fintype.card_finset_len, Fintype.card_fin]
  apply Nat.mul_left_cancel (show 0 < 2 by decide)
  calc
    _ = (m+2) * (m+1) * m *
        (2 * (m+1)^2 * weight m k h.val * (m.choose (k-h.val) * m.choose (k-h.val+1))) := by
      unfold degree
      ring
    _ = _ := by
      have he : 2 * (m+2).choose 2 = (m+2) * (m+1) := two_choose _
      rw [local_mult hk, ← he]
      ring

end Degrees

section Matching

variable {m k : ℕ} [NeZero m]

lemma pos_degree (m : ℕ) [NeZero m] : 0 < degree m := by
  have := NeZero.pos m
  unfold degree
  positivity

lemma bounds (hk : k ≤ m) (u : Left m k → ℕ) (v : Right m k → ℕ) :
    ((∀ a b, Linked a b → u a ≤ v b) → (∑ a, u a) ≤ ∑ b, v b) ∧
    ((∀ a b, Linked a b → v b ≤ u a) → (∑ b, v b) ≤ ∑ a, u a) := by
  have hp : 0 < m * Fintype.card (Big m k) :=
    Nat.mul_pos (NeZero.pos m) (Fintype.card_pos_iff.mpr
      ⟨draw (Nat.lt_succ_of_le hk) (1,1), pick (show 2 ≤ m+2 by omega) 1⟩)
  let x (h : Fin 3) := (∑ a, u a) * ((m+1) * Fintype.card (Small m k h))
  let y (h : Fin 3) := (∑ b : Block m k h, v ⟨h,b⟩) * (m * Fintype.card (Big m k))
  have hx : (∑ h, x h) * degree m =
      (∑ a, u a) * (degree m * (m * Fintype.card (Big m k))) := by
    unfold x
    rw [← mul_sum, mul_assoc]
    apply congrArg ((∑ a, u a) * ·)
    rw [sum_mul]
    exact (sum_congr rfl (fun h _ => balance hk h)).trans (by rw [← sum_mul, total_mult hk])
  have hy : (∑ h, y h) * degree m =
      (∑ b, v b) * (degree m * (m * Fintype.card (Big m k))) := by
    unfold y
    rw [← sum_mul, Fintype.sum_sigma v, mul_assoc, mul_comm _ (degree m)]
  constructor
  · intro huv
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos_degree m) hp)
    rw [← hx, ← hy]
    exact Nat.mul_le_mul_right _ (sum_le_sum fun h _ => (compare_block hk h u v).1 huv)
  · intro hvu
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos_degree m) hp)
    rw [← hx, ← hy]
    exact Nat.mul_le_mul_right _ (sum_le_sum fun h _ => (compare_block hk h u v).2 hvu)

lemma hall_injection {A B : Type} [Fintype A] [Fintype B] (r : A → B → Prop)
    (estimate : ∀ (u : A → ℕ) (v : B → ℕ), (∀ a b, r a b → u a ≤ v b) →
      (∑ a, u a) ≤ ∑ b, v b) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, r a (f a) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
  intro S
  let T := univ.filter (fun b : B => ∃ a ∈ S, r a b)
  have hs {X : Type} [Fintype X] [DecidableEq X] (s : Finset X) :
      (∑ x, if x ∈ s then 1 else 0) = s.card := by
    rw [← sum_filter]
    simp
  change S.card ≤ T.card
  rw [← hs S, ← hs T]
  apply estimate
  intro a b hab
  by_cases ha : a ∈ S
  · have hb : b ∈ T := mem_filter.mpr ⟨mem_univ _, a, ha, hab⟩
    simp [ha, hb]
  · simp [ha]

/-- 在两个方向分别使用 Hall 定理。有限性使正向匹配覆盖全部顶点。 -/
lemma matching (hk : k ≤ m) :
    ∃ e : Left m k ≃ Right m k, ∀ a, Linked a (e a) := by
  obtain ⟨f, hf, hr⟩ := hall_injection Linked (fun u v => (bounds hk u v).1)
  obtain ⟨g, hg, -⟩ := hall_injection (fun b a => Linked a b)
    (fun v u h => (bounds hk u v).2 (fun a b => h b a))
  have hc := le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective g hg)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩), hr⟩

end Matching
end Narayana

open Narayana

theorem OMA.solution : type_of% @OMA.S_mo_348907_c2.main := by
  intro m k hm hk
  obtain ⟨e, he⟩ := matching hk
  refine ⟨⟨e, he⟩, ?_⟩
  calc
    _ = Fintype.card (Left m k) := (card_left m k).symm
    _ = Fintype.card (Right m k) := Fintype.card_congr e
    _ = _ := by
      rw [Fintype.card_sigma]
      exact sum_congr rfl fun h _ => card_block m k h
