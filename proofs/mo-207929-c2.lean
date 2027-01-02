import OMAStatements.S_mo_207929_c2

open Finset OMA.S_mo_207929_c2

namespace AP
variable {G : Type} [AddCommGroup G] [DecidableEq G]

/- 固定公差 d，记两项和三项都在 S 中的起点数为 E 和 T。
把只有前两项在 S 中的起点平移 d，得到 2E − |S| ≤ T ≤ E。 -/
def edges (S : Finset G) (d : G) := S.filter fun x => x + d ∈ S
def runs (S : Finset G) (d : G) := S.filter fun x => x + d ∈ S ∧ x + d + d ∈ S

lemma row (S : Finset G) (d : G) :
    (runs S d).card ≤ (edges S d).card ∧
    2 * (edges S d).card ≤ S.card + (runs S d).card := by
  have h₁ : edges S d ⊆ S := filter_subset _ _
  have h₂ : runs S d ⊆ edges S d := by
    intro x hx
    simp only [runs, edges, mem_filter] at *
    exact ⟨hx.1, hx.2.1⟩
  have h : (edges S d \ runs S d).card ≤ (S \ edges S d).card := by
    apply card_le_card_of_injOn (fun x => x + d)
    · intro x hx
      simp only [mem_coe, mem_sdiff, runs, edges, mem_filter] at *
      exact ⟨hx.1.2, fun h => hx.2 ⟨hx.1.1, hx.1.2, h.2⟩⟩
    · exact (add_left_injective d).injOn
  rw [card_sdiff_of_subset h₂, card_sdiff_of_subset h₁] at h
  have := card_le_card h₁
  have := card_le_card h₂
  omega

lemma edge_sum (S : Finset G) (d : G) :
    ((edges S d).card : ℝ) = ∑ x ∈ S, ∑ y ∈ S, if x + d = y then (1 : ℝ) else 0 := by
  simp only [sum_ite_eq, edges, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

variable [Fintype G]

lemma fullEdges (S : Finset G) :
    ∑ d : G, ((edges S d).card : ℝ) = (S.card : ℝ)^2 := by
  simp_rw [edge_sum]
  rw [sum_comm]
  have h (x : G) : ∑ d : G, ∑ y ∈ S, (if x + d = y then (1 : ℝ) else 0) = S.card := by
    rw [sum_comm]
    simp [show ∀ d y : G, x + d = y ↔ d = y - x from
      fun d y => by rw [add_comm, eq_sub_iff_add_eq]]
  simp only [h, sum_const, nsmul_eq_mul, sq]

omit [Fintype G] in
lemma bounds (S D : Finset G) (hs : S.Nonempty) (hd : D.Nonempty) :
    density S D ≤ (∑ d ∈ D, ((edges S d).card : ℝ)) / (S.card * (D.card : ℝ)) ∧
    2 * ((∑ d ∈ D, ((edges S d).card : ℝ)) / (S.card * (D.card : ℝ))) - 1 ≤ density S D ∧
    0 ≤ density S D := by
  have sm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have dm : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hd
  have pos : 0 < (S.card : ℝ) * D.card := by positivity
  change (∑ d ∈ D, ((runs S d).card : ℝ)) / _ ≤ _ ∧ _
  refine ⟨div_le_div_of_nonneg_right (sum_le_sum (fun d _ => ?_)) pos.le, ?_, ?_⟩
  · exact_mod_cast (row S d).1
  · have h := sum_le_sum (s := D) (f := fun d => 2 * ((edges S d).card : ℝ))
        (g := fun d => (S.card : ℝ) + (runs S d).card)
        (fun d _ => by exact_mod_cast (row S d).2)
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h
    unfold density
    rw [← mul_div_assoc, div_sub_one pos.ne', div_le_div_iff_of_pos_right pos]
    unfold runs at h
    linarith
  · unfold density
    positivity

lemma fullBounds (S : Finset G) (hs : S.Nonempty) :
    density S univ ≤ (S.card : ℝ) / Fintype.card G ∧
    2 * ((S.card : ℝ) / Fintype.card G) - 1 ≤ density S univ := by
  have h := bounds S univ hs univ_nonempty
  have sm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  rw [fullEdges, card_univ, sq, mul_div_mul_left _ _ sm.ne'] at h
  exact ⟨h.1, h.2.1⟩

lemma denseEdges (S D : Finset G) :
    (D.card : ℝ) * (2 * S.card - (Fintype.card G : ℝ)) ≤
      ∑ d ∈ D, ((edges S d).card : ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro d _
  have h : (S \ edges S d).card ≤ (univ \ S).card := by
    apply card_le_card_of_injOn (fun x => x + d)
    · intro x hx
      simp only [mem_coe, mem_sdiff, edges, mem_filter, mem_univ, true_and] at *
      exact fun hx' => hx.2 ⟨hx.1, hx'⟩
    · exact (add_left_injective d).injOn
  rw [card_sdiff_of_subset (show edges S d ⊆ S from filter_subset _ _),
    card_sdiff_of_subset (subset_univ S), card_univ] at h
  have := card_le_univ S
  rw [sub_le_iff_le_add]
  exact_mod_cast (show 2 * S.card ≤ (edges S d).card + Fintype.card G by omega)

/- 取系数盒在群中的像。每个沿 d 方向离开盒像的点，其后方有 K 个连续的点
（含自身）留在盒像中。这些区间两两不交，无须假设系数表示唯一。 -/
omit [Fintype G] in
lemma boundary (S : Finset G) (d : G) (K : ℕ)
    (back : ∀ x ∈ S, x + d ∉ S → ∀ i : ℕ, i < K → x - i • d ∈ S) :
    (K : ℝ) * ((S.card : ℝ) - (edges S d).card) ≤ S.card := by
  let B := S \ edges S d
  have spec {x : G} (hx : x ∈ B) : x ∈ S ∧ x + d ∉ S := by
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    exact ⟨hx, fun h => hn (mem_filter.mpr ⟨hx, h⟩)⟩
  have order {i j : ℕ} {x y : G} (hx : x ∈ B) (hy : y ∈ B) (hj : j < K)
      (he : x - i • d = y - j • d) : j ≤ i := by
    by_contra! lt
    have eq : x + d = y - (j - i - 1) • d := by
      have hm : j • d = (j - i - 1) • d + i • d + d := by
        rw [← add_smul, ← succ_nsmul]
        congr 1
        omega
      rw [hm] at he
      rw [← sub_add_cancel x (i • d), he]
      abel
    apply (spec hx).2
    rw [eq]
    exact back y (spec hy).1 (spec hy).2 _ (by omega)
  have h : ((range K) ×ˢ B).card ≤ S.card := by
    apply card_le_card_of_injOn (fun p => p.2 - p.1 • d)
    · rintro ⟨i,x⟩ hp
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      exact back x (spec hx).1 (spec hx).2 i (mem_range.mp hi)
    · rintro ⟨i,x⟩ hp ⟨j,y⟩ hq he
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      obtain ⟨hj,hy⟩ := mem_product.mp hq
      have e := le_antisymm (order hy hx (mem_range.mp hi) he.symm)
        (order hx hy (mem_range.mp hj) he)
      change i = j at e
      subst j
      exact Prod.ext rfl (sub_left_injective he)
  have sub : edges S d ⊆ S := filter_subset _ _
  unfold B at h
  rw [card_product, card_range, card_sdiff_of_subset sub] at h
  have h' : (K : ℝ) * ↑(S.card - (edges S d).card) ≤ S.card := by exact_mod_cast h
  rwa [Nat.cast_sub (card_le_card sub)] at h'

omit [Fintype G] in
lemma box (D : Finset G) (K : ℕ) (hk : 0 < K) :
    ∃ S : Finset G, S.Nonempty ∧ S.card ≤ K ^ D.card ∧
      ∀ d ∈ D, (K : ℝ) * ((S.card : ℝ) - (edges S d).card) ≤ S.card := by
  let v (f : D → Fin K) := ∑ a : D, (f a).val • a.val
  let S := univ.image v
  refine ⟨S, ⟨v (fun _ => ⟨0,hk⟩), mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩,
    card_image_le.trans (by simp), ?_⟩
  intro d hd
  apply boundary
  intro x hx hout i hi
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  let b : D := ⟨d,hd⟩
  let r := ∑ a ∈ univ.erase b, (f a).val • a.val
  have hv : v f = (f b).val • d + r := (add_sum_erase _ _ (mem_univ b)).symm
  have line (j : ℕ) (hj : j < K) : j • d + r ∈ S := by
    refine mem_image.mpr ⟨Function.update f b ⟨j,hj⟩, mem_univ _, ?_⟩
    unfold v
    rw [← add_sum_erase _ _ (mem_univ b), Function.update_self]
    congr 1
    apply sum_congr rfl
    intro a ha
    rw [Function.update_of_ne (mem_erase.mp ha).1]
  have top : K ≤ (f b).val + 1 := by
    by_contra! h
    apply hout
    rw [hv, add_right_comm, ← succ_nsmul]
    exact line _ h
  rw [hv, sub_eq_iff_eq_add.mpr
    (show (f b).val • d + r = ((f b).val - i) • d + r + i • d by
      rw [add_right_comm, ← add_smul, Nat.sub_add_cancel (by omega)])]
  exact line _ (by omega)

/- 盒像上的受限密度至少为 1 − 2/K，完整密度至多为盒像占全群的比例。
选择 K 使 K(1 − ε) > 3，便有 |G| ≤ K · |S| ≤ K^(|D|+1)。 -/
lemma lower (ε : ℝ) (he : 0 < ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H],
      Odd (Fintype.card H) → ∀ D : Finset H, Approximates ε D →
        c * Real.log (Fintype.card H) ≤ (D.card : ℝ) := by
  obtain ⟨K,hk⟩ := exists_nat_gt (3 / (1 - ε))
  have hk' := (div_lt_iff₀ (by linarith : 0 < 1 - ε)).mp hk
  have k1 : (1 : ℝ) < K := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have kp : (0 : ℝ) < K := by linarith
  have lp := Real.log_pos k1
  refine ⟨1 / (2 * Real.log K), by positivity, ?_⟩
  intro H _ _ _ _ D h
  obtain ⟨S,hs,sc,bd⟩ := box D K (by exact_mod_cast kp)
  have sm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have dm : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr h.1
  have nm : (0 : ℝ) < Fintype.card H := by positivity
  have q := sum_le_sum bd
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at q
  have qe : 1 - 1 / (K : ℝ) ≤
      (∑ d ∈ D, ((edges S d).card : ℝ)) / (S.card * (D.card : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith
  have t := (bounds S D hs h.1).2.1
  have u := (fullBounds S hs).1
  have w := (abs_le.mp (h.2 S)).1
  have key : 1 / (K : ℝ) ≤ (S.card : ℝ) / Fintype.card H := by
    have hk'' : 3 / (K : ℝ) < 1 - ε := (div_lt_iff₀ kp).mpr (by linarith)
    rw [show 3 / (K : ℝ) = 3 * (1 / (K : ℝ)) by ring] at hk''
    linarith
  have size : (Fintype.card H : ℝ) ≤ (K : ℝ) ^ (D.card + 1) := by
    rw [pow_succ]
    have bound : (S.card : ℝ) ≤ (K : ℝ) ^ D.card := by exact_mod_cast sc
    exact le_trans (by simpa using (div_le_div_iff₀ kp nm).mp key :
      (Fintype.card H : ℝ) ≤ S.card * (K : ℝ)) (mul_le_mul_of_nonneg_right bound kp.le)
  have l := Real.log_le_log nm size
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at l
  have d1 : (1 : ℝ) ≤ D.card := by exact_mod_cast card_pos.mpr h.1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

abbrev V (n : ℕ) := Fin n → ZMod 3
variable {n : ℕ}

/- 在三元向量空间上，用 w(u) = 2 cos(2πu/3) 的整数值计算。
乘积公式和平方和公式只需检查模 3 的九种输入。 -/
def k (u : ZMod 3) : ℤ := if u = 0 then 2 else -1
def w (u : ZMod 3) : ℝ := k u

lemma wval (u : ZMod 3) : w u = if u = 0 then 2 else -1 := by
  by_cases h : u = 0 <;> simp [w,k,h]

lemma wmul (u v : ZMod 3) : w u * w v = w (u + v) + w (u - v) := by
  have h : ∀ u v : ZMod 3, k u * k v = k (u + v) + k (u - v) := by decide
  unfold w
  exact_mod_cast h u v

lemma wgram (u v : ZMod 3) : 3 * w (u - v) =
    w u * w v + w (u + 1) * w (v + 1) + w (u - 1) * w (v - 1) := by
  have h : ∀ u v : ZMod 3, 3 * k (u - v) =
    k u * k v + k (u + 1) * k (v + 1) + k (u - 1) * k (v - 1) := by decide
  unfold w
  exact_mod_cast h u v

lemma orth (a : V n) :
    ∑ x : V n, w (a ⬝ᵥ x) = if a = 0 then 2 * (Fintype.card (V n) : ℝ) else 0 := by
  split_ifs with ha
  · simp [ha, wval, mul_comm]
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let b : V n := Pi.single i 1
  have hb : w (a ⬝ᵥ b) = -1 := by simp [b,dotProduct_single,wval,hi]
  have plus : ∑ x : V n, w (a ⬝ᵥ x + a ⬝ᵥ b) = ∑ x : V n, w (a ⬝ᵥ x) :=
    Fintype.sum_equiv (Equiv.addRight b) _ _ (fun x => by simp [dotProduct_add])
  have minus : ∑ x : V n, w (a ⬝ᵥ x - a ⬝ᵥ b) = ∑ x : V n, w (a ⬝ᵥ x) :=
    Fintype.sum_equiv (Equiv.addRight (-b)) _ _ (fun x => by
      simp only [Equiv.coe_addRight, ← sub_eq_add_neg, dotProduct_sub])
  have h := sum_congr (s₁ := (univ : Finset (V n))) rfl
    (fun x _ => wmul (a ⬝ᵥ x) (a ⬝ᵥ b))
  rw [← sum_mul, hb, sum_add_distrib, plus, minus] at h
  linarith

/- 每个频率上的权重非负。正交关系给出权重总和及其平移后的求和公式。 -/
def power (S : Finset (V n)) (a : V n) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, w (a ⬝ᵥ (x - y))

lemma power_pos (S : Finset (V n)) (a : V n) : 0 ≤ power S a := by
  have id : 3 * power S a =
      (∑ x ∈ S, w (a ⬝ᵥ x))^2 + (∑ x ∈ S, w (a ⬝ᵥ x + 1))^2 +
      (∑ x ∈ S, w (a ⬝ᵥ x - 1))^2 := by
    simp only [sq, sum_mul_sum]
    simp only [power, mul_sum, dotProduct_sub, wgram, sum_add_distrib]
  linarith [sq_nonneg (∑ x ∈ S, w (a ⬝ᵥ x)), sq_nonneg (∑ x ∈ S, w (a ⬝ᵥ x + 1)),
    sq_nonneg (∑ x ∈ S, w (a ⬝ᵥ x - 1))]

lemma reindex (S : Finset (V n)) (f : V n → V n → V n → ℝ) :
    ∑ a, ∑ x ∈ S, ∑ y ∈ S, f a x y = ∑ x ∈ S, ∑ y ∈ S, ∑ a, f a x y := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma orth' (b : V n) :
    ∑ a : V n, w (a ⬝ᵥ b) = if b = 0 then 2 * (Fintype.card (V n) : ℝ) else 0 := by
  simpa only [dotProduct_comm b] using orth b

lemma total (S : Finset (V n)) :
    ∑ a, power S a = 2 * (Fintype.card (V n) : ℝ) * S.card := by
  unfold power
  rw [reindex]
  simp only [orth', sub_eq_zero, sum_ite_eq, sum_congr rfl
    (show ∀ x ∈ S, (if x ∈ S then 2 * (Fintype.card (V n) : ℝ) else 0) =
      2 * (Fintype.card (V n) : ℝ) from fun x hx => if_pos hx),
    sum_const,nsmul_eq_mul,mul_comm]

lemma shifted (S : Finset (V n)) (d : V n) :
    ∑ a, power S a * w (a ⬝ᵥ d) = 4 * (Fintype.card (V n) : ℝ) * (edges S d).card := by
  unfold power
  simp only [sum_mul, wmul, ← dotProduct_add, ← dotProduct_sub]
  rw [reindex]
  have ep (x y : V n) : x - y + d = 0 ↔ x + d = y := by
    rw [← sub_eq_zero (a := x + d) (b := y), show x - y + d = x + d - y by abel]
  have em (x y : V n) : x - y - d = 0 ↔ y + d = x := by
    rw [sub_sub, sub_eq_zero, eq_comm]
  simp only [sum_add_distrib, orth', ep, em]
  rw [sum_comm (s := S) (t := S) (f := fun x y =>
    if y + d = x then 2 * (Fintype.card (V n) : ℝ) else 0)]
  rw [edge_sum]
  simp only [mul_sum, mul_ite, mul_one, mul_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split <;> ring

/- 对非零 a，按 a 与 D 中多少个公差正交赋予指数权重。
加入新公差 d 后，只有与 d 正交的那些权重翻倍。 -/
def hits (D : Finset (V n)) (a : V n) : ℕ :=
  (D.filter fun d => a ⬝ᵥ d = 0).card

lemma coef (D : Finset (V n)) (a : V n) :
    ∑ d ∈ D, w (a ⬝ᵥ d) = 3 * (hits D a : ℝ) - D.card := by
  have h (u : ZMod 3) : w u = (if u = 0 then (3 : ℝ) else 0) - 1 := by
    rw [wval]
    split <;> norm_num
  simp only [h, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, one_mul, hits, mul_comm]

def cost (D : Finset (V n)) : ℝ :=
  ∑ a ∈ univ.erase (0 : V n), (2 : ℝ) ^ hits D a

def inc (D : Finset (V n)) (d : V n) : ℝ :=
  ∑ a ∈ univ.erase (0 : V n), if a ⬝ᵥ d = 0 then (2 : ℝ) ^ hits D a else 0

lemma cost_step (D : Finset (V n)) (d : V n) (hd : d ∉ D) :
    cost (insert d D) = cost D + inc D d := by
  unfold cost inc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold hits
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hd]), pow_succ]
    ring
  · simp

lemma inc_sum (D : Finset (V n)) :
    ∑ d, inc D d = (Fintype.card (V n) : ℝ) / 3 * cost D := by
  unfold inc cost
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro a ha
  have h := orth a
  rw [coef, card_univ, if_neg (mem_erase.mp ha).1] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact congrArg (fun t : ℝ => t * 2 ^ hits D a)
    (show (hits univ a : ℝ) = (Fintype.card (V n) : ℝ) / 3 by linarith)

/- 只要已选公差不超过全群的三分之一，剩余公差中就有一个
使总权重至多增长一半。逐次选择保证公差互异。 -/
lemma choose_set (n m : ℕ) (hm : 3 * m ≤ Fintype.card (V n)) :
    ∃ D : Finset (V n), D.card = m ∧
      cost D ≤ (Fintype.card (V n) : ℝ) * (3/2 : ℝ)^m := by
  induction m with
  | zero =>
    refine ⟨∅, card_empty, ?_⟩
    simp only [cost, hits, filter_empty, card_empty, pow_zero, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_univ _
  | succ m ih =>
    obtain ⟨D,hD,hc⟩ := ih (by omega)
    have hc0 : 0 ≤ cost D := by unfold cost; positivity
    have ht : (univ \ D).card + D.card = Fintype.card (V n) := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_add_cancel (card_le_univ _)]
    have hn : (univ \ D).Nonempty := card_pos.mp (by omega)
    have hx : ∃ d ∈ univ \ D, inc D d ≤ cost D / 2 := by
      by_contra! hh
      have lt := sum_lt_sum_of_nonempty hn hh
      rw [sum_const, nsmul_eq_mul] at lt
      have le : ∑ d ∈ univ \ D, inc D d ≤ ∑ d, inc D d := by
        apply sum_le_univ_sum_of_nonneg
        intro d
        unfold inc
        apply sum_nonneg
        intro a _
        split <;> positivity
      rw [inc_sum] at le
      have hsize : 2 * (Fintype.card (V n) : ℝ) ≤ 3 * (univ \ D).card := by
        exact_mod_cast (show 2 * Fintype.card (V n) ≤ 3 * (univ \ D).card by omega)
      nlinarith [mul_le_mul_of_nonneg_right hsize hc0]
    obtain ⟨d,hd,hi⟩ := hx
    have hnot := (mem_sdiff.mp hd).2
    refine ⟨insert d D, by rw [card_insert_of_notMem hnot, hD], ?_⟩
    rw [cost_step D d hnot, pow_succ]
    linarith

lemma cardV (n : ℕ) : Fintype.card (V n) = 3^n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma sparse (n : ℕ) (hn : 10 ≤ n) :
    ∃ D : Finset (V n), D.card = 24*n ∧
      ∀ a : V n, a ≠ 0 → ∑ d ∈ D, w (a ⬝ᵥ d) ≤ (D.card : ℝ) := by
  have size : 3 * (24*n) ≤ Fintype.card (V n) := by
    rw [cardV]
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  obtain ⟨D,hd,hc⟩ := choose_set n (24*n) size
  have upper : cost D ≤ (2 : ℝ)^(16*n) := by
    apply hc.trans
    rw [cardV, Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine ⟨D,hd,?_⟩
  intro a ha
  have lb : (2 : ℝ)^hits D a ≤ cost D :=
    single_le_sum (f := fun b => (2 : ℝ)^hits D b) (fun _ _ => by positivity)
      (mem_erase.mpr ⟨ha,mem_univ a⟩)
  have z : hits D a ≤ 16*n := by
    by_contra! h
    exact (not_lt.mpr (lb.trans upper)) (pow_lt_pow_right₀ (by norm_num) h)
  rw [coef,hd]
  have z' : (hits D a : ℝ) ≤ 16*n := by exact_mod_cast z
  push_cast
  linarith

/- 分离零频率，用其余频率的统一上界估计两项都在 S 中的比例。 -/
lemma mixing (S D : Finset (V n))
    (hd : ∀ a : V n, a ≠ 0 → ∑ d ∈ D, w (a ⬝ᵥ d) ≤ (D.card : ℝ)) :
    2 * (Fintype.card (V n) : ℝ) * (∑ d ∈ D, ((edges S d).card : ℝ)) ≤
      D.card * ((Fintype.card (V n) : ℝ) * S.card + (S.card : ℝ)^2) := by
  let t (a : V n) := ∑ d ∈ D, w (a ⬝ᵥ d)
  have ev : ∑ a, power S a * t a =
      4 * (Fintype.card (V n) : ℝ) * (∑ d ∈ D, ((edges S d).card : ℝ)) := by
    unfold t
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun d _ => shifted S d)
  have z : power S 0 = 2 * (S.card : ℝ)^2 := by
    simp [power,wval]
    ring
  have z' : t 0 = 2 * (D.card : ℝ) := by simp [t,wval,mul_comm]
  have h : ∑ a ∈ univ.erase (0 : V n), power S a * t a ≤
      ∑ a ∈ univ.erase (0 : V n), power S a * (D.card : ℝ) :=
    sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
      (hd a (mem_erase.mp ha).1) (power_pos S a))
  rw [← sum_mul, sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),
    ev, total, z, z'] at h
  linarith

/- 设 δ = |S|/|G|。受限密度至多为 (1+δ)/2，完整密度至少为 max(0, 2δ−1)。
反向误差只需在 δ > 3/4 时另估，此时每个平移都与 S 有很大的交集。 -/
lemma approx (D : Finset (V n)) (hd : D.Nonempty)
    (spec : ∀ a : V n, a ≠ 0 → ∑ d ∈ D, w (a ⬝ᵥ d) ≤ (D.card : ℝ))
    (ε : ℝ) (he : 3/4 ≤ ε) : Approximates ε D := by
  refine ⟨hd, fun S => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [density]
    linarith
  have sm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have dm : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hd
  have nm : (0 : ℝ) < Fintype.card (V n) := by positivity
  obtain ⟨ha,hb,hc⟩ := bounds S D hs hd
  obtain ⟨hu,hl⟩ := fullBounds S hs
  let δ := (S.card : ℝ) / Fintype.card (V n)
  have up : density S D ≤ (1 + δ) / 2 := by
    apply ha.trans
    unfold δ
    field_simp
    linarith only [mixing S D spec]
  have h0 := (bounds S univ hs univ_nonempty).2.2
  apply abs_le.mpr
  constructor
  · unfold δ at up
    linarith only [hl,h0,up,he]
  · by_cases small : δ ≤ 3/4
    · unfold δ at small
      linarith only [hu,small,he,hc]
    have large : 3 * (Fintype.card (V n) : ℝ) ≤ 4 * S.card := by
      unfold δ at small
      push Not at small
      field_simp at small
      linarith
    have lo : 2/3 ≤ (∑ d ∈ D, ((edges S d).card : ℝ)) / (S.card * (D.card : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans _ (denseEdges S D)
      nlinarith only [mul_le_mul_of_nonneg_left large dm.le]
    have le : (S.card : ℝ) / Fintype.card (V n) ≤ 1 := by
      rw [div_le_one nm]
      exact_mod_cast card_le_univ S
    linarith only [hu,le,hb,lo,he]

end AP

theorem OMA.solution : type_of% @OMA.S_mo_207929_c2.main := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨AP.lower, 24 / Real.log 3, by positivity, ?_⟩
  intro ε he _ N
  let n := N + 10
  have hn : 10 ≤ n := by omega
  obtain ⟨D,hd,h⟩ := AP.sparse n hn
  have nd : D.Nonempty := card_pos.mp (by omega)
  refine ⟨n, ?_, ?_, D, AP.approx D nd h ε he, ?_⟩
  · rw [AP.cardV]
    exact lt_of_le_of_lt (show N ≤ n by omega)
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n))
  · rw [AP.cardV]
    exact (by decide : Odd (3 : ℕ)).pow
  · rw [hd, AP.cardV, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    exact le_of_eq (by field_simp)
