import OMAStatements.S_mo_143882_c2

namespace HalfCycleBound

open OMA.S_mo_143882_c2 Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v w : Fin n}

def Ready (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∉ S ∧ ∃ u ∈ S, G.Adj v u

def Fresh (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u

lemma mem_moves : w ∈ moves G S v ↔ G.Adj v w ∧ w ∉ S := by
  simp only [moves, mem_sdiff, SimpleGraph.mem_neighborFinset]

lemma after_move (hw : w ∈ moves G S v) : Ready G (insert v S) w := by
  obtain ⟨ha, hn⟩ := mem_moves.mp hw
  exact ⟨by simp [ha.ne.symm, hn], v, mem_insert_self .., ha.symm⟩

lemma count_step (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) (m : ℕ) :
    (paths G S v (m + 1)).card =
      ∑ w ∈ moves G S v, (paths G (insert v S) w m).card := by
  rw [paths, card_biUnion]
  · refine sum_congr rfl fun w _ => card_image_of_injective _ ?_
    intro l t h
    exact (List.cons.inj h).2
  · intro x _ y _ hne
    apply disjoint_left.mpr
    intro l hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, he⟩ := mem_image.mp hy
    exact hne (List.cons.inj he).1.symm

variable (reg : ∀ x, (G.neighborFinset x).card = 3)
include reg

lemma choices_le (hv : Ready G S v) : (moves G S v).card ≤ 2 := by
  obtain ⟨u, hu, ha⟩ := hv.2
  have h := card_sdiff_add_card_inter (G.neighborFinset v) S
  rw [reg] at h
  have hp : 0 < (G.neighborFinset v ∩ S).card :=
    card_pos.mpr ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr ha, hu⟩⟩
  unfold moves
  omega

lemma child_fresh (hv : v ∉ S) (hw : w ∈ moves G S v)
    (h : (moves G (insert v S) w).card = 2) : Fresh G S w := by
  obtain ⟨ha, hn⟩ := mem_moves.mp hw
  refine ⟨hn, fun u hu hau => ?_⟩
  have hi := card_sdiff_add_card_inter (G.neighborFinset w) (insert v S)
  unfold moves at h
  rw [h, reg] at hi
  have hs : ({v, u} : Finset _) ⊆ G.neighborFinset w ∩ insert v S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.symm, mem_insert_self ..⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hau, mem_insert_of_mem hu⟩
  have hc := card_le_card hs
  rw [card_pair (show v ≠ u from fun e => hv (e.symm ▸ hu))] at hc
  omega

lemma binary_bound (hv : Ready G S v) (m : ℕ) : (paths G S v m).card ≤ 2 ^ m := by
  induction m generalizing S v with
  | zero => simp [paths]
  | succ m ih =>
    rw [count_step]
    calc
      _ ≤ ∑ _ ∈ moves G S v, 2 ^ m := sum_le_sum fun _ hw => ih (after_move hw)
      _ = (moves G S v).card * 2 ^ m := by simp
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_right _ (choices_le reg hv)
      _ = _ := by rw [pow_succ, mul_comm]

lemma full_step (hv : Ready G S v) (m : ℕ)
    (h : (paths G S v (m + 1)).card = 2 ^ (m + 1)) :
    (moves G S v).card = 2 ∧
      ∀ w ∈ moves G S v, (paths G (insert v S) w m).card = 2 ^ m := by
  have hb : ∀ w ∈ moves G S v, (paths G (insert v S) w m).card ≤ 2 ^ m :=
    fun w hw => binary_bound reg (after_move hw) m
  rw [count_step, pow_succ, mul_comm] at h
  have he : (moves G S v).card = 2 := by
    have hle := sum_le_sum hb
    rw [h, sum_const, smul_eq_mul] at hle
    exact le_antisymm (choices_le reg hv) (le_of_mul_le_mul_right hle (by positivity))
  refine ⟨he, fun w hw => le_antisymm (hb w hw) (le_of_not_gt fun hlt => ?_)⟩
  have hf := sum_lt_sum hb ⟨w, hw, hlt⟩
  rw [h, sum_const, smul_eq_mul, he] at hf
  exact lt_irrefl _ hf

omit reg in
lemma split_count (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
    (m d : ℕ) (B : ℝ)
    (h : ∀ T : Finset (Fin n), S ⊆ T → ∀ u, Ready G T u → ((paths G T u m).card : ℝ) ≤ B)
    (hv : Ready G S v) :
    ((paths G S v (m + d)).card : ℝ) ≤ (paths G S v d).card * B := by
  induction d generalizing S v with
  | zero => simpa [paths] using h S (Subset.refl _) v hv
  | succ d ih =>
    rw [← Nat.add_assoc, count_step, count_step, Nat.cast_sum, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun w hw => ih _ w ?_ (after_move hw)
    exact fun T hT => h T (Subset.trans (subset_insert _ _) hT)


omit reg

/- 用有序对记录有向边。 -/
noncomputable def fan (X : Finset (Fin n)) (N : Fin n → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  X.biUnion fun x => (N x).image (Prod.mk x)

lemma mem_fan {X : Finset (Fin n)} {N : Fin n → Finset (Fin n)} {x y : Fin n} :
    (x, y) ∈ fan X N ↔ x ∈ X ∧ y ∈ N x := by
  simp [fan]

lemma card_fan (X : Finset (Fin n)) (N : Fin n → Finset (Fin n)) :
    (fan X N).card = ∑ x ∈ X, (N x).card := by
  rw [fan, card_biUnion]
  · refine sum_congr rfl fun x _ => card_image_of_injective _ ?_
    exact fun a b hab => (Prod.mk.inj hab).2
  · intro x _ y _ hne
    apply disjoint_left.mpr
    intro p hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, he⟩ := mem_image.mp hy
    exact hne (Prod.mk.inj he).1.symm

/-- 势函数所计的有向边。两个端点均不在已访问集合及其邻域内。 -/
noncomputable def arcs (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  (fan univ (fun x => G.neighborFinset x)).filter fun p => Fresh G S p.1 ∧ Fresh G S p.2

lemma mem_arcs {x y : Fin n} :
    (x, y) ∈ arcs G S ↔ G.Adj x y ∧ Fresh G S x ∧ Fresh G S y := by
  simp only [arcs, mem_filter, mem_fan, mem_univ, true_and, SimpleGraph.mem_neighborFinset]

lemma arcs_anti {T : Finset (Fin n)} (h : S ⊆ T) :
    arcs G T ⊆ arcs G S := by
  have hf : ∀ x, Fresh G T x → Fresh G S x :=
    fun _ hx => ⟨fun he => hx.1 (h he), fun u hu => hx.2 u (h hu)⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨ha, hx, hy⟩ := mem_arcs.mp hp
  exact mem_arcs.mpr ⟨ha, hf x hx, hf y hy⟩

include reg

lemma arcs_le (S : Finset (Fin n)) : (arcs G S).card ≤ n * 3 := by
  unfold arcs
  apply le_trans (card_filter_le _ _)
  rw [card_fan]
  simp [reg]

/-- 三步的八种走法全部实现时，第二步的四条有向边及其反向边
在更新已访问集合后全部消失。即便不同分支抵达同一顶点，也可按起点区分。 -/
lemma spend (hv : Ready G S v) (h : (paths G S v 3).card = 2 ^ 3) :
    (arcs G (insert v S)).card + 8 ≤ (arcs G S).card := by
  obtain ⟨h₁, h₂⟩ := full_step reg hv 2 h
  have hchild := fun x (hx : x ∈ moves G S v) =>
    full_step reg (after_move hx) 1 (h₂ x hx)
  let D := fan (moves G S v) (moves G (insert v S))
  have hc : D.card = 4 := by
    unfold D
    rw [card_fan]
    calc
      _ = ∑ _ ∈ moves G S v, 2 := sum_congr rfl fun x hx => (hchild x hx).1
      _ = 4 := by simp [h₁]
  have hd : ∀ x y, (x,y) ∈ D →
      (x,y) ∈ arcs G S ∧ G.Adj x v ∧ ¬ G.Adj y v := by
    intro x y hp
    obtain ⟨hx, hy⟩ := mem_fan.mp hp
    have fx := child_fresh reg hv.1 hx (hchild x hx).1
    have fy := child_fresh reg (after_move hx).1 hy
      (full_step reg (after_move hy) 0 ((hchild x hx).2 y hy)).1
    have fy' : Fresh G S y :=
      ⟨fun he => fy.1 (mem_insert_of_mem he), fun u hu => fy.2 u (mem_insert_of_mem hu)⟩
    exact ⟨mem_arcs.mpr ⟨(mem_moves.mp hy).1, fx, fy'⟩,
      (mem_moves.mp hx).1.symm, fy.2 v (mem_insert_self ..)⟩
  have hr : Disjoint D (D.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hp hq
    obtain ⟨⟨a,b⟩, hab, he⟩ := mem_image.mp hq
    change (b,a) = (x,y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hd a b hab).2.2 (hd b a hp).2.1
  have hs : D ∪ D.image Prod.swap ⊆ arcs G S \ arcs G (insert v S) := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨x,y⟩ := p
      obtain ⟨ha, hx, _⟩ := hd x y hp
      exact mem_sdiff.mpr ⟨ha, fun he =>
        (mem_arcs.mp he).2.1.2 v (mem_insert_self ..) hx⟩
    · obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hp
      obtain ⟨ha, hx, _⟩ := hd x y hxy
      obtain ⟨he, fx, fy⟩ := mem_arcs.mp ha
      change (y,x) ∈ _
      exact mem_sdiff.mpr ⟨mem_arcs.mpr ⟨he.symm, fy, fx⟩,
        fun h' => (mem_arcs.mp h').2.2.2 v (mem_insert_self ..) hx⟩
  have hh := card_le_card hs
  rw [card_union_of_disjoint hr, card_image_of_injective _ Prod.swap_injective, hc,
    card_sdiff_of_subset (arcs_anti (subset_insert v S))] at hh
  omega


/- 每一步的因子为 a，每条仍可用的有向边的因子为 b。
系数 6/5 用来处理不足三步的尾段。 -/
private noncomputable def a : ℝ := 383 / 200
private noncomputable def b : ℝ := 2011 / 2000

omit reg in
private lemma weighted_step {r s m : ℕ} (h : r + 8 ≤ s) :
    2 * (6 / 5 * a ^ m * b ^ r) ≤ 6 / 5 * a ^ (m + 1) * b ^ s := by
  have ha : 0 < a := by norm_num [a]
  have hb : 1 ≤ b := by norm_num [b]
  have hb' : 0 < b := by linarith
  calc
    _ ≤ (a * b ^ 8) * (6 / 5 * a ^ m * b ^ r) :=
      mul_le_mul_of_nonneg_right (by norm_num [a, b]) (by positivity)
    _ = 6 / 5 * a ^ (m + 1) * b ^ (r + 8) := by rw [pow_succ, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb h) (by positivity)

omit reg in
private lemma weighted_three (r m : ℕ) :
    7 * (6 / 5 * a ^ m * b ^ r) ≤ 6 / 5 * a ^ (m + 3) * b ^ r := by
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  calc
    _ ≤ a ^ 3 * (6 / 5 * a ^ m * b ^ r) :=
      mul_le_mul_of_nonneg_right (by norm_num [a]) (by positivity)
    _ = _ := by rw [pow_add]; ring

private lemma path_bound (hv : Ready G S v) (m : ℕ) :
    ((paths G S v m).card : ℝ) ≤ 6 / 5 * a ^ m * b ^ (arcs G S).card := by
  have ha : 0 < a := by norm_num [a]
  have hb : 1 ≤ b := by norm_num [b]
  have hb' : 0 < b := by linarith
  induction m using Nat.strong_induction_on generalizing S v with
  | h m ih =>
    by_cases hm : m < 3
    · calc
        _ ≤ (2 : ℝ) ^ m := by exact_mod_cast binary_bound reg hv m
        _ ≤ 6 / 5 * a ^ m := by interval_cases m <;> norm_num [a]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 3 := ⟨m - 3, by omega⟩
    by_cases hf : (paths G S v 3).card = 2 ^ 3
    · rw [count_step, Nat.cast_sum]
      apply le_trans _ (weighted_step (m := t + 2) (spend reg hv hf))
      calc
        _ ≤ ∑ _ ∈ moves G S v, 6 / 5 * a ^ (t + 2) * b ^ (arcs G (insert v S)).card :=
          sum_le_sum fun _ hw => ih (t + 2) (by omega) (after_move hw)
        _ = _ := by rw [sum_const, nsmul_eq_mul, (full_step reg hv 2 hf).1]; norm_num
    · have hc : (paths G S v 3).card ≤ 7 := by
        have := binary_bound reg hv 3
        omega
      let B := 6 / 5 * a ^ t * b ^ (arcs G S).card
      have hB : ∀ T : Finset (Fin n), S ⊆ T → ∀ u, Ready G T u →
          ((paths G T u t).card : ℝ) ≤ B := by
        intro T hT u hu
        exact (ih t (by omega) hu).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hb (card_le_card (arcs_anti hT))) (by positivity))
      calc
        _ ≤ ((paths G S v 3).card : ℝ) * B := split_count G S v t 3 B hB hv
        _ ≤ 7 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold B; positivity)
        _ ≤ _ := weighted_three _ _

omit reg in
/-- 第一步至多有三种选择。其后用三正则图的 6k 条有向边控制初始势函数。 -/
lemma rooted_bound {k : ℕ} {H : SimpleGraph (Fin (2 * k))}
    (hH : ∀ x, (H.neighborFinset x).card = 3) (hk : 3 ≤ k) (x : Fin (2 * k)) :
    ((paths H ∅ x (k - 1)).card : ℝ) ≤ (99 / 50 : ℝ) ^ k := by
  have ha : 0 < a := by norm_num [a]
  have hb : 1 ≤ b := by norm_num [b]
  have hb' : 0 < b := by linarith
  have hfirst : (moves H ∅ x).card = 3 := by simp [moves, hH]
  have hE : (arcs H (insert x ∅)).card ≤ 6 * k := by
    have := arcs_le hH (insert x ∅)
    omega
  rw [show k - 1 = k - 2 + 1 by omega, count_step, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ moves H ∅ x, 6 / 5 * a ^ (k - 2) * b ^ (6 * k) := by
      apply sum_le_sum
      intro w hw
      exact (path_bound hH (after_move hw) (k - 2)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hE) (by positivity))
    _ = 3 * (6 / 5 * a ^ (k - 2) * b ^ (6 * k)) := by
      rw [sum_const, nsmul_eq_mul, hfirst, Nat.cast_ofNat]
    _ = (3 * (6 / 5)) * (a ^ (k - 2) * b ^ (6 * k)) := by ring
    _ ≤ a ^ 2 * (a ^ (k - 2) * b ^ (6 * k)) :=
      mul_le_mul_of_nonneg_right (by norm_num [a]) (by positivity)
    _ = (a * b ^ 6) ^ k := by
      rw [← mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega, pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num [a, b]) _

end HalfCycleBound

open OMA.S_mo_143882_c2 HalfCycleBound Finset

theorem OMA.solution : type_of% @OMA.S_mo_143882_c2.main := by
  classical
  intro k G reg
  by_cases hk : k < 3
  · rw [halfCycles, if_pos hk, Nat.cast_zero]
    positivity
  let c (x : Fin (2 * k)) := ((paths G ∅ x (k - 1)).filter fun l =>
    ∃ w, l.getLast? = some w ∧ G.Adj w x).card
  have hsum : (↑(∑ x, c x) : ℝ) ≤ (2 * (k : ℝ)) * (99 / 50 : ℝ) ^ k := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin (2 * k), (99 / 50 : ℝ) ^ k := by
        refine sum_le_sum fun x _ => le_trans ?_ (rooted_bound reg (le_of_not_gt hk) x)
        exact Nat.cast_le.mpr (card_filter_le _ _)
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  rw [halfCycles, if_neg hk]
  change (↑((∑ x, c x) / (2 * k)) : ℝ) ≤ _
  have hk' : 0 < k := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (k : ℝ) by positivity)
  apply le_trans _ hsum
  rw [mul_comm]
  exact_mod_cast Nat.div_mul_le_self (∑ x, c x) (2 * k)
