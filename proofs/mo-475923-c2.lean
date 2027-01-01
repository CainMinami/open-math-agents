import OMAStatements.S_mo_475923_c2

open OMA.S_mo_475923_c2 Filter Topology
open scoped ENNReal
namespace Arrival
noncomputable section
variable {n K : ℕ} {x : Pos n}

lemma stop (h : hit K x) (d : ℕ) : tree K d x = 0 := by
  cases d <;> simp [tree, h]

lemma below (h : ¬ hit K x) (d : ℕ) (a : Act n) :
    tree K (d+1) x ≤ charge (tree K d) x a := by
  rw [tree, if_neg h]
  exact Finset.inf'_le _ (Finset.mem_univ a)

lemma best (h : ¬ hit K x) (d : ℕ) :
    ∃ a, tree K (d+1) x = charge (tree K d) x a := by
  rw [tree, if_neg h]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (charge (tree K d) x)
  exact ⟨a, ha⟩

lemma nn (K d : ℕ) (x : Pos n) : 0 ≤ tree K d x := by
  induction d generalizing x with
  | zero => simp [tree]
  | succ d ih =>
    by_cases h : hit K x
    · rw [stop h]
    obtain ⟨a, ha⟩ := best h d
    rw [ha, charge]
    exact add_nonneg zero_le_one (div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num))

lemma mono (K : ℕ) (x : Pos n) : Monotone (fun d => tree K d x) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing x with
  | zero => simpa only [tree] using nn K 1 x
  | succ d ih =>
    by_cases h : hit K x
    · rw [stop h, stop h]
    obtain ⟨a, ha⟩ := best h (d+1)
    rw [ha]
    apply (below h d a).trans
    unfold charge
    exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)) _

/- 将两组人推向相反方向，直到其中一组净前进 s 步。二次势在每步平均减一。 -/
lemma stages (K s m : ℕ) (S : Finset (Fin n)) (hc : 2^m ≤ S.card)
    (x : Pos n) (hx : ∀ i ∈ S, (K:ℤ) ≤ x i + (m:ℤ)*s) (d : ℕ) :
    tree K d x ≤ (m:ℝ)*s^2 := by
  induction m generalizing S x d with
  | zero =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by simpa using hc)
    have h : hit K x := ⟨i, by simpa using hx i hi⟩
    simp [stop h]
  | succ m ih =>
    rw [pow_succ] at hc
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (show 2^m ≤ S.card by omega)
    let B := S \ A
    have hb : 2^m ≤ B.card := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset hA]
      omega
    let a : Act n := fun i => decide (i ∈ A)
    have aux (t : ℕ) (y : Pos n) (z : ℤ) (lo : -(s:ℤ) ≤ z) (hi : z ≤ s)
        (u : ∀ i ∈ A, (K:ℤ) ≤ y i + (m:ℤ)*s + s - z)
        (v : ∀ i ∈ B, (K:ℤ) ≤ y i + (m:ℤ)*s + s + z) :
        tree K t y ≤ (m:ℝ)*s^2 + (s:ℝ)^2 - (z:ℝ)^2 := by
      induction t generalizing y z
      all_goals
        by_cases hr : z = s
        · subst z
          simpa using ih A hcard.ge y (fun i hi => by specialize u i hi; omega) _
        by_cases hl : z = -(s:ℤ)
        · subst z
          simpa using ih B hb y (fun i hi => by specialize v i hi; omega) _
        have hz : (z:ℝ)^2 ≤ (s:ℝ)^2 := by
          have l : -(s:ℝ) ≤ (z:ℝ) := by exact_mod_cast lo
          have r : (z:ℝ) ≤ (s:ℝ) := by exact_mod_cast hi
          nlinarith
        have hpos : 0 ≤ (m:ℝ)*s^2 + (s:ℝ)^2 - (z:ℝ)^2 := by
          linarith [show (0:ℝ) ≤ (m:ℝ)*s^2 by positivity]
        first | exact (show tree K 0 y = 0 by rfl).le.trans hpos | skip
      rename_i t recStep
      by_cases h : hit K y
      · rw [stop h]; exact hpos
      apply (below h t a).trans
      have rt := recStep (move y a true) (z+1) (by omega) (by omega)
        (fun i hi => by simp [move, a, hi]; specialize u i hi; omega)
        (fun i hi => by
          have hn := (Finset.mem_sdiff.mp hi).2
          simp [move, a, hn]; specialize v i hi; omega)
      have rf := recStep (move y a false) (z-1) (by omega) (by omega)
        (fun i hi => by simp [move, a, hi]; specialize u i hi; omega)
        (fun i hi => by
          have hn := (Finset.mem_sdiff.mp hi).2
          simp [move, a, hn]; specialize v i hi; omega)
      unfold charge
      push_cast at rt rf
      linarith
    have hu (i) (hi : i ∈ S) : (K:ℤ) ≤ x i + (m:ℤ)*s + s := by
      specialize hx i hi
      rw [Nat.cast_succ, add_mul, one_mul] at hx
      omega
    have h0 := aux d x 0 (by omega) (by omega)
      (fun i hi => by simpa using hu i (hA hi))
      (fun i hi => by simpa using hu i (Finset.mem_sdiff.mp hi).1)
    push_cast at h0 ⊢
    linarith

lemma bounded (hn : 2 ≤ n) (K : ℕ) (x : Pos n) :
    BddAbove (Set.range fun d => tree K d x) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let s := (K - Finset.univ.inf' Finset.univ_nonempty x : ℤ).toNat
  refine ⟨((1:ℕ):ℝ)*s^2, ?_⟩
  rintro _ ⟨d, rfl⟩
  apply stages K s 1 Finset.univ (by simpa using hn) x _ d
  intro i hi
  have h := Finset.inf'_le x hi
  dsimp [s]
  omega

lemma posTerm (K : ℕ) (x : Pos n) (d : ℕ) : 0 ≤ term K d x :=
  sub_nonneg.mpr (mono K x (Nat.le_succ d))

lemma series (hn : 2 ≤ n) (K : ℕ) (x : Pos n) :
    HasSum (fun d => term K d x) (time K x) := by
  have h : HasSum (fun d => term K d x) (⨆ d, tree K d x) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (posTerm K x)]
    simp only [term, Finset.sum_range_sub (fun i => tree K i x), show tree K 0 x = 0 from rfl, sub_zero]
    exact tendsto_atTop_ciSup (mono K x) (bounded hn K x)
  exact h.summable.hasSum

lemma lim (hn : 2 ≤ n) (K : ℕ) (x : Pos n) :
    Tendsto (fun d => tree K d x) atTop (𝓝 (time K x)) := by
  have h := (series hn K x).tendsto_sum_nat
  simpa only [term, Finset.sum_range_sub (fun i => tree K i x), show tree K 0 x = 0 from rfl, sub_zero] using h

lemma leTime (hn : 2 ≤ n) (K d : ℕ) (x : Pos n) : tree K d x ≤ time K x :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (lim hn K x)
    ((eventually_ge_atTop d).mono fun _ h => mono K x h)

lemma timeNN (hn : 2 ≤ n) (K : ℕ) (x : Pos n) : 0 ≤ time K x :=
  (nn K 0 x).trans (leTime hn K 0 x)


lemma limQ (hn : 2 ≤ n) (K : ℕ) (x : Pos n) (a : Act n) :
    Tendsto (fun d => charge (tree K d) x a) atTop (𝓝 (charge (time K) x a)) :=
  tendsto_const_nhds.add (((lim hn K (move x a true)).add
    (lim hn K (move x a false))).div_const 2)

lemma limS (hn : 2 ≤ n) (K : ℕ) (x : Pos n) :
    Tendsto (fun d => tree K (d+1) x) atTop (𝓝 (time K x)) :=
  (lim hn K x).comp (tendsto_add_atTop_nat 1)

lemma bell (hn : 2 ≤ n) (h : ¬hit K x) (a : Act n) :
    time K x ≤ charge (time K) x a :=
  le_of_tendsto_of_tendsto (limS hn K x) (limQ hn K x a)
    (Eventually.of_forall fun d => below h d a)

lemma often (K : ℕ) (x : Pos n) : ∃ a, recurring K x a := by
  simp only [recurring, ← frequently_atTop, ← frequently_exists]
  apply Eventually.frequently
  apply Eventually.of_forall
  intro d
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (charge (tree K d) x)
  exact ⟨a, fun b => ha.ge.trans (Finset.inf'_le _ (Finset.mem_univ b))⟩

lemma optimalMove (hn : 2 ≤ n) (h : ¬hit K x) {a : Act n} (ha : recurring K x a) :
    charge (time K) x a ≤ time K x := by
  by_contra! bad
  have ev := (limS hn K x).eventually_lt (limQ hn K x a) bad
  obtain ⟨d, hd⟩ := eventually_atTop.1 ev
  obtain ⟨e, he, he'⟩ := ha d
  obtain ⟨b, hb⟩ := best h e
  exact (hd e he).not_ge ((he' b).trans hb.ge)

lemma test (hn : 2 ≤ n) (K : ℕ) (x : Pos n) (a : Act n) :
    passes K x a ↔ charge (time K) x a ≤ time K x := by
  constructor
  · intro hp
    by_contra! bad
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn bad
    obtain ⟨d, hd⟩ := ((limQ hn K x a).eventually (lt_mem_nhds hq')).exists
    obtain ⟨e, he⟩ := hp d q hd
    exact (not_lt_of_ge (leTime hn K e x)) (hq.trans he)
  · intro ha d q hq
    have hle : charge (tree K d) x a ≤ charge (time K) x a := by
      unfold charge
      gcongr <;> apply leTime hn
    exact ((lim hn K x).eventually (lt_mem_nhds (hq.trans_le (hle.trans ha)))).exists

variable {p : Policy n} {h : Hist n}

def branch (K : ℕ) (p : Policy n) (d : ℕ) (h : Hist n) (x : Pos n) (a : Act n) :=
  1 + (cost K p d ((a,true)::h) (move x a true) +
      cost K p d ((a,false)::h) (move x a false)) / 2

lemma mean (p : Policy n) (h : Hist n) (x : Pos n) (r : ℝ) :
    ∑ a, p.w h x a * r = r := by rw [← Finset.sum_mul, p.total, one_mul]

lemma costEq (hx : ¬ hit K x) (p : Policy n) (d : ℕ) (h : Hist n) :
    cost K p (d+1) h x = ∑ a, p.w h x a * branch K p d h x a := by
  rw [cost, if_neg hx]
  rfl

lemma costLB (K : ℕ) (p : Policy n) (d : ℕ) (h : Hist n) (x : Pos n) :
    tree K d x ≤ cost K p d h x := by
  induction d generalizing h x with
  | zero => simp [tree, cost]
  | succ d ih =>
    by_cases hx : hit K x
    · simp [cost, hx, stop hx]
    rw [costEq hx, ← mean p h x (tree K (d+1) x)]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      ((below hx d a).trans ?_) (p.pos h x a)
    unfold branch charge
    gcongr <;> apply ih

lemma costMono (K : ℕ) (p : Policy n) (h : Hist n) (x : Pos n) :
    Monotone (fun d => cost K p d h x) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing h x with
  | zero => exact (nn K 1 x).trans (costLB K p 1 h x)
  | succ d ih =>
    by_cases hx : hit K x
    · simp [cost, hx]
    rw [costEq hx, costEq hx]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (p.pos h x a)
    unfold branch
    gcongr <;> apply ih

lemma expectedLB (hn : 2 ≤ n) (K : ℕ) (x : Pos n) (p : Policy n) :
    ENNReal.ofReal (time K x) ≤ expected K p x := by
  by_cases hi : expected K p x = ⊤
  · simp [hi]
  rw [ENNReal.ofReal_le_iff_le_toReal hi]
  apply le_of_tendsto (lim hn K x)
  apply Eventually.of_forall
  intro d
  apply (costLB K p d [] x).trans
  rw [← ENNReal.ofReal_le_iff_le_toReal hi]
  exact le_iSup (fun i => ENNReal.ofReal (cost K p i [] x)) d


def tight (K : ℕ) (p : Policy n) (h : Hist n) (x : Pos n) :=
  ∀ d, cost K p d h x ≤ time K x

/- 一个正权重分支的超额代价不超过整个节点相对于有限树的差额。 -/
lemma force (hn : 2 ≤ n) (hx : ¬ hit K x) (ht : tight K p h x)
    {a : Act n} (ha : 0 < p.w h x a) {f : ℕ → ℝ} {r : ℝ}
    (hf : Tendsto f atTop (𝓝 r)) (hb : ∀ᶠ d in atTop, f d ≤ branch K p d h x a) :
    r ≤ time K x := by
  have hh : p.w h x a * (r - time K x) ≤ time K x - time K x := by
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (hf.sub (limS hn K x)))
      (tendsto_const_nhds.sub (limS hn K x))
    filter_upwards [hb] with d hd
    let G (b : Act n) := p.w h x b * (branch K p d h x b - tree K (d+1) x)
    have hg (b : Act n) (_ : b ∈ Finset.univ) : 0 ≤ G b := by
      apply mul_nonneg (p.pos _ _ _)
      apply sub_nonneg.mpr
      apply (below hx d b).trans
      unfold branch charge
      gcongr <;> apply costLB
    calc
      _ ≤ G a := mul_le_mul_of_nonneg_left (sub_le_sub_right hd _) ha.le
      _ ≤ ∑ b, G b := Finset.single_le_sum hg (Finset.mem_univ a)
      _ = cost K p (d+1) h x - tree K (d+1) x := by
        simp only [G, mul_sub, Finset.sum_sub_distrib, mean, costEq hx]
      _ ≤ _ := sub_le_sub (ht (d+1)) le_rfl
  by_contra! bad
  exact (not_lt_of_ge hh) (by rw [sub_self]; exact mul_pos ha (sub_pos.mpr bad))

lemma inheritTight (hn : 2 ≤ n) (hx : ¬hit K x) (ht : tight K p h x)
    {a : Act n} (ha : 0 < p.w h x a) (b : Bool) :
    tight K p ((a,b)::h) (move x a b) := by
  intro d
  have hb := bell hn hx a
  unfold charge at hb
  cases b
  · have ht' := force hn hx ht ha
      ((tendsto_const_nhds (x := (1:ℝ))).add (((lim hn K (move x a true)).add
        (tendsto_const_nhds (x := cost K p d ((a,false)::h) (move x a false)))).div_const 2)
       ) (by
          filter_upwards [eventually_ge_atTop d] with e he
          unfold branch
          exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add
            (costLB K p e _ _) (costMono K p _ _ he)) (by norm_num)) _)
    linarith
  · have ht' := force hn hx ht ha
      ((tendsto_const_nhds (x := (1:ℝ))).add (((tendsto_const_nhds
        (x := cost K p d ((a,true)::h) (move x a true))).add
        (lim hn K (move x a false))).div_const 2)) (by
          filter_upwards [eventually_ge_atTop d] with e he
          unfold branch
          exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add
            (costMono K p _ _ he) (costLB K p e _ _)) (by norm_num)) _)
    linarith

lemma characterize (hn : 2 ≤ n) (K : ℕ) (x : Pos n) (p : Policy n) :
    expected K p x = ENNReal.ofReal (time K x) ↔
      ∀ h y, Reach K p x h y → ¬ hit K y → ∀ a, 0 < p.w h y a → passes K y a := by
  constructor
  · intro he h y hr hy a ha
    have ht : tight K p h y := by
      clear hy ha a
      induction hr with
      | start =>
        intro d
        rw [← ENNReal.ofReal_le_ofReal_iff (timeNN hn K x), ← he]
        exact le_iSup (fun i => ENNReal.ofReal (cost K p i [] x)) d
      | step b _ h1 h2 ih => exact inheritTight hn h1 ih h2 b
    rw [test hn]
    apply force hn hy ht ha (limQ hn K y a)
    apply Eventually.of_forall
    intro d
    unfold charge branch
    gcongr <;> apply costLB
  · intro hp
    apply le_antisymm _ (expectedLB hn K x p)
    have localBound (d : ℕ) (h : Hist n) (y : Pos n) (hr : Reach K p x h y) :
        cost K p d h y ≤ time K y := by
      induction d generalizing h y with
      | zero => exact timeNN hn K y
      | succ d ih =>
        by_cases hy : hit K y
        · rw [cost, if_pos hy]; exact timeNN hn K y
        rw [costEq hy, ← mean p h y (time K y)]
        apply Finset.sum_le_sum
        intro a _
        rcases (p.pos h y a).eq_or_lt with ha | ha
        · simp [← ha]
        apply mul_le_mul_of_nonneg_left _ ha.le
        apply le_trans _ ((test hn K y a).mp (hp h y hr hy a ha))
        unfold branch charge
        exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add
          (ih _ _ (.step true hr hy ha)) (ih _ _ (.step false hr hy ha))) (by norm_num)) _
    exact iSup_le fun d => ENNReal.ofReal_le_ofReal (localBound d [] x .start)

lemma pureOptimal (hn : 2 ≤ n) (K : ℕ) (f : Pos n → Act n)
    (hf : ∀ x, recurring K x (f x)) (x : Pos n) :
    expected K (pureRule f) x = ENNReal.ofReal (time K x) := by
  rw [characterize hn]
  intro h y _ hy a ha
  have eq : a = f y := by
    by_contra ne
    simp [pureRule, ne] at ha
  rw [eq, test hn]
  exact optimalMove hn hy (hf y)


lemma timeStop (hn : 2 ≤ n) (h : hit K x) : time K x = 0 := by
  apply tendsto_nhds_unique (lim hn K x)
  simp only [stop h]
  exact tendsto_const_nhds

lemma pick (hn : 2 ≤ n) (h : ¬ hit K x) : ∃ a, time K x = charge (time K) x a := by
  obtain ⟨a, ha⟩ := often K x
  exact ⟨a, le_antisymm (bell hn h a) (optimalMove hn h ha)⟩

lemma distance (hn : 2 ≤ n) (r : ℕ) (hx : ∀ i, x i + (r:ℤ) ≤ K) :
    (r:ℝ) ≤ time K x := by
  induction r generalizing x with
  | zero => simpa using timeNN hn K x
  | succ r ih =>
    have h : ¬ hit K x := by rintro ⟨i, hi⟩; specialize hx i; omega
    obtain ⟨a, ha⟩ := pick hn h
    have step (b : Bool) : (r:ℝ) ≤ time K (move x a b) := by
      apply ih
      intro i
      specialize hx i
      unfold move
      split <;> omega
    rw [ha, charge, Nat.cast_succ]
    linarith [step true, step false]

def extend (a : Act n) (b : Bool) : Act (n+1) := Fin.lastCases b a

lemma follow {y : Pos (n+1)} (hy : ∀ i : Fin n, y i.castSucc = x i)
    (a : Act n) (b c : Bool) (i : Fin n) :
    move y (extend a b) c i.castSucc = move x a c i := by
  simp [move, extend, hy]

lemma extra (hn : 2 ≤ n) (K : ℕ) (x : Pos n) (y : Pos (n+1))
    (hy : ∀ i : Fin n, y i.castSucc = x i) : time K y ≤ time K x := by
  apply le_of_tendsto_of_tendsto (lim (by omega) K y) (lim hn K x)
  apply Eventually.of_forall
  intro d
  change tree K d y ≤ tree K d x
  induction d generalizing x y with
  | zero => simp [tree]
  | succ d ih =>
    by_cases h : hit K y
    · rw [stop h]; exact nn _ _ _
    have hx : ¬ hit K x := by
      rintro ⟨i, hi⟩
      exact h ⟨i.castSucc, by rwa [hy]⟩
    obtain ⟨a, ha⟩ := best hx d
    rw [ha]
    apply (below h d (extend a true)).trans
    unfold charge
    exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add
      (ih _ _ (follow hy a true true)) (ih _ _ (follow hy a true false))) (by norm_num)) _

/- 若领先者不足以覆盖 r 位串，就让新玩家押注覆盖人数较少的一侧。
在这条路径的末端，原来每个人至少还差两步。 -/
lemma gain (hn : 2 ≤ n) (K r : ℕ) (x : Pos n) (y : Pos (n+1))
    (hy : ∀ i : Fin n, y i.castSucc = x i)
    (last : y (Fin.last n) + (r:ℤ) = K)
    (S : Finset (Fin n)) (small : S.card < 2^r)
    (front : ∀ i, x i + (r:ℤ) ≤ K)
    (back : ∀ i, i ∉ S → x i + (r:ℤ) + 2 ≤ K) :
    time K y + 2 / (2:ℝ)^r ≤ time K x := by
  have hn' : 2 ≤ n+1 := by omega
  induction r generalizing x y S with
  | zero =>
    have hs : S = ∅ := Finset.card_eq_zero.mp (by rw [pow_zero] at small; omega)
    have h : hit K y := ⟨Fin.last n, by omega⟩
    have h2 := distance (K := K) (x := x) hn 2 (fun i => by
      specialize back i (by simp [hs]); omega)
    rw [timeStop hn' h]
    norm_num at h2 ⊢
    exact h2
  | succ r ih =>
    have hx : ¬hit K x := by rintro ⟨i, hi⟩; specialize front i; omega
    have hny : ¬hit K y := by
      rintro ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => omega
      | cast i => rw [hy] at hi; specialize front i; omega
    obtain ⟨a, ha⟩ := pick hn hx
    have splitSmall : ∃ b : Bool, (S.filter fun i => a i = b).card < 2^r := by
      have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun i => a i = true)
      simp only [Bool.not_eq_true] at hsum
      rw [pow_succ] at small
      by_cases h : (S.filter fun i => a i = true).card < 2^r
      · exact ⟨true, h⟩
      · exact ⟨false, by omega⟩
    obtain ⟨b, hb⟩ := splitSmall
    have step := ih (move x a b) (move y (extend a b) b) (follow hy a b b)
      (by simp [move, extend]; omega) _ hb
      (fun i => by specialize front i; unfold move; split <;> omega)
      (fun i hi => by
        simp only [Finset.mem_filter] at hi
        specialize front i
        unfold move
        split
        · next he => specialize back i (fun h => hi ⟨h, he⟩); omega
        · omega)
    have other := extra hn K _ _ (follow hy a b (!b))
    rw [ha, pow_succ]
    have half : 2 / ((2:ℝ)^r * 2) = (2 / (2:ℝ)^r) / 2 := by ring
    rw [half]
    have hh := bell hn' hny (extend a b)
    unfold charge at hh ⊢
    cases b <;> simp only [Bool.not_true, Bool.not_false] at other <;> linarith

lemma upper (hn : 2 ≤ n) (K m s : ℕ) (hc : 2^m ≤ n) (hk : K ≤ m*s) :
    startTime n K ≤ (m:ℝ)*s^2 := by
  apply le_of_tendsto (lim hn K (0 : Pos n))
  apply Eventually.of_forall
  intro d
  apply stages K s m Finset.univ (by simpa using hc) _ _ d
  intro i _
  simp only [Pi.zero_apply, zero_add]
  exact_mod_cast hk

lemma strictGain (hn : 2 ≤ n) (h : n < 2^K) :
    startTime (n+1) K + 2 / (2:ℝ)^K ≤ startTime n K :=
  gain hn K K 0 0 (by simp) (by simp) Finset.univ (by simpa using h)
    (by simp) (by simp)

lemma minimum (hn : 2 ≤ n) (K : ℕ) : (K:ℝ) ≤ startTime n K :=
  distance hn K (by simp)

lemma threshold (hn : 2 ≤ n) (K : ℕ) : startTime n K = (K:ℝ) ↔ 2^K ≤ n := by
  constructor
  · intro he
    by_contra! h
    have h1 := strictGain hn h
    have h2 := minimum (n := n+1) (by omega) K
    linarith [show 0 < 2 / (2:ℝ)^K by positivity]
  · intro h
    apply le_antisymm _ (minimum hn K)
    simpa using upper hn K K 1 h (by simp)


/- 有界上势的比较原理。在无界位置空间，给每步加 ε 的严格余量，
再对全体位置取上确界，避免未经证明的可选停止假设。 -/
lemma compareBound (hn : 2 ≤ n) (K : ℕ) (U : Pos n → ℝ)
    (ub : BddAbove (Set.range U))
    (endU : ∀ y, hit K y → U y ≤ 0)
    (drift : ∀ y a, U y ≤ charge U y a) (x : Pos n) :
    U x ≤ time K x := by
  have approx (ε : ℝ) (he : 0 < ε) : U x ≤ (1+ε)*time K x := by
    let D (y : Pos n) := U y - (1+ε)*time K y
    let M := ⨆ y, D y
    have bd : BddAbove (Set.range D) := by
      obtain ⟨B, hB⟩ := ub
      refine ⟨B, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (sub_le_self _ (mul_nonneg (by linarith) (timeNN hn K y))).trans
        (hB (Set.mem_range_self y))
    have leM (y : Pos n) : D y ≤ M := le_ciSup bd y
    have hM : M ≤ max 0 (M - ε) := by
      apply ciSup_le
      intro y
      by_cases hy : hit K y
      · apply le_max_of_le_left
        simpa [D, timeStop hn hy] using endU y hy
      apply le_max_of_le_right
      obtain ⟨a, ha⟩ := pick hn hy
      have hu := drift y a
      have hl := leM (move y a true)
      have hr := leM (move y a false)
      unfold D at hl hr ⊢
      rw [ha]
      unfold charge at hu ⊢
      linarith
    have h0 : M ≤ 0 := by rcases le_max_iff.mp hM with h|h <;> linarith
    exact sub_nonpos.mp ((leM x).trans h0)
  by_contra! bad
  have ht := timeNN hn K x
  let ε := (U x - time K x) / (time K x + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr bad) (by linarith)
  have eq : ε * (time K x + 1) = U x - time K x := div_mul_cancel₀ _ (by linarith)
  linarith [approx ε he]

open Real in
def mass (t : ℝ) (x : Pos n) := 1 + ∑ i, exp (t * x i)

open Real
lemma massOne (t : ℝ) (x : Pos n) : 1 ≤ mass t x := by
  unfold mass
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (exp_pos _).le)

lemma massPos (t : ℝ) (x : Pos n) : 0 < mass t x := lt_of_lt_of_le zero_lt_one (massOne t x)

lemma twoMass (t : ℝ) (x : Pos n) (a : Act n) :
    mass t (move x a true) + mass t (move x a false) ≤ 2 * (mass t x * cosh t) := by
  have eq (i : Fin n) :
      exp (t * move x a true i) + exp (t * move x a false i) =
        exp (t * x i) * (2 * cosh t) := by
    cases h : a i <;> simp [move, h, mul_add, mul_sub, exp_add, exp_sub, cosh_eq, exp_neg] <;> ring
  unfold mass
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  simp_rw [eq]
  rw [← Finset.sum_mul]
  linarith [Real.one_le_cosh t]

lemma logDrift (t : ℝ) (x : Pos n) (a : Act n) :
    log (mass t (move x a true)) + log (mass t (move x a false)) ≤
      2 * log (mass t x) + t^2 := by
  have hu := massPos t (move x a true)
  have hv := massPos t (move x a false)
  have hz := massPos t x
  have hc : 0 < cosh t := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh t)
  have hmul : mass t (move x a true) * mass t (move x a false) ≤
      mass t x * cosh t * (mass t x * cosh t) := by
    have sq := pow_le_pow_left₀ (add_nonneg hu.le hv.le) (twoMass t x a) 2
    nlinarith only [sq, sq_nonneg (mass t (move x a true) - mass t (move x a false))]
  have hl := Real.log_le_log (mul_pos hu hv) hmul
  have hlog := Real.log_le_log hc (Real.cosh_le_exp_half_sq t)
  rw [Real.log_exp] at hlog
  rw [Real.log_mul hu.ne' hv.ne', Real.log_mul (mul_pos hz hc).ne' (mul_pos hz hc).ne',
    Real.log_mul hz.ne' hc.ne'] at hl
  linarith

lemma expBound (hn : 2 ≤ n) (K : ℕ) (t : ℝ) (ht : 0 < t) (x : Pos n) :
    (t*K - log (mass t x)) / (t^2/2) ≤ time K x := by
  have ht2 : 0 < t^2/2 := by positivity
  apply compareBound hn K (fun y => (t*K - log (mass t y)) / (t^2/2)) _ _ _ x
  · refine ⟨t*K/(t^2/2), ?_⟩
    rintro _ ⟨y, rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.log_nonneg (massOne t y))) ht2.le
  · rintro y ⟨i, hi⟩
    apply div_nonpos_of_nonpos_of_nonneg _ ht2.le
    apply sub_nonpos.mpr
    have hi' : (K:ℝ) ≤ (y i:ℝ) := by exact_mod_cast hi
    calc
      t*K ≤ t*y i := mul_le_mul_of_nonneg_left hi' ht.le
      _ = log (exp (t*y i)) := (Real.log_exp _).symm
      _ ≤ log (mass t y) := by
        apply Real.log_le_log (exp_pos _)
        apply le_add_of_nonneg_of_le (by norm_num)
        exact Finset.single_le_sum (f := fun j => exp (t*y j))
          (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)
  · intro y a
    unfold charge
    rw [← add_div, div_le_iff₀ ht2, add_mul, div_mul_eq_mul_div,
      div_mul_cancel₀ _ ht2.ne']
    linarith [logDrift t y a]

lemma logBound (hn : 2 ≤ n) (hk : 0 < K) :
    (K:ℝ)^2 / (2 * Real.log ((n:ℝ)+1)) ≤ startTime n K := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log ((n:ℝ)+1) := Real.log_pos (by linarith)
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  let t := 2 * Real.log ((n:ℝ)+1) / (K:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have h := expBound hn K t ht (0 : Pos n)
  have h0 : mass t (0 : Pos n) = (n:ℝ)+1 := by simp [mass, add_comm]
  rw [h0] at h
  apply le_trans _ h
  apply le_of_eq
  unfold t
  field_simp
  ring

lemma chooseBound (hn : 2 ≤ n) (K : ℕ) (x : Pos n) (a : Act n) :
    time K x ≤ charge (time K) x a := by
  by_cases h : hit K x
  · rw [timeStop hn h, charge]
    exact add_nonneg zero_le_one
      (div_nonneg (add_nonneg (timeNN hn K _) (timeNN hn K _)) (by norm_num))
  exact bell hn h a

lemma cover (hn : 2 ≤ n) (K r : ℕ) (x : Pos n) (S : Finset (Fin n))
    (hS : 2^r ≤ S.card) (hx : ∀ i ∈ S, (K:ℤ) ≤ x i + r) :
    time K x ≤ (r:ℝ) := by
  apply le_of_tendsto (lim hn K x)
  apply Eventually.of_forall
  intro j
  simpa using stages K 1 r S hS x (by simpa using hx) j

/- 一名全对者还差 d 步。每次预留一批落后两步的玩家，保证若全对者
这次答错，从下一步起一定能在原定时刻后两步内获胜。 -/
lemma reserve (hn : 2 ≤ n) (K d : ℕ) (x : Pos n) (i : Fin n)
    (hi : x i + (d:ℤ) = K) (B : Finset (Fin n))
    (hb : ∀ j ∈ B, x j + (d:ℤ) + 2 = K)
    (hc : 4 * 2^d ≤ B.card + d + 4) :
    time K x ≤ (d:ℝ) + 2 * (1 - 1 / (2:ℝ)^d) := by
  induction d generalizing x B with
  | zero =>
    have h : hit K x := ⟨i, by omega⟩
    simp [timeStop hn h]
  | succ d ih =>
    rw [pow_succ] at hc
    have hd : d < 2^d := Nat.lt_two_pow_self
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq
      (show 4 * 2^d - 1 ≤ B.card by omega)
    have hiA : i ∉ A := by intro h; have hh := hb i (hA h); omega
    let a : Act n := fun j => decide (j ∉ A)
    have htrue := ih (move x a true) (by simp [move, a, hiA]; omega) (B \ A)
      (fun j hj => by
        obtain ⟨hj', hjA⟩ := Finset.mem_sdiff.mp hj
        specialize hb j hj'
        simp [move, a, hjA]; omega)
      (by rw [Finset.card_sdiff_of_subset hA]; omega)
    have hfalse := cover hn K (d+2) (move x a false) (insert i A)
      (by rw [Finset.card_insert_of_notMem hiA, pow_add]; norm_num; omega)
      (fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | h
        · simp [move, a, hiA]; omega
        · specialize hb j (hA h)
          simp [move, a, h]; omega)
    apply (chooseBound hn K x a).trans
    unfold charge
    push_cast at hfalse ⊢
    rw [pow_succ, show 1 / ((2:ℝ)^d * 2) = (1 / (2:ℝ)^d) / 2 by ring]
    linarith

/- 将全对组与错一次组分别平分。下一轮全对人数减半，
而每名全对者所对应的错一次人数恰好增加一。 -/
lemma divideTeams (hn : 2 ≤ n) (K d r q : ℕ) (x : Pos n)
    (F B : Finset (Fin n)) (hf : F.card = 2^r) (hb : q * 2^r ≤ B.card)
    (front : ∀ i ∈ F, x i + (r:ℤ) + d = K)
    (back : ∀ i ∈ B, x i + (r:ℤ) + d + 2 = K)
    (hq : 4 * 2^d ≤ q + r + d + 4) :
    time K x ≤ (r:ℝ) + d + 2 * (1 - 1 / (2:ℝ)^d) := by
  induction r generalizing q x F B with
  | zero =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < F.card by rw [hf]; simp)
    simp only [pow_zero, mul_one] at hb
    simpa using reserve hn K d x i (by simpa using front i hi) B
      (by simpa using back) (by omega)
  | succ r ih =>
    rw [pow_succ] at hf hb
    rw [← mul_assoc] at hb
    obtain ⟨A, ha, ca⟩ := Finset.exists_subset_card_eq (show 2^r ≤ F.card by omega)
    obtain ⟨C, hc, cc⟩ := Finset.exists_subset_card_eq (show q*2^r ≤ B.card by omega)
    have sep (i) (h : i ∈ F) : i ∉ B := by
      intro hi
      specialize front i h
      specialize back i hi
      omega
    let a : Act n := fun i => decide (i ∈ A ∨ i ∈ C)
    have step (b : Bool) (P Q R : Finset (Fin n)) (hp : P ⊆ F) (hq' : Q ⊆ F)
        (hr : R ⊆ B) (cp : P.card = 2^r) (cq : Q.card = 2^r) (cr : q*2^r ≤ R.card)
        (ap : ∀ i ∈ P, a i = b) (aq : ∀ i ∈ Q, a i ≠ b) (ar : ∀ i ∈ R, a i = b) :
        time K (move x a b) ≤ (r:ℝ) + d + 2 * (1 - 1 / (2:ℝ)^d) := by
      apply ih (q+1) (move x a b) P (Q ∪ R) cp
      · rw [Finset.card_union_of_disjoint
          (Finset.disjoint_left.mpr fun i hi hj => sep i (hq' hi) (hr hj)), add_mul, one_mul]
        omega
      · intro i hi
        specialize front i (hp hi)
        rw [move, if_pos (ap i hi)]
        omega
      · intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · specialize front i (hq' hi)
          rw [move, if_neg (aq i hi)]
          omega
        · specialize back i (hr hi)
          rw [move, if_pos (ar i hi)]
          omega
      · omega
    have cf : (F \ A).card = 2^r := by rw [Finset.card_sdiff_of_subset ha]; omega
    have cb : q*2^r ≤ (B \ C).card := by rw [Finset.card_sdiff_of_subset hc]; omega
    have f0 (i) (hi : i ∈ F \ A) : a i = false := by
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
      have h'' : i ∉ C := fun hC => sep i h (hc hC)
      simp [a, h', h'']
    have ht := step true A (F \ A) C ha Finset.sdiff_subset hc ca cf cc.ge
      (fun i hi => by simp [a, hi]) (fun i hi => by simp [f0 i hi]) (fun i hi => by simp [a, hi])
    have hf' := step false (F \ A) A (B \ C) Finset.sdiff_subset ha Finset.sdiff_subset cf ca cb
      f0 (fun i hi => by simp [a, hi]) (fun i hi => by
        obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
        have h'' : i ∉ A := fun hA => sep i (ha hA) h
        simp [a, h', h''])
    apply (chooseBound hn K x a).trans
    rw [charge, Nat.cast_succ]
    linarith


lemma accumulate {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ 2^K) :
    startTime j K + (j:ℝ)*(2 / (2:ℝ)^K) ≤ startTime i K + (i:ℝ)*(2 / (2:ℝ)^K) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | @succ j hij ih =>
    have h := strictGain (n := j) (K := K) (by omega) (by omega)
    specialize ih (by omega)
    rw [Nat.cast_succ]
    linarith

lemma formula (hn : 2 ≤ n) (hk : 0 < K) (r d : ℕ) (he : K = r+d)
    (hd : 4 * 2^d ≤ K+4) (hl : 2^r ≤ n) (hu : n ≤ 2^K) :
    startTime n K = (K:ℝ) + 2 * (1 - (n:ℝ) / (2:ℝ)^K) := by
  have hr : 2 ≤ 2^r := by
    have hd' : d < 2^d := Nat.lt_two_pow_self
    have hr' : r < 2^r := Nat.lt_two_pow_self
    omega
  have top := accumulate hn hu le_rfl
  rw [(threshold (n := 2^K) (by omega) K).mpr le_rfl] at top
  push_cast at top
  have low := accumulate hr hl hu
  push_cast at low
  have h0 : startTime (2^r) K ≤ (K:ℝ) + 2 * (1 - 1 / (2:ℝ)^d) := by
    have h := divideTeams hr K d r 0 0 Finset.univ ∅ (by simp) (by simp)
      (by simp [he]) (by simp) (by omega)
    have he' : (K:ℝ) = (r:ℝ)+d := by exact_mod_cast he
    rw [he']
    exact h
  have eq1 : (2:ℝ)^r * (2 / (2:ℝ)^K) = 2 * (1 / (2:ℝ)^d) := by
    rw [he, pow_add]
    field_simp
  have eq2 : (2:ℝ)^K * (2 / (2:ℝ)^K) = 2 := by field_simp
  rw [eq1] at low
  rw [eq2] at top
  have rearrange : (n:ℝ)*(2 / (2:ℝ)^K) = 2*((n:ℝ)/(2:ℝ)^K) := by ring
  rw [rearrange] at low top
  linarith only [low, top, h0]

end
end Arrival

open Arrival in
theorem OMA.solution : type_of% @OMA.S_mo_475923_c2.main := by
  intro n K hn hk
  exact ⟨fun x => ⟨posTerm K x, series hn K x, often K x, expectedLB hn K x,
    characterize hn K x⟩, pureOptimal hn K, minimum hn K, threshold hn K,
    strictGain hn, formula hn hk, logBound hn hk, upper hn K⟩

