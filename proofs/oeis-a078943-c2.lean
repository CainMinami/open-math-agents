import OMAStatements.S_oeis_a078943_c2

open OMA.S_oeis_a078943_c2
open List

namespace Munn

variable {p q : List ℕ} {x n m : ℕ}

lemma last_at (hp : 0 < p.length) :
    p.getLastD 0 = p[p.length - 1] := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rfl

lemma cut (h : p <+: q) (w : Walk q) : Walk p := by
  refine ⟨w.1.sublist h.sublist, fun i hi => ?_⟩
  rw [h.getElem hi, h.getElem (show i < p.length by omega)]
  exact w.2 i (lt_of_lt_of_le hi h.length_le)

lemma snoc (w : Walk p) (hp : 0 < p.length) (z : ℕ) (hz : z ∉ p)
    (step : z = p.getLastD 0 + p.length ∨ p.getLastD 0 = z + p.length) :
    Walk (p ++ [z]) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨w.1, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    exact fun e => hz ((e.trans hb) ▸ ha)
  intro i hi
  have il : i + 1 < p.length + 1 := by simpa using hi
  rw [List.getElem_append_left (show i < p.length by omega)]
  by_cases h : i + 1 < p.length
  · rw [List.getElem_append_left h]
    exact w.2 i h
  have he : i + 1 = p.length := by omega
  rw [List.getElem_append_right he.ge]
  rw [last_at hp] at step
  have e : p.length - 1 = i := by omega
  simpa [he, e] using step

/-- 从 x 出发，第一步的长度为 n。 -/
def Moves : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | n, x, y :: ys => (y = x + n ∨ x = y + n) ∧ Moves (n + 1) y ys

lemma grow (w : Walk p) (hn : p.length = n) (hx : p.getLastD 0 = x)
    (pos : 0 < n) (r : List ℕ) (steps : Moves n x r) (nd : r.Nodup)
    (fresh : ∀ z ∈ r, z ∉ p) : Walk (p ++ r) := by
  induction r generalizing p n x with
  | nil => simpa using w
  | cons y r ih =>
    rw [Moves] at steps
    rw [List.nodup_cons] at nd
    have w' := snoc w (by omega) y (fresh y (by simp)) (by rw [hx, hn]; exact steps.1)
    rw [← List.singleton_append, ← List.append_assoc]
    refine ih w' (by simp [hn]) (List.getLastD_concat) (by omega) steps.2 nd.2 ?_
    intro z hz h
    rcases List.mem_append.mp h with h | h
    · exact fresh z (by simp [hz]) h
    · have e := List.mem_singleton.mp h
      exact nd.1 (e ▸ hz)

/-- 从纪录 x 出发，交替向下和向上，逐步扩大两个互不相交的区间。 -/
lemma spread (w : Walk p) (hn : p.length = n) (hx : p.getLastD 0 = x)
    (recp : RecordEnd p) (k : ℕ) (hk : k < n) :
    ∃ q : List ℕ, p <+: q ∧ Walk q ∧ q.length = n + 2*k + 2 ∧
      q.getLastD 0 = x + 2*n + 1 + k ∧
      ∀ z ∈ q, z ≤ x ∨ (x + n - k ≤ z ∧ z ≤ x + n) ∨
        (x + 2*n + 1 ≤ z ∧ z ≤ x + 2*n + 1 + k) := by
  induction k with
  | zero =>
    let r := [x + n, x + 2*n + 1]
    refine ⟨p ++ r, prefix_append _ _, grow w hn hx (by omega) r ?_ ?_ ?_,
      by simp [r, hn], by simp [r, List.getLastD_eq_getLast?], ?_⟩
    · exact ⟨Or.inl rfl, Or.inl (by omega), trivial⟩
    · simp [r]; omega
    · intro z hz hp
      have := recp z hp
      simp only [r, List.mem_cons, not_mem_nil, or_false] at hz
      omega
    · intro z hz
      rcases mem_append.mp hz with h | h
      · exact Or.inl (hx ▸ recp z h)
      · simp only [r, List.mem_cons, not_mem_nil, or_false] at h
        omega
  | succ k ih =>
    obtain ⟨q, pq, wq, lq, eq, bd⟩ := ih (by omega)
    let r := [x + n - (k+1), x + 2*n + 1 + (k+1)]
    refine ⟨q ++ r, pq.trans (prefix_append _ _), grow wq lq eq (by omega) r ?_ ?_ ?_,
      by simp only [r, length_append, length_cons, length_nil]; omega,
      by simp [r, List.getLastD_eq_getLast?], ?_⟩
    · simp only [r, Moves, and_true]; constructor <;> omega
    · simp [r]; omega
    · intro z hz h
      have := bd z h
      simp only [r, List.mem_cons, not_mem_nil, or_false] at hz
      omega
    · intro z hz
      rcases mem_append.mp hz with h | h
      · have := bd z h
        omega
      · simp only [r, List.mem_cons, not_mem_nil, or_false] at h
        omega

lemma adjust (w : Walk p) (hn : p.length = n) (hx : p.getLastD 0 = x)
    (recp : RecordEnd p) (r : ℕ) (hr : r < n) :
    ∃ q : List ℕ, p <+: q ∧ Walk q ∧ RecordEnd q ∧ q.length = 3*n - 2*r ∧
      q.getLastD 0 = x + 3*n - r := by
  obtain ⟨q, pq, wq, lq, eq, bd⟩ := spread w hn hx recp (n - 1 - r) (by omega)
  refine ⟨q, pq, wq, ?_, by omega, by omega⟩
  intro z hz
  have := bd z hz
  omega

/-- 取 r = 0 时，长度变为三倍，差值 2n - x 增加 3n。 -/
lemma prepare (w : Walk p) (recp : RecordEnd p) (pos : 0 < p.length) (m : ℕ) :
    ∃ q : List ℕ, p <+: q ∧ Walk q ∧ RecordEnd q ∧
      q.getLastD 0 + m + 1000 ≤ 2*q.length := by
  suffices ∀ (d : ℕ) (a : List ℕ), Walk a → RecordEnd a → 0 < a.length →
      a.getLastD 0 + m + 1000 ≤ 2*a.length + d →
      ∃ q : List ℕ, a <+: q ∧ Walk q ∧ RecordEnd q ∧
        q.getLastD 0 + m + 1000 ≤ 2*q.length by
    exact this (p.getLastD 0 + m + 1000) p w recp pos (by omega)
  intro d
  induction d with
  | zero => exact fun a wa ra _ h => ⟨a, prefix_refl _, wa, ra, by omega⟩
  | succ d ih =>
    intro a wa ra ha hb
    obtain ⟨b, ab, wb, rb, lb, eb⟩ := adjust wa rfl rfl ra 0 ha
    obtain ⟨q, bq, h⟩ := ih b wb rb (by omega) (by omega)
    exact ⟨q, ab.trans bq, h⟩

/-- 三次加法后接三次减法。总位移为 -9，下一步的长度增加 6。 -/
def loop6 (b t : ℕ) : List ℕ :=
  [b+t, b+2*t+1, b+3*t+3, b+2*t, b+t-4, b-9]

/-- 用当前低点 b、下一步长度 t 反推 j 个循环前经过的点。 -/
def Trail (b t i z : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ i ∧
    (z = b + 9*j ∨ (0 < j ∧
      (z = b+t+3*j ∨ z+4 = b+t+3*j ∨
       z+3*j = b+2*t+1 ∨ z+3*j = b+2*t ∨ z+9*j = b+3*t+3)))

variable {b t i z : ℕ}

lemma trail_shift (hb : 9 ≤ b) (h : Trail b t i z) :
    Trail (b-9) (t+6) (i+1) z := by
  obtain ⟨j, hj, eq⟩ := h
  refine ⟨j+1, by omega, ?_⟩
  omega

lemma loop_trail (hb : 9 ≤ b) (ht : 5 ≤ t) (h : z ∈ loop6 b t) :
    Trail (b-9) (t+6) (i+1) z := by
  simp only [loop6, mem_cons, not_mem_nil, or_false] at h
  by_cases e : z = b-9
  · exact ⟨0, by omega, Or.inl (by omega)⟩
  refine ⟨1, by omega, Or.inr ⟨by omega, ?_⟩⟩
  omega

lemma loop_fresh (hb : 9 ≤ b) (ht : 9*i + 10 < t)
    (h : z ∈ loop6 b t) : ¬ Trail b t i z := by
  rintro ⟨j, hj, eq⟩
  simp only [loop6, mem_cons, not_mem_nil, or_false] at h
  omega

lemma loops (w : Walk p) (hn : p.length = n) (hx : p.getLastD 0 = x)
    (recp : RecordEnd p) (i : ℕ) (hi : 9*i + 14 < n) :
    ∃ q : List ℕ, p <+: q ∧ Walk q ∧ q.length = n+1+6*i ∧
      q.getLastD 0 = x+n-9*i ∧
      ∀ z ∈ q, z ∈ p ∨ Trail (x+n-9*i) (n+1+6*i) i z := by
  induction i with
  | zero =>
    have hz : x+n ∉ p := by
      intro h
      have := recp _ h
      omega
    refine ⟨p ++ [x+n], prefix_append _ _,
      snoc w (by omega) _ hz (Or.inl (by rw [hn, hx])), by simp [hn],
      by simp, ?_⟩
    intro z h
    rcases mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, le_rfl, Or.inl (by simpa using h)⟩
  | succ i ih =>
    obtain ⟨q, pq, wq, lq, eq, cover⟩ := ih (by omega)
    let b := x+n-9*i
    let t := n+1+6*i
    have hb : x+23 < b := by dsimp [b]; omega
    have ht : 9*i+10 < t := by dsimp [t]; omega
    have step : Moves t b (loop6 b t) := by
      exact ⟨Or.inl rfl, Or.inl (by omega), Or.inl (by omega),
        Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), trivial⟩
    have nd : (loop6 b t).Nodup := by
      simp [loop6]
      omega
    have fresh : ∀ z ∈ loop6 b t, z ∉ q := by
      intro z hz hq
      rcases cover z hq with hp | tr
      · have := recp _ hp
        simp only [loop6, mem_cons, not_mem_nil, or_false] at hz
        omega
      · exact loop_fresh (by omega) ht hz tr
    refine ⟨q ++ loop6 b t, pq.trans (prefix_append _ _),
      grow wq lq eq (by omega) _ step nd fresh, ?_, ?_, ?_⟩
    · simp only [loop6, length_append, length_cons, length_nil]
      omega
    · simp [loop6, List.getLastD_eq_getLast?]
      omega
    · intro z hz
      rw [show x+n-9*(i+1) = b-9 by omega, show n+1+6*(i+1) = t+6 by omega]
      rcases mem_append.mp hz with h | h
      · exact (cover _ h).imp_right (trail_shift (by omega))
      · exact Or.inr (loop_trail (by omega) (by omega) h)

/-- 与低点距离为 t+22 的目标在第九步到达。最后四步通往新纪录。 -/
def bridge (b t m : ℕ) : List ℕ :=
  [b+t, b+2*t+1, b+3*t+3, b+2*t, b+3*t+4, b+2*t-1, b+t-7,
   b-14, m, b-13, b+t-3, b+2*t+8, b+3*t+20]

lemma bridge_moves (hb : b = m+t+22) (ht : 14 < t) :
    Moves t b (bridge b t m) := by
  exact ⟨Or.inl rfl, Or.inl (by omega), Or.inl (by omega), Or.inr (by omega),
    Or.inl (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
    Or.inr (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
    Or.inl (by omega), trivial⟩

set_option maxHeartbeats 800000 in
lemma bridge_nodup (hb : b = m+t+22) (ht : 14 < t) :
    (bridge b t m).Nodup := by
  simp [bridge]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 800000 in
lemma bridge_fresh (hb : b = m+t+22) (ht : 9*i+14 < t)
    (hz : z ∈ bridge b t m) : ¬ Trail b t i z := by
  rintro ⟨j, hj, eq⟩
  simp only [bridge, mem_cons, not_mem_nil, or_false] at hz
  omega

lemma bridge_bounds (hb : b = m+t+22) (ht : 14 < t) (hz : z ∈ bridge b t m) :
    (z = m ∨ b-14 ≤ z) ∧ z ≤ b+3*t+20 := by
  simp only [bridge, mem_cons, not_mem_nil, or_false] at hz
  omega

def Hit (p : List ℕ) (m : ℕ) : Prop :=
  ∃ q : List ℕ, p <+: q ∧ Walk q ∧ RecordEnd q ∧ m ∈ q

lemma hit_of_aligned (w : Walk p) (hn : p.length = n) (hx : p.getLastD 0 = x)
    (recp : RecordEnd p) (i : ℕ) (hi : 9*i+14 < n) (align : x = m+15*i+23) :
    Hit p m := by
  by_cases h : m ∈ p
  · exact ⟨p, prefix_refl _, w, recp, h⟩
  obtain ⟨q, pq, wq, lq, eq, cover⟩ := loops w hn hx recp i hi
  let b := x+n-9*i
  let t := n+1+6*i
  have hb : b = m+t+22 := by dsimp [b, t]; omega
  have ht : 9*i+14 < t := by dsimp [t]; omega
  have lo : x < b-14 := by dsimp [b]; omega
  have fresh : ∀ z ∈ bridge b t m, z ∉ q := by
    intro z hz hq
    rcases cover z hq with hp | tr
    · have hne : z ≠ m := by rintro rfl; contradiction
      have := recp _ hp
      have := (bridge_bounds hb (by omega) hz).1
      omega
    · exact bridge_fresh hb ht hz tr
  refine ⟨q ++ bridge b t m, pq.trans (prefix_append _ _),
    grow wq lq eq (by omega) _ (bridge_moves hb (by omega)) (bridge_nodup hb (by omega))
      fresh, ?_, by simp [bridge]⟩
  intro z hz
  have last : (q ++ bridge b t m).getLastD 0 = b+3*t+20 := by
    simp [bridge, List.getLastD_eq_getLast?]
  rw [last]
  rcases mem_append.mp hz with hq | hr
  · rcases cover z hq with hp | tr
    · have := recp _ hp
      omega
    · change Trail b t i z at tr
      obtain ⟨j, hj, e⟩ := tr
      omega
  · exact (bridge_bounds hb (by omega) hr).2

/-- 从任意纪录都能经过指定自然数，再到达纪录。先调整长度，
然后略缩短最后一次交替行走，选中所需的模 15 余数。 -/
lemma hit (w : Walk p) (recp : RecordEnd p) (pos : 0 < p.length) (m : ℕ) :
    Hit p m := by
  obtain ⟨q, pq, wq, rq, bd⟩ := prepare w recp pos m
  let d := q.getLastD 0 + 3*q.length - m - 23
  have hd : q.getLastD 0 + 3*q.length = m+d+23 := by dsimp [d]; omega
  have hr : d % 15 < q.length := by omega
  obtain ⟨a, qa, wa, ra, la, ea⟩ := adjust wq rfl rfl rq _ hr
  have hi : 9*(d/15)+14 < a.length := by omega
  have he : a.getLastD 0 = m+15*(d/15)+23 := by omega
  obtain ⟨s, as', hs⟩ := hit_of_aligned wa rfl rfl ra _ hi he
  exact ⟨s, pq.trans (qa.trans as'), hs⟩


/-- 当前前缀保有通往纪录的合法延伸，延伸可以为空。 -/
def Good (p : List ℕ) : Prop :=
  0 < p.length ∧ ∃ q : List ℕ, p <+: q ∧ Walk q ∧ RecordEnd q

lemma Good.walk (h : Good p) : Walk p := by
  obtain ⟨_, q, pq, wq, _⟩ := h
  exact cut pq wq

lemma record_more (w : Walk q) (rq : RecordEnd q) (pos : 0 < q.length) :
    ∃ y, Walk (q ++ [y]) ∧ RecordEnd (q ++ [y]) ∧
      ∀ z ∈ q, z < (q ++ [y]).getLastD 0 := by
  let y := q.getLastD 0 + q.length
  have gt : ∀ z ∈ q, z < y := fun z hz => lt_of_le_of_lt (rq z hz) (by dsimp [y]; omega)
  have hy : y ∉ q := fun h => (lt_irrefl y) (gt y h)
  refine ⟨y, snoc w pos y hy (Or.inl rfl), ?_, ?_⟩
  · intro z hz
    rw [List.getLastD_concat]
    rcases mem_append.mp hz with h | h
    · exact (gt z h).le
    · exact (mem_singleton.mp h).le
  · rw [List.getLastD_concat]
    exact gt

lemma exists_route (g : Good p) (hm : m ∉ p) : ∃ r, Suitable p m r := by
  obtain ⟨pos, q, pq, wq, rq⟩ := g
  obtain ⟨a, qa, wa, ra, ma⟩ := hit wq rq (lt_of_lt_of_le pos pq.length_le) m
  have pa := pq.trans qa
  obtain ⟨y, wy, ry, gy⟩ := record_more wa ra (lt_of_lt_of_le pos pa.length_le)
  obtain ⟨u, hu⟩ := pa
  have mu : m ∈ u := (mem_append.mp (hu.symm ▸ ma : m ∈ p ++ u)).resolve_left hm
  obtain ⟨v, s, hv⟩ := append_of_mem mu
  let r := v ++ [m]
  have e : p ++ r ++ s = a := by simpa [r, hv] using hu
  have pre : p ++ r <+: a := ⟨s, e⟩
  refine ⟨r, by simp [r], cut pre wa, ?_, s ++ [y], ?_⟩
  · dsimp [r]
    rw [← List.append_assoc, List.getLastD_concat]
  · rw [← List.append_assoc, e]
    exact ⟨wy, ry, fun z hz => gy z (pre.subset hz)⟩

lemma next_stage (g : Good p) : ∃ q, Stage p q ∧ Good q := by
  classical
  have some_missing : ∃ m, m ∉ p := p.finite_toSet.exists_notMem
  let m := Nat.find some_missing
  have hm : IsLeast {z : ℕ | z ∉ p} m :=
    ⟨Nat.find_spec some_missing, fun _ h => Nat.find_min' some_missing h⟩
  have ex : {r | Suitable p m r}.Nonempty := exists_route g hm.1
  obtain ⟨r, hr, first⟩ :=
    (List.Shortlex.wf (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop))).has_min _ ex
  refine ⟨p ++ r, ⟨m, r, hm, hr, ?_, rfl⟩, ?_⟩
  · intro u hu
    have h := first u hu
    rcases lt_trichotomy r.length u.length with hlt | he | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨he, le_of_not_gt (fun h' => h (List.Shortlex.of_lex he.symm h'))⟩
    · exact (h (List.Shortlex.of_length_lt hgt)).elim
  · obtain ⟨s, ws, rs, _⟩ := hr.2.2.2
    exact ⟨lt_of_lt_of_le g.1 (prefix_append p r).length_le, _,
      prefix_append _ s, ws, rs⟩

lemma stages :
    ∃ P : ℕ → List ℕ, P 0 = [0] ∧ (∀ k, Stage (P k) (P (k+1))) ∧ ∀ k, Walk (P k) := by
  have g0 : Good [0] := by
    refine ⟨by simp, [0], prefix_refl _, ⟨by simp, ?_⟩, ?_⟩
    · intro i hi
      simp at hi
    · intro z hz
      simp at hz
      rw [hz]
      exact Nat.zero_le _
  have nxt : ∀ p : {p : List ℕ // Good p}, ∃ q : {q : List ℕ // Good q}, Stage p.val q.val := by
    intro p
    obtain ⟨q, st, h⟩ := next_stage p.property
    exact ⟨⟨q, h⟩, st⟩
  choose f hf using nxt
  let F : ℕ → {p : List ℕ // Good p} := Nat.rec ⟨[0], g0⟩ (fun _ a => f a)
  exact ⟨fun k => (F k).val, rfl, fun k => hf (F k), fun k => (F k).property.walk⟩

lemma stage_info (h : Stage p q) :
    p <+: q ∧ p.length < q.length ∧
      ∃ m, IsLeast {z : ℕ | z ∉ p} m ∧ m ∈ q := by
  obtain ⟨m, r, hm, ⟨ne, _, last, _⟩, _, rfl⟩ := h
  have lt : p.length < (p ++ r).length := by
    have hr := List.length_pos_of_ne_nil ne
    rw [List.length_append]
    omega
  refine ⟨prefix_append _ _, lt, m, hm, ?_⟩
  rw [last_at (by omega)] at last
  rw [← last]
  exact List.getElem_mem _

/-- 最小缺失值严格递增，第 k 阶段已覆盖从 0 到 k 的所有数。 -/
lemma limit_walk (P : ℕ → List ℕ) (start : P 0 = [0])
    (st : ∀ k, Stage (P k) (P (k+1))) (w : ∀ k, Walk (P k)) :
    ∃ a : ℕ → ℕ,
      (∀ k i, ∀ h : i < (P k).length, (P k)[i] = a i) ∧
      a 0 = 0 ∧ Function.Bijective a ∧
      ∀ i, a (i+1) = a i + (i+1) ∨ a i = a (i+1) + (i+1) := by
  have pref : ∀ j k : ℕ, j ≤ k → P j <+: P k := by
    intro j k h
    induction h with
    | refl => exact prefix_refl _
    | step _ ih => exact ih.trans (stage_info (st _)).1
  have len : ∀ k, k < (P k).length := by
    intro k
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have := (stage_info (st k)).2.1
      omega
  have cover : ∀ k m : ℕ, m ≤ k → m ∈ P k := by
    intro k
    induction k with
    | zero =>
      intro m h
      simp [start, show m = 0 by omega]
    | succ k ih =>
      intro m h
      obtain ⟨pre, _, j, hj, hj'⟩ := stage_info (st k)
      by_cases hm : m ∈ P k
      · exact pre.subset hm
      have h1 : j ≤ m := hj.2 hm
      have h2 : ¬ j ≤ k := fun h' => hj.1 (ih j h')
      rwa [show m = j by omega]
  let a : ℕ → ℕ := fun i => (P i)[i]'(len i)
  have same : ∀ k i, ∀ h : i < (P k).length, (P k)[i] = a i := by
    intro k i h
    rcases le_total k i with hki | hik
    · exact (pref k i hki).getElem h
    · exact ((pref i k hik).getElem (len i)).symm
  refine ⟨a, same, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← same 0 0 (len 0)]
    simp [start]
  · intro i j e
    have h := len (i+j)
    have hi : i < (P (i+j)).length := by omega
    have hj : j < (P (i+j)).length := by omega
    rw [← same _ _ hi, ← same _ _ hj] at e
    exact (w (i+j)).1.getElem_inj_iff.mp e
  · intro m
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (cover m m le_rfl)
    exact ⟨i, (same m i hi).symm.trans he⟩
  · intro i
    have hi := len (i+1)
    have h := (w (i+1)).2 i hi
    rwa [same _ _ hi, same (i+1) i (by omega)] at h

end Munn

theorem OMA.solution : type_of% @OMA.S_oeis_a078943_c2.main := by
  obtain ⟨P, start, st, w⟩ := Munn.stages
  obtain ⟨a, same, zero, bij, steps⟩ := Munn.limit_walk P start st w
  let b : ℕ → ℕ := fun n => a (n-1) + 1
  have shift : ∀ i, b (i+1) = a i + 1 := fun i => rfl
  refine ⟨P, a, start, st, same, zero, bij, steps, b, shift, ?_, ?_, ?_⟩
  · exact congrArg (· + 1) zero
  · rintro (_ | i) hn
    · omega
    rw [shift, shift]
    have := steps i
    omega
  · rintro (_ | m) hm
    · omega
    obtain ⟨i, hi⟩ := bij.2 m
    refine ⟨i+1, ⟨by omega, by rw [shift, hi]⟩, ?_⟩
    rintro (_ | j) ⟨hj, he⟩
    · omega
    rw [shift] at he
    exact congrArg Nat.succ (bij.1 (by omega : a j = a i))
