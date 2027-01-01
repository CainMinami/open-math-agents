import OMAStatements.S_arxiv_1809_08639_c2
import Mathlib

open OMA.S_arxiv_1809_08639_c2

namespace FiveBlock

/-- Twice the signed area. -/
def ar (p q r : Point) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma aligned_iff (p q r : Point) : aligned p q r ↔ ar p q r = 0 := by
  unfold aligned ar; rw [sub_eq_zero]

lemma ar_left (p q : Point) : ar p q p = 0 := by unfold ar; ring
lemma ar_right (p q : Point) : ar p q q = 0 := by unfold ar; ring
lemma ar_swap (p q r : Point) : ar p q r = -ar q p r := by unfold ar; ring
lemma ar_rot (p q r : Point) : ar p q r = ar q r p := by unfold ar; ring

/-- The functions given by polynomials of degree at most three. -/
def IsCubic (F : Point → ℝ) : Prop := ∃ c : Fin 10 → ℝ, ∀ p, F p = cubicEval c p

lemma IsCubic.add {F G : Point → ℝ} (hF : IsCubic F) (hG : IsCubic G) :
    IsCubic fun p => F p + G p := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨fun i => c i + d i, fun p => ?_⟩
  beta_reduce
  rw [hc, hd]; simp only [cubicEval]; ring

lemma IsCubic.lines (m : ℝ) (a b c d e f : Point) :
    IsCubic fun p => m * (ar a b p * ar c d p * ar e f p) := by
  have h : ∀ a b : Point, ∃ A B C : ℝ, ∀ p : Point, ar a b p = A + B * p.1 + C * p.2 := by
    intro a b
    refine ⟨-(b.1 - a.1) * a.2 + (b.2 - a.2) * a.1, -(b.2 - a.2), b.1 - a.1, fun p => ?_⟩
    unfold ar; ring
  obtain ⟨A, B, C, h1⟩ := h a b
  obtain ⟨A', B', C', h2⟩ := h c d
  obtain ⟨A'', B'', C'', h3⟩ := h e f
  refine ⟨![m * (A * A' * A''), m * (B * A' * A'' + A * B' * A'' + A * A' * B''),
    m * (C * A' * A'' + A * C' * A'' + A * A' * C''),
    m * (B * B' * A'' + B * A' * B'' + A * B' * B''),
    m * (B * C' * A'' + B * A' * C'' + C * B' * A'' + A * B' * C'' + C * A' * B'' + A * C' * B''),
    m * (C * C' * A'' + C * A' * C'' + A * C' * C''),
    m * (B * B' * B''), m * (B * B' * C'' + B * C' * B'' + C * B' * B''),
    m * (B * C' * C'' + C * B' * C'' + C * C' * B''), m * (C * C' * C'')], fun p => ?_⟩
  beta_reduce
  rw [h1, h2, h3]
  simp [cubicEval]
  ring

/-- The cubic through the ten points. -/
def F (a b c d e p : Point) : ℝ :=
  ar b c d * ar c d e * ar e a b * (ar a b p * ar a e p * ar c d p) +
  ar c d e * ar d e a * ar a b c * (ar b c p * ar b a p * ar d e p) +
  ar d e a * ar e a b * ar b c d * (ar c d p * ar c b p * ar e a p) +
  ar e a b * ar a b c * ar c d e * (ar d e p * ar d c p * ar a b p) +
  ar a b c * ar b c d * ar d e a * (ar e a p * ar e d p * ar b c p)

lemma F_cubic (a b c d e : Point) : IsCubic (F a b c d e) := by
  unfold F
  exact ((((IsCubic.lines _ _ _ _ _ _ _).add (IsCubic.lines _ _ _ _ _ _ _)).add
    (IsCubic.lines _ _ _ _ _ _ _)).add (IsCubic.lines _ _ _ _ _ _ _)).add
    (IsCubic.lines _ _ _ _ _ _ _)

lemma F_rot (a b c d e p : Point) : F a b c d e p = F b c d e a p := by unfold F; ring

lemma F_vertex (a b c d e : Point) : F a b c d e a = 0 := by
  unfold F
  simp only [ar_left, ar_right]; ring

lemma F_blocker (a b c d e q : Point) (h1 : ar b e q = 0) (h2 : ar c d q = 0) :
    F a b c d e q = 0 := by
  have h3 : ar d c q = 0 := by rw [ar_swap, h2, neg_zero]
  have key : ar b c d * ar e a q = ar c d e * ar b a q := by
    have : ar c d b * ar e a q - ar c d e * ar b a q = 0 := by
      have e1 : ar c d b * ar e a q - ar c d e * ar b a q =
          -(ar c d a * ar b e q) + ar b e a * ar c d q := by unfold ar; ring
      rw [e1, h1, h2]; ring
    rw [ar_rot b c d]; linarith
  unfold F
  rw [h2, h3, ar_swap e d q]
  linear_combination (-(ar a b c * ar d e a * ar b c q * ar d e q)) * key

/-- General position for five points in cyclic notation. -/
lemma F_ne (a b c d e : Point) (h1 : ar a b c ≠ 0) (h2 : ar c d e ≠ 0) (h3 : ar e a b ≠ 0)
    (h4 : ar a b d ≠ 0) (h5 : ar d e a ≠ 0) (h6 : ar b c d ≠ 0) : ∃ p, F a b c d e p ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let q : ℝ → Point := fun t => (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
  have g : ∀ t : ℝ, t ≠ 0 → t ≠ 1 →
      (1 - t) * (-(ar e a b) * ar c d a + ar a b c * -ar d e a)
        + t * (-(ar e a b) * ar c d b + ar a b c * ar e d b) = 0 := by
    intro t ht0 ht1
    have hq := hcon (q t)
    have e1 : ar a b (q t) = 0 := by simp only [ar, q]; ring
    have e2 : ar b a (q t) = 0 := by simp only [ar, q]; ring
    have e3 : ar b c (q t) = (1 - t) * ar a b c := by simp only [ar, q]; ring
    have e4 : ar e a (q t) = t * ar e a b := by simp only [ar, q]; ring
    have e5 : ar c d (q t) = (1 - t) * ar c d a + t * ar c d b := by simp only [ar, q]; ring
    have e6 : ar e d (q t) = (1 - t) * -ar d e a + t * ar e d b := by simp only [ar, q]; ring
    have e7 : ar c b (q t) = -((1 - t) * ar a b c) := by rw [ar_swap, e3]
    unfold F at hq
    rw [e1, e2, e3, e4, e5, e6, e7] at hq
    have hne : ar d e a * ar b c d * (t * ar e a b) * ((1 - t) * ar a b c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h5 h6) (mul_ne_zero ht0 h3))
        (mul_ne_zero (sub_ne_zero.2 (Ne.symm ht1)) h1)
    refine (mul_eq_zero.1 ?_).resolve_left hne
    linear_combination hq
  have g2 := g 2 (by norm_num) (by norm_num)
  have g3 := g 3 (by norm_num) (by norm_num)
  have ga : -(ar e a b) * ar c d a + ar a b c * -ar d e a = 0 := by linarith
  have gb : -(ar e a b) * ar c d b + ar a b c * ar e d b = 0 := by linarith
  have fin : ar e a b * (ar c d e * ar a b d) = 0 := by
    have e1 : ar c d e * ar a b d = -(ar e d b * ar c d a + ar d e a * ar c d b) := by
      unfold ar; ring
    rw [e1]
    linear_combination (ar e d b) * ga + (ar d e a) * gb
  exact (mul_ne_zero h3 (mul_ne_zero h2 h4)) fin

/-! Combinatorics: the colouring of the ten lines by five blockers. -/

/-- Symmetric table of the ten colours. -/
def tab (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Fin 5) : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, c01, c02, c03, c04], ![c01, 0, c12, c13, c14], ![c02, c12, 0, c23, c24],
    ![c03, c13, c23, 0, c34], ![c04, c14, c24, c34, 0]]

/-- The table is the pentagon pattern in the cyclic order `v`. -/
def Pent (v : Fin 5 → Fin 5) (t : Fin 5 → Fin 5 → Fin 5) : Bool :=
  decide (t (v 1) (v 4) = t (v 2) (v 3)) && decide (t (v 2) (v 0) = t (v 3) (v 4)) &&
  decide (t (v 3) (v 1) = t (v 4) (v 0)) && decide (t (v 4) (v 2) = t (v 0) (v 1)) &&
  decide (t (v 0) (v 3) = t (v 1) (v 2)) &&
  decide (∀ k, k = t (v 1) (v 4) ∨ k = t (v 2) (v 0) ∨ k = t (v 3) (v 1) ∨ k = t (v 4) (v 2) ∨
    k = t (v 0) (v 3))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
lemma colouring : ∀ c01 : Fin 5, ∀ c02, c02 ≠ c01 → ∀ c03, (c03 ≠ c01 ∧ c03 ≠ c02) →
    ∀ c04, (c04 ≠ c01 ∧ c04 ≠ c02 ∧ c04 ≠ c03) → ∀ c12, (c12 ≠ c01 ∧ c12 ≠ c02) →
    ∀ c13, (c13 ≠ c01 ∧ c13 ≠ c03 ∧ c13 ≠ c12) →
    ∀ c14, (c14 ≠ c01 ∧ c14 ≠ c04 ∧ c14 ≠ c12 ∧ c14 ≠ c13) →
    ∀ c23, (c23 ≠ c02 ∧ c23 ≠ c03 ∧ c23 ≠ c12 ∧ c23 ≠ c13) →
    ∀ c24, (c24 ≠ c02 ∧ c24 ≠ c04 ∧ c24 ≠ c12 ∧ c24 ≠ c14 ∧ c24 ≠ c23) →
    ∀ c34, (c34 ≠ c03 ∧ c34 ≠ c04 ∧ c34 ≠ c13 ∧ c34 ≠ c14 ∧ c34 ≠ c23 ∧ c34 ≠ c24) →
    (Pent ![0, 1, 2, 3, 4] (tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) ||
      Pent ![0, 1, 2, 4, 3] (tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) ||
      Pent ![0, 1, 3, 2, 4] (tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) ||
      Pent ![0, 1, 3, 4, 2] (tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) ||
      Pent ![0, 1, 4, 2, 3] (tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) ||
      Pent ![0, 1, 4, 3, 2] (tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34)) = true := by
  decide +kernel

lemma meet_ne {a b c q : Point} (h : ar a b c ≠ 0) (h1 : ar a b q = 0) (h2 : ar a c q = 0) :
    a = q := by
  have e1 : ar a b c * (q.1 - a.1) = 0 := by
    have : ar a b c * (q.1 - a.1) = (c.1 - a.1) * ar a b q - (b.1 - a.1) * ar a c q := by
      unfold ar; ring
    rw [this, h1, h2]; ring
  have e2 : ar a b c * (q.2 - a.2) = 0 := by
    have : ar a b c * (q.2 - a.2) = (c.2 - a.2) * ar a b q - (b.2 - a.2) * ar a c q := by
      unfold ar; ring
    rw [this, h1, h2]; ring
  have e3 := (mul_eq_zero.1 e1).resolve_left h
  have e4 := (mul_eq_zero.1 e2).resolve_left h
  exact Prod.ext (by linarith) (by linarith)

lemma finish (P B : Fin 5 → Point) (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ar (P i) (P j) (P k) ≠ 0)
    (t : Fin 5 → Fin 5 → Fin 5) (ht : ∀ i j, i ≠ j → ar (P i) (P j) (B (t i j)) = 0)
    (v : Fin 5 → Fin 5) (hv : Function.Injective v) (hp : Pent v t = true) :
    ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ (∀ i, cubicEval c (P i) = 0) ∧ (∀ j, cubicEval c (B j) = 0) := by
  have hne : ∀ i j, i ≠ j → v i ≠ v j := fun i j h h' => h (hv h')
  have hg' : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ar (P (v i)) (P (v j)) (P (v k)) ≠ 0 :=
    fun i j k h1 h2 h3 => hg _ _ _ (hne _ _ h1) (hne _ _ h2) (hne _ _ h3)
  have ht' : ∀ i j, i ≠ j → ar (P (v i)) (P (v j)) (B (t (v i) (v j))) = 0 :=
    fun i j h => ht _ _ (hne _ _ h)
  simp only [Pent, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩, hall⟩ := hp
  obtain ⟨c, hc⟩ := F_cubic (P (v 0)) (P (v 1)) (P (v 2)) (P (v 3)) (P (v 4))
  obtain ⟨z, hz⟩ := F_ne (P (v 0)) (P (v 1)) (P (v 2)) (P (v 3)) (P (v 4))
    (hg' _ _ _ (by decide) (by decide) (by decide)) (hg' _ _ _ (by decide) (by decide) (by decide))
    (hg' _ _ _ (by decide) (by decide) (by decide)) (hg' _ _ _ (by decide) (by decide) (by decide))
    (hg' _ _ _ (by decide) (by decide) (by decide)) (hg' _ _ _ (by decide) (by decide) (by decide))
  refine ⟨c, ?_, ?_, ?_⟩
  · rintro rfl
    apply hz; rw [hc]; simp [cubicEval]
  · intro i
    obtain ⟨s, rfl⟩ := (Finite.injective_iff_surjective.1 hv) i
    rw [← hc]
    fin_cases s
    · exact F_vertex _ _ _ _ _
    · rw [F_rot]; exact F_vertex _ _ _ _ _
    · rw [F_rot, F_rot]; exact F_vertex _ _ _ _ _
    · rw [F_rot, F_rot, F_rot]; exact F_vertex _ _ _ _ _
    · rw [F_rot, F_rot, F_rot, F_rot]; exact F_vertex _ _ _ _ _
  · intro k
    rw [← hc]
    rcases hall k with h | h | h | h | h
    · refine F_blocker _ _ _ _ _ _ ?_ ?_
      · rw [h]; exact ht' 1 4 (by decide)
      · rw [h, p0]; exact ht' 2 3 (by decide)
    · rw [F_rot]
      refine F_blocker _ _ _ _ _ _ ?_ ?_
      · rw [h]; exact ht' 2 0 (by decide)
      · rw [h, p1]; exact ht' 3 4 (by decide)
    · rw [F_rot, F_rot]
      refine F_blocker _ _ _ _ _ _ ?_ ?_
      · rw [h]; exact ht' 3 1 (by decide)
      · rw [h, p2]; exact ht' 4 0 (by decide)
    · rw [F_rot, F_rot, F_rot]
      refine F_blocker _ _ _ _ _ _ ?_ ?_
      · rw [h]; exact ht' 4 2 (by decide)
      · rw [h, p3]; exact ht' 0 1 (by decide)
    · rw [F_rot, F_rot, F_rot, F_rot]
      refine F_blocker _ _ _ _ _ _ ?_ ?_
      · rw [h]; exact ht' 0 3 (by decide)
      · rw [h, p4]; exact ht' 1 2 (by decide)

lemma five (P B : Fin 5 → Point) (hd : ∀ i j, P i ≠ B j) (hg0 : GeneralPosition P)
    (hb : Blocks B P) :
    ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ (∀ i, cubicEval c (P i) = 0) ∧ (∀ j, cubicEval c (B j) = 0) := by
  have hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ar (P i) (P j) (P k) ≠ 0 :=
    fun i j k h1 h2 h3 h => hg0 i j k h1 h2 h3 ((aligned_iff _ _ _).2 h)
  have hb' : ∀ i j, i ≠ j → ∃ k, ar (P i) (P j) (B k) = 0 := fun i j h => by
    obtain ⟨k, hk⟩ := hb i j h; exact ⟨k, (aligned_iff _ _ _).1 hk⟩
  obtain ⟨c01, h01⟩ := hb' 0 1 (by decide)
  obtain ⟨c02, h02⟩ := hb' 0 2 (by decide)
  obtain ⟨c03, h03⟩ := hb' 0 3 (by decide)
  obtain ⟨c04, h04⟩ := hb' 0 4 (by decide)
  obtain ⟨c12, h12⟩ := hb' 1 2 (by decide)
  obtain ⟨c13, h13⟩ := hb' 1 3 (by decide)
  obtain ⟨c14, h14⟩ := hb' 1 4 (by decide)
  obtain ⟨c23, h23⟩ := hb' 2 3 (by decide)
  obtain ⟨c24, h24⟩ := hb' 2 4 (by decide)
  obtain ⟨c34, h34⟩ := hb' 3 4 (by decide)
  have sw : ∀ {p q r : Point}, ar p q r = 0 → ar q p r = 0 := fun h => by
    rw [ar_swap, h, neg_zero]
  have ht : ∀ i j, i ≠ j →
      ar (P i) (P j) (B (tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 i j)) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact h01 | exact h02 | exact h03 | exact h04 | exact h12
      | exact h13 | exact h14 | exact h23 | exact h24 | exact h34
      | exact sw h01 | exact sw h02 | exact sw h03 | exact sw h04 | exact sw h12
      | exact sw h13 | exact sw h14 | exact sw h23 | exact sw h24 | exact sw h34
  have pr : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 i j ≠
        tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 i k := by
    intro i j k h1 h2 h3 h
    have e1 := ht i j h1
    have e2 := ht i k h2
    rw [← h] at e2
    exact hd _ _ (meet_ne (hg i j k h1 h2 h3) e1 e2)
  have pr' : ∀ i j k, (i ≠ j ∧ i ≠ k ∧ j ≠ k) →
      tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 i j ≠
        tab c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 i k := fun i j k h => pr i j k h.1 h.2.1 h.2.2
  have hcol := colouring c01 c02 (pr' 0 2 1 (by decide))
    c03 ⟨pr' 0 3 1 (by decide), pr' 0 3 2 (by decide)⟩
    c04 ⟨pr' 0 4 1 (by decide), pr' 0 4 2 (by decide), pr' 0 4 3 (by decide)⟩
    c12 ⟨pr' 1 2 0 (by decide), pr' 2 1 0 (by decide)⟩
    c13 ⟨pr' 1 3 0 (by decide), pr' 3 1 0 (by decide), pr' 1 3 2 (by decide)⟩
    c14 ⟨pr' 1 4 0 (by decide), pr' 4 1 0 (by decide), pr' 1 4 2 (by decide), pr' 1 4 3 (by decide)⟩
    c23 ⟨pr' 2 3 0 (by decide), pr' 3 2 0 (by decide), pr' 2 3 1 (by decide), pr' 3 2 1 (by decide)⟩
    c24 ⟨pr' 2 4 0 (by decide), pr' 4 2 0 (by decide), pr' 2 4 1 (by decide), pr' 4 2 1 (by decide),
      pr' 2 4 3 (by decide)⟩
    c34 ⟨pr' 3 4 0 (by decide), pr' 4 3 0 (by decide), pr' 3 4 1 (by decide), pr' 4 3 1 (by decide),
      pr' 3 4 2 (by decide), pr' 4 3 2 (by decide)⟩
  simp only [Bool.or_eq_true] at hcol
  rcases hcol with ((((h | h) | h) | h) | h) | h
  all_goals exact finish P B hg _ ht _ (by decide) h

/-! At most four points: dimension count. -/

lemma few (n : ℕ) (hn : n ≤ 4) (P B : Fin n → Point) :
    ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ (∀ i, cubicEval c (P i) = 0) ∧ (∀ j, cubicEval c (B j) = 0) := by
  let ev : (Fin 10 → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) :=
    { toFun := fun c s => cubicEval c (Sum.elim P B s)
      map_add' := by intro c d; funext s; simp only [cubicEval, Pi.add_apply]; ring
      map_smul' := by
        intro m c; funext s; simp only [cubicEval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hker : LinearMap.ker ev ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp; omega
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hc' : ev c = 0 := hc
  exact ⟨c, hc0, fun i => congrFun hc' (Sum.inl i), fun i => congrFun hc' (Sum.inr i)⟩

end FiveBlock

open FiveBlock in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08639_c2.main := by
  intro n hn P B _ _ hd hg hb
  rcases Nat.lt_or_ge n 5 with h | h
  · exact few n (by omega) P B
  · obtain rfl : n = 5 := le_antisymm hn h
    exact five P B hd hg hb
