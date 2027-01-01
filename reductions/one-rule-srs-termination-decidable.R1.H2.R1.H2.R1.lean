import OMAReductions.R_one_rule_srs_termination_decidable_R1_H2_R1

-- Reduction one-rule-srs-termination-decidable.R1.H2.R1.H2.R1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421951 (parent, count_blocks)
-- Source: https://www.cs.tau.ac.il/~nachum/rtaloop/problems/21.html (monadic rule)
-- Source: https://www.numdam.org/item/ITA_1999__33_3_279_0.pdf (sections on touched positions)

/-!
# Irreducible factors in shortest divergent words

A divergent word admits an infinite derivation. Consider a shortest one.

* At an end, an irreducible prefix must be consumed from the right in
  nonempty pieces, each a proper prefix of the left side of the rule.
  Reversal gives the corresponding suffix statement. H1 asks for a
  computable bound on the number of pieces.
* In the interior, cut a word into u and v. C n u v allows independent
  rewrites on each side and at most n interactions across the cut before
  one side can continue forever. An interaction splits l at i and r at j.
  Endpoints are allowed. Every divergent cut has some finite record.
  H2 asks for one cut of cost at most k in each irreducible interval of
  length at least k with a rewrite possible on each side.

The offsets and final side suffice to combine the left preparation at
one cut with the right preparation at another. A repeated record would
give a shorter divergent word. Counting records bounds the number of
disjoint windows, allowing one extra letter to separate adjacent windows.

Both uniform estimates are open. Together they are equivalent to the
requested computable length bound.
-/

namespace OMA.R_one_rule_srs_termination_decidable_R1_H2_R1_H2_R1

open OMA.S_one_rule_srs_termination_decidable

/-- Count blocks in an irreducible initial segment of a shortest divergent
word, only when each block is a nonempty proper prefix of the left side. -/
def H1 : Prop :=
  ∃ h : List ℕ × List ℕ → ℕ, Computable h ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    let D := fun u : List ℕ => ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1))
    ∀ z, D z → (∀ t, D t → z.length ≤ t.length) →
    ∀ (ps : List (List ℕ)) (y : List ℕ), z = ps.flatten ++ y →
    (¬ ∃ v, Step l r ps.flatten v) →
    (∀ p ∈ ps, p ≠ [] ∧ ∃ q, q ≠ [] ∧ l = p ++ q) → ps.length ≤ h (l, r)

/-- Within a long irreducible interval flanked by rewrites, find one cut
where at most k interactions suffice. Between interactions each side
can rewrite independently. The last cut has a divergent side. -/
def H2 : Prop :=
  ∃ h : List ℕ × List ℕ → ℕ, Computable h ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    let k := h (l, r)
    let D := fun u : List ℕ => ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1))
    let C := Nat.rec (motive := fun _ => List ℕ → List ℕ → Prop)
      (fun u v => D u ∨ D v)
      (fun _ prev u v => prev u v ∨
        ∃ i ≤ l.length, ∃ j ≤ r.length, ∃ a b,
          Relation.ReflTransGen (Step l r) u (a ++ l.take i) ∧
          Relation.ReflTransGen (Step l r) v (l.drop i ++ b) ∧
          prev (a ++ r.take j) (r.drop j ++ b))
    ∀ z, D z → (∀ t, D t → z.length ≤ t.length) →
    ∀ x w y : List ℕ, z = x ++ w ++ y →
    (∃ v, Step l r x v) → (∃ v, Step l r y v) →
    (¬ ∃ v, Step l r w v) → k ≤ w.length →
    ∃ p q, w = p ++ q ∧ C k (x ++ p) (q ++ y)

lemma predecessor {l r u v : List ℕ} {D : List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (h : Step l r u v) (hv : D v) : D u := by
  obtain ⟨f, start, run⟩ := (diverges v).mp hv
  apply (diverges u).mpr
  refine ⟨fun n => Nat.casesOn (motive := fun _ => List ℕ) n u f, rfl, ?_⟩
  intro n
  cases n with
  | zero => change Step l r u (f 0); rw [start]; exact h
  | succ i => exact run i

lemma along {l r u v : List ℕ} {D : List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (h : Relation.ReflTransGen (Step l r) u v) : D v → D u := by
  induction h with
  | refl => exact id
  | tail _ e ih => exact fun d => ih (predecessor diverges e d)

lemma next_word {l r u : List ℕ} {D : List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (h : D u) : ∃ v, Step l r u v ∧ D v := by
  obtain ⟨f, rfl, run⟩ := (diverges u).mp h
  exact ⟨f 1, run 0, (diverges _).mpr ⟨fun n => f (n + 1), rfl, fun n => run (n + 1)⟩⟩

lemma accessible {l r u : List ℕ} {D : List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (h : ¬ D u) : Acc (fun y x => Step l r x y) u := by
  let bad (w : List ℕ) := ¬ Acc (fun y x => Step l r x y) w
  have child (a : {w // bad w}) : ∃ b : {w // bad w}, Step l r a.val b.val := by
    by_contra none
    apply a.property
    constructor
    intro y e
    by_contra stuck
    exact none ⟨⟨y, stuck⟩, e⟩
  choose advance step using child
  by_contra root
  apply h
  apply (diverges u).mpr
  let a : {w // bad w} := ⟨u, root⟩
  refine ⟨fun n => (advance^[n] a).val, rfl, ?_⟩
  intro n
  change Step l r (advance^[n] a).val (advance^[n.succ] a).val
  rw [Function.iterate_succ_apply']
  exact step _

lemma inside {l r p q : List ℕ} (x y : List ℕ) (h : Step l r p q) :
    Step l r (x ++ p ++ y) (x ++ q ++ y) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨x ++ a, b ++ y, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- A step lies on one side of a cut or consumes a nonempty part on both sides. -/
lemma split_step {l r u v w : List ℕ} (h : Step l r (u ++ v) w) :
    (∃ a, Step l r u a ∧ w = a ++ v) ∨
    (∃ b, Step l r v b ∧ w = u ++ b) ∨
    ∃ a p q b : List ℕ, p ≠ [] ∧ q ≠ [] ∧ u = a ++ p ∧ v = q ++ b ∧
      l = p ++ q ∧ w = a ++ r ++ b := by
  obtain ⟨a, b, h, rfl⟩ := h
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨s, rfl, eq⟩ | ⟨p, hu, eq⟩
  · exact Or.inr (Or.inl ⟨s ++ r ++ b, ⟨s, b, by simpa [List.append_assoc] using eq, rfl⟩,
      by simp [List.append_assoc]⟩)
  rcases List.append_eq_append_iff.mp eq with ⟨s, hp, hb⟩ | ⟨q, hl, hv⟩
  · left
    rw [hp] at hu
    exact ⟨a ++ r ++ s, ⟨a, s, by simpa [List.append_assoc] using hu, rfl⟩,
      by rw [hb]; simp [List.append_assoc]⟩
  · by_cases ep : p = []
    · subst p
      simp only [List.append_nil] at hu
      simp only [List.nil_append] at hl
      exact Or.inr (Or.inl ⟨r ++ b, ⟨[], b, by simp [hv, hl], by simp⟩,
        by simp [hu, List.append_assoc]⟩)
    by_cases eq : q = []
    · subst q
      simp only [List.append_nil] at hl
      simp only [List.nil_append] at hv
      exact Or.inl ⟨a ++ r, ⟨a, [], by simp [hl, hu], by simp⟩, by rw [hv]⟩
    exact Or.inr (Or.inr ⟨a, p, q, b, ep, eq, hu, hv, hl, rfl⟩)

/-- If the prefix cannot be shortened, steps confined to the right must
eventually give way to an interaction. Record the chunk it removes. -/
lemma peel {l r u v : List ℕ} {D : List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (free : ¬ ∃ t, Step l r u t) (nonempty : u ≠ [])
    (live : D (u ++ v))
    (minimal : ∀ a b : List ℕ, u = a ++ b → a ≠ [] → ¬ D (b ++ v)) :
    ∃ a p q y : List ℕ, u = a ++ p ∧ p ≠ [] ∧ q ≠ [] ∧ l = p ++ q ∧
      D (a ++ y) ∧ ∀ c d : List ℕ, a = c ++ d → c ≠ [] → ¬ D (d ++ y) := by
  have halt : ¬ D v := by simpa using minimal u [] (by simp) nonempty
  have acc := accessible diverges halt
  clear halt
  induction acc with
  | intro v _ ih =>
    obtain ⟨w, step, next⟩ := next_word diverges live
    rcases split_step step with ⟨a, e, _⟩ | ⟨b, e, rfl⟩ | ⟨a, p, q, b, hp, hq, hu, hv, hl, rfl⟩
    · exact False.elim (free ⟨a, e⟩)
    · apply ih b e next
      intro c d eq ne h
      exact minimal c d eq ne (predecessor diverges (by simpa using inside d [] e) h)
    · refine ⟨a, p, q, r ++ b, hu, hp, hq, hl, by simpa [List.append_assoc] using next, ?_⟩
      intro c d eq ne h
      apply minimal c (d ++ p) (by rw [hu, eq, List.append_assoc]) ne
      apply predecessor diverges _ h
      exact ⟨d, b, by simp [hl, hv, List.append_assoc], by simp [List.append_assoc]⟩

lemma prefix_parse {l r u v : List ℕ} {D : List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (free : ¬ ∃ t, Step l r u t) (live : D (u ++ v))
    (minimal : ∀ a b : List ℕ, u = a ++ b → a ≠ [] → ¬ D (b ++ v)) :
    ∃ ps : List (List ℕ), u = ps.flatten ∧
      ∀ p ∈ ps, p ≠ [] ∧ ∃ q, q ≠ [] ∧ l = p ++ q := by
  by_cases empty : u = []
  · exact ⟨[], empty, by simp⟩
  obtain ⟨a, p, q, y, eq, hp, hq, hl, act, mins⟩ := peel diverges free empty live minimal
  have shorter : a.length < u.length := by
    rw [eq, List.length_append]
    have := List.length_pos_iff.mpr hp
    omega
  have sub : ¬ ∃ t, Step l r a t := by
    rintro ⟨t, e⟩
    exact free ⟨t ++ p, by rw [eq]; simpa using inside [] p e⟩
  obtain ⟨ps, ha, ok⟩ := prefix_parse diverges sub act mins
  refine ⟨ps ++ [p], by simp [eq, ha], ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ok _ h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨hp, q, hq, hl⟩
termination_by u.length

lemma parse_size {l : List ℕ} (ps : List (List ℕ))
    (ok : ∀ p ∈ ps, p ≠ [] ∧ ∃ q, q ≠ [] ∧ l = p ++ q) :
    ps.flatten.length ≤ ps.length * l.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨_, q, _, eq⟩ := ok p (by simp)
    have bound := ih (fun t h => ok t (List.mem_cons_of_mem _ h))
    have h : p.length ≤ l.length := by rw [eq, List.length_append]; omega
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

lemma reverse_step {l r u v : List ℕ} (h : Step l r u v) :
    Step l.reverse r.reverse u.reverse v.reverse := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨b.reverse, a.reverse, by simp [List.append_assoc], by simp [List.append_assoc]⟩

lemma reverse_run {l r u : List ℕ} {f : ℕ → List ℕ} (start : f 0 = u)
    (run : ∀ n, Step l r (f n) (f (n + 1))) :
    ∃ g : ℕ → List ℕ, g 0 = u.reverse ∧
      ∀ n, Step l.reverse r.reverse (g n) (g (n + 1)) :=
  ⟨fun n => (f n).reverse, congrArg List.reverse start, fun n => reverse_step (run n)⟩

/-- One bound suffices for both ends, since reversing a rule is computable. -/
lemma ends (h : H1) : ∃ e : List ℕ × List ℕ → ℕ, Computable e ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    let D := fun u : List ℕ => ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1))
    ∀ z, D z → (∀ t, D t → z.length ≤ t.length) →
    ∀ u v : List ℕ, z = u ++ v →
      ((¬ ∃ t, Step l r u t) → u.length ≤ e (l, r)) ∧
      ((¬ ∃ t, Step l r v t) → v.length ≤ e (l, r)) := by
  obtain ⟨h, hc, bound⟩ := h
  let F (p : List ℕ × List ℕ) := h p * p.1.length
  have comp : Computable F := Primrec.nat_mul.to_comp.comp hc
    (Primrec.list_length.to_comp.comp Computable.fst)
  have left (l r : List ℕ) (bin : ∀ i ∈ l ++ r, i ≤ 1) :
      let D := fun u : List ℕ => ∃ f : ℕ → List ℕ, f 0 = u ∧
        ∀ n, Step l r (f n) (f (n + 1))
      ∀ u v : List ℕ, D (u ++ v) → (∀ t, D t → (u ++ v).length ≤ t.length) →
        (¬ ∃ t, Step l r u t) → u.length ≤ F (l, r) := by
    intro D u v live shortest free
    have minimal (a b : List ℕ) (eq : u = a ++ b) (ne : a ≠ []) : ¬ D (b ++ v) := by
      intro short
      have len := shortest _ short
      rw [eq, List.length_append, List.length_append, List.length_append] at len
      have := List.length_pos_iff.mpr ne
      omega
    obtain ⟨ps, eq, ok⟩ := prefix_parse (D := D) (fun _ => Iff.rfl) free live minimal
    subst u
    exact (parse_size ps ok).trans
      (Nat.mul_le_mul_right _ (bound l r bin _ live shortest ps v rfl free ok))
  refine ⟨fun p => F p + F (p.1.reverse, p.2.reverse), ?_, ?_⟩
  · exact Primrec.nat_add.to_comp.comp comp (comp.comp
      ((Primrec.list_reverse.comp Primrec.fst).pair
        (Primrec.list_reverse.comp Primrec.snd)).to_comp)
  intro l r bin D z live shortest u v eq
  subst z
  constructor
  · exact fun free => (left l r bin u v live shortest free).trans (Nat.le_add_right _ _)
  intro free
  have bin' : ∀ i ∈ l.reverse ++ r.reverse, i ≤ 1 := by
    intro i hi
    exact bin i (by simpa using hi)
  obtain ⟨f, start, run⟩ := live
  have rev := reverse_run start run
  rw [List.reverse_append] at rev
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  rw [← show v.reverse.length = v.length from List.length_reverse]
  apply left _ _ bin' _ _ rev
  · rintro t ⟨g, hg, steps⟩
    have orig : D t.reverse := by simpa [D] using reverse_run hg steps
    simpa [List.length_append, Nat.add_comm] using shortest _ orig
  · rintro ⟨t, ht⟩
    exact free ⟨t.reverse, by simpa using reverse_step ht⟩

/-- A transcript specifies a set of left words and independently a set of
right words. There are two choices of the final live side. Each interaction
adds only the two offsets in the input and output of the rule. -/
lemma rectangles {l r : List ℕ} {D : List ℕ → Prop} {C : ℕ → List ℕ → List ℕ → Prop}
    (zero : ∀ u v, C 0 u v ↔ D u ∨ D v)
    (more : ∀ n u v, C (n + 1) u v ↔ C n u v ∨
        ∃ i ≤ l.length, ∃ j ≤ r.length, ∃ a b,
          Relation.ReflTransGen (Step l r) u (a ++ l.take i) ∧
          Relation.ReflTransGen (Step l r) v (l.drop i ++ b) ∧
          C n (a ++ r.take j) (r.drop j ++ b))
    (n : ℕ) : ∃ (T : Type) (_ : Fintype T) (P Q : T → List ℕ → Prop),
      Fintype.card T = (1 + (l.length + 1) * (r.length + 1)) ^ n * 2 ∧
      ∀ u v, C n u v ↔ ∃ t, P t u ∧ Q t v := by
  induction n with
  | zero =>
    refine ⟨Bool, inferInstance, fun t u => t = true → D u,
      fun t v => t = false → D v, by simp, ?_⟩
    intro u v
    rw [zero]
    constructor
    · rintro (d | d)
      · exact ⟨true, fun _ => d, by simp⟩
      · exact ⟨false, by simp, fun _ => d⟩
    · rintro ⟨t, x, y⟩
      cases t
      · exact Or.inr (y rfl)
      · exact Or.inl (x rfl)
  | succ n ih =>
    obtain ⟨T, inst, P, Q, size, cover⟩ := ih
    let U := T ⊕ Fin (l.length + 1) × Fin (r.length + 1) × T
    let A (tag : U) (u : List ℕ) := match tag with
      | .inl t => P t u
      | .inr (i, j, t) => ∃ a, Relation.ReflTransGen (Step l r) u (a ++ l.take i.val) ∧
          P t (a ++ r.take j.val)
    let B (tag : U) (v : List ℕ) := match tag with
      | .inl t => Q t v
      | .inr (i, j, t) => ∃ b, Relation.ReflTransGen (Step l r) v (l.drop i.val ++ b) ∧
          Q t (r.drop j.val ++ b)
    refine ⟨U, inferInstance, A, B, ?_, ?_⟩
    · simp only [U, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, size]
      rw [pow_succ']
      simp only [Nat.mul_assoc]
      rw [Nat.add_mul 1, Nat.one_mul, Nat.mul_assoc (l.length + 1)]
    intro u v
    rw [more]
    constructor
    · rintro (old | ⟨i, hi, j, hj, a, b, left, right, next⟩)
      · obtain ⟨t, hp, hq⟩ := (cover _ _).mp old
        exact ⟨.inl t, hp, hq⟩
      · obtain ⟨t, hp, hq⟩ := (cover _ _).mp next
        exact ⟨.inr (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩, t),
          ⟨a, left, hp⟩, ⟨b, right, hq⟩⟩
    · rintro ⟨t, hp, hq⟩
      rcases t with t | ⟨i, j, t⟩
      · exact Or.inl ((cover _ _).mpr ⟨t, hp, hq⟩)
      · obtain ⟨a, left, pa⟩ := hp
        obtain ⟨b, right, qb⟩ := hq
        exact Or.inr ⟨i.val, Nat.le_of_lt_succ i.isLt, j.val, Nat.le_of_lt_succ j.isLt,
          a, b, left, right, (cover _ _).mpr ⟨t, pa, qb⟩⟩

lemma run_inside {l r u : List ℕ} {D : List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (x y : List ℕ) (live : D u) : D (x ++ u ++ y) := by
  obtain ⟨f, rfl, run⟩ := (diverges u).mp live
  exact (diverges _).mpr ⟨fun n => x ++ f n ++ y, rfl, fun n => inside x y (run n)⟩

lemma reach_inside {l r u v : List ℕ} (x y : List ℕ)
    (h : Relation.ReflTransGen (Step l r) u v) :
    Relation.ReflTransGen (Step l r) (x ++ u ++ y) (x ++ v ++ y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (inside x y e)

/-- A successful interaction record really gives an infinite derivation.
The two independent preparations commute because they stay on their sides. -/
lemma sound {l r : List ℕ} {D : List ℕ → Prop} {C : ℕ → List ℕ → List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (zero : ∀ u v, C 0 u v ↔ D u ∨ D v)
    (more : ∀ n u v, C (n + 1) u v ↔ C n u v ∨
        ∃ i ≤ l.length, ∃ j ≤ r.length, ∃ a b,
          Relation.ReflTransGen (Step l r) u (a ++ l.take i) ∧
          Relation.ReflTransGen (Step l r) v (l.drop i ++ b) ∧
          C n (a ++ r.take j) (r.drop j ++ b))
    {n : ℕ} {u v : List ℕ} (cut : C n u v) : D (u ++ v) := by
  induction n generalizing u v with
  | zero =>
    rcases (zero _ _).mp cut with h | h
    · simpa using run_inside diverges [] v h
    · simpa using run_inside diverges u [] h
  | succ n ih =>
    rcases (more _ _ _).mp cut with old | ⟨i, _, j, _, a, b, left, right, next⟩
    · exact ih old
    have out : D (a ++ r ++ b) := by
      have e : a ++ r.take j ++ (r.drop j ++ b) = a ++ r ++ b := by
        rw [← List.append_assoc, List.append_assoc a, List.take_append_drop]
      exact e ▸ ih next
    have step : Step l r (a ++ l.take i ++ (l.drop i ++ b)) (a ++ r ++ b) := by
      refine ⟨a, b, ?_, rfl⟩
      rw [← List.append_assoc, List.append_assoc a, List.take_append_drop]
    have crossing := predecessor diverges step out
    have second := along diverges (reach_inside (a ++ l.take i) [] right)
    have first := along diverges (reach_inside [] v left)
    simp only [List.append_nil, List.nil_append] at first second
    exact first (second crossing)

lemma prepare {l r : List ℕ} {D : List ℕ → Prop} {C : ℕ → List ℕ → List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (zero : ∀ u v, C 0 u v ↔ D u ∨ D v)
    (more : ∀ n u v, C (n + 1) u v ↔ C n u v ∨
        ∃ i ≤ l.length, ∃ j ≤ r.length, ∃ a b,
          Relation.ReflTransGen (Step l r) u (a ++ l.take i) ∧
          Relation.ReflTransGen (Step l r) v (l.drop i ++ b) ∧
          C n (a ++ r.take j) (r.drop j ++ b))
    {n : ℕ} {u v x y : List ℕ} (a : Relation.ReflTransGen (Step l r) u x)
    (b : Relation.ReflTransGen (Step l r) v y) (cut : C n x y) : C n u v := by
  induction n with
  | zero =>
    exact (zero _ _).mpr (((zero _ _).mp cut).imp (along diverges a) (along diverges b))
  | succ n ih =>
    apply (more _ _ _).mpr
    rcases (more _ _ _).mp cut with old | ⟨i, hi, j, hj, p, q, left, right, next⟩
    · exact Or.inl (ih old)
    · exact Or.inr ⟨i, hi, j, hj, p, q, a.trans left, b.trans right, next⟩

/-- On a terminating input we may also discard nonempty prefixes.
Remembering the discarded letters lets us replay each actual rewrite. -/
lemma discard {l r z : List ℕ} (h : Acc (fun y x => Step l r x y) z)
    {x v : List ℕ} (eq : z = x ++ v) :
    Acc (fun y u => Step l r u y ∨ ∃ p : List ℕ, p ≠ [] ∧ u = p ++ y) v := by
  induction h generalizing x v with
  | intro z _ ih =>
    suffices ∀ n : ℕ, ∀ a b : List ℕ, z = a ++ b → b.length ≤ n →
        Acc (fun y u => Step l r u y ∨ ∃ p : List ℕ, p ≠ [] ∧ u = p ++ y) b from
      this _ x v eq (Nat.le_refl _)
    intro n
    induction n using Nat.strong_induction_on with
    | h n small =>
      intro a b split len
      constructor
      rintro y (step | ⟨p, hp, hb⟩)
      · have e : Step l r z (a ++ y) := by rw [split]; simpa using inside a [] step
        exact ih _ e (x := a) (v := y) rfl
      · have pos := List.length_pos_iff.mpr hp
        rw [hb, List.length_append] at len
        apply small y.length (by omega) (a ++ p) y _ (Nat.le_refl _)
        rw [split, hb, List.append_assoc]

/-- Finite records exist at every divergent cut, even without the two
hypotheses. Assign all of r to the left at each interaction. On the right
this only discards a prefix, so the process cannot require infinitely
many interactions unless the right side already diverges. -/
lemma complete {l r : List ℕ} {D : List ℕ → Prop} {C : ℕ → List ℕ → List ℕ → Prop}
    (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1)))
    (zero : ∀ u v, C 0 u v ↔ D u ∨ D v)
    (more : ∀ n u v, C (n + 1) u v ↔ C n u v ∨
        ∃ i ≤ l.length, ∃ j ≤ r.length, ∃ a b,
          Relation.ReflTransGen (Step l r) u (a ++ l.take i) ∧
          Relation.ReflTransGen (Step l r) v (l.drop i ++ b) ∧
          C n (a ++ r.take j) (r.drop j ++ b))
    {u v : List ℕ} (live : D (u ++ v)) : ∃ n, C n u v := by
  by_cases h : D v
  · exact ⟨0, (zero _ _).mpr (Or.inr h)⟩
  have acc := discard (accessible diverges h) (x := []) (v := v) rfl
  clear h
  induction acc generalizing u with
  | intro v _ right =>
    by_cases h : D u
    · exact ⟨0, (zero _ _).mpr (Or.inl h)⟩
    have leftAcc := accessible diverges h
    clear h
    induction leftAcc with
    | intro u _ left =>
      obtain ⟨w, step, next⟩ := next_word diverges live
      rcases split_step step with
        ⟨a, e, rfl⟩ | ⟨b, e, rfl⟩ | ⟨a, p, q, b, _, hq, hu, hv, hl, rfl⟩
      · obtain ⟨n, code⟩ := left a e next
        exact ⟨n, prepare diverges zero more (.single e) .refl code⟩
      · obtain ⟨n, code⟩ := right b (Or.inl e) next
        exact ⟨n, prepare diverges zero more .refl (.single e) code⟩
      · obtain ⟨n, code⟩ := right b (Or.inr ⟨q, hq, hv⟩) next
        refine ⟨n + 1, (more _ _ _).mpr (Or.inr ⟨p.length, ?_, r.length, le_rfl,
          a, b, ?_, ?_, ?_⟩)⟩
        · rw [hl, List.length_append]; omega
        · rw [hl, List.take_left, hu]
        · rw [hl, List.drop_left, hv]
        · simpa using code

/-- Pick a cut in a window of length k. The two margins force a rewrite
on each side, even if the original interval reached the end of the word. -/
lemma window {l r z x w y : List ℕ} {k e : ℕ} {C : List ℕ → List ℕ → Prop}
    (ends_bound : ∀ u v : List ℕ, z = u ++ v →
      ((¬ ∃ t, Step l r u t) → u.length ≤ e) ∧ ((¬ ∃ t, Step l r v t) → v.length ≤ e))
    (middle : ∀ a m b : List ℕ, z = a ++ m ++ b →
      (∃ v, Step l r a v) → (∃ v, Step l r b v) →
      (¬ ∃ v, Step l r m v) → k ≤ m.length → ∃ p q, m = p ++ q ∧ C (a ++ p) (q ++ b))
    (eq : z = x ++ w ++ y) (free : ¬ ∃ t, Step l r w t)
    (s : ℕ) (lo : e < s) (hi : s + k + e < w.length) :
    ∃ u v : List ℕ, z = u ++ v ∧ C u v ∧
      x.length + s ≤ u.length ∧ u.length ≤ x.length + s + k := by
  let a := w.take s
  let m := (w.drop s).take k
  let b := (w.drop s).drop k
  have ha : a.length = s := List.length_take.trans (Nat.min_eq_left (by omega))
  have hm : m.length = k := List.length_take.trans
    (Nat.min_eq_left (by rw [List.length_drop]; omega))
  have hb : e < b.length := by simp only [b, List.length_drop]; omega
  have split : w = a ++ m ++ b := by
    rw [List.append_assoc]
    simp only [a, m, b, List.take_append_drop]
  have here : z = x ++ a ++ m ++ (b ++ y) := by rw [eq, split]; simp [List.append_assoc]
  have left : ∃ v, Step l r (x ++ a) v := by
    by_contra no
    have bad := (ends_bound (x ++ a) (m ++ (b ++ y))
      (by rw [here]; simp [List.append_assoc])).1 no
    rw [List.length_append] at bad
    omega
  have right : ∃ v, Step l r (b ++ y) v := by
    by_contra no
    have bad := (ends_bound _ _ here).2 no
    rw [List.length_append] at bad
    omega
  have sub : ¬ ∃ v, Step l r m v := by
    rintro ⟨t, h⟩
    exact free ⟨a ++ t ++ b, by rw [split]; exact inside a b h⟩
  obtain ⟨p, q, mp, code⟩ := middle _ _ _ here left right sub hm.ge
  refine ⟨_, _, ?_, code, ?_, ?_⟩
  · rw [here, mp]
    simp [List.append_assoc]
  · simp only [List.length_append]
    omega
  · rw [mp, List.length_append] at hm
    simp only [List.length_append]
    omega

/-- Disjoint windows must use different transcripts. If an earlier prefix
and a later suffix admit the same transcript, concatenate those two sides
to obtain a strictly shorter divergent word. -/
lemma packing {T : Type} [Fintype T] {P Q : T → List ℕ → Prop}
    {D : List ℕ → Prop} {C : List ℕ → List ℕ → Prop}
    {z : List ℕ} {k e a m : ℕ}
    (minimal : ∀ t, D t → z.length ≤ t.length)
    (valid : ∀ u v, C u v → D (u ++ v))
    (cover : ∀ u v, C u v ↔ ∃ t, P t u ∧ Q t v)
    (windows : ∀ s : ℕ, e < s → s + k + e < m →
      ∃ u v : List ℕ, z = u ++ v ∧ C u v ∧ a + s ≤ u.length ∧ u.length ≤ a + s + k) :
    m ≤ (e + 1) + (Fintype.card T + 1) * (k + 1) + e := by
  apply Nat.le_of_not_lt
  intro long
  let N := Fintype.card T
  let start (i : Fin (N + 1)) := e + 1 + i.val * (k + 1)
  have witness (i : Fin (N + 1)) : ∃ (u v : List ℕ) (t : T),
      z = u ++ v ∧ P t u ∧ Q t v ∧
      a + start i ≤ u.length ∧ u.length ≤ a + start i + k := by
    have hi := Nat.mul_le_mul_right (k + 1) i.isLt
    change i.val.succ * (k + 1) ≤ (Fintype.card T + 1) * (k + 1) at hi
    rw [Nat.succ_mul] at hi
    obtain ⟨u, v, eq, c, lo, up⟩ := windows (start i) (by unfold start; omega)
      (by unfold start; omega)
    obtain ⟨t, hp, hq⟩ := (cover _ _).mp c
    exact ⟨u, v, t, eq, hp, hq, lo, up⟩
  choose U V tag spec using witness
  have different (i j : Fin (N + 1)) (lt : i.val < j.val) : tag i ≠ tag j := by
    intro same
    obtain ⟨_, hp, _, _, up⟩ := spec i
    obtain ⟨eq, _, hq, lo, _⟩ := spec j
    rw [same] at hp
    have short := minimal _ (valid (U i) (V j) ((cover _ _).mpr ⟨tag j, hp, hq⟩))
    rw [eq, List.length_append, List.length_append] at short
    have sep := Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at sep
    unfold start at up lo
    omega
  have inj : Function.Injective tag := by
    intro i j same
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (different i j lt same)
    · exact Fin.ext eq
    · exact False.elim (different j i gt same.symm)
  have impossible := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_fin] at impossible
  exact Nat.not_succ_le_self N impossible

lemma power : Primrec₂ (fun a n : ℕ => a ^ n) := by
  have it : Primrec (fun z : ℕ × ℕ => (fun b => z.1 * b)^[z.2] (1 : ℕ)) :=
    Primrec.nat_iterate (h := fun z : ℕ × ℕ => fun b => z.1 * b) Primrec.snd
      (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  apply it.to₂.of_eq
  intro a n
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']

/-- Neither estimate asks for a stronger uniform conclusion than the target.
A length bound counts nonempty blocks. One more than the same length bound
is a threshold at which no irreducible window can remain. -/
lemma necessary (h : OMA.R_one_rule_srs_termination_decidable_R1_H2_R1.H2) : H1 ∧ H2 := by
  obtain ⟨b, hb, bound⟩ := h
  refine ⟨⟨b, hb, ?_⟩, ⟨fun p => b p + 1, Computable.succ.comp hb, ?_⟩⟩
  · intro l r bin D z live minimal ps y eq free ok
    obtain ⟨f, rfl, run⟩ := live
    have shortest (g : ℕ → List ℕ) (hg : ∀ n, Step l r (g n) (g (n + 1))) :=
      minimal (g 0) ⟨g, rfl, hg⟩
    have size := bound l r bin f run shortest [] ps.flatten y (by simpa using eq) free
    have pos : ∀ p ∈ ps, 0 < p.length := fun p h => List.length_pos_iff.mpr (ok p h).1
    exact (OMA.R_one_rule_srs_termination_decidable_R1_H2_R1.count_blocks ps pos).trans size
  · intro l r bin k D C z live minimal x w y eq _ _ free long
    obtain ⟨f, rfl, run⟩ := live
    have shortest (g : ℕ → List ℕ) (hg : ∀ n, Step l r (g n) (g (n + 1))) :=
      minimal (g 0) ⟨g, rfl, hg⟩
    have size := bound l r bin f run shortest x w y eq free
    exact False.elim ((Nat.not_succ_le_self (b (l, r))) (long.trans size))

theorem main : H1 → H2 → OMA.R_one_rule_srs_termination_decidable_R1_H2_R1.H2 := by
  intro edge interior
  obtain ⟨e, he, exterior⟩ := ends edge
  obtain ⟨h, hh, middle⟩ := interior
  let B (p : List ℕ × List ℕ) :=
    (1 + (p.1.length + 1) * (p.2.length + 1)) ^ h p * 2
  have cb : Computable B := by
    have a : Computable (fun p : List ℕ × List ℕ => p.1.length + 1) :=
      Computable.succ.comp (Primrec.list_length.to_comp.comp Computable.fst)
    have b : Computable (fun p : List ℕ × List ℕ => p.2.length + 1) :=
      Computable.succ.comp (Primrec.list_length.to_comp.comp Computable.snd)
    exact Primrec.nat_mul.to_comp.comp (power.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const 1)
        (Primrec.nat_mul.to_comp.comp a b)) hh) (Computable.const 2)
  refine ⟨fun p => (e p + 1) + (B p + 1) * (h p + 1) + e p, ?_, ?_⟩
  · exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.succ.comp he)
        (Primrec.nat_mul.to_comp.comp (Computable.succ.comp cb) (Computable.succ.comp hh))) he
  intro l r bin f run shortest x w y eq free
  let D := fun u : List ℕ => ∃ f : ℕ → List ℕ, f 0 = u ∧
      ∀ n, Step l r (f n) (f (n + 1))
  let C := Nat.rec (motive := fun _ => List ℕ → List ℕ → Prop)
      (fun u v => D u ∨ D v)
      (fun _ prev u v => prev u v ∨
        ∃ i ≤ l.length, ∃ j ≤ r.length, ∃ a b,
          Relation.ReflTransGen (Step l r) u (a ++ l.take i) ∧
          Relation.ReflTransGen (Step l r) v (l.drop i ++ b) ∧
          prev (a ++ r.take j) (r.drop j ++ b))
  have spec : ∀ u, D u ↔ ∃ g : ℕ → List ℕ, g 0 = u ∧
      ∀ n, Step l r (g n) (g (n + 1)) := fun _ => Iff.rfl
  have live : D (f 0) := ⟨f, rfl, run⟩
  have minimal : ∀ t, D t → (f 0).length ≤ t.length := by
    rintro _ ⟨g, rfl, steps⟩
    exact shortest g steps
  have valid (u v : List ℕ) (c : C (h (l, r)) u v) : D (u ++ v) :=
    sound (C := C) spec (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) c
  obtain ⟨T, inst, P, Q, size, cover⟩ := rectangles (l := l) (r := r) (C := C) (D := D)
    (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (h (l, r))
  have cuts := window (k := h (l, r)) (C := C (h (l, r)))
    (exterior l r bin _ live minimal) (middle l r bin _ live minimal) eq free
  have estimate := packing minimal valid cover cuts
  rw [size] at estimate
  exact estimate

end OMA.R_one_rule_srs_termination_decidable_R1_H2_R1_H2_R1
