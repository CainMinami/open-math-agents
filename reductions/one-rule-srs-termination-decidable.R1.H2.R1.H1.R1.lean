import OMAReductions.R_one_rule_srs_termination_decidable_R1_H2_R1

-- Reduction one-rule-srs-termination-decidable.R1.H2.R1.H1.R1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421951 (parent)
-- Source: https://www.cs.tau.ac.il/~nachum/rtaloop/problems/21.html (one-rule question)
-- Source: https://www.numdam.org/item/ITA_1999__33_3_279_0.pdf (touched positions)

/-!
For a shortest divergent start, take a largest set of disjoint occurrences
whose simultaneous replacement still permits an infinite run. Call this a
layer. Its size is controlled by H1, since contraction of all its outputs
already gives a shortest divergent start.

The gaps are protected. A live step in a gap after firing the layer would
enlarge it. Accessibility on each side and induction on first contacts
force the gap to consist of proper suffixes, a short factor and proper
prefixes. H2 only concerns the two outer products. The same argument
applied to a single interior output gives the restriction on H1.

The lemmas use D for divergence, J for inserting copies after listed
gaps, B for the packing bound, S for this factorization and F for a
protected gap. G also records termination after cutting off either end.
`two_blocks` gives a direct bound outside the two exceptional cases.
`necessary` proves the converse to the reduction with the original bound.
-/

namespace OMA.R_one_rule_srs_termination_decidable_R1_H2_R1_H1_R1

open OMA.S_one_rule_srs_termination_decidable Relation

/-- Improve strictly on undoing all the displayed copies of r.
Only outputs with the stated factorization need to be considered. -/
def H1 : Prop :=
  let D (l r w : List ℕ) := ∃ f : ℕ → List ℕ, f 0 = w ∧
    ∀ n, Step l r (f n) (f (n + 1))
  let J (c : List ℕ) (ps : List (List ℕ)) := ps.flatMap (fun p => p ++ c)
  let shape (l w : List ℕ) :=
    ∃ (us vs : List (List ℕ)) (a c b : List ℕ),
      w = us.flatten ++ c ++ vs.flatten ∧ l = a ++ c ++ b ∧ c.length < l.length ∧
      (∀ t ∈ us, t ≠ [] ∧ ∃ p, p ≠ [] ∧ l = p ++ t) ∧
      (∀ t ∈ vs, t ≠ [] ∧ ∃ q, q ≠ [] ∧ l = t ++ q)
  ∃ k : List ℕ × List ℕ → ℕ, Computable k ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    l ≠ [] → l.length < r.length → (¬∃ u, Step l r r u) →
    shape l r → ∀ (ps : List (List ℕ)) (z : List ℕ),
    k (l,r) < ps.length → D l r (J r ps ++ z) →
    ∃ v, D l r v ∧ v.length + ps.length * (r.length - l.length) < (J r ps ++ z).length

/-- Bound disjoint matches inside products of proper prefixes or
proper suffixes. Rewrites in the product would stop all divergence
after the two flanks have been prepared independently. -/
def H2 : Prop :=
  let D (l r w : List ℕ) := ∃ f : ℕ → List ℕ, f 0 = w ∧
    ∀ n, Step l r (f n) (f (n + 1))
  let J (c : List ℕ) (ps : List (List ℕ)) := ps.flatMap (fun p => p ++ c)
  let frame (l r w t : List ℕ) :=
    ∃ a b x y : List ℕ, w = a ++ t ++ b ∧
      ReflTransGen (Step l r) a x ∧ ReflTransGen (Step l r) b y ∧ D l r (x ++ t ++ y) ∧
      ∀ u, Step l r t u → ¬ D l r (x ++ u ++ y)
  let pure (l t : List ℕ) :=
    ∃ ps : List (List ℕ), t = ps.flatten ∧
      ((∀ u ∈ ps, u ≠ [] ∧ ∃ v, v ≠ [] ∧ l = v ++ u) ∨
       (∀ u ∈ ps, u ≠ [] ∧ ∃ v, v ≠ [] ∧ l = u ++ v))
  ∃ k : List ℕ × List ℕ → ℕ, Computable k ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    l ≠ [] → l.length < r.length → (¬∃ u, Step l r r u) →
    (∃ p a b : List ℕ, p ≠ [] ∧ a ≠ [] ∧ b ≠ [] ∧ l = p ++ a ∧ l = b ++ p) →
    ∀ w t, D l r w → (∀ v, D l r v → w.length ≤ v.length) →
    frame l r w t → pure l t →
    ∀ (ps : List (List ℕ)) (z : List ℕ), t = J l ps ++ z → ps.length ≤ k (l,r)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424586 (via LTS Wiki)
-- Credit: @winsid96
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

section Packing

variable {l r : List ℕ} {J : List ℕ → List (List ℕ) → List ℕ}
  {B : List ℕ → ℕ → Prop}
  (join : ∀ c ps, J c ps = ps.flatMap (fun p => p ++ c))
  (bound : ∀ w n, B w n ↔ ∀ ps z, w = J l ps ++ z → ps.length ≤ n)

include join in
lemma put (c x : List ℕ) (xs : List (List ℕ)) :
    J c (x::xs) = x ++ c ++ J c xs := by
  rw [join, join, List.flatMap_cons]

include join in
lemma together (c : List ℕ) (xs ys : List (List ℕ)) :
    J c (xs ++ ys) = J c xs ++ J c ys := by
  simp only [join, List.flatMap_append]

include join in
lemma length_join (c : List ℕ) (ps : List (List ℕ)) :
    (J c ps).length = ps.flatten.length + ps.length * c.length := by
  induction ps with
  | nil => simp [join]
  | cons p ps ih =>
    rw [put join, List.length_append, List.length_append, ih, List.length_cons,
      List.flatten_cons, List.length_append, Nat.succ_mul]
    omega

include join in
lemma cost {l r : List ℕ} (le : l.length ≤ r.length)
    (ps : List (List ℕ)) (z : List ℕ) :
    (J l ps ++ z).length + ps.length * (r.length - l.length) = (J r ps ++ z).length := by
  rw [List.length_append, List.length_append, length_join join, length_join join,
    Nat.mul_sub_left_distrib]
  have := Nat.mul_le_mul_left ps.length le
  omega

include join in
lemma layer (ps : List (List ℕ)) (l r : List ℕ) :
    ReflTransGen (Step l r) (J l ps) (J r ps) := by
  induction ps with
  | nil => simp only [join, List.flatMap_nil]; exact .refl
  | cons x xs ih =>
    rw [put join, put join]
    refine .head (b := x ++ r ++ J l xs) ⟨x, J l xs, rfl, rfl⟩ ?_
    exact ReflTransGen.lift (p := Step l r) (fun t => x ++ r ++ t)
      (fun _ _ e => by simpa using inside (x ++ r) [] e) _ _ ih

include join bound in
lemma subword {t : List ℕ} {n : ℕ} (x y : List ℕ) (p : B (x ++ t ++ y) n) : B t n := by
  apply (bound ..).mpr
  rintro (_ | ⟨u, us⟩) z rfl
  · exact Nat.zero_le n
  · have h := (bound ..).mp p ((x ++ u) :: us) (z ++ y)
      (by simp [put join, List.append_assoc])
    exact h

include join bound in
lemma short {w : List ℕ} (h : w.length < l.length) : B w 0 := by
  apply (bound ..).mpr
  rintro (_ | ⟨u, us⟩) z rfl
  · exact le_rfl
  · simp only [put join, List.length_append] at h
    omega

include join bound in
lemma singleton (hl : l ≠ []) : B l 1 := by
  apply (bound ..).mpr
  intro ps z e
  have h := congrArg List.length e
  rw [List.length_append, length_join join] at h
  by_contra! big
  have := Nat.mul_le_mul_right l.length (show 2 ≤ ps.length by omega)
  have := List.length_pos_iff.mpr hl
  omega

include join bound in
lemma combine {x y : List ℕ} {a b : ℕ} (p : B x a) (q : B y b) :
    B (x ++ y) (a+b+1) := by
  apply (bound ..).mpr
  intro ps z eq
  induction ps generalizing x a with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    rw [put join, List.append_assoc (u ++ l)] at eq
    rw [List.length_cons]
    rcases List.append_eq_append_iff.mp eq with ⟨t, _, e⟩ | ⟨t, e, h⟩
    · rw [e, ← List.append_assoc] at q
      have h := subword join bound t z q
      have := (bound ..).mp h us [] (by simp)
      omega
    · rw [e] at p
      have one := (bound ..).mp p [u] t (by simp [join])
      have small : B t (a-1) := by
        apply (bound ..).mpr
        intro zs rest h
        have v := (bound ..).mp p (u::zs) rest (by simp [put join, h, List.append_assoc])
        rw [List.length_cons] at v
        omega
      have := ih small h.symm
      simp only [List.length_singleton] at one
      omega

include join in
lemma collect (ps : List (List ℕ)) (steps : ∀ p ∈ ps, ∃ u, Step l r p u) (a : List ℕ) :
    ∃ (xs : List (List ℕ)) (t : List ℕ),
      xs.length = ps.length ∧ a ++ ps.flatten = J l xs ++ t := by
  induction ps generalizing a with
  | nil => exact ⟨[], a, rfl, by simp [join]⟩
  | cons p ps ih =>
    obtain ⟨_, x, y, rfl, _⟩ := steps p (by simp)
    obtain ⟨xs, t, e, h⟩ := ih (fun u hu => steps u (by simp [hu])) y
    refine ⟨(a++x)::xs, t, by simp [e], ?_⟩
    simp [put join, List.append_assoc, h]

include join bound in
lemma translate (hl : l ≠ []) (r w : List ℕ) (n : ℕ) : B w n ↔
    ∀ (pieces : List (List ℕ)) (rest : List ℕ), w = pieces.flatten ++ rest →
    (∀ u ∈ pieces, 0 < u.length ∧ ∃ v, Step l r u v) → pieces.length ≤ n := by
  constructor
  · intro h ps rest e ok
    obtain ⟨xs, t, he, hx⟩ := collect join ps (fun u hu => (ok u hu).2) []
    rw [List.nil_append] at hx
    rw [← he]
    exact (bound ..).mp h xs (t ++ rest) (by rw [e, hx, List.append_assoc])
  · intro h
    apply (bound ..).mpr
    intro ps rest e
    let xs := ps.map fun p => p ++ l
    have eq : w = xs.flatten ++ rest := by
      simpa [xs, join, List.flatMap_def] using e
    have ok (u) (hu : u ∈ xs) : 0 < u.length ∧ ∃ v, Step l r u v := by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
      have := List.length_pos_iff.mpr hl
      refine ⟨by simp; omega, x ++ r, x, [], by simp, by simp⟩
    simpa [xs] using h xs rest eq ok

end Packing

lemma same_length {l r : List ℕ} (bin : ∀ a ∈ l ++ r, a ≤ 1)
    (hlen : l.length = r.length) (ne : l ≠ r)
    (f : ℕ → List ℕ) (path : ∀ n, Step l r (f n) (f (n+1))) : False := by
  let val (w : List ℕ) := w.foldr (fun a n => a % 2 + 2*n) 0
  have add (x y : List ℕ) : val (x ++ y) = val x + 2^x.length * val y := by
    induction x with
    | nil => simp [val]
    | cons a x ih =>
      change a % 2 + 2*val (x ++ y) = (a % 2 + 2*val x) + 2^(x.length+1) * val y
      rw [ih, pow_succ', Nat.mul_add, Nat.mul_assoc]
      omega
  have limit (x : List ℕ) : val x < 2^x.length := by
    induction x with
    | nil => simp [val]
    | cons a x ih =>
      change a % 2 + 2*val x < 2^(x.length+1)
      rw [pow_succ']
      omega
  have inj (x y : List ℕ) (h : x.length = y.length) (e : val x = val y)
      (bits : ∀ a ∈ x ++ y, a ≤ 1) : x = y := by
    induction x generalizing y with
    | nil => exact (List.eq_nil_of_length_eq_zero h.symm).symm
    | cons a x ih =>
      cases y with
      | nil => simp at h
      | cons b y =>
        have a2 := bits a (by simp)
        have b2 := bits b (by simp)
        change a % 2 + 2*val x = b % 2 + 2*val y at e
        have ab : a = b := by omega
        rw [ab]
        apply congrArg (List.cons b)
        apply ih _ (by simpa using h) (by omega)
        intro z hz
        apply bits z
        simp only [List.mem_append, List.mem_cons] at hz ⊢
        exact hz.elim (fun p => Or.inl (Or.inr p)) (fun p => Or.inr (Or.inr p))
  have same (n) : (f n).length = (f 0).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨x, y, a, b⟩ := path n
      rw [b, ← ih, a]
      simp [hlen]
  have neq : val l ≠ val r := fun e => ne (inj l r hlen e bin)
  rcases lt_or_gt_of_ne neq with up | down
  · have grows (n : ℕ) : val (f n) < val (f (n+1)) := by
      obtain ⟨x, y, h, e⟩ := path n
      rw [h, e, List.append_assoc, List.append_assoc]
      simp only [add, hlen]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
        (Nat.add_lt_add_right up _) (by exact Nat.two_pow_pos _)) _
    have low (n : ℕ) : n ≤ val (f n) := by
      induction n with
      | zero => omega
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grows n))
    let n := 2^(f 0).length
    have bound := limit (f n)
    rw [same] at bound
    exact (low n).not_gt bound
  · have drops (n : ℕ) : val (f (n+1)) < val (f n) := by
      obtain ⟨x, y, h, e⟩ := path n
      rw [h, e, List.append_assoc, List.append_assoc]
      simp only [add, hlen]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
        (Nat.add_lt_add_right down _) (by exact Nat.two_pow_pos _)) _
    have high (n : ℕ) : val (f n) + n ≤ val (f 0) := by
      induction n with
      | zero => omega
      | succ n ih => have := drops n; omega
    have := high (val (f 0) + 1)
    omega

lemma wrap {l r x y : List ℕ} (a b : List ℕ) (h : ReflTransGen (Step l r) x y) :
    ReflTransGen (Step l r) (a ++ x ++ b) (a ++ y ++ b) := by
  induction h with
  | refl => exact .refl
  | tail _ t ih => exact ih.tail (inside a b t)

lemma pair_step {l r a b x y : List ℕ} (t : List ℕ)
    (p : ReflTransGen (Step l r) a x) (q : ReflTransGen (Step l r) b y) :
    ReflTransGen (Step l r) (a ++ t ++ b) (x ++ t ++ y) := by
  refine ReflTransGen.trans (b := x ++ t ++ b) ?_ ?_
  · simpa [List.append_assoc] using wrap [] (t ++ b) p
  · simpa using wrap (x ++ t) [] q

section Gaps

variable {l r : List ℕ} {D S : List ℕ → Prop} {F : List ℕ → List ℕ → Prop}
  (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
    ∀ n, Step l r (f n) (f (n + 1)))
  (shape : ∀ w, S w ↔
    ∃ (us vs : List (List ℕ)) (a c b : List ℕ),
    w = us.flatten ++ c ++ vs.flatten ∧ l = a ++ c ++ b ∧ c.length < l.length ∧
    (∀ t ∈ us, t ≠ [] ∧ ∃ p, p ≠ [] ∧ l = p ++ t) ∧
    (∀ t ∈ vs, t ≠ [] ∧ ∃ q, q ≠ [] ∧ l = t ++ q))
  (frame : ∀ w t, F w t ↔
    ∃ a b x y : List ℕ, w = a ++ t ++ b ∧
      ReflTransGen (Step l r) a x ∧ ReflTransGen (Step l r) b y ∧ D (x ++ t ++ y) ∧
      ∀ u, Step l r t u → ¬ D (x ++ u ++ y))
  {G : List ℕ → List ℕ → List ℕ → Prop}
  (guard : ∀ x t y, G x t y ↔
    D (x ++ t ++ y) ∧ (∀ u, Step l r t u → ¬ D (x ++ u ++ y)) ∧
    ∀ a b, t = a ++ b → (b ≠ [] → ¬ D (x ++ a)) ∧ (a ≠ [] → ¬ D (b ++ y)))

include frame in
lemma narrow {w t : List ℕ} (a b : List ℕ) (h : F w (a ++ t ++ b)) : F w t := by
  obtain ⟨u, v, x, y, e, p, q, live, blocked⟩ := (frame ..).mp h
  apply (frame ..).mpr
  refine ⟨u ++ a, b ++ v, x ++ a, b ++ y, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.append_assoc] using e
  · simpa using wrap [] a p
  · simpa using wrap b [] q
  · simpa [List.append_assoc] using live
  · intro z s d
    exact blocked _ (inside a b s) (by simpa [List.append_assoc] using d)

include shape in
lemma core {a b t : List ℕ} (e : l = a ++ t ++ b) (h : t.length < l.length) :
    S t := (shape t).mpr ⟨[], [], a, t, b, by simp, e, h, by simp, by simp⟩

include shape in
lemma add_front {a t p : List ℕ} (ha : a ≠ []) (hp : p ≠ []) (eq : l = a ++ p)
    (h : S t) : S (p ++ t) := by
  obtain ⟨us, vs, x, c, y, rfl, e, hc, left, right⟩ := (shape ..).mp h
  apply (shape ..).mpr
  refine ⟨p::us, vs, x, c, y, by simp [List.append_assoc], e, hc, ?_, right⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | g
  · exact ⟨hp, a, ha, eq⟩
  · exact left t g

include shape in
lemma add_back {p t b : List ℕ} (hp : p ≠ []) (hb : b ≠ []) (eq : l = p ++ b)
    (h : S t) : S (t ++ p) := by
  obtain ⟨us, vs, x, c, y, rfl, e, hc, left, right⟩ := (shape ..).mp h
  apply (shape ..).mpr
  refine ⟨us, vs ++ [p], x, c, y, by simp [List.append_assoc], e, hc, left, ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with g | g
  · exact right t g
  · obtain rfl := List.mem_singleton.mp g
    exact ⟨hp, b, hb, eq⟩

include guard diverges in
lemma shift_front {a b c t y : List ℕ} (h : G (a ++ b) (c ++ t) y)
    (e : l = b ++ c) (d : D (a ++ r ++ t ++ y)) : G (a ++ r) t y := by
  obtain ⟨_, no, ends⟩ := (guard ..).mp h
  have replace (v : List ℕ) :
      Step l r (a ++ b ++ (c ++ v)) (a ++ r ++ v) :=
    ⟨a, v, by simp [e, List.append_assoc], rfl⟩
  apply (guard ..).mpr
  refine ⟨d, ?_, ?_⟩
  · intro u s p
    exact no _ (by simpa using inside c [] s)
      (predecessor diverges (by simpa using inside [] y (replace u)) p)
  · intro u v f
    have old := ends (c ++ u) v (by rw [f, List.append_assoc])
    exact ⟨fun hv p => old.1 hv (predecessor diverges (replace u) p),
      fun hu => old.2 (by simp [hu])⟩

include guard diverges in
lemma shift_back {x t a b c : List ℕ} (h : G x (t ++ a) (b ++ c))
    (e : l = a ++ b) (d : D (x ++ t ++ (r ++ c))) : G x t (r ++ c) := by
  obtain ⟨_, no, ends⟩ := (guard ..).mp h
  have replace (v : List ℕ) :
      Step l r (v ++ a ++ (b ++ c)) (v ++ (r ++ c)) :=
    ⟨v, c, by simp [e, List.append_assoc], by simp [List.append_assoc]⟩
  apply (guard ..).mpr
  refine ⟨d, ?_, ?_⟩
  · intro u s p
    apply no (u ++ a) (by simpa using inside [] a s)
    apply predecessor diverges _ p
    simpa [List.append_assoc] using replace (x ++ u)
  · intro u v f
    have old := ends u (v ++ a) (by rw [f, List.append_assoc])
    exact ⟨fun hv => old.1 (by simp [hv]),
      fun hu p => old.2 hu (predecessor diverges (replace v) p)⟩

include guard diverges in
lemma advance {x t y a b : List ℕ} (h : G x t y) (lft : ReflTransGen (Step l r) x a)
    (rgt : ReflTransGen (Step l r) y b) (live : D (a ++ t ++ b)) : G a t b := by
  obtain ⟨_, no, ends⟩ := (guard ..).mp h
  apply (guard ..).mpr
  refine ⟨live, fun u s p => no u s (along diverges (pair_step u lft rgt) p), ?_⟩
  intro u v e
  obtain ⟨i, j⟩ := ends u v e
  constructor
  · intro hv p
    exact i hv (along diverges (by simpa using wrap [] u lft) p)
  · intro hu p
    exact j hu (along diverges (by simpa using wrap v [] rgt) p)

-- Between successive contacts with t each side can take only finitely many
-- steps. A contact peels off a proper suffix on the left, a proper prefix on
-- the right, or covers the remaining interval in a single step.
include diverges shape guard in
lemma parse (hl : l ≠ []) {x t y : List ℕ} (h : G x t y) : S t := by
  generalize hn : t.length = n
  induction n using Nat.strong_induction_on generalizing x t y with
  | h n ih =>
    by_cases empty : t = []
    · subst t
      exact core shape (a := []) (b := l) (by simp) (List.length_pos_iff.mpr hl)
    have sides := ((guard ..).mp h).2.2
    have ax := accessible diverges (u := x)
      (by simpa using (sides [] t (by simp)).1 empty)
    have ay := accessible diverges (u := y)
      (by simpa using (sides t [] (by simp)).2 empty)
    clear sides
    induction ax generalizing y with
    | intro x _ ix =>
      induction ay with
      | intro y _ iy =>
        obtain ⟨w, s, d⟩ := next_word diverges ((guard ..).mp h).1
        rcases split_step s with ⟨v, p, rfl⟩ | ⟨v, p, rfl⟩ |
          ⟨a, p, q, b, hp, hq, e, rfl, eq, rfl⟩
        · rcases split_step p with ⟨u, e, rfl⟩ | ⟨u, e, rfl⟩ |
            ⟨a, p, q, b, hp, hq, rfl, rfl, eq, rfl⟩
          · exact ix u e (advance diverges guard h (.single e) .refl d)
              (Acc.intro y (by assumption))
          · exact (((guard ..).mp h).2.1 u e d).elim
          · have small := shift_front diverges guard h eq d
            apply add_front shape hp hq eq
            have := List.length_pos_iff.mpr hq
            rw [List.length_append] at hn
            exact ih b.length (by omega) small rfl
        · exact iy _ p (advance diverges guard h .refl (.single p) d)
        · rcases List.append_eq_append_iff.mp e with ⟨u, rfl, rfl⟩ | ⟨u, _, f⟩
          · have small := shift_back diverges guard h eq
              (by simpa [List.append_assoc] using d)
            apply add_back shape hp hq eq
            have := List.length_pos_iff.mpr hp
            rw [List.length_append] at hn
            exact ih u.length (by omega) small rfl
          · rw [f] at eq
            apply core shape eq
            have := List.length_pos_iff.mpr hq
            rw [eq, List.length_append, List.length_append]
            omega

include diverges frame guard in
lemma frame_guard {w t : List ℕ}
    (least : ∀ v, D v → w.length ≤ v.length) (h : F w t) : ∃ x y, G x t y := by
  obtain ⟨a, b, x, y, rfl, p, q, d, blocked⟩ := (frame ..).mp h
  refine ⟨x, y, (guard ..).mpr ⟨d, blocked, ?_⟩⟩
  rintro u v rfl
  constructor
  · intro hv hit
    have := List.length_pos_iff.mpr hv
    have len := least (a ++ u) (along diverges (by simpa using wrap [] u p) hit)
    simp only [List.length_append] at len
    omega
  · intro hu hit
    have := List.length_pos_iff.mpr hu
    have len := least (v ++ b) (along diverges (by simpa using wrap v [] q) hit)
    simp only [List.length_append] at len
    omega

include diverges in
lemma enlarge {t : List ℕ} (a b : List ℕ) (d : D t) : D (a ++ t ++ b) := by
  obtain ⟨f, rfl, p⟩ := (diverges ..).mp d
  exact (diverges ..).mpr ⟨fun n => a ++ f n ++ b, rfl, fun n => inside a b (p n)⟩

include diverges guard in
lemma output_guard {x y : List ℕ} (hx : x ≠ []) (hy : y ≠ [])
    (normal : ¬∃ u, Step l r r u) (least : ∀ v, D v → (x ++ l ++ y).length ≤ v.length)
    (d : D (x ++ r ++ y)) : G x r y := by
  apply (guard ..).mpr
  refine ⟨d, fun u s => (normal ⟨u, s⟩).elim, ?_⟩
  intro a b e
  constructor
  · intro _ bad
    have hit : D (x ++ r) := by simpa [e, List.append_assoc] using enlarge diverges [] b bad
    have len := least (x ++ l)
      (predecessor diverges ⟨x, [], by simp, by simp⟩ hit)
    have := List.length_pos_iff.mpr hy
    rw [List.length_append] at len
    omega
  · intro _ bad
    have hit : D (r ++ y) := by simpa [e, List.append_assoc] using enlarge diverges a [] bad
    have len := least (l ++ y)
      (predecessor diverges ⟨[], y, by simp, by simp⟩ hit)
    have := List.length_pos_iff.mpr hx
    simp only [List.length_append] at len
    omega

include shape in
lemma border (h : S l) :
    ∃ p a b : List ℕ, p ≠ [] ∧ a ≠ [] ∧ b ≠ [] ∧ l = p ++ a ∧ l = b ++ p := by
  obtain ⟨us, vs, _, c, _, e, _, small, left, right⟩ := (shape ..).mp h
  cases us with
  | cons p ps =>
    obtain ⟨hp, b, hb, eq⟩ := left p (by simp)
    have f : l = p ++ (ps.flatten ++ c ++ vs.flatten) := by
      simpa [List.append_assoc] using e
    refine ⟨p, ps.flatten ++ c ++ vs.flatten, b, hp, ?_, hb, f, eq⟩
    intro zero
    rw [zero, List.append_nil] at f
    have := List.length_pos_iff.mpr hb
    have len := congrArg List.length eq
    rw [List.length_append] at len
    rw [f] at len
    omega
  | nil =>
    induction vs using List.reverseRecOn with
    | nil =>
      have same : l = c := by simpa using e
      exact (small.ne (congrArg List.length same.symm)).elim
    | append_singleton vs p _ =>
      obtain ⟨hp, a, ha, eq⟩ := right p (by simp)
      have f : l = c ++ vs.flatten ++ p := by simpa [List.append_assoc] using e
      refine ⟨p, a, c ++ vs.flatten, hp, ha, ?_, eq, f⟩
      intro zero
      rw [zero, List.nil_append] at f
      have := List.length_pos_iff.mpr ha
      have len := congrArg List.length eq
      rw [List.length_append] at len
      rw [f] at len
      omega

-- Any internal redex that destroys all infinite runs, even after the
-- flanks have evolved, forces a nonempty proper border.
include diverges shape frame guard in
lemma frame_shape (hl : l ≠ []) {w t : List ℕ}
    (least : ∀ v, D v → w.length ≤ v.length) (h : F w t) : S t := by
  obtain ⟨x, y, g⟩ := frame_guard diverges frame guard least h
  exact parse diverges shape guard hl g

include diverges shape guard in
lemma active (hl : l ≠ []) (normal : ¬∃ u, Step l r r u)
    {x y : List ℕ} (hx : x ≠ []) (hy : y ≠ [])
    (least : ∀ v, D v → (x ++ l ++ y).length ≤ v.length)
    (d : D (x ++ r ++ y)) : S r :=
  parse diverges shape guard hl (output_guard diverges guard hx hy normal least d)

lemma unique_step {u : List ℕ} (s : Step l r l u) : u = r := by
  obtain ⟨a, b, e, rfl⟩ := s
  have len := congrArg List.length e
  simp only [List.length_append] at len
  rw [List.eq_nil_of_length_eq_zero (show a.length = 0 by omega),
    List.eq_nil_of_length_eq_zero (show b.length = 0 by omega)]
  simp

include diverges shape frame guard in
lemma middle (hl : l ≠ []) (normal : ¬∃ u, Step l r r u)
    {x y : List ℕ} (hx : x ≠ []) (hy : y ≠ []) (d : D (x ++ l ++ y))
    (least : ∀ v, D v → (x ++ l ++ y).length ≤ v.length) :
    S r ∨ ∃ p a b : List ℕ, p ≠ [] ∧ a ≠ [] ∧ b ≠ [] ∧ l = p ++ a ∧ l = b ++ p := by
  by_cases live : D (x ++ r ++ y)
  · exact Or.inl (active diverges shape guard hl normal hx hy least live)
  right
  apply border shape
  apply frame_shape diverges shape frame guard hl least
  apply (frame ..).mpr
  exact ⟨x, y, x, y, rfl, .refl, .refl, d, fun u s => by rw [unique_step s]; exact live⟩

end Gaps

section Layers

variable {l r : List ℕ} {J : List ℕ → List (List ℕ) → List ℕ}
  {B : List ℕ → ℕ → Prop}
  (join : ∀ c ps, J c ps = ps.flatMap (fun p => p ++ c))
  (bound : ∀ w n, B w n ↔ ∀ ps z, w = J l ps ++ z → ps.length ≤ n)
  {D S : List ℕ → Prop} {F : List ℕ → List ℕ → Prop}
  (diverges : ∀ u, D u ↔ ∃ f : ℕ → List ℕ, f 0 = u ∧
    ∀ n, Step l r (f n) (f (n + 1)))
  (shape : ∀ w, S w ↔
    ∃ (us vs : List (List ℕ)) (a c b : List ℕ),
    w = us.flatten ++ c ++ vs.flatten ∧ l = a ++ c ++ b ∧ c.length < l.length ∧
    (∀ t ∈ us, t ≠ [] ∧ ∃ p, p ≠ [] ∧ l = p ++ t) ∧
    (∀ t ∈ vs, t ≠ [] ∧ ∃ q, q ≠ [] ∧ l = t ++ q))
  (frame : ∀ w t, F w t ↔
    ∃ a b x y : List ℕ, w = a ++ t ++ b ∧
      ReflTransGen (Step l r) a x ∧ ReflTransGen (Step l r) b y ∧ D (x ++ t ++ y) ∧
      ∀ u, Step l r t u → ¬ D (x ++ u ++ y))
  {G : List ℕ → List ℕ → List ℕ → Prop}
  (guard : ∀ x t y, G x t y ↔
    D (x ++ t ++ y) ∧ (∀ u, Step l r t u → ¬ D (x ++ u ++ y)) ∧
    ∀ a b, t = a ++ b → (b ≠ [] → ¬ D (x ++ a)) ∧ (a ≠ [] → ¬ D (b ++ y)))

include join in
lemma middle_split (a b : List ℕ) (ps : List (List ℕ)) (z : List ℕ) :
    J l (a::b::ps) ++ z = a ++ l ++ b ++ l ++ (J l ps ++ z) := by
  simp [put join, List.append_assoc]

include join in
lemma has_match (hl : l ≠ []) (c : List ℕ) (ps : List (List ℕ)) (z : List ℕ) :
    J l (c::ps) ++ z ≠ [] := by simp [put join, hl]

-- Unconditional bound in the absence of both exceptional patterns.
include join bound diverges shape frame guard in
lemma two_blocks (hl : l ≠ []) (normal : ¬∃ u, Step l r r u)
    (unbordered : ¬∃ p a b : List ℕ, p ≠ [] ∧ a ≠ [] ∧ b ≠ [] ∧ l = p ++ a ∧ l = b ++ p)
    (outside : ¬ S r) {w : List ℕ} (d : D w)
    (least : ∀ v, D v → w.length ≤ v.length) : B w 2 := by
  apply (bound ..).mpr
  rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩) z eq
  · decide
  · exact Nat.le_succ _
  · exact le_rfl
  rw [eq, middle_split join] at d least
  exact ((middle diverges shape frame guard hl normal
    (show a ++ l ++ b ≠ [] by simp [hl]) (has_match join hl c cs z) d least).elim
    outside unbordered).elim

-- Use only sets of pairwise disjoint steps whose simultaneous application
-- preserves divergence. The empty set is always admissible.
include join in
lemma maximal (hl : l ≠ []) {w : List ℕ} (d : D w) :
    ∃ ps z, w = J l ps ++ z ∧ D (J r ps ++ z) ∧
      ∀ qs t, w = J l qs ++ t → D (J r qs ++ t) → qs.length ≤ ps.length := by
  classical
  let P (n : ℕ) := ∃ ps z, w = J l ps ++ z ∧ D (J r ps ++ z) ∧ ps.length = n
  have p : P 0 := ⟨[], w, by simp [join], by simpa [join] using d, rfl⟩
  obtain ⟨ps, z, e, ok, size⟩ := Nat.findGreatest_spec (Nat.zero_le w.length) p
  refine ⟨ps, z, e, ok, ?_⟩
  intro qs t f live
  rw [size]
  apply Nat.le_findGreatest _ (show P qs.length from ⟨qs, t, f, live, rfl⟩)
  rw [f, List.length_append, length_join join]
  have := Nat.le_mul_of_pos_right qs.length (List.length_pos_iff.mpr hl)
  omega

include join frame in
lemma last_gap {ps : List (List ℕ)} {z : List ℕ} (live : D (J r ps ++ z))
    (max : ∀ qs t, J l ps ++ z = J l qs ++ t → D (J r qs ++ t) →
      qs.length ≤ ps.length) : F (J l ps ++ z) z := by
  apply (frame ..).mpr
  refine ⟨J l ps, [], J r ps, [], by simp, layer join ps l r, .refl, by simpa, ?_⟩
  rintro u ⟨x, y, rfl, rfl⟩ d
  have one (k : List ℕ) : J k [x] = x ++ k := by simp [join]
  have h := max (ps ++ [x]) y (by simp [together join, one, List.append_assoc])
    (by simpa [together join, one, List.append_assoc] using d)
  simp at h

include join frame in
lemma inner_gap {ps : List (List ℕ)} {z : List ℕ} (live : D (J r ps ++ z))
    (max : ∀ qs t, J l ps ++ z = J l qs ++ t → D (J r qs ++ t) →
      qs.length ≤ ps.length) (g : List ℕ) (hg : g ∈ ps) : F (J l ps ++ z) g := by
  obtain ⟨xs, ys, rfl⟩ := List.mem_iff_append.mp hg
  apply (frame ..).mpr
  have right : ReflTransGen (Step l r) (l ++ J l ys ++ z) (r ++ J r ys ++ z) := by
    refine .head (b := r ++ J l ys ++ z) ⟨[], J l ys ++ z, ?_, ?_⟩ (wrap r z (layer join ys l r))
    · simp [List.append_assoc]
    · simp [List.append_assoc]
  refine ⟨J l xs, l ++ J l ys ++ z, J r xs, r ++ J r ys ++ z,
    by simp [together join, put join, List.append_assoc], layer join xs l r, right,
    by simpa [together join, put join, List.append_assoc] using live, ?_⟩
  rintro u ⟨x, y, rfl, rfl⟩ d
  have h := max (xs ++ x::y::ys) z (by simp [together join, put join, List.append_assoc])
    (by simpa [together join, put join, List.append_assoc] using d)
  simp at h

include join diverges shape guard in
lemma large_layer (hl : l ≠ []) (normal : ¬∃ u, Step l r r u)
    {ps : List (List ℕ)} {z : List ℕ} (live : D (J r ps ++ z))
    (least : ∀ v, D v → (J l ps ++ z).length ≤ v.length) (many : 2 < ps.length) :
    S r := by
  match ps with
  | [] | [_] | [_, _] => simp at many
  | a::b::c::cs =>
    rw [middle_split join] at live least
    have p : ReflTransGen (Step l r) (a ++ l ++ b) (a ++ r ++ b) :=
      .single ⟨a, b, rfl, rfl⟩
    have q : ReflTransGen (Step l r) (J l (c::cs) ++ z) (J r (c::cs) ++ z) := by
      simpa using wrap [] z (layer join (c::cs) l r)
    exact active diverges shape guard hl normal
      (show a ++ l ++ b ≠ [] by simp [hl]) (has_match join hl c cs z) least
      (along diverges (pair_step r p q) live)

include join diverges shape guard in
lemma layer_bound (hl : l ≠ []) (grow : l.length < r.length)
    (normal : ¬∃ u, Step l r r u) {k : ℕ}
    (improve : S r → ∀ ps z, k < ps.length → D (J r ps ++ z) →
      ∃ v, D v ∧ v.length + ps.length * (r.length - l.length) < (J r ps ++ z).length)
    {ps : List (List ℕ)} {z : List ℕ} (live : D (J r ps ++ z))
    (least : ∀ v, D v → (J l ps ++ z).length ≤ v.length) : ps.length ≤ k + 2 := by
  by_contra! big
  have h := large_layer join diverges shape guard hl normal live least (by omega)
  obtain ⟨v, d, shorter⟩ := improve h ps z (by omega) live
  rw [← cost join grow.le] at shorter
  have := least v d
  omega

include join bound diverges shape frame guard in
lemma gap_bound (hl : l ≠ []) {w : List ℕ} (least : ∀ v, D v → w.length ≤ v.length)
    {m : ℕ}
    (pure : (∃ p a b : List ℕ, p ≠ [] ∧ a ≠ [] ∧ b ≠ [] ∧ l = p ++ a ∧ l = b ++ p) →
      ∀ t, F w t → (∃ ps : List (List ℕ), t = ps.flatten ∧
        ((∀ u ∈ ps, u ≠ [] ∧ ∃ v, v ≠ [] ∧ l = v ++ u) ∨
         (∀ u ∈ ps, u ≠ [] ∧ ∃ v, v ≠ [] ∧ l = u ++ v))) → B t m)
    {t : List ℕ} (h : F w t) : B t (2*m+2) := by
  by_cases bor : ∃ p a b : List ℕ, p ≠ [] ∧ a ≠ [] ∧ b ≠ [] ∧ l = p ++ a ∧ l = b ++ p
  · obtain ⟨us, vs, _, c, _, rfl, _, hc, left, right⟩ :=
      (shape ..).mp (frame_shape diverges shape frame guard hl least h)
    have p : F w us.flatten := narrow frame [] (c ++ vs.flatten)
      (by simpa [List.append_assoc] using h)
    have q : F w vs.flatten := narrow frame (us.flatten ++ c) [] (by simpa using h)
    have a := pure bor _ p ⟨us, rfl, Or.inl left⟩
    have b := pure bor _ q ⟨vs, rfl, Or.inr right⟩
    have k := combine join bound (combine join bound a (short join bound hc)) b
    rwa [show 2*m+2 = m+0+1+m+1 by omega]
  · apply (bound ..).mpr
    rintro (_ | ⟨x, xs⟩) z rfl
    · exact Nat.zero_le _
    have copy : F w l := narrow frame x (J l xs ++ z)
      (by simpa [put join, List.append_assoc] using h)
    exact (bor (border shape (frame_shape diverges shape frame guard hl least copy))).elim

include join bound in
lemma add_gaps (hl : l ≠ []) {m : ℕ} (ps : List (List ℕ)) {z : List ℕ} (last : B z m)
    (each : ∀ t ∈ ps, B t m) : B (J l ps ++ z) (ps.length * (m+3) + m) := by
  induction ps with
  | nil => simpa [join] using last
  | cons p ps ih =>
    have tail := ih (fun t ht => each t (by simp [ht]))
    have head := combine join bound (each p (by simp)) (singleton join bound hl)
    rw [put join, List.append_assoc (p ++ l), List.length_cons, Nat.succ_mul,
      show ps.length * (m+3) + (m+3) + m = m+1+1+(ps.length*(m+3)+m)+1 by omega]
    exact combine join bound head tail

include join bound diverges shape frame guard in
lemma packing_bound (hl : l ≠ []) (grow : l.length < r.length)
    (normal : ¬∃ u, Step l r r u) {k m : ℕ} {w : List ℕ}
    (d : D w) (least : ∀ v, D v → w.length ≤ v.length)
    (improve : S r → ∀ ps z, k < ps.length → D (J r ps ++ z) →
      ∃ v, D v ∧ v.length + ps.length * (r.length - l.length) < (J r ps ++ z).length)
    (pure : (∃ p a b : List ℕ, p ≠ [] ∧ a ≠ [] ∧ b ≠ [] ∧ l = p ++ a ∧ l = b ++ p) →
      ∀ t, F w t → (∃ ps : List (List ℕ), t = ps.flatten ∧
        ((∀ u ∈ ps, u ≠ [] ∧ ∃ v, v ≠ [] ∧ l = v ++ u) ∨
         (∀ u ∈ ps, u ≠ [] ∧ ∃ v, v ≠ [] ∧ l = u ++ v))) → B t m) :
    B w ((k+2)*(2*m+2+3)+(2*m+2)) := by
  obtain ⟨ps, z, rfl, live, max⟩ := maximal join (r := r) hl d
  have size := layer_bound join diverges shape guard hl grow normal improve live least
  have gaps {t} : F (J l ps ++ z) t → B t (2*m+2) :=
    gap_bound join bound diverges shape frame guard hl least pure
  have fin := add_gaps join bound hl ps (gaps (last_gap join frame live max))
    (fun t ht => gaps (inner_gap join frame live max t ht))
  apply (bound ..).mpr
  intro qs t e
  exact le_trans ((bound ..).mp fin qs t e)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _)

-- The converse uses exactly the original computable bound for both estimates.
include join bound diverges in
lemma apply_bound {n : ℕ} (hl : l ≠ [])
    (h : ∀ f : ℕ → List ℕ, (∀ i, Step l r (f i) (f (i + 1))) →
      (∀ g : ℕ → List ℕ, (∀ i, Step l r (g i) (g (i + 1))) →
        (f 0).length ≤ (g 0).length) →
      ∀ (pieces : List (List ℕ)) (rest : List ℕ), f 0 = pieces.flatten ++ rest →
      (∀ t ∈ pieces, 0 < t.length ∧ ∃ u, Step l r t u) → pieces.length ≤ n)
    {w : List ℕ} (d : D w) (least : ∀ v, D v → w.length ≤ v.length) : B w n := by
  obtain ⟨f, rfl, run⟩ := (diverges w).mp d
  exact (translate join bound hl r _ n).mpr (h f run
    (fun g steps => least _ ((diverges _).mpr ⟨g, rfl, steps⟩)))

include join bound diverges in
lemma improvement (le : l.length ≤ r.length) {n : ℕ}
    (h : ∀ {w}, D w → (∀ v, D v → w.length ≤ v.length) → B w n)
    (ps : List (List ℕ)) (z : List ℕ) (big : n < ps.length) (live : D (J r ps ++ z)) :
    ∃ v, D v ∧ v.length + ps.length * (r.length - l.length) < (J r ps ++ z).length := by
  have d : D (J l ps ++ z) := along diverges
    (by simpa using wrap [] z (layer join ps l r)) live
  by_contra! none
  have least (v) (p : D v) : (J l ps ++ z).length ≤ v.length := by
    have len := none v p
    rw [← cost join le] at len
    omega
  exact big.not_ge ((bound ..).mp (h d least) ps z rfl)

end Layers

lemma loop {l r : List ℕ} (hit : ∃ u, Step l r r u) :
    ∃ f : ℕ → List ℕ, f 0 = l ∧ ∀ n, Step l r (f n) (f (n+1)) := by
  obtain ⟨_, a, b, e, _⟩ := hit
  let f := Nat.rec (motive := fun _ => List ℕ) l (fun _ t => a ++ t ++ b)
  refine ⟨f, rfl, ?_⟩
  intro n
  induction n with
  | zero => exact ⟨[], [], by simp [f], by simp [f, e]⟩
  | succ n ih => exact inside a b ih

lemma growth {l r : List ℕ} (bin : ∀ i ∈ l ++ r, i ≤ 1)
    (normal : ¬∃ u, Step l r r u)
    (f : ℕ → List ℕ) (run : ∀ n, Step l r (f n) (f (n+1)))
    (least : ∀ g : ℕ → List ℕ, (∀ n, Step l r (g n) (g (n+1))) →
      (f 0).length ≤ (g 0).length) : l ≠ [] ∧ l.length < r.length := by
  have hl : l ≠ [] := by
    rintro rfl
    exact normal ⟨r ++ r, r, [], by simp, by simp⟩
  refine ⟨hl, ?_⟩
  have ne : l ≠ r := by
    rintro rfl
    exact normal ⟨l, [], [], by simp, by simp⟩
  have len := least (fun n => f (n+1)) (fun n => run (n+1))
  obtain ⟨a, b, e, h⟩ := run 0
  rw [e, h] at len
  simp only [List.length_append] at len
  exact lt_of_le_of_ne (by omega) (fun same => same_length bin same ne f run)

lemma small_start {l r w : List ℕ} (len : w.length ≤ l.length)
    (ps : List (List ℕ)) (rest : List ℕ) (e : w = ps.flatten ++ rest)
    (ok : ∀ u ∈ ps, 0 < u.length ∧ ∃ v, Step l r u v) : ps.length ≤ 1 := by
  match ps with
  | [] => decide
  | [_] => exact le_rfl
  | a::b::ps =>
    obtain ⟨_, _, x, y, ha, _⟩ := ok a (by simp)
    have hb := (ok b (by simp)).1
    rw [e] at len
    simp only [List.flatten_cons, ha, List.length_append] at len
    omega

lemma necessary (h : OMA.R_one_rule_srs_termination_decidable_R1_H2_R1.H1) : H1 ∧ H2 := by
  obtain ⟨b, hb, limit⟩ := h
  let J (c : List ℕ) (ps : List (List ℕ)) := ps.flatMap (fun p => p ++ c)
  let B (l w : List ℕ) (n : ℕ) := ∀ ps z, w = J l ps ++ z → ps.length ≤ n
  let D (l r u : List ℕ) := ∃ f : ℕ → List ℕ, f 0 = u ∧
    ∀ n, Step l r (f n) (f (n + 1))
  have join : ∀ c ps, J c ps = ps.flatMap (fun p => p ++ c) := fun _ _ => rfl
  have bound (l) : ∀ w n, B l w n ↔ ∀ ps z, w = J l ps ++ z → ps.length ≤ n :=
    fun _ _ => Iff.rfl
  have diverges (l r) : ∀ w, D l r w ↔ ∃ f : ℕ → List ℕ, f 0 = w ∧
    ∀ n, Step l r (f n) (f (n + 1)) := fun _ => Iff.rfl
  have use_limit (l r : List ℕ) (bin : ∀ i ∈ l ++ r, i ≤ 1) (hl : l ≠ []) {w} :
      D l r w → (∀ v, D l r v → w.length ≤ v.length) → B l w (b (l,r)) :=
    apply_bound join (bound l) (diverges l r) hl (limit l r bin)
  refine ⟨⟨b, hb, ?_⟩, ⟨b, hb, ?_⟩⟩
  · intro l r bin hl grow _ _
    exact improvement join (bound l) (diverges l r) grow.le (use_limit l r bin hl)
  · intro l r bin hl _ _ _ w t d least fact _
    obtain ⟨x, y, _, _, e, _⟩ := fact
    have hw := use_limit l r bin hl d least
    rw [e] at hw
    exact subword join (bound l) x y hw

theorem main : H1 → H2 → OMA.R_one_rule_srs_termination_decidable_R1_H2_R1.H1 := by
  rintro ⟨k, ck, improve⟩ ⟨m, cm, pure⟩
  let M (p : List ℕ × List ℕ) := 2*m p+2
  have cM : Computable M := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) cm) (Computable.const 2)
  refine ⟨fun p => (k p+2)*(M p+3)+M p, ?_, ?_⟩
  · exact Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp ck (Computable.const 2))
      (Primrec.nat_add.to_comp.comp cM (Computable.const 3))) cM
  intro l r bin f run shortest
  by_cases hit : ∃ u, Step l r r u
  · obtain ⟨g, e, path⟩ := loop hit
    have len := shortest g path
    rw [e] at len
    intro ps z eq ok
    have := small_start len ps z eq ok
    dsimp [M]
    omega
  obtain ⟨hl, grow⟩ := growth bin hit f run shortest
  let J (c : List ℕ) (ps : List (List ℕ)) := ps.flatMap (fun p => p ++ c)
  let B (l w : List ℕ) (n : ℕ) := ∀ ps z, w = J l ps ++ z → ps.length ≤ n
  let D (l r u : List ℕ) := ∃ f : ℕ → List ℕ, f 0 = u ∧
    ∀ n, Step l r (f n) (f (n + 1))
  have join : ∀ c ps, J c ps = ps.flatMap (fun p => p ++ c) := fun _ _ => rfl
  have bound (l) : ∀ w n, B l w n ↔ ∀ ps z, w = J l ps ++ z → ps.length ≤ n :=
    fun _ _ => Iff.rfl
  have diverges (l r) : ∀ w, D l r w ↔ ∃ f : ℕ → List ℕ, f 0 = w ∧
    ∀ n, Step l r (f n) (f (n + 1)) := fun _ => Iff.rfl
  let S (w : List ℕ) :=
    ∃ (us vs : List (List ℕ)) (a c b : List ℕ),
    w = us.flatten ++ c ++ vs.flatten ∧ l = a ++ c ++ b ∧ c.length < l.length ∧
    (∀ t ∈ us, t ≠ [] ∧ ∃ p, p ≠ [] ∧ l = p ++ t) ∧
    (∀ t ∈ vs, t ≠ [] ∧ ∃ q, q ≠ [] ∧ l = t ++ q)
  let F (w t : List ℕ) :=
    ∃ a b x y : List ℕ, w = a ++ t ++ b ∧
      ReflTransGen (Step l r) a x ∧ ReflTransGen (Step l r) b y ∧ D l r (x ++ t ++ y) ∧
      ∀ u, Step l r t u → ¬ D l r (x ++ u ++ y)
  let G (x t y : List ℕ) :=
    D l r (x ++ t ++ y) ∧ (∀ u, Step l r t u → ¬ D l r (x ++ u ++ y)) ∧
    ∀ a b, t = a ++ b → (b ≠ [] → ¬ D l r (x ++ a)) ∧ (a ≠ [] → ¬ D l r (b ++ y))
  have d : D l r (f 0) := ⟨f, rfl, run⟩
  have least : ∀ v, D l r v → (f 0).length ≤ v.length := by
    rintro _ ⟨g, rfl, path⟩
    exact shortest g path
  apply (translate join (bound l) hl r _ _).mp
  exact packing_bound (S := S) (F := F) (G := G) (k := k (l,r)) (m := m (l,r))
    join (bound l) (diverges l r) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) hl grow hit d least (improve l r bin hl grow hit)
    (fun bor t => pure l r bin hl grow hit bor _ t d least)

end OMA.R_one_rule_srs_termination_decidable_R1_H2_R1_H1_R1
