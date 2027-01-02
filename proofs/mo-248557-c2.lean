import OMAStatements.S_mo_248557_c2
open OMA.S_mo_248557_c2 Finset

namespace Approx
variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {x : I → Plane} {S : Finset I} {t : ℝ}

lemma nonneg (h : Tree x S t) : 0 ≤ t := by
  induction h with
  | leaf => exact le_rfl
  | join _ _ _ _ _ h k => exact add_nonneg (add_nonneg h k) dist_nonneg

def Near (y : J → Plane) (A : Finset J) (z : Plane) (c : ℝ) :=
  (A = ∅ ∧ 0 ≤ c) ∨ ∃ u, Tree y A u ∧ ∃ j ∈ A, u + dist (y j) z ≤ c

variable {y : J → Plane} {A : Finset J} {z w : Plane} {c d : ℝ}

lemma move (h : Near y A z c) (hd : c + dist z w ≤ d) : Near y A w d := by
  rcases h with ⟨e,h⟩ | ⟨u,H,j,hj,b⟩
  · exact .inl ⟨e, (add_nonneg h dist_nonneg).trans hd⟩
  · exact .inr ⟨u,H,j,hj,by linarith [dist_triangle (y j) z w]⟩

lemma visit (h : Near y A z c) (B : Finset J) :
    Near y (A ∪ B) z (c + 2 * ∑ j ∈ B, dist (y j) z) := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | @insert j B hj ih =>
    rw [sum_insert hj, union_insert]
    by_cases hj' : j ∈ A ∪ B
    · rw [insert_eq_of_mem hj']
      apply move ih
      rw [dist_self]
      linarith [dist_nonneg (x := y j) (y := z)]
    rcases ih with ⟨e,hc⟩ | ⟨u,H,k,hk,b⟩
    · rw [e, insert_empty_eq]
      exact .inr ⟨0,.leaf j,j,mem_singleton_self _,by linarith [dist_nonneg (x := y j) (y := z)]⟩
    · have ht := Tree.join (Tree.leaf (x := y) j) H (by simpa using hj')
        (mem_singleton_self j) hk
      rw [singleton_union] at ht
      exact .inr ⟨_,ht,j,mem_insert_self ..,by
        linarith [dist_triangle (y j) z (y k), dist_comm z (y k)]⟩

def Pass (y : J → Plane) (z : Plane) (B : Finset J) (b : ℝ) :=
  ∀ A c, Near y A z c → Near y (A ∪ B) z (c + b)

def collect (B : I → Finset J) (S : Finset I) := S.biUnion B

lemma splice {U V : Finset I} {k l i : I} {u v : ℝ}
    (hk : k ∈ U) (_hl : l ∈ V) (hi : i ∈ U)
    (left : ∀ (B : I → Finset J) (b : I → ℝ), (∀ j ∈ U, Pass y (x j) (B j) (b j)) →
      ∀ i ∈ U, Pass y (x i) (collect B U) (2*u + ∑ j ∈ U, b j))
    (B : I → Finset J) (b : I → ℝ)
    (h : ∀ j ∈ U, Pass y (x j) (B j) (b j))
    (right : Pass y (x l) (collect B V) (2*v + ∑ j ∈ V, b j)) :
    Pass y (x i) (collect B U ∪ collect B V)
      (2*(u+v+dist (x k) (x l)) + ((∑ j ∈ U, b j) + ∑ j ∈ V, b j)) := by
  let D := 2 * dist (x k) (x l) + (2*v + ∑ j ∈ V, b j)
  let C := fun j => B j ∪ if j = k then collect B V else ∅
  let d := fun j => b j + if j = k then D else 0
  have p : ∀ j ∈ U, Pass y (x j) (C j) (d j) := by
    intro j hj
    by_cases e : j = k
    · subst j
      simp only [C,d,if_true]
      intro A c H
      rw [← union_assoc]
      apply move (right _ _ (move (h k hk _ _ H) (w := x l) le_rfl))
      unfold D
      rw [dist_comm (x l)]
      linarith
    · simpa [C,d,e] using h j hj
  have E : collect C U = collect B U ∪ collect B V := by
    ext j
    simp only [collect,mem_biUnion,C,mem_union]
    constructor
    · rintro ⟨r,hr,hj|hj⟩
      · exact .inl ⟨r,hr,hj⟩
      · split at hj
        · exact .inr (mem_biUnion.mp hj)
        · simp at hj
    · rintro (⟨r,hr,hj⟩|hj)
      · exact ⟨r,hr,.inl hj⟩
      · exact ⟨k,hk,.inr (by simpa using hj)⟩
  have q := left C d p i hi
  rw [E,show 2*u + ∑ j ∈ U, d j =
      2*(u+v+dist (x k) (x l)) + ((∑ j ∈ U, b j) + ∑ j ∈ V, b j) by
        simp [d,sum_add_distrib,hk,D]; ring] at q
  exact q

lemma walk (h : Tree x S t) (B : I → Finset J) (b : I → ℝ)
    (p : ∀ j ∈ S, Pass y (x j) (B j) (b j)) :
    ∀ i ∈ S, Pass y (x i) (collect B S) (2*t + ∑ j ∈ S, b j) := by
  induction h generalizing B b with
  | leaf k =>
    intro i hi
    obtain rfl := mem_singleton.mp hi
    simpa [collect] using p i (mem_singleton_self _)
  | @join U V u v k l hu hv dis hk hl left right =>
    intro i hi
    have a := fun j (hj : j ∈ U) => p j (mem_union_left _ hj)
    have g := fun j (hj : j ∈ V) => p j (mem_union_right _ hj)
    rw [show collect B (U ∪ V) = collect B U ∪ collect B V by simp [collect,union_biUnion],
      sum_union dis]
    rcases mem_union.mp hi with h1|h2
    · exact splice hk hl h1 left B b a (right B b g l hl)
    · rw [union_comm,add_comm u v,dist_comm,add_comm (∑ j ∈ U, b j)]
      exact splice hl hk h2 right B b g (left B b a k hk)

lemma transfer [Fintype J] [Fintype I] [Nonempty J] (h : Tree x univ t) (f : J → I) (y : J → Plane) :
    ∃ u, Tree y univ u ∧ u ≤ 2 * (t + ∑ j, dist (y j) (x (f j))) := by
  let B := fun i => univ.filter fun j => f j = i
  let b := fun i => 2 * ∑ j ∈ B i, dist (y j) (x i)
  have p : ∀ i ∈ univ, Pass y (x i) (B i) (b i) := fun i _ _ _ H => visit H _
  obtain ⟨j⟩ := ‹Nonempty J›
  have q := walk h B b p (f j) (mem_univ _) ∅ 0 (.inl ⟨rfl,le_rfl⟩)
  have E : collect B univ = univ := by ext; simp [collect,B]
  have F : ∑ i, b i = 2 * ∑ j, dist (y j) (x (f j)) := by
    simp only [b,B,sum_filter,← mul_sum]
    rw [sum_comm]
    simp
  rw [E,F,empty_union,zero_add,← mul_add] at q
  rcases q with ⟨e,_⟩|⟨u,H,k,_,d⟩
  · exact (univ_nonempty.ne_empty e).elim
  exact ⟨u,H,le_trans (le_add_of_nonneg_right dist_nonneg) d⟩

lemma radii (h : Tree x S t) (r : I → ℝ)
    (hr : ∀ i j, i ≠ j → r i ≤ dist (x i) (x j)) :
    ∀ i ∈ S, ∑ j ∈ S, r j ≤ t + r i := by
  induction h with
  | leaf k => simp
  | @join U V u v k l hu hv dis hk hl left right =>
    have e : k ≠ l := fun eq => disjoint_left.mp dis hk (eq.symm ▸ hl)
    intro i hi
    rw [sum_union dis]
    rcases mem_union.mp hi with a|a
    · linarith [left i a,right l hl,hr l k e.symm,dist_comm (x l) (x k)]
    · linarith [left k hk,right i a,hr k l e]

variable {n m : ℕ} [NeZero n] [NeZero m]
abbrev Sample (m n : ℕ) := Fin m → Fin n
abbrev Batch (m n : ℕ) := Option (Fin m) → Fin n

def pack : (Sample m n × Fin n) ≃ Batch m n where
  toFun z := fun j => j.elim z.2 z.1
  invFun w := (fun j => w (some j), w none)
  left_inv _ := rfl
  right_inv w := by funext j; cases j <;> rfl

def flip (j : Option (Fin m)) : Batch m n ≃ Batch m n where
  toFun w := w ∘ Equiv.swap none j
  invFun w := w ∘ Equiv.swap none j
  left_inv w := by ext; simp
  right_inv w := by ext; simp

noncomputable def loss (p : Fin n → Plane) (w : Batch m n) :=
  dist (output p (fun j => w (some j)) (w none)) (p (w none))

omit [NeZero n] in
lemma loo (p : Fin n → Plane) (w : Batch m n) (i j : Option (Fin m)) (h : i ≠ j) :
    loss p (flip i w) ≤ dist (p (w i)) (p (w j)) := by
  let e := Equiv.swap none i
  obtain ⟨k,hk⟩ : ∃ k, e (some k) = j := by
    obtain ⟨a,ha⟩ := e.surjective j
    cases a with
    | none => exact (h (by simpa [e] using ha)).elim
    | some a => exact ⟨a,ha⟩
  let s := fun k => w (e (some k))
  have q : dist (output p s (w i)) (p (w i)) ≤ dist (p (s k)) (p (w i)) :=
    (exists_min_image univ (fun l => dist (p (s l)) (p (w i))) univ_nonempty).choose_spec.2 k
      (mem_univ _)
  rw [show s k = w j by unfold s; rw [hk],dist_comm (p (w j))] at q
  change dist (output p s (w (e none))) (p (w (e none))) ≤ _
  rwa [show e none = i from Equiv.swap_apply_left ..]

omit [NeZero n] in
lemma batch_bound (p x : Fin n → Plane) (w : Batch m n) (h : Tree x univ t) :
    ∑ i : Option (Fin m), loss p (flip i w) ≤
      4 * (t + ∑ i, dist (p (w i)) (x (w i))) := by
  obtain ⟨u,H,b⟩ := transfer h w (p ∘ w)
  let r := fun i => loss p (flip i w)
  have q := radii H r (loo p w)
  have d : r none + r (some 0) ≤ ∑ i, r i := by
    rw [Fintype.sum_option]
    exact add_le_add le_rfl (single_le_sum (f := fun i => r (some i))
      (fun _ _ => dist_nonneg) (mem_univ 0))
  change ∑ i, r i ≤ _
  simp only [Function.comp_apply] at b
  linarith [q none (mem_univ _), q (some 0) (mem_univ _)]

noncomputable def count (m n : ℕ) : ℝ := Fintype.card (Sample m n)

omit [NeZero n] [NeZero m] in
lemma marginal (d : Fin n → ℝ) (i : Option (Fin m)) :
    ∑ w : Batch m n, d (w i) = count m n * ∑ j, d j := by
  calc
    _ = ∑ w : Batch m n, d (w none) := by
      apply Fintype.sum_equiv (flip i)
      intro w
      simp [flip]
    _ = ∑ z : Sample m n × Fin n, d z.2 := by
      symm
      exact Fintype.sum_equiv pack _ _ (fun z => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [count]

omit [NeZero n] [NeZero m] in
lemma sample_sum (d : Fin n → ℝ) :
    (n : ℝ) * (∑ s : Sample m n, ∑ j, d (s j)) =
      m * (count m n * ∑ i, d i) := by
  rw [sum_comm, mul_sum]
  have eq (j : Fin m) : (n : ℝ) * (∑ s : Sample m n, d (s j)) =
      count m n * ∑ i, d i := by
    rw [← marginal d (some j)]
    have e : ∑ z : Sample m n × Fin n, d (z.1 j) =
        ∑ w : Batch m n, d (w (some j)) :=
      Fintype.sum_equiv pack _ _ (fun z => rfl)
    rw [← e,Fintype.sum_prod_type]
    simp [mul_sum]
  simp_rw [eq]
  simp

omit [NeZero n] in
lemma sum_loss (p : Fin n → Plane) :
    (∑ w : Batch m n, ∑ i, loss p (flip i w)) =
    ((m : ℝ)+1) * ∑ s : Sample m n, ∑ i, dist (output p s i) (p i) := by
  rw [sum_comm]
  have eq (i : Option (Fin m)) : ∑ w : Batch m n, loss p (flip i w) =
      ∑ s : Sample m n, ∑ j, dist (output p s j) (p j) := by
    rw [Equiv.sum_comp (flip i) (loss p)]
    have e : ∑ z : Sample m n × Fin n, dist (output p z.1 z.2) (p z.2) =
        ∑ w : Batch m n, loss p w := Fintype.sum_equiv pack _ _ (fun z => rfl)
    rw [← e,Fintype.sum_prod_type]
  simp_rw [eq]
  simp

omit [NeZero n] in
lemma movement (p x : Fin n → Plane) (h : Tree x univ t)
    {a b : ℝ} (hb : 0 < b) (ha : 0 < a) (big : (n : ℝ)*b ≤ m*a) :
    b * (∑ s : Sample m n, ∑ i, dist (output p s i) (p i)) ≤
      4 * count m n * cost p x a b t := by
  let d := fun i => dist (p i) (x i)
  have q := sum_le_sum (s := univ) fun (w : Batch m n) _ => batch_bound p x w h
  rw [sum_loss,← mul_sum,sum_add_distrib,sum_comm (f := fun (w : Batch m n) i => dist (p (w i)) (x (w i)))] at q
  have e : (∑ _w : Batch m n, t) = count m n * n * t := by
    simp [← Fintype.card_congr (pack (m := m) (n := n)),count]
  have e' : (∑ i : Option (Fin m), ∑ w : Batch m n, dist (p (w i)) (x (w i))) =
      ((m : ℝ)+1) * (count m n * ∑ i, d i) := by
    change (∑ i : Option (Fin m), ∑ w : Batch m n, d (w i)) = _
    simp_rw [marginal d]
    simp
  rw [e,e'] at q
  have cn : 0 ≤ count m n := by unfold count; positivity
  have ht := nonneg h
  have g := mul_le_mul_of_nonneg_right (show (n : ℝ)*b ≤ (m+1:ℝ)*a by linarith)
    (mul_nonneg cn ht)
  have ed : (∑ i, dist (x i) (p i)) = ∑ i, d i := sum_congr rfl fun i _ => dist_comm ..
  unfold cost
  rw [ed]
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left q hb.le,g]

lemma output_tree (p x : Fin n → Plane) (h : Tree x univ t) (s : Sample m n) :
    ∃ u, Tree (output p s) univ u ∧
      u ≤ 4 * (t + ∑ j, dist (p (s j)) (x (s j))) := by
  obtain ⟨v,H,b⟩ := transfer h s (p ∘ s)
  obtain ⟨u,G,c⟩ := transfer H (nearest p s) (output p s)
  simp [output] at c
  simp only [Function.comp_apply] at b
  exact ⟨u,G,by linarith⟩

omit [NeZero n] in
lemma cost_nonneg (p x : Fin n → Plane) (h : Tree x univ t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ cost p x a b t :=
  add_nonneg (mul_nonneg ha.le (nonneg h))
    (mul_nonneg hb.le (sum_nonneg fun _ _ => dist_nonneg))

lemma wiring (p x : Fin n → Plane) (h : Tree x univ t)
    {a b : ℝ} (hb : 0 < b) (ha : 0 < a) (small : (m - 1 : ℝ)*a ≤ n*b) :
    ∃ u : Sample m n → ℝ, (∀ s, Tree (output p s) univ (u s)) ∧
      a * ∑ s, u s ≤ 8 * count m n * cost p x a b t := by
  have cn : 0 ≤ count m n := by unfold count; positivity
  by_cases em : m = 1
  · subst m
    have zero (s : Sample 1 n) : Tree (output p s) univ 0 := by
      have H : Tree (p ∘ s) univ 0 := by
        rw [show (univ : Finset (Fin 1)) = {0} by ext i; simp [Subsingleton.elim i 0]]
        exact .leaf _
      obtain ⟨u,G,c⟩ := transfer H (nearest p s) (output p s)
      simp [output] at c
      rwa [le_antisymm c (nonneg G)] at G
    refine ⟨fun _ => 0,zero,?_⟩
    rw [sum_const_zero,mul_zero]
    exact mul_nonneg (by positivity) (cost_nonneg p x h ha hb)
  choose u H K using output_tree (m := m) p x h
  refine ⟨u,H,?_⟩
  have g := sum_le_sum (s := univ) fun s _ => K s
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at g
  let d := fun i => dist (p i) (x i)
  change ∑ s, u s ≤ 4 * (count m n * t + ∑ s : Sample m n, ∑ j, d (s j)) at g
  have hm : (2:ℝ) ≤ m := by
    have := NeZero.ne m
    exact_mod_cast (show 2 ≤ m by omega)
  have ma : (m:ℝ)*a ≤ 2*n*b := by nlinarith
  have ds : 0 ≤ ∑ i, d i := sum_nonneg fun _ _ => dist_nonneg
  have ds' : (∑ i, dist (x i) (p i)) = ∑ i, d i := sum_congr rfl fun i _ => dist_comm ..
  have e := sample_sum (m := m) d
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold cost
  rw [ds']
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left g (mul_pos hn ha).le,
    congrArg (fun z : ℝ => a * z) e,
    mul_le_mul_of_nonneg_right ma (mul_nonneg cn ds),
    mul_nonneg (mul_pos hn ha).le (mul_nonneg cn (nonneg h))]

end Approx

open Approx

theorem OMA.solution : type_of% @OMA.S_mo_248557_c2.main := by
  intro n inst p a b ha hb
  constructor
  · intro hab x t h
    obtain ⟨u,H,bound⟩ := transfer h id p
    refine ⟨u,H,?_⟩
    simp only [id_eq] at bound
    have e : (∑ i, dist (p i) (x i)) = ∑ i, dist (x i) (p i) :=
      sum_congr rfl fun i _ => dist_comm ..
    rw [e] at bound
    have d : 0 ≤ ∑ i, dist (x i) (p i) := sum_nonneg fun _ _ => dist_nonneg
    have z := cost_nonneg p x h ha hb
    simp only [cost,dist_self,sum_const_zero,mul_zero,add_zero] at z ⊢
    linarith only [z,mul_le_mul_of_nonneg_left bound ha.le,mul_le_mul_of_nonneg_right hab d]
  · intro hba
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    let m := ⌈(n:ℝ)*b/a⌉₊
    have pos := div_pos (mul_pos hn hb) ha
    have big : (n:ℝ)*b ≤ m*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    have small : (m-1:ℝ)*a ≤ n*b := by
      apply (le_div_iff₀ ha).mp
      unfold m
      linarith [Nat.ceil_lt_add_one pos.le]
    have hm : NeZero m := ⟨by
      intro e
      rw [e,Nat.cast_zero,zero_mul] at big
      exact (mul_pos hn hb).not_ge big⟩
    have mn : m ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ ha).mpr
      (mul_le_mul_of_nonneg_left hba.le hn.le))
    refine ⟨m,hm,mn,small,big,?_⟩
    intro x t h
    obtain ⟨u,H,q⟩ := wiring p x h hb ha small
    refine ⟨u,H,?_⟩
    have r := movement p x h hb ha big
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [cost,sum_add_distrib,← mul_sum] at q r ⊢
    unfold count at q r
    linarith only [q,r]
