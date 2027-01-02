import OMAStatements.S_oeis_a002294_c2

/-!
We follow the insertion argument of Defant and Kravitz, Theorem 5.6.
We also count descendants of an arbitrary label directly by Pascal's identity.
-/

open OMA.S_oeis_a002294_c2 Finset

namespace FourWords

abbrev Word := List ℕ

def Sep (u v : Word) : Prop := ∀ x ∈ u, ∀ y ∈ v, x ≤ y

def Below (n : ℕ) (w : Word) : Prop := ∀ x ∈ w, x < n

lemma restrict {u v : Word} (hv : Avoid v) (hu : u.Sublist v) : Avoid u :=
  fun a b c h g s => hv a b c h g (s.trans hu)

lemma join {u v : Word} (hu : Avoid u) (hv : Avoid v) (hs : Sep u v) :
    Avoid (u ++ v) := by
  intro a b c h g s
  obtain ⟨p, q, e, hp, hq⟩ := List.sublist_append_iff.mp s
  rcases List.append_eq_cons_iff.mp e.symm with ⟨rfl, rfl⟩ | ⟨r, rfl, e'⟩
  · exact hv a b c h g hq
  rcases List.append_eq_cons_iff.mp e'.symm with ⟨rfl, rfl⟩ | ⟨t, rfl, e''⟩
  · exact h.not_ge (hs a (hp.subset (by simp)) c (hq.subset (by simp)))
  rcases List.append_eq_cons_iff.mp e''.symm with ⟨rfl, rfl⟩ | ⟨z, rfl, ez⟩
  · exact h.not_ge (hs a (hp.subset (by simp)) c (hq.subset (by simp)))
  simp only [eq_comm (a := ([] : Word)), List.append_eq_nil_iff] at ez
  obtain ⟨rfl, rfl⟩ := ez
  exact hu a b c h g hp

lemma putMax {u v : Word} {n : ℕ} (hu : Avoid u) (hv : Avoid v)
    (lu : Below (n+1) u) (lv : Below n v) (hs : Sep u v) :
    Avoid (u ++ n :: v) := by
  apply join hu
  · intro a b c h g s
    rcases List.sublist_cons_iff.mp s with s' | ⟨r, e, hr⟩
    · exact hv a b c h g s'
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact g.not_gt (lv b (hr.subset (by simp)))
  · intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact Nat.le_of_lt_succ (lu x hx)
    exact hs x hx y h

def make (n : ℕ) (u v : Word) : Word := (u ++ n :: v) ++ [n,n,n]

lemma belowMake {n : ℕ} {u v : Word} (lu : Below n u) (lv : Below n v) :
    Below (n+1) (make n u v) := by
  intro x hx
  simp only [make, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (ha | rfl | hb) | rfl | rfl | rfl
  · exact Nat.lt_succ_of_lt (lu x ha)
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (lv x hb)
  all_goals exact Nat.lt_succ_self _

lemma countMake (n x : ℕ) (u v : Word) :
    (make n u v).count x = (u ++ v).count x + if n = x then 4 else 0 := by
  by_cases h : n = x <;> simp [make, h]
  omega

lemma nextWord {n : ℕ} {u v : Word} (hw : Uniform n (u ++ v))
    (ha : Avoid (u ++ v)) (hs : Sep u v) :
    Uniform (n+1) (make n u v) ∧ Avoid (make n u v) := by
  have lu : Below n u := fun x hx => hw.1 x (List.mem_append_left v hx)
  have lv : Below n v := fun x hx => hw.1 x (List.mem_append_right u hx)
  have lm := belowMake lu lv
  refine ⟨⟨lm, ?_⟩, ?_⟩
  · intro x hx
    rw [countMake]
    by_cases h : n = x
    · subst x
      have hn : n ∉ u ++ v := fun h => (lt_irrefl n) (hw.1 n h)
      simp [List.count_eq_zero_of_not_mem hn]
    simp [h, hw.2 x (by omega)]
  · apply join (putMax (restrict ha (List.sublist_append_left u v))
        (restrict ha (List.sublist_append_right u v))
        (fun x hx => Nat.lt_succ_of_lt (lu x hx)) lv hs)
    · intro a b c h g s
      have h₁ : a ∈ [n,n,n] := s.subset (by simp)
      have h₂ : c ∈ [n,n,n] := s.subset (by simp)
      simp at h₁ h₂
      omega
    · intro x hx y hy
      simp at hy
      subst y
      exact Nat.le_of_lt_succ (lm x (List.mem_append_left _ hx))

lemma firstSplit {w : Word} {n : ℕ} (h : n ∈ w) :
    ∃ u v : Word, w = u ++ n :: v ∧ n ∉ u := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases e : n = a
    · subst a
      exact ⟨[], w, rfl, by simp⟩
    obtain ⟨u,v,rfl,h'⟩ := ih ((List.mem_cons.mp h).resolve_left e)
    exact ⟨a::u,v,rfl,by simp [e,h']⟩

lemma constantList {w : Word} {n : ℕ} (h : ∀ x ∈ w, x = n) :
    w = List.replicate (w.count n) n := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    have e := h a (by simp)
    subst a
    rw [List.count_cons_self, List.replicate_succ]
    exact congrArg (List.cons n) (ih fun x hx => h x (by simp [hx]))

lemma decompose {n : ℕ} {w : Word} (hw : Uniform (n+1) w) (ha : Avoid w) :
    ∃ u v : Word, w = make n u v ∧ Uniform n (u ++ v) ∧ Avoid (u ++ v) ∧ Sep u v := by
  have hn := hw.2 n (Nat.lt_succ_self n)
  obtain ⟨u,t,rfl,hu⟩ := firstSplit (List.count_pos_iff.mp (show 0 < w.count n by omega))
  rw [List.count_append, List.count_eq_zero_of_not_mem hu, List.count_cons_self] at hn
  obtain ⟨v,r,rfl,hv⟩ := firstSplit (List.count_pos_iff.mp (show 0 < t.count n by omega))
  rw [List.count_append, List.count_eq_zero_of_not_mem hv, List.count_cons_self] at hn
  have lr : ∀ x ∈ r, x = n := by
    intro x hx
    have le := hw.1 x (by simp [hx])
    by_contra h
    apply ha n n x (by omega) le_rfl
    apply List.Sublist.trans _ (List.sublist_append_right u _)
    apply List.Sublist.cons_cons
    apply List.Sublist.trans _ (List.sublist_append_right v _)
    exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr hx)
  have er := constantList lr
  rw [show r.count n = 2 by omega] at er
  subst r
  have e : u ++ n :: (v ++ n :: List.replicate 2 n) = make n u v := by
    simp [make, List.replicate_succ]
  rw [e] at hw ha
  have sub : (u ++ v).Sublist (make n u v) := by
    apply List.Sublist.trans _ (List.sublist_append_left _ [n,n,n])
    exact (List.append_sublist_append_left u).mpr (List.Sublist.cons _ (List.Sublist.refl _))
  have lo : Below n (u ++ v) := by
    intro x hx
    have le := hw.1 x (sub.subset hx)
    have ne : x ≠ n := by
      rintro rfl
      simp [hu,hv] at hx
    omega
  refine ⟨u,v,e,⟨lo,?_⟩,restrict ha sub,?_⟩
  · intro x hx
    have c := hw.2 x (by omega)
    simpa [countMake, ne_of_gt hx] using c
  · intro x hx y hy
    by_contra! h
    apply ha x n y h (le_of_lt (lo x (List.mem_append_left _ hx)))
    apply List.Sublist.trans _ (List.sublist_append_left _ [n,n,n])
    exact (List.singleton_sublist.mpr hx).append (List.Sublist.cons_cons n (List.singleton_sublist.mpr hy))

/- Legal insertion positions are cuts with no inversion across them. -/
noncomputable def sites (w : Word) : Finset ℕ := by
  classical
  exact (range (w.length + 1)).filter fun i => Sep (w.take i) (w.drop i)

lemma atSite {i : ℕ} {w : Word} :
    i ∈ sites w ↔ i ≤ w.length ∧ Sep (w.take i) (w.drop i) := by
  classical
  simp [sites]

lemma cutSite {u v : Word} (h : Sep u v) : u.length ∈ sites (u ++ v) := by
  rw [atSite, List.take_left, List.drop_left]
  exact ⟨by simp, h⟩

lemma sitesBefore {u v : Word} (hs : Sep u v) :
    (sites (u ++ v)).filter (· ≤ u.length) = sites u := by
  ext i
  rw [mem_filter, atSite, atSite]
  by_cases hi : i ≤ u.length
  · rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hi]
    constructor
    · rintro ⟨⟨_, h⟩, _⟩
      exact ⟨hi, fun x hx y hy => h x hx y (List.mem_append_left v hy)⟩
    · rintro ⟨_, h⟩
      refine ⟨⟨by simp; omega, ?_⟩,hi⟩
      intro x hx y hy
      rcases List.mem_append.mp hy with h' | h'
      · exact h x hx y h'
      exact hs x (List.take_subset _ _ hx) y h'
  simp [hi]

/-- There is no legal cut strictly inside the block consisting of a new
maximum and the smaller letters to its right. -/
lemma cardPut {n : ℕ} {u v : Word} (hs : Sep u (n::v)) (lv : Below n v) :
    (sites (u ++ n::v)).card = (sites u).card + 1 := by
  let m := (u ++ n :: v).length
  have hm : m = u.length + (v.length + 1) := by simp [m]
  have ne : m ∉ sites u := fun h => by have := (atSite.mp h).1; omega
  suffices sites (u ++ n::v) = insert m (sites u) by rw [this, card_insert_of_notMem ne]
  ext i
  rw [mem_insert]
  have before := mem_filter (s := sites (u ++ n::v)) (p := (· ≤ u.length)) (a := i)
  rw [sitesBefore hs] at before
  by_cases hi : i ≤ u.length
  · have : i ≠ m := by omega
    simp [this, before, hi]
  rw [before]
  simp only [hi, and_false, or_false]
  constructor
  · intro h
    obtain ⟨hle, sep⟩ := atSite.mp h
    change i ≤ m at hle
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i - u.length ≠ 0 by omega)
    rw [List.take_append, List.drop_append, hk, List.take_succ_cons, List.drop_succ_cons] at sep
    have hn : n ∈ u.take i ++ n :: v.take k := by simp
    have hem : v.drop k = [] := by
      cases he : v.drop k with
      | nil => rfl
      | cons a t =>
        have ha : a ∈ v.drop k := by rw [he]; simp
        exact False.elim ((lv a (List.drop_subset _ _ ha)).not_ge
          (sep n hn a (List.mem_append_right _ ha)))
    have len := congrArg List.length hem
    rw [List.length_drop, List.length_nil] at len
    omega
  · rintro rfl
    apply atSite.mpr
    simp [m, Sep]

lemma cardLast {n : ℕ} {w : Word} (hw : Below (n+1) w) :
    (sites (w ++ [n])).card = (sites w).card + 1 :=
  cardPut (by
    intro x hx y hy
    simp at hy
    subst y
    exact Nat.le_of_lt_succ (hw x hx)) (by simp [Below])

lemma belowLast {n : ℕ} {w : Word} (hw : Below (n+1) w) :
    Below (n+1) (w ++ [n]) := by
  intro x hx
  simp at hx
  rcases hx with h | rfl
  · exact hw x h
  exact Nat.lt_succ_self _

lemma cardMake {n : ℕ} {u v : Word} (hw : Uniform n (u ++ v)) (hs : Sep u v) :
    (sites (make n u v)).card = (sites u).card + 4 := by
  have lu : Below n u := fun x hx => hw.1 x (List.mem_append_left v hx)
  have lv : Below n v := fun x hx => hw.1 x (List.mem_append_right u hx)
  have h : Sep u (n::v) := by
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact (lu x hx).le
    exact hs x hx y h
  have l : Below (n+1) (u ++ n::v) :=
    fun x hx => belowMake lu lv x (List.mem_append_left _ hx)
  rw [show make n u v = (((u ++ n::v) ++ [n]) ++ [n]) ++ [n] by simp [make],
    cardLast (belowLast (belowLast l)), cardLast (belowLast l), cardLast l, cardPut h lv]

lemma makeUnique {n : ℕ} {u v p q : Word} (hu : Below n u) (hp : Below n p)
    (e : make n u v = make n p q) : u = p ∧ v = q := by
  have e' := (List.append_left_inj [n,n,n]).mp (show (u ++ n::v) ++ [n,n,n] =
    (p ++ n::q) ++ [n,n,n] from e)
  rcases List.append_eq_append_iff.mp e' with ⟨r,rfl,h⟩ | ⟨r,rfl,h⟩
  · cases r with
    | nil => simpa using h
    | cons a t =>
      have ha : n = a := (List.cons.inj h).1
      subst a
      exact False.elim ((lt_irrefl n) (hp n (by simp)))
  · cases r with
    | nil => simpa using h.symm
    | cons a t =>
      have ha : n = a := (List.cons.inj h).1
      subst a
      exact False.elim ((lt_irrefl n) (hu n (by simp)))

/- Count paths of length k starting at a vertex with m legal positions. -/
def paths : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, m => ∑ i ∈ range m, paths k (i + 5)

lemma paths_step (k m : ℕ) :
    paths (k+1) (m+1) = paths (k+1) m + paths k (m+5) := by
  simp only [paths, sum_range_succ]

/-- The difference of two binomial coefficients satisfies the same
recurrence and boundary values. We keep it in additive form over ℕ. -/
lemma paths_binom (k m : ℕ) :
    paths (k+1) m + 4 * (5*k+4+m).choose k = (5*k+4+m).choose (k+1) := by
  induction k generalizing m with
  | zero =>
    induction m with
    | zero => simp [paths]
    | succ m ih =>
      rw [paths_step]
      simp [paths] at ih ⊢
      omega
  | succ k ih =>
    induction m with
    | zero =>
      simp only [paths, range_zero, sum_empty, zero_add, add_zero]
      apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (k+1))
      rw [Nat.choose_succ_right_eq, show 5*(k+1)+4-(k+1) = 4*(k+1+1) by omega]
      simp only [Nat.succ_eq_add_one]
      ring
    | succ m hm =>
      specialize ih (m+5)
      rw [show 5*k+4+(m+5) = 5*(k+1)+4+m by omega] at ih
      have h₁ := Nat.choose_succ_succ (5*(k+1)+4+m) k
      have h₂ := Nat.choose_succ_succ (5*(k+1)+4+m) (k+1)
      simp only [Nat.succ_eq_add_one] at h₁ h₂
      rw [paths_step, ← Nat.add_assoc _ m 1, h₁, h₂]
      omega

lemma paths_root (n : ℕ) : paths n 1 * (4*n+1) = (5*n).choose n := by
  cases n with
  | zero => rfl
  | succ k =>
    have h := paths_binom k 1
    rw [show 5*k+4+1 = 5*(k+1) by omega] at h
    have e := Nat.choose_succ_right_eq (5*(k+1)) k
    rw [show 5*(k+1)-k = 4*(k+1)+1 by omega] at e
    nlinarith only [congrArg (fun a => a * (4*(k+1)+1)) h, e]

/-- Reindex the cuts by their ranks, starting at one. -/
lemma rankSum (s : Finset ℕ) (k : ℕ) :
    (∑ i ∈ s, paths k ((s.filter (· ≤ i)).card + 4)) = paths (k+1) s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [paths]
  | insert a s h ih =>
    have ha : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have f : (insert a s).filter (· ≤ a) = insert a s := by
      apply filter_true_of_mem
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      exact (h i hi).le
    rw [sum_insert ha, f, card_insert_of_notMem ha, paths_step, ← ih, add_comm]
    apply congrArg (· + paths k (s.card + 5))
    apply sum_congr rfl
    intro i hi
    rw [filter_insert, if_neg (h i hi).not_ge]

def child (n : ℕ) (w : Word) (i : ℕ) : Word := make n (w.take i) (w.drop i)

lemma splitUniform {w : Word} {n : ℕ} (hw : Uniform n w) (i : ℕ) :
    Uniform n (w.take i ++ w.drop i) := by rwa [List.take_append_drop]

lemma childSum {w : Word} {n : ℕ} (hw : Uniform n w) (k : ℕ) :
    (∑ i ∈ sites w, paths k (sites (child n w i)).card) = paths (k+1) (sites w).card := by
  rw [← rankSum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hle, hs⟩ := atSite.mp hi
  have e := sitesBefore hs
  rw [List.take_append_drop, List.length_take, min_eq_left hle] at e
  rw [child, cardMake (splitUniform hw i) hs, e]

abbrev Entry := Σ _ : Word, ℕ

def fromEntry (n : ℕ) (p : Entry) : Word := child n p.1 p.2

lemma entryInj {n : ℕ} {s : Finset Word} (hw : ∀ w ∈ s, Uniform n w) :
    Set.InjOn (fromEntry n) ↑(s.sigma sites) := by
  rintro ⟨u,i⟩ h ⟨v,j⟩ g e
  obtain ⟨hu,hi⟩ := mem_sigma.mp h
  obtain ⟨hv,hj⟩ := mem_sigma.mp g
  obtain ⟨a,b⟩ := makeUnique (u := u.take i) (p := v.take j)
    (n := n) (v := u.drop i) (q := v.drop j)
    (fun x hx => (hw u hu).1 x (List.take_subset _ _ hx))
    (fun x hx => (hw v hv).1 x (List.take_subset _ _ hx)) e
  have l := congrArg List.length a
  rw [List.length_take, List.length_take, min_eq_left (atSite.mp hi).1,
    min_eq_left (atSite.mp hj).1] at l
  have r := congrArg₂ List.append a b
  change u.take i ++ u.drop i = v.take j ++ v.drop j at r
  rw [List.take_append_drop, List.take_append_drop] at r
  change i = j at l
  subst v
  subst j
  rfl

/-- The explicit finite levels witness finiteness of the sets in the statement.
Weighting by the number of further paths makes the induction uniform in k. -/
lemma level (n : ℕ) : ∃ s : Finset Word,
    (∀ w, w ∈ s ↔ Uniform n w ∧ Avoid w) ∧
    ∀ k, (∑ w ∈ s, paths k (sites w).card) = paths (k+n) 1 := by
  induction n with
  | zero =>
    refine ⟨{[]}, ?_, ?_⟩
    · intro w
      rw [mem_singleton]
      constructor
      · rintro rfl
        exact ⟨by simp [Uniform], by simp [Avoid]⟩
      · rintro ⟨h,_⟩
        cases w with
        | nil => rfl
        | cons a w => exact False.elim (Nat.not_lt_zero a (h.1 a (by simp)))
    · intro k
      have e : sites [] = {0} := by ext i; simp [atSite, Sep]
      simp [e]
  | succ n ih =>
    obtain ⟨s,hs,weight⟩ := ih
    refine ⟨(s.sigma sites).image (fromEntry n), ?_, ?_⟩
    · intro w
      rw [mem_image]
      constructor
      · rintro ⟨⟨u,i⟩,hp,rfl⟩
        obtain ⟨hu,hi⟩ := mem_sigma.mp hp
        obtain ⟨hw,ha⟩ := (hs u).mp hu
        exact nextWord (splitUniform hw i) (by rwa [List.take_append_drop]) (atSite.mp hi).2
      · rintro ⟨hw,ha⟩
        obtain ⟨u,v,rfl,hu,hv,hsep⟩ := decompose hw ha
        refine ⟨⟨u ++ v,u.length⟩, mem_sigma.mpr ⟨(hs _).mpr ⟨hu,hv⟩,cutSite hsep⟩,?_⟩
        simp [fromEntry, child]
    · intro k
      rw [sum_image (entryInj (n := n) (s := s) fun w h => ((hs w).mp h).1),
        sum_sigma, show k + n.succ = (k+1) + n by omega, ← weight]
      apply sum_congr rfl
      exact fun w h => childSum ((hs w).mp h).1 k

end FourWords

theorem OMA.solution : type_of% @OMA.S_oeis_a002294_c2.main := by
  intro n
  obtain ⟨s,hs,h⟩ := FourWords.level n
  have e : {w : List ℕ | Uniform n w ∧ Avoid w} = (s : Set FourWords.Word) :=
    Set.ext fun w => (hs w).symm
  have c : s.card = FourWords.paths n 1 := by simpa [FourWords.paths] using h 0
  rw [count, e, Set.ncard_coe_finset, c, FourWords.paths_root]
