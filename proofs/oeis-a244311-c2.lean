import OMAStatements.S_oeis_a244311_c2

namespace OMA.S_oeis_a244311_c2

private abbrev Rows := List (List ℕ × ℕ)
private def grow (d : ℕ) (rs : Rows) : Rows :=
  rs.flatMap fun t => expand d t.2 t.1 []

private def Valid (d : ℕ) (rs : Rows) :=
  ∀ t ∈ rs, t.1.Perm (List.range d) ∧ t.2 ≤ d

private theorem validExpand (d k : ℕ) (hk : k ≤ d) (l r : List ℕ)
    (h : (l ++ r).Perm (List.range d)) : Valid (d+1) (expand d k l r) := by
  induction l generalizing r with
  | nil =>
    simp only [List.nil_append] at h
    intro t ht
    simp [expand] at ht
    subst t
    exact ⟨by rw [List.range_succ]; exact (h.cons d).trans (show ([d] ++ List.range d).Perm _ from List.perm_append_comm),
      Nat.succ_le_succ hk⟩
  | cons a l ih =>
    intro t ht
    rw [expand, List.mem_cons] at ht
    rcases ht with rfl | ht
    · refine ⟨?_, Nat.succ_le_succ (Nat.zero_le _)⟩
      rw [List.range_succ]
      exact List.perm_middle.trans ((h.cons d).trans (show ([d] ++ List.range d).Perm _ from List.perm_append_comm))
    · apply ih (r ++ [a]) _ t ht
      rw [← List.append_assoc]
      exact List.perm_append_comm.trans h

private theorem valid (d : ℕ) : Valid d (rows d) := by
  induction d with
  | zero => simp [Valid, rows]
  | succ d ih =>
    intro t ht
    rw [rows, List.mem_flatMap] at ht
    obtain ⟨s, hs, ht⟩ := ht
    exact validExpand d s.2 (ih s hs).2 s.1 [] (by simpa using (ih s hs).1) t ht

private theorem block (d k : ℕ) (l r : List ℕ) :
    emit (expand d k l r) = l ++ d :: (r ++ l).take k := by
  induction l generalizing r with
  | nil => simp [expand, emit]
  | cons a l ih =>
    rw [expand]
    change a :: emit (expand d k l (r ++ [a])) = _
    rw [ih]
    simp

private theorem countBlock (d k : ℕ) (l r : List ℕ) :
    (expand d k l r).length = l.length + 1 := by
  induction l generalizing r <;> simp [expand, *]

private theorem sizes (d : ℕ) (rs : Rows) (h : Valid d rs) :
    (grow d rs).length = rs.length * (d+1) ∧
    (emit (grow d rs)).length = (emit rs).length + rs.length * (d+1) := by
  induction rs with
  | nil => simp [grow, emit]
  | cons t rs ih =>
    obtain ⟨hp, hk⟩ := h t (by simp)
    have hl : t.1.length = d := by simpa using hp.length_eq
    obtain ⟨ha,hb⟩ := ih (fun s hs => h s (by simp [hs]))
    have he (a b : Rows) : emit (a ++ b) = emit a ++ emit b := by simp [emit]
    change (expand d t.2 t.1 [] ++ grow d rs).length = _ ∧
      (emit (expand d t.2 t.1 [] ++ grow d rs)).length =
      (t.1.take t.2 ++ emit rs).length + _
    rw [he, block]
    simp only [List.length_append, List.length_cons, List.nil_append, countBlock,
      ha, hb, hl, Nat.add_mul, Nat.one_mul]
    constructor <;> omega

private theorem lengths (d : ℕ) :
    (rows d).length = d.factorial ∧
    (standard d).length = ∑ i ∈ Finset.range d, (i+1).factorial := by
  induction d with
  | zero => simp [standard, rows, emit]
  | succ d ih =>
    obtain ⟨ha,hb⟩ := sizes d _ (valid d)
    change (grow d (rows d)).length = _ ∧ (emit (grow d (rows d))).length = _
    rw [ha, hb, ih.1, ← standard, ih.2, Finset.sum_range_succ, Nat.factorial_succ,
      Nat.mul_comm d.factorial]

    exact ⟨rfl, rfl⟩

private def Fits : Rows → Prop
  | [] => True
  | t :: rs => (∃ z, emit (t :: rs) = t.1 ++ z) ∧ Fits rs

private theorem fitsBlock (d k : ℕ) (tail : Rows) (ht : Fits tail)
    (l r z : List ℕ)
    (h : emit (expand d k l r ++ tail) = l ++ d :: ((r ++ l) ++ z)) :
    Fits (expand d k l r ++ tail) := by
  induction l generalizing r with
  | nil =>
    rw [expand, List.singleton_append, Fits]
    exact ⟨⟨z, by simpa [expand] using h⟩, ht⟩
  | cons a l ih =>
    rw [expand, List.cons_append, Fits]
    constructor
    · exact ⟨(a :: l) ++ z, by simpa [expand] using h⟩
    · apply ih (r ++ [a])
      change a :: emit (expand d k l (r ++ [a]) ++ tail) = a :: _ at h
      simpa using (List.cons.inj h).2

private theorem growFits (d : ℕ) (rs : Rows) (hv : Valid d rs) (hf : Fits rs) :
    Fits (grow d rs) ∧ (emit (grow d rs)).take d = (emit rs).take d := by
  induction rs with
  | nil => exact ⟨trivial, rfl⟩
  | cons t rs ih =>
    rw [Fits] at hf
    obtain ⟨⟨z,hz⟩,ht⟩ := hf
    obtain ⟨ft,et⟩ := ih (fun s hs => hv s (by simp [hs])) ht
    have hl : t.1.length = d := by simpa using (hv t (by simp)).1.length_eq
    have he : (emit (t :: rs)).take d = t.1 := by
      rw [hz, ← hl, List.take_left]
    let u := t.1.take t.2 ++ emit (grow d rs)
    have hu : u.take d = t.1 := by
      change (t.1.take t.2 ++ emit rs).take d = _ at he
      unfold u
      rw [List.take_append] at he ⊢
      have eq := congrArg (List.take (d - (t.1.take t.2).length)) et
      simp only [List.take_take, min_eq_left (Nat.sub_le _ _)] at eq
      rw [eq, he]
    have hu' : u = t.1 ++ u.drop d := by
      exact (List.take_append_drop d u).symm.trans (by rw [hu])
    have hg : emit (grow d (t :: rs)) = t.1 ++ d :: (t.1 ++ u.drop d) := by
      change emit (expand d t.2 t.1 [] ++ grow d rs) = _
      have app (a b : Rows) : emit (a ++ b) = emit a ++ emit b := by simp [emit]
      rw [app, block, List.nil_append, List.append_assoc, List.cons_append]
      exact congrArg (fun w => t.1 ++ d :: w) hu'
    refine ⟨fitsBlock d t.2 _ ft t.1 [] (u.drop d) hg, ?_⟩
    rw [he, hg, ← hl, List.take_left]

private theorem fits (d : ℕ) : Fits (rows d) := by
  induction d with
  | zero => exact ⟨⟨[], rfl⟩, trivial⟩
  | succ d ih => exact (growFits d _ (valid d) ih).1

private theorem window (rs : Rows) (hf : Fits rs) (t : List ℕ × ℕ) (hm : t ∈ rs) :
    t.1 <:+: emit rs := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    rw [Fits] at hf
    rcases List.mem_cons.mp hm with rfl | h
    · obtain ⟨z,hz⟩ := hf.1
      exact ⟨[],z,hz.symm⟩
    · obtain ⟨a,b,e⟩ := ih hf.2 h
      refine ⟨s.1.take s.2 ++ a,b,?_⟩
      change _ = s.1.take s.2 ++ emit rs
      rw [← e, List.append_assoc, List.append_assoc, List.append_assoc]

private theorem rotation (d k : ℕ) (r a b : List ℕ) :
    ∃ j, (b ++ d :: (r ++ a), j) ∈ expand d k (a ++ b) r := by
  induction a generalizing r with
  | nil =>
    cases b with
    | nil => exact ⟨k+1, by simp [expand]⟩
    | cons x xs => exact ⟨1, by simp [expand]⟩
  | cons x xs ih =>
    obtain ⟨j,h⟩ := ih (r ++ [x])
    exact ⟨j, List.mem_cons_of_mem _ (by simpa using h)⟩

private theorem covers (d : ℕ) (w : List ℕ) (h : w.Perm (List.range d)) :
    ∃ k, (w,k) ∈ rows d := by
  induction d generalizing w with
  | zero =>
    have hw := h.length_eq
    simp at hw
    exact ⟨0, by simp [hw, rows]⟩
  | succ d ih =>
    rw [List.range_succ] at h
    obtain ⟨b,a,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mpr (by simp : d ∈ List.range d ++ [d]))
    have hp : (d :: (b ++ a)).Perm (d :: List.range d) :=
      List.perm_middle.symm.trans (h.trans List.perm_append_comm)
    obtain ⟨k,hk⟩ := ih (a ++ b) (List.perm_append_comm.trans hp.cons_inv)
    obtain ⟨j,hj⟩ := rotation d k [] a b
    rw [rows]
    exact ⟨j, List.mem_flatMap.mpr ⟨(a ++ b,k), hk, hj⟩⟩

private theorem inBounds (d i : ℕ) (hi : i ∈ standard d) : i < d := by
  unfold standard emit at hi
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hi
  exact List.mem_range.mp ((valid d t ht).1.mem_iff.mp (List.mem_of_mem_take h))

private theorem selection (ds idx xs : List ℕ) (hb : ∀ i ∈ idx, i < ds.length) :
    List.Forall₂ (fun i x => ds[i]? = some x) idx xs ↔
      xs = idx.map (fun i => ds[i]!) := by
  induction idx generalizing xs with
  | nil => cases xs <;> simp
  | cons a l ih =>
    have ha := hb a (by simp)
    have ht := ih (xs := xs.tail) (fun i h => hb i (by simp [h]))
    cases xs with
    | nil => simp
    | cons b bs =>
      simp only [List.tail_cons] at ht
      simp only [List.forall₂_cons, List.map_cons, List.cons.injEq, ht,
        List.getElem?_eq_getElem ha, getElem!_pos ds a ha, Option.some.injEq]
      rw [eq_comm (a := b)]

private theorem readDigits (ds : List ℕ) (acc : ℕ) :
    ds.foldl (fun n x => 10 * n + x) acc =
      Nat.ofDigits 10 ds.reverse + 10 ^ ds.length * acc := by
  induction ds generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, Nat.ofDigits_append,
      List.length_reverse, List.length_cons, pow_succ]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring

private theorem spec (N p : ℕ) : p ∈ termsBelow N ↔
    10 ≤ p ∧ p < N ∧ p.Prime ∧ ∃ digits : List ℕ,
      List.Forall₂ (fun i x => (decimal p)[i]? = some x)
        (standard (decimal p).length) digits ∧
      (Nat.ofDigits 10 digits.reverse).Prime := by
  have hs (xs : List ℕ) : List.Forall₂ (fun i x => (decimal p)[i]? = some x)
      (standard (decimal p).length) xs ↔ xs = selected p :=
    selection _ _ _ (inBounds _)
  simp only [termsBelow, List.mem_filter, List.mem_range, decide_eq_true_eq, hs,
    exists_eq_left, transform, readDigits, mul_zero, add_zero]
  tauto

private def survives (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 71, 83, 331, 421, 457, 601, 619, 1999].all
    fun f => decide (2 ≤ f → f < n → n % f ≠ 0)

private theorem survives_prime (n : ℕ) (hn : n.Prime) : survives n = true := by
  unfold survives
  apply List.all_eq_true.mpr
  intro f _
  apply decide_eq_true
  intro hf hlt hd
  rcases hn.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

private def sieve (p : ℕ) := decide (10 ≤ p) && survives p && survives (transform p)

private def initial := [13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991]

set_option maxRecDepth 20000 in
private theorem screened : (List.range 1000).filter sieve = initial := by
  decide +kernel

private theorem checkTerm (p n : ℕ) (he : transform p = n := by decide +kernel)
    (h : 10 ≤ p ∧ p.Prime ∧ n.Prime := by norm_num) :
    10 ≤ p ∧ p.Prime ∧ (transform p).Prime := by rwa [he]

set_option maxRecDepth 100000 in
private theorem initial_ok (p : ℕ) (hp : p ∈ initial) :
    10 ≤ p ∧ p.Prime ∧ (transform p).Prime := by
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTerm 13 131
  · exact checkTerm 19 191
  · exact checkTerm 31 313
  · exact checkTerm 37 373
  · exact checkTerm 79 797
  · exact checkTerm 109 109101901
  · exact checkTerm 113 113111311
  · exact checkTerm 139 139131931
  · exact checkTerm 193 193191391
  · exact checkTerm 317 317313713
  · exact checkTerm 331 331333133
  · exact checkTerm 911 911919119
  · exact checkTerm 991 991999199

private theorem prefix_ok : termsBelow 1000 = initial := by
  rw [← screened]
  unfold termsBelow
  apply List.filter_congr
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨h,hp',ht⟩
    simp [sieve, h, survives_prime p hp', survives_prime _ ht]
  · intro h
    apply initial_ok
    rw [← screened]
    exact List.mem_filter.mpr ⟨hp,h⟩

end OMA.S_oeis_a244311_c2

open OMA.S_oeis_a244311_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a244311_c2.main := by
  refine ⟨fun d => (lengths d).2, ?_, spec, prefix_ok⟩
  intro d w h
  obtain ⟨k,hk⟩ := covers d w h
  exact window _ (fits d) (w,k) hk
