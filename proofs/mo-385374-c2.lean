import OMAStatements.S_mo_385374_c2
open OMA.S_mo_385374_c2

namespace TableauSwitch

abbrev Word := List Cell
variable {a b x y : Cell} {s t L M U V : Word}

def far (a b : Cell) : Prop := a.1 + 1 < b.1 ∨ b.1 + 1 < a.1

lemma far.symm (h : far a b) : far b a := Or.symm h

lemma far.ok (h : far a b) : legal a b := by
  unfold far at h
  unfold legal
  omega

lemma distinct (h : t.Pairwise legal) : t.Nodup := by
  apply h.imp
  intro x y hxy e
  subst y
  exact Nat.lt_irrefl _ (hxy.1 rfl)

lemma toggle_perm (a b : Cell) (t : Word) : (toggle a b t).Perm t := by
  induction t with
  | nil => simp [toggle]
  | cons x t ih =>
    cases t with
    | nil => simp [toggle]
    | cons y t =>
      rw [toggle]
      split
      · exact List.Perm.swap _ _ _
      · exact ih.cons _

lemma toggle_ok (h : far a b) (ht : t.Pairwise legal) :
    (toggle a b t).Pairwise legal := by
  induction t with
  | nil => simp [toggle]
  | cons x t ih =>
    cases t with
    | nil => simp [toggle]
    | cons y t =>
      rw [toggle]
      split
      next e =>
        simp only [List.pairwise_cons, List.forall_mem_cons] at ht ⊢
        have hyx : legal y x := by
          rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact h.symm.ok
          · exact h.ok
        exact ⟨⟨hyx,ht.2.1⟩,ht.1.2,ht.2.2⟩
      next =>
        rw [List.pairwise_cons] at ht ⊢
        exact ⟨fun z hz => ht.1 z ((toggle_perm _ _ _).mem_iff.mp hz), ih ht.2⟩

lemma toggle_absent (h : a ∉ t ∨ b ∉ t) : toggle a b t = t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      rw [toggle]
      simp only [List.mem_cons] at h
      split
      · grind
      · rw [ih (by simp only [List.mem_cons]; grind)]

lemma toggle_twice (a b : Cell) (ht : t.Nodup) : toggle a b (toggle a b t) = t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      obtain ⟨hx,hn⟩ := List.nodup_cons.mp ht
      rw [toggle]
      split
      next e =>
        rw [toggle, if_pos (by grind)]
      next e =>
        by_cases he : x = a ∨ x = b
        · have ha : a ∉ y :: t ∨ b ∉ y :: t := by grind
          rw [toggle_absent ha, toggle, if_neg e, toggle_absent ha]
        · have aux : ∀ u : Word, toggle a b (x :: u) = x :: toggle a b u := by
            intro u
            cases u with
            | nil => rfl
            | cons z u => rw [toggle, if_neg (by grind)]
          rw [aux, ih hn]

lemma toggle_bij (s : Word) (h : far a b) :
    Set.BijOn (toggle a b) (SYT s) (SYT s) := by
  have hm : Set.MapsTo (toggle a b) (SYT s) (SYT s) :=
    fun t ht => ⟨(toggle_perm _ _ _).trans ht.1, toggle_ok h ht.2⟩
  refine ⟨hm, ?_, fun t ht => ⟨_, hm ht, toggle_twice a b (distinct ht.2)⟩⟩
  intro u hu v hv e
  have eq := congrArg (toggle a b) e
  rwa [toggle_twice a b (distinct hu.2), toggle_twice a b (distinct hv.2)] at eq

/-- 标签从小到大的次序为 L，若 y 先出现则 x 到 y 是下降。 -/
def desc : Word → Cell → Cell → Bool
  | [], _, _ => false
  | z :: l, x, y => if z = y then true else if z = x then false else desc l x y

def twins (d : Cell → Cell → Bool) (a b : Cell) : Prop :=
  ∀ z, z ≠ a → z ≠ b → d z a = d z b ∧ d a z = d b z

lemma same (P Q : Word) (h : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    desc (P ++ a :: b :: Q) x y = desc (P ++ b :: a :: Q) x y := by
  induction P with
  | nil => simp only [List.nil_append, desc]; grind
  | cons z P ih => simp only [List.cons_append, desc, ih]

lemma adjacent (P Q : Word) (ha : a ∉ P) (hb : b ∉ P) :
    twins (desc (P ++ a :: b :: Q)) a b := by
  intro z za zb
  induction P with
  | nil => simp [desc, Ne.symm za, Ne.symm zb]
  | cons w P ih =>
    simp only [List.mem_cons, not_or] at ha hb
    obtain ⟨h1,h2⟩ := ih ha.2 hb.2
    simp only [List.cons_append, desc, Ne.symm ha.1, Ne.symm hb.1, if_false, h1,h2, and_self]

lemma on_pair (P Q : Word) (ha : a ∉ P) (hb : b ∉ P) (ne : a ≠ b) :
    desc (P ++ a :: b :: Q) a b = false ∧ desc (P ++ a :: b :: Q) b a = true := by
  induction P with
  | nil => simp [desc, ne]
  | cons w P ih =>
    simp only [List.mem_cons, not_or] at ha hb
    simpa [desc, Ne.symm ha.1, Ne.symm hb.1] using ih ha.2 hb.2

abbrev Test := Cell → Cell → Bool
variable {d e : Test}

lemma edge (d : Test) (x y : Cell) (t : Word) :
    comaj d (x :: y :: t) = (if d x y then t.length + 1 else 0) + comaj d (y :: t) := by
  rw [comaj]

lemma score_congr (h : ∀ x ∈ t, ∀ y ∈ t, legal x y → d x y = e x y)
    (ht : t.Pairwise legal) : comaj d t = comaj e t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      obtain ⟨hx,ht⟩ := List.pairwise_cons.mp ht
      have he := h x (by simp) y (by simp) (hx y (by simp))
      rw [edge d, edge e, he, ih (fun u hu v hv => h u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv)) ht]

lemma tail_eq (h : ∀ x y, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → d x y = e x y)
    (hd : twins d a b) (ha : a ∉ t) (hb : b ∉ t) (ht : t.Pairwise legal) :
    comaj d (b :: t) = comaj e (a :: t) := by
  cases t with
  | nil => rfl
  | cons z t =>
    have he : comaj d (z :: t) = comaj e (z :: t) := by
      apply score_congr _ ht
      intro x hx y hy _
      exact h x y (by grind)
    have hz := (hd z (by grind) (by grind)).2
    rw [edge d, edge e, he, ← hz, h a z (by grind)]

lemma switch_score (h : ∀ x y, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → d x y = e x y)
    (hd : twins d a b) (he : twins e a b)
    (hab : d a b = e b a) (hba : d b a = e a b) (ht : t.Pairwise legal) :
    comaj d t = comaj e (toggle a b t) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      have hn := distinct ht
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      have ht' := (List.pairwise_cons.mp ht).2
      rw [toggle]
      split
      next p =>
        have ht'' := (List.pairwise_cons.mp ht').2
        rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rw [edge d, edge e, hab, tail_eq h hd hn.1.2 hn.2.1 ht'']
        · have hd' : twins d x y := by
            intro z h1 h2
            exact ⟨(hd z h2 h1).1.symm,(hd z h2 h1).2.symm⟩
          rw [edge d, edge e, hba, tail_eq (e := e) (fun u v p => h u v (by grind))
            hd' hn.1.2 hn.2.1 ht'']
      next p =>
        rw [comaj, h x y p, ih ht']
        cases t with
        | nil => rfl
        | cons z t =>
          have hl := (toggle_perm a b (y :: z :: t)).length_eq
          rw [toggle] at hl ⊢
          split at hl
          next q =>
            rw [if_pos q, edge e x z]
            have hx : e x y = e x z := by
              rcases q with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact (he x (by grind) (by grind)).1
              · exact (he x (by grind) (by grind)).1.symm
            rw [hx]
            rfl
          next q =>
            rw [if_neg q]
            simp only [List.length_cons, Nat.succ.injEq] at hl
            rw [edge e x y, hl, List.length_cons]

/-- 用指定格子交换串在两个标签次序之间传递统计量。 -/
def Route (s L M : Word) (m : Moves) : Prop :=
  Set.BijOn (run m) (SYT s) (SYT s) ∧
  ∀ t ∈ SYT s, comaj (desc L) t = comaj (desc M) (run m t)

lemma stay (s L : Word) : Route s L L [] :=
  ⟨Set.bijOn_id _, fun _ _ => rfl⟩

lemma run_append (m n : Moves) : run (m ++ n) = run n ∘ run m := by
  funext t
  simp [run]

lemma Route.trans {N : Word} {m n : Moves} (hm : Route s L M m)
    (hn : Route s M N n) : Route s L N (m ++ n) := by
  unfold Route
  rw [run_append]
  exact ⟨hn.1.comp hm.1, fun t ht => (hm.2 t ht).trans (hn.2 _ (hm.1.1 ht))⟩

lemma single (s P Q : Word) (h : far a b) (nd : (P ++ a :: b :: Q).Nodup) :
    Route s (P ++ a :: b :: Q) (P ++ b :: a :: Q) [(a,b)] := by
  have hp := (List.pairwise_append.mp nd).2.2
  have ha : a ∉ P := fun e => hp a e a (by simp) rfl
  have hb : b ∉ P := fun e => hp b e b (by simp) rfl
  have ne : a ≠ b := by unfold far at h; grind
  have u := on_pair P Q ha hb ne
  have v := on_pair P Q hb ha ne.symm
  refine ⟨toggle_bij s h, fun t ht => ?_⟩
  have h' : twins (desc (P ++ b :: a :: Q)) a b := by
    intro z za zb
    have v' := adjacent P Q hb ha z zb za
    exact ⟨v'.1.symm, v'.2.symm⟩
  exact switch_score (fun _ _ => same P Q) (adjacent P Q ha hb)
    h' (u.1.trans v.1.symm) (u.2.trans v.2.symm) ht.2

lemma pull (s P A Q : Word) (h : ∀ a ∈ A, far a b)
    (nd : (P ++ (A ++ b :: Q)).Nodup) :
    Route s (P ++ (A ++ b :: Q)) (P ++ b :: (A ++ Q))
      (A.reverse.map fun a => (a,b)) := by
  induction A generalizing P with
  | nil => exact stay _ _
  | cons a A ih =>
    have h₁ := ih (P ++ [a]) (fun z hz => h z (by simp [hz])) (by simpa using nd)
    have hp : (P ++ a :: b :: (A ++ Q)).Perm (P ++ ((a :: A) ++ b :: Q)) := by
      apply List.Perm.append_left
      apply List.Perm.cons
      exact List.perm_middle.symm
    have h₂ := single s P (A ++ Q) (h a (by simp)) (hp.nodup_iff.mpr nd)
    simp only [List.append_assoc, List.singleton_append] at h₁
    simpa using h₁.trans h₂

lemma block (s P A B : Word) (h : ∀ a ∈ A, ∀ b ∈ B, far a b)
    (nd : (P ++ (A ++ B)).Nodup) :
    Route s (P ++ (A ++ B)) (P ++ (B ++ A)) (cross A B) := by
  induction B generalizing P with
  | nil => simpa [cross] using stay s (P ++ A)
  | cons b B ih =>
    have h₁ := pull s P A B (b := b) (fun a ha => h a ha b (by simp)) nd
    have hp : (P ++ b :: (A ++ B)).Perm (P ++ (A ++ b :: B)) :=
      List.Perm.append_left _ List.perm_middle.symm
    have h₂ := ih (P ++ [b]) (fun a ha z hz => h a ha z (by simp [hz]))
      (by simpa using hp.nodup_iff.mpr nd)
    simp only [List.append_assoc, List.singleton_append] at h₂
    simpa [cross] using h₁.trans h₂

def south (a b : Cell) : Prop :=
  b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

lemma compare_labels {R : Cell → Cell → Prop} (hl : L.Pairwise R)
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) :
    (R x y ∧ desc L x y = false) ∨ (R y x ∧ desc L x y = true) := by
  induction L with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hz,hr⟩ := List.pairwise_cons.mp hl
    rw [desc]
    by_cases hzy : z = y
    · subst z
      exact Or.inr ⟨hz _ (by simpa [ne] using hx), by simp⟩
    rw [if_neg hzy]
    have hy' : y ∈ l := by simpa [Ne.symm hzy] using hy
    by_cases hzx : z = x
    · subst z
      exact Or.inl ⟨hz _ hy', by simp⟩
    rw [if_neg hzx]
    exact ih hr (by simpa [Ne.symm hzx] using hx) hy'

lemma endpointN (hl : s.Pairwise north) (ht : t ∈ SYT s) :
    comaj (desc s) t = comaj natural t := by
  apply score_congr _ ht.2
  intro x hx y hy h
  have ne : x ≠ y := by intro e; subst y; exact Nat.lt_irrefl _ (h.1 rfl)
  have hc := compare_labels hl (ht.1.mem_iff.mp hx) (ht.1.mem_iff.mp hy) ne
  unfold north at hc
  unfold legal at h
  unfold natural
  rcases hc with ⟨hh,e⟩ | ⟨hh,e⟩
  · rw [e, decide_eq_false (by omega)]
  · rw [e, decide_eq_true (by omega)]

lemma endpointS (hl : L.Pairwise south) (hp : L.Perm s) (ht : t ∈ SYT s) :
    comaj schur t = comaj (desc L) t := by
  apply score_congr _ ht.2
  intro x hx y hy h
  have ne : x ≠ y := by intro e; subst y; exact Nat.lt_irrefl _ (h.1 rfl)
  have hm := ht.1.trans hp.symm
  have hc := compare_labels hl (hm.mem_iff.mp hx) (hm.mem_iff.mp hy) ne
  unfold south at hc
  unfold legal at h
  unfold schur
  rcases hc with ⟨hh,e⟩ | ⟨hh,e⟩
  · rw [e, decide_eq_false (by omega)]
  · rw [e, decide_eq_true (by omega)]

lemma skip (V : Word) (hx : x ∉ U) (hy : y ∉ U) :
    desc (U ++ V) x y = desc V x y := by
  induction U with
  | nil => rfl
  | cons z U ih =>
    simp only [List.mem_cons, not_or] at hx hy
    simp [desc, Ne.symm hx.1, Ne.symm hy.1, ih hx.2 hy.2]

lemma keep (V : Word) (h : x ∈ U ∨ y ∈ U) :
    desc (U ++ V) x y = desc U x y := by
  induction U with
  | nil => simp at h
  | cons z U ih =>
    simp only [List.cons_append, desc]
    split
    · rfl
    split
    · rfl
    exact ih (by grind)

lemma foundX (hx : x ∈ U) (hy : y ∉ U) : desc U x y = false := by
  induction U with
  | nil => simp at hx
  | cons z U ih =>
    rw [desc, if_neg (by grind)]
    split
    · rfl
    exact ih (by grind) (by grind)

lemma foundY (hx : x ∉ U) (hy : y ∈ U) : desc U x y = true := by
  induction U with
  | nil => simp at hy
  | cons z U ih =>
    rw [desc]
    split
    · rfl
    rw [if_neg (by grind)]
    exact ih (by grind) (by grind)

/-- 将 V 从标签次序末尾转到最前，只有跨界的两类相邻项改变下降状态。 -/
def mark (k : ℕ) (x : Cell) : ℕ := if k ≤ x.1 then 1 else 0

lemma rotate_aux (k : ℕ) (hu : ∀ z ∈ U, z.1 < k) (hv : ∀ z ∈ V, k ≤ z.1)
    (hm : ∀ z ∈ x :: t, z ∈ U ++ V) :
    comaj (desc (V ++ U)) (x :: t) + (t.length + 1) * mark k x =
    comaj (desc (U ++ V)) (x :: t) + ((x :: t).map (mark k)).sum := by
  induction t generalizing x with
  | nil => simp [comaj]
  | cons y t ih =>
    have ht := ih (x := y) (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    have hx := List.mem_append.mp (hm x (by simp))
    have hy := List.mem_append.mp (hm y (by simp))
    rw [edge (desc (V ++ U)), edge (desc (U ++ V)), List.map_cons, List.sum_cons,
      List.length_cons]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have nx : x ∉ V := fun h => Nat.not_le_of_gt (hu x hx) (hv x h)
      have ny : y ∉ V := fun h => Nat.not_le_of_gt (hu y hy) (hv y h)
      rw [skip U nx ny, keep V (Or.inl hx)]
      simp only [mark, if_neg (Nat.not_le.mpr (hu _ hx)), if_neg (Nat.not_le.mpr (hu _ hy)),
        mul_zero] at ht ⊢
      omega
    · have nx : x ∉ V := fun h => Nat.not_le_of_gt (hu x hx) (hv x h)
      have ny : y ∉ U := fun h => Nat.not_le_of_gt (hu y h) (hv y hy)
      rw [keep U (Or.inr hy), foundY nx hy, keep V (Or.inl hx), foundX hx ny]
      simp only [mark, if_neg (Nat.not_le.mpr (hu _ hx)), if_pos (hv _ hy), mul_zero,
        mul_one, Bool.false_eq_true, if_false, if_true] at ht ⊢
      omega
    · have nx : x ∉ U := fun h => Nat.not_le_of_gt (hu x h) (hv x hx)
      have ny : y ∉ V := fun h => Nat.not_le_of_gt (hu y hy) (hv y h)
      rw [keep U (Or.inl hx), foundX hx ny, keep V (Or.inr hy), foundY nx hy]
      simp only [mark, if_neg (Nat.not_le.mpr (hu _ hy)), if_pos (hv _ hx), mul_zero,
        mul_one, Bool.false_eq_true, if_false, if_true] at ht ⊢
      omega
    · have nx : x ∉ U := fun h => Nat.not_le_of_gt (hu x h) (hv x hx)
      have ny : y ∉ U := fun h => Nat.not_le_of_gt (hu y h) (hv y hy)
      rw [skip V nx ny, keep U (Or.inl hx)]
      simp only [mark, if_pos (hv _ hx), if_pos (hv _ hy), mul_one] at ht ⊢
      omega

lemma first_zero (hs : Shape s) (ht : x :: t ∈ SYT s) : x.1 = 0 := by
  by_contra hn
  have hx := ht.1.mem_iff.mp (List.mem_cons_self (a := x) (l := t))
  have hy := hs.2 x hx (x.1 - 1,x.2) (by simp) (le_refl _)
  have hm := ht.1.mem_iff.mpr hy
  rw [List.mem_cons] at hm
  rcases hm with e | h
  · have := congrArg Prod.fst e
    dsimp at this
    omega
  · have := ((List.pairwise_cons.mp ht.2).1 _ h).2 rfl
    dsimp at this
    omega

lemma rotate (k : ℕ) (hk : 0 < k) (hs : Shape s) (hp : (U ++ V).Perm s)
    (hu : ∀ z ∈ U, z.1 < k) (hv : ∀ z ∈ V, k ≤ z.1) (ht : t ∈ SYT s) :
    comaj (desc (V ++ U)) t = comaj (desc (U ++ V)) t + (s.map (mark k)).sum := by
  rw [← (ht.1.map (mark k)).sum_eq]
  cases t with
  | nil => simp [comaj]
  | cons x t =>
    have eq := rotate_aux k hu hv (x := x) (t := t)
      (fun _ hz => (ht.1.trans hp.symm).mem_iff.mp hz)
    have hx : mark k x = 0 := by simp [mark, first_zero hs ht, Nat.not_le.mpr hk]
    simpa [hx] using eq

def cost (k : ℕ) (s : Word) : ℕ := (s.map fun x => x.1 + 1 - k).sum

lemma cost_step (k : ℕ) (s : Word) :
    cost k s = (s.map (mark k)).sum + cost (k+1) s := by
  unfold cost
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  unfold mark
  split <;> omega

lemma cost_end (k : ℕ) (h : ∀ x ∈ s, x.1 < k) : cost k s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx := h x (by simp)
    have he := ih (fun z hz => h z (by simp [hz]))
    unfold cost at *
    rw [List.map_cons, List.sum_cons, he]
    omega

def row (k : ℕ) (V : Word) := V.takeWhile (fun x => x.1 == k)
def rest (k : ℕ) (V : Word) := V.dropWhile (fun x => x.1 == k)

lemma split_row (k : ℕ) (V : Word) : row k V ++ rest k V = V :=
  List.takeWhile_append_dropWhile

lemma row_eq {k : ℕ} (hx : x ∈ row k V) : x.1 = k :=
  beq_iff_eq.mp (List.mem_takeWhile_imp (p := fun z : Cell => z.1 == k) hx)

lemma row_sorted (k : ℕ) (h : V.Pairwise north) : (row k V).Pairwise south := by
  have hp : (row k V).Pairwise north := h.sublist (List.takeWhile_sublist _)
  apply hp.imp_of_mem
  intro x y hx hy hxy
  have ex := row_eq hx
  have ey := row_eq hy
  unfold north at hxy
  unfold south
  omega

lemma rest_sorted (k : ℕ) (h : V.Pairwise north) : (rest k V).Pairwise north :=
  h.sublist (List.dropWhile_sublist _)

lemma rest_bound (k : ℕ) (h : V.Pairwise north) (hv : ∀ z ∈ V, k ≤ z.1) :
    ∀ z ∈ rest k V, k + 1 ≤ z.1 := by
  induction V with
  | nil => simp [rest]
  | cons y V ih =>
    obtain ⟨hy,hl⟩ := List.pairwise_cons.mp h
    by_cases he : y.1 = k
    · simpa [rest, he] using ih hl (fun z hz => hv z (by simp [hz]))
    · have hgt := hv y (by simp)
      have hrest : rest k (y :: V) = y :: V := by simp [rest, he]
      rw [hrest]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := hy z hz
        unfold north at this
        omega

lemma shape_nodup (hs : Shape s) : s.Nodup := by
  apply hs.1.imp
  intro x y h e
  subst y
  simp [north] at h

/-- 递归不变量。U 包含前 k 行，按从下向上的次序排列，V 包含其余行，
按从上向下的次序排列。下一步的标签次序为 R U W，其中 V = R W。
先交换 U 与 W 得到 V U，再将 V 转到末尾得到 U V。 -/
lemma sweep (f k : ℕ) (hs : Shape s) (hk : 0 < k)
    (bound : ∀ x ∈ s, x.1 < k + f) (hp : (U ++ V).Perm s)
    (su : U.Pairwise south) (sv : V.Pairwise north)
    (hu : ∀ x ∈ U, x.1 < k) (hv : ∀ x ∈ V, k ≤ x.1) :
    Set.BijOn (run (passes f k U V)) (SYT s) (SYT s) ∧
    ∀ t ∈ SYT s, comaj schur t =
      comaj (desc (U ++ V)) (run (passes f k U V) t) + cost k s := by
  induction f generalizing k U V with
  | zero =>
    have hnil : V = [] := by
      cases V with
      | nil => rfl
      | cons y V =>
        have hlo := hv y (by simp)
        have hhi := bound y (hp.mem_iff.mp (by simp))
        omega
    subst V
    rw [cost_end k bound, passes, List.append_nil]
    rw [List.append_nil] at hp
    exact ⟨Set.bijOn_id _, fun t ht => (endpointS su hp ht).trans (Nat.add_zero _).symm⟩
  | succ f ih =>
    let R := row k V
    let W := rest k V
    have splitV : R ++ W = V := split_row k V
    have hw : ∀ z ∈ W, k + 1 ≤ z.1 := rest_bound k sv hv
    have hR : ∀ z ∈ R, z.1 = k := fun _ hz => row_eq hz
    have hp' : ((R ++ U) ++ W).Perm s := by
      have e : (U ++ R) ++ W = U ++ V := by rw [List.append_assoc, splitV]
      exact (List.perm_append_comm.append_right W).trans (e.symm ▸ hp : ((U ++ R) ++ W).Perm s)
    have su' : (R ++ U).Pairwise south := by
      rw [List.pairwise_append]
      refine ⟨row_sorted k sv, su, ?_⟩
      intro x hx y hy
      exact Or.inl ((hu y hy).trans_eq (hR x hx).symm)
    have hu' : ∀ x ∈ R ++ U, x.1 < k + 1 := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [hR _ h]; omega
      · exact Nat.lt_succ_of_lt (hu _ h)
    have recStep := ih (k+1) (by omega) (fun z hz => by have := bound _ hz; omega)
      hp' su' (rest_sorted k sv) hu' hw
    have sep : ∀ a ∈ U, ∀ b ∈ W, far a b := by
      intro a ha b hb
      exact Or.inl (by have := hu _ ha; have := hw _ hb; omega)
    have nd := hp'.nodup_iff.mpr (shape_nodup hs)
    rw [List.append_assoc] at nd
    have exchange := block s R U W sep nd
    rw [← List.append_assoc, ← List.append_assoc R W U, splitV] at exchange
    change Set.BijOn (run (passes f (k+1) (R ++ U) W ++ cross U W)) _ _ ∧
      ∀ t ∈ SYT s, comaj schur t = comaj (desc (U ++ V))
        (run (passes f (k+1) (R ++ U) W ++ cross U W) t) + cost k s
    rw [run_append]
    refine ⟨exchange.1.comp recStep.1, ?_⟩
    intro t ht
    have hm := recStep.1.1 ht
    have hn := exchange.1.1 hm
    rw [recStep.2 t ht, exchange.2 _ hm, rotate k hk hs hp hu hv hn, cost_step k,
      Nat.add_assoc, Function.comp_apply]

end TableauSwitch

open TableauSwitch

theorem OMA.solution : type_of% @OMA.S_mo_385374_c2.main := by
  intro s hs
  have hp : (row 0 s ++ rest 0 s).Perm s := by rw [split_row]
  have bound : ∀ x ∈ s, x.1 < 1 + s.toFinset.sup Prod.fst := by
    intro x hx
    have h : x.1 ≤ s.toFinset.sup Prod.fst :=
      Finset.le_sup (f := Prod.fst) (List.mem_toFinset.mpr hx)
    omega
  have h := sweep _ 1 hs Nat.one_pos bound hp (row_sorted 0 hs.1) (rest_sorted 0 hs.1)
    (fun x hx => by rw [row_eq hx]; omega) (rest_bound 0 hs.1 (fun _ _ => Nat.zero_le _))
  refine ⟨h.1, ?_⟩
  intro t ht
  have he := h.2 _ ht
  rw [split_row, endpointN hs.1 (h.1.1 ht)] at he
  have hc : cost 1 s = bStat s := by simp [cost, bStat]
  rw [hc] at he
  exact he.symm
