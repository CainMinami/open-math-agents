import OMAReductions.R_arxiv_2407_05827_R1_H1_R1

-- Credit: @sashaMSU
-- Source: the directed Brooks step of @PythonProgrammer77.
open Finset OMA.R_arxiv_2407_05827_R1_H1_R1
namespace TwoPaint
open scoped Classical
variable {n : ℕ} {D : Fin n → Fin n → Prop} {U W B A : Finset (Fin n)}
variable {v x y : Fin n}
abbrev Link (D : Fin n → Fin n → Prop) (x y : Fin n) := D x y ∨ D y x
def Joined (D : Fin n → Fin n → Prop) (W : Finset (Fin n)) :=
  ∀ P : Fin n → Prop, (∀ x ∈ W, ∀ y ∈ W, Link D x y → P x → P y) →
    ∀ x ∈ W, ∀ y ∈ W, P x → P y

lemma Joined.more (h : Joined D W) (xw : x ∈ W) (e : Link D x y) :
    Joined D (insert y W) := by
  intro P step
  have move := h P (fun a ha b hb => step a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
  have xx : x ∈ insert y W := mem_insert_of_mem xw
  have yy := mem_insert_self y W
  intro u hu t ht pu
  have px : P x := by
    rcases mem_insert.mp hu with rfl|uw
    · exact step _ yy x xx e.symm pu
    exact move u uw x xw pu
  rcases mem_insert.mp ht with rfl|tw
  · exact step x xx _ yy e px
  exact move x xw t tw px

def Avoids (D : Fin n → Fin n → Prop) (v : Fin n) (W : Finset (Fin n)) :=
  (∀ x ∈ W, ¬ D v x) ∨ (∀ x ∈ W, ¬ D x v)

def Parts (D : Fin n → Fin n → Prop) (U W : Finset (Fin n)) :=
  W ⊆ U ∧ Joined D W ∧ ∃ v ∈ W, Avoids D v W

structure Regular (D : Fin n → Fin n → Prop) (U : Finset (Fin n)) : Prop where
  orient : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)
  bound : ∀ v ∈ U, (U.filter (D v)).card ≤ 2 ∧ (U.filter (fun x => D x v)).card ≤ 2

lemma Regular.loop (g : Regular D U) (xU : x ∈ U) : ¬ D x x :=
  fun e => g.orient x xU x xU ⟨e,e⟩

lemma Regular.sub (g : Regular D U) (s : W ⊆ U) : Regular D W := by
  refine ⟨fun x hx y hy => g.orient x (s hx) y (s hy),fun v hv => ?_⟩
  have h := g.bound v (s hv)
  exact ⟨(card_le_card (filter_subset_filter _ s)).trans h.1,
    (card_le_card (filter_subset_filter _ s)).trans h.2⟩

-- Maximize the connected part left around a root after reserving
-- either all its outgoing neighbors or all its incoming neighbors.
lemma allIns {P : Fin n → Prop} (h : P x ∧ ∀ z ∈ W, P z) :
    ∀ z ∈ insert x W, P z := by
  intro z hz
  rcases mem_insert.mp hz with rfl|e
  · exact h.1
  exact h.2 _ e

lemma splitOff (g : Regular D U) (ne : U.Nonempty) :
    ∃ (W B : Finset (Fin n)) (v : Fin n), W ⊆ U ∧ B ⊆ U ∧ Joined D W ∧
      v ∈ W ∧ Avoids D v W ∧ Disjoint W B ∧ B.card ≤ 2 ∧
      ∀ x ∈ W ∪ B, ∀ y ∈ U, y ∉ W ∪ B → ¬ Link D x y := by
  obtain ⟨u,hu⟩ := ne
  let L := U.powerset.filter (Parts D U)
  have ex : L.Nonempty := by
    have j : Joined D {u} := by simp [Joined]
    exact ⟨{u},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu),
      singleton_subset_iff.mpr hu,j,u,mem_singleton_self _,.inl (by simpa using g.loop hu)⟩⟩
  obtain ⟨W,hw,maxi⟩ := exists_max_image L card ex
  obtain ⟨wu,j,v,vw,free⟩ := (mem_filter.mp hw).2
  have stop (T : Finset (Fin n)) (wt : W ⊂ T) (tu : T ⊆ U)
      (jt : Joined D T) (z) (zt : z ∈ T) (a : Avoids D z T) : False :=
    (card_lt_card wt).not_ge (maxi T (mem_filter.mpr
      ⟨mem_powerset.mpr tu,tu,jt,z,zt,a⟩))
  obtain ⟨B,bu,dis,cap,near,miss⟩ : ∃ B : Finset (Fin n), B ⊆ U ∧ Disjoint W B ∧
      B.card ≤ 2 ∧ (∀ b ∈ B, Link D v b) ∧
      ∀ z ∈ U, z ∉ B → Avoids D v (insert z W) := by
    rcases free with h|h
    · exact ⟨U.filter (D v),filter_subset _ _,disjoint_left.mpr (fun x hx l => h x hx (mem_filter.mp l).2),
        (g.bound _ (wu vw)).1,fun b hb => .inl (mem_filter.mp hb).2,
        fun z zu zb => .inl (allIns
          ⟨fun e => zb (mem_filter.mpr ⟨zu,e⟩),h⟩)⟩
    exact ⟨U.filter (fun x => D x v),filter_subset _ _,disjoint_left.mpr (fun x hx l => h x hx (mem_filter.mp l).2),
      (g.bound _ (wu vw)).2,fun b hb => .inr (mem_filter.mp hb).2,
      fun z zu zb => .inr (allIns
        ⟨fun e => zb (mem_filter.mpr ⟨zu,e⟩),h⟩)⟩
  refine ⟨W,B,v,wu,bu,j,vw,free,dis,cap,?_⟩
  have isolated (x) (hx : x ∈ W) (y) (hy : y ∈ U) (out : y ∉ W ∪ B)
      (e : Link D x y) : False :=
    stop _ (ssubset_insert (fun h => out (mem_union_left _ h)))
      (insert_subset hy wu) (j.more hx e) v (mem_insert_of_mem vw)
      (miss y hy (fun h => out (mem_union_right _ h)))
  intro x hx y hy out e
  rcases mem_union.mp hx with xw|xb
  · exact isolated x xw y hy out e
  -- If the reserved side has an external neighbor, reroot there.
  -- Of its two sides at least one avoids the new connecting vertex x.
  have m : Avoids D y (insert y (insert x W)) := by
    by_cases h : D y x
    · exact .inr (allIns ⟨g.loop hy,allIns
        ⟨fun a => g.orient y hy x (bu xb) ⟨h,a⟩,fun z hz a => isolated z hz y hy out (.inl a)⟩⟩)
    exact .inl (allIns ⟨g.loop hy,allIns
      ⟨h,fun z hz a => isolated z hz y hy out (.inr a)⟩⟩)
  exact stop _ (Finset.ssubset_of_ssubset_of_subset
    (ssubset_insert (disjoint_right.mp dis xb)) (subset_insert _ _))
    (insert_subset hy (insert_subset (bu xb) wu))
    ((j.more vw (near x xb)).more (mem_insert_self _ _) e) y (mem_insert_self _ _) m

abbrev Color := Fin 2
def Valid (D : Fin n → Fin n → Prop) (A : Finset (Fin n)) (c : Fin n → Color)
    (r : Fin n → ℤ) := ∀ i ∈ A, ∀ j ∈ A, D i j → c i = c j → r i < r j
def Good (D : Fin n → Fin n → Prop) (A : Finset (Fin n)) :=
  ∃ c r, Valid D A c r

lemma addOne {c : Fin n → Color} {r : Fin n → ℤ} (h : Valid D A c r)
    (loop : ¬ D x x) (xa : x ∉ A) (a : Color)
    (free : Avoids D x (A.filter (fun z => c z = a))) :
    ∃ r', Valid D (insert x A) (Function.update c x a) r' := by
  obtain ⟨l,_,low⟩ := univ.exists_min_image r ⟨x,mem_univ _⟩
  obtain ⟨u,_,high⟩ := univ.exists_max_image r ⟨x,mem_univ _⟩
  let m := if ∀ y ∈ A, D x y → c y ≠ a then r u + 1 else r l - 1
  refine ⟨Function.update r x m,?_⟩
  intro i hi j hj e col
  rcases mem_insert.mp hi with rfl|ia
  · rcases mem_insert.mp hj with rfl|ja
    · exact (loop e).elim
    have ne : j ≠ i := fun t => xa (t ▸ ja)
    rw [Function.update_self,Function.update_of_ne ne] at col ⊢
    have bad : ¬ (∀ y ∈ A, D i y → c y ≠ a) := fun b => b j ja e col.symm
    unfold m
    rw [if_neg bad]
    have := low j (mem_univ _)
    omega
  have ni : i ≠ x := fun t => xa (t ▸ ia)
  rw [Function.update_of_ne ni] at col ⊢
  rcases mem_insert.mp hj with rfl|ja
  · rw [Function.update_self] at col ⊢
    have t := free.resolve_right (fun k => k _ (mem_filter.mpr ⟨ia,col⟩) e)
    have yes : ∀ y ∈ A, D j y → c y ≠ a :=
      fun y ya d cy => t _ (mem_filter.mpr ⟨ya,cy⟩) d
    unfold m
    rw [if_pos yes]
    have := high i (mem_univ _)
    omega
  have nj : j ≠ x := fun t => xa (t ▸ ja)
  rw [Function.update_of_ne nj] at col ⊢
  exact h i ia j ja e col

lemma missing (c : Fin n → Color) (S : Finset (Fin n)) (cap : S.card ≤ 2)
    (hy : y ∈ S) (ya : y ∉ A) : ∃ a : Color, ∀ i ∈ A, i ∈ S → c i ≠ a := by
  have small : ((S.erase y).image c).card < (univ : Finset Color).card := by
    have le := card_image_le (s:=S.erase y) (f:=c)
    rw [card_erase_of_mem hy] at le
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨a,_,out⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨a,fun i ia is eq => out (mem_image.mpr
    ⟨i,mem_erase.mpr ⟨fun e => ya (e ▸ ia),is⟩,eq⟩)⟩

lemma spare (g : Regular D U) (s : A ⊆ U) (c : Fin n → Color)
    (xu : x ∈ U) (yu : y ∈ U) (ya : y ∉ A) (e : Link D x y) :
    ∃ a : Color, Avoids D x (A.filter (fun z => c z = a)) := by
  rcases e with e|e
  · obtain ⟨a,h⟩ := missing c _ (g.bound _ xu).1 (mem_filter.mpr ⟨yu,e⟩) ya
    exact ⟨a,.inl (fun i hi l => h i (mem_filter.mp hi).1
      (mem_filter.mpr ⟨s (mem_filter.mp hi).1,l⟩) (mem_filter.mp hi).2)⟩
  obtain ⟨a,h⟩ := missing c _ (g.bound _ xu).2 (mem_filter.mpr ⟨yu,e⟩) ya
  exact ⟨a,.inr (fun i hi l => h i (mem_filter.mp hi).1
    (mem_filter.mpr ⟨s (mem_filter.mp hi).1,l⟩) (mem_filter.mp hi).2)⟩

lemma initial (g : Regular D U) (bu : B ⊆ U) (cap : B.card ≤ 2) :
    ∃ r, Valid D B (fun _ => 0) r := by
  refine ⟨fun i => if ∃ j ∈ B, D j i then 1 else 0,?_⟩
  intro i hi j hj e _
  have none : ¬ ∃ t ∈ B, D t i := by
    rintro ⟨t,ht,ti⟩
    have ne : t ≠ i := fun h => g.loop (bu hi) (h ▸ ti)
    have nj : j ≠ i := fun h => g.loop (bu hi) (h ▸ e)
    have s : (B.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
    have eq := card_le_one.mp s t (mem_erase.mpr ⟨ne,ht⟩) j (mem_erase.mpr ⟨nj,hj⟩)
    exact g.orient i (bu hi) j (bu hj) ⟨e,eq ▸ ti⟩
  simp only [if_neg none,if_pos (show ∃ t ∈ B, D t j from ⟨i,hi,e⟩)]
  exact zero_lt_one

-- T is reserved for the end of the greedy order. Any valid partial
-- coloring outside T which is zero on B extends to a solution.
def Tail (D : Fin n → Fin n → Prop) (W B T : Finset (Fin n)) :=
  ∀ c r, Valid D ((W ∪ B) \ T) c r → (∀ x ∈ B, c x = 0) → Good D (W ∪ B)

lemma component (g : Regular D U) (wu : W ⊆ U) (bu : B ⊆ U) (j : Joined D W)
    (vw : v ∈ W) (free : Avoids D v W) (dis : Disjoint W B) (cap : B.card ≤ 2) :
    Good D (W ∪ B) := by
  let L := W.powerset.filter (fun T => v ∈ T ∧ Tail D W B T)
  have last : Tail D W B {v} := by
    intro c r h cb
    have sub : (((W ∪ B) \ {v}).filter fun z => c z = 1) ⊆ W := by
      intro z hz
      obtain ⟨l,a⟩ := mem_filter.mp hz
      rcases mem_union.mp (mem_sdiff.mp l).1 with w|b
      · exact w
      exact (zero_ne_one ((cb _ b).symm.trans a)).elim
    have f : Avoids D v (((W ∪ B) \ {v}).filter fun z => c z = 1) :=
      free.imp (fun p t ht => p t (sub ht)) (fun p t ht => p t (sub ht))
    obtain ⟨r',hr⟩ := addOne h (g.loop (wu vw)) (by simp) 1 f
    rw [sdiff_singleton_eq_erase,insert_erase (mem_union_left B vw)] at hr
    exact ⟨_,_,hr⟩
  have nb : L.Nonempty :=
    ⟨{v},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr vw),
      mem_singleton_self _,last⟩⟩
  obtain ⟨T,ht,best⟩ := exists_max_image L card nb
  obtain ⟨s,vt,finish⟩ := mem_filter.mp ht
  have tw := mem_powerset.mp s
  have closed (x) (xw : x ∈ W) (y) (yw : y ∈ W) (e : Link D x y)
      (xt : x ∈ T) : y ∈ T := by
    by_contra yt
    apply (card_lt_card (ssubset_insert yt)).not_ge
    apply best
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset yw tw),mem_insert_of_mem vt,?_⟩
    intro c r h cb
    have au : (W ∪ B) \ insert y T ⊆ U := sdiff_subset.trans (union_subset wu bu)
    obtain ⟨a,q⟩ := spare g au c (wu yw) (wu xw) (by simp [xt]) e.symm
    obtain ⟨r',hr⟩ := addOne h (g.loop (wu yw)) (by simp) a q
    have eq : insert y ((W ∪ B) \ insert y T) = (W ∪ B) \ T := by
      ext z
      by_cases zy : z = y
      · subst z; simp [yw,yt]
      simp [zy]
    rw [eq] at hr
    apply finish _ _ hr
    intro z zb
    rw [Function.update_of_ne (show z ≠ y from fun e => disjoint_left.mp dis yw (e ▸ zb))]
    exact cb _ zb
  have eq := Subset.antisymm tw (show W ⊆ T from fun y hy => j (· ∈ T) closed v vw y hy vt)
  subst T
  obtain ⟨r,hr⟩ := initial g bu cap
  apply finish (fun _ => 0) r _ (fun _ _ => rfl)
  have eq : (W ∪ B) \ W = B := by
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun b => ⟨.inr b,disjoint_right.mp dis b⟩⟩
  rwa [eq]

lemma colorAll (g : Regular D U) : Good D U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|ne
    · subst U
      exact ⟨fun _ => 0,fun _ => 0,by simp [Valid]⟩
    obtain ⟨W,B,v,wu,bu,j,vw,free,dis,cap,closed⟩ := splitOff g ne
    obtain ⟨c,r,h⟩ := component g wu bu j vw free dis cap
    let S := W ∪ B
    have smaller : U \ S ⊂ U := by
      exact ⟨sdiff_subset,fun t => (mem_sdiff.mp (t (wu vw))).2 (mem_union_left _ vw)⟩
    obtain ⟨d,t,q⟩ := ih _ smaller (g.sub sdiff_subset)
    refine ⟨fun i => if i ∈ S then c i else d i,fun i => if i ∈ S then r i else t i,?_⟩
    intro x hx y hy e
    dsimp only
    split_ifs with xs ys ys
    · exact h x xs y ys e
    · exact (closed x xs y hy ys (.inl e)).elim
    · exact (closed y ys x hx xs (.inr e)).elim
    exact q x (mem_sdiff.mpr ⟨hx,xs⟩) y (mem_sdiff.mpr ⟨hy,ys⟩) e

end TwoPaint

theorem OMA.solution : OMA.R_arxiv_2407_05827_R1_H1_R1.H1 := by
  intro n D U ho hd
  exact TwoPaint.colorAll ⟨ho,fun v hv => ⟨(hd v hv).1.le,(hd v hv).2.le⟩⟩


