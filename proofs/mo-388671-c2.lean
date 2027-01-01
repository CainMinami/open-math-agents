import OMAStatements.S_mo_388671_c2

namespace OMA.S_mo_388671_c2

variable {S : Type} [Fintype S] [LinearOrder S] {f g : S → S}
  {r t u : Arrows S} {x y : S}

private def Single (r : Arrows S) :=
  ∀ a b c, (a,b) ∈ r → (a,c) ∈ r → b = c

private def ClosedUnder (f : S → S) (r : Arrows S) :=
  ∀ a b, (a,b) ∈ r → (b,f a) ∈ r

private theorem src (h : (x,y) ∈ r) : x ∈ sources r :=
  Finset.mem_image.mpr ⟨_,h,rfl⟩

private theorem monoSrc (h : r ⊆ t) : sources r ⊆ sources t :=
  Finset.image_mono Prod.fst h

private theorem traceSound {n : ℕ} (hs : Single r)
    (hc : ∀ a b, (a,b) ∈ r → (b,f a) ∈ r ∨ (b,f a) = (x,y))
    (ht : tracePath f n r x y = some t) :
    r ⊆ t ∧ (x,y) ∈ t ∧ Single t ∧ ClosedUnder f t := by
  induction n generalizing r x y with
  | zero => simp [tracePath] at ht
  | succ n ih =>
    rw [tracePath] at ht
    split at ht
    · split at ht
      · rename_i he
        cases ht
        exact ⟨Finset.Subset.refl _, he, hs, fun a b h =>
          (hc a b h).elim id (fun e => e.symm ▸ he)⟩
      · contradiction
    · rename_i hx
      have si : Single (insert (x,y) r) := by
        intro a b c hb hc'
        simp only [Finset.mem_insert, Prod.mk.injEq] at hb hc'
        rcases hb with ⟨ha,hb⟩ | hb <;> rcases hc' with ⟨ha2,hc2⟩ | hc'
        · exact hb.trans hc2.symm
        · exact (hx (ha ▸ src hc')).elim
        · exact (hx (ha2 ▸ src hb)).elim
        · exact hs _ _ _ hb hc'
      have ci : ∀ a b, (a,b) ∈ insert (x,y) r →
          (b,f a) ∈ insert (x,y) r ∨ (b,f a) = (y,f x) := by
        intro a b h
        simp only [Finset.mem_insert, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩ | h
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_insert.mpr (hc a b h).symm)
      obtain ⟨sub, _, st, ct⟩ := ih si ci ht
      exact ⟨fun _ h => sub (Finset.mem_insert_of_mem h),
        sub (Finset.mem_insert_self _ _), st, ct⟩

private theorem graphMem : (x,y) ∈ graphOf g ↔ g x = y := by
  simp [graphOf]

private theorem traceFull {n : ℕ} (hg : g ∘ g = f) (hr : r ⊆ graphOf g)
    (hn : Fintype.card S < (sources r).card + n) (x : S) :
    ∃ t, tracePath f n r x (g x) = some t ∧ t ⊆ graphOf g ∧
      r ⊆ t ∧ x ∈ sources t := by
  induction n generalizing r x with
  | zero =>
    have := Finset.card_le_univ (sources r)
    omega
  | succ n ih =>
    rw [tracePath]
    split
    · rename_i hx
      have he : (x,g x) ∈ r := by
        obtain ⟨⟨a,b⟩,hab,ha⟩ := Finset.mem_image.mp hx
        change a = x at ha
        subst a
        rwa [graphMem.mp (hr hab)]
      rw [if_pos he]
      exact ⟨r,rfl,hr,Finset.Subset.refl _,hx⟩
    · rename_i hx
      have sub : insert (x,g x) r ⊆ graphOf g :=
        Finset.insert_subset (graphMem.mpr rfl) hr
      have hcard : (sources (insert (x,g x) r)).card = (sources r).card + 1 := by
        unfold sources at *
        rw [Finset.image_insert, Finset.card_insert_of_notMem hx]
      obtain ⟨t,ht,st,rt,_⟩ := ih sub (by omega) (g x)
      have e : g (g x) = f x := congrFun hg x
      rw [e] at ht
      exact ⟨t,ht,st,fun _ h => rt (Finset.mem_insert_of_mem h),
        src (rt (Finset.mem_insert_self _ _))⟩

private theorem growSound {xs : List S} (hs : Single r) (hc : ClosedUnder f r)
    (hu : u ∈ grow f xs r) :
    Single u ∧ ClosedUnder f u ∧ r ⊆ u ∧ ∀ a ∈ xs, a ∈ sources u := by
  induction xs generalizing r with
  | nil =>
    simp only [grow, Finset.mem_singleton] at hu
    subst u
    exact ⟨hs,hc,Finset.Subset.refl _,by simp⟩
  | cons x xs ih =>
    rw [grow] at hu
    split at hu
    · rename_i hx
      obtain ⟨su,cu,ru,cov⟩ := ih hs hc hu
      exact ⟨su,cu,ru,List.forall_mem_cons.mpr ⟨monoSrc ru hx,cov⟩⟩
    · obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp hu
      cases ht : tracePath f (Fintype.card S + 1) r x y with
      | none => simp [ht] at hy
      | some t =>
        simp only [ht] at hy
        obtain ⟨rt,he,st,ct⟩ := traceSound hs (fun a b h => Or.inl (hc a b h)) ht
        obtain ⟨su,cu,tu,cov⟩ := ih st ct hy
        exact ⟨su,cu,fun _ h => tu (rt h),
          List.forall_mem_cons.mpr ⟨src (tu he),cov⟩⟩

private theorem growFull (xs : List S) (hg : g ∘ g = f) (hr : r ⊆ graphOf g) :
    ∃ u ∈ grow f xs r, u ⊆ graphOf g := by
  induction xs generalizing r with
  | nil => exact ⟨r,by simp [grow],hr⟩
  | cons x xs ih =>
    rw [grow]
    split
    · exact ih hr
    · obtain ⟨t,ht,st,_,_⟩ := traceFull (n := Fintype.card S + 1) hg hr (by omega) x
      obtain ⟨u,hu,su⟩ := ih st
      refine ⟨u,Finset.mem_biUnion.mpr ⟨g x,Finset.mem_univ _,?_⟩,su⟩
      simpa only [ht] using hu

private theorem sound (hu : u ∈ roots f) :
    ∃ g : S → S, g ∘ g = f ∧ u = graphOf g := by
  unfold roots at hu
  obtain ⟨hs,hc,_,cov⟩ := growSound (by simp [Single]) (by simp [ClosedUnder]) hu
  have total : ∀ a : S, ∃ b, (a,b) ∈ u := by
    intro a
    obtain ⟨⟨x,y⟩,h,e⟩ := Finset.mem_image.mp (cov a (by simp))
    change x = a at e
    subst x
    exact ⟨y,h⟩
  choose g hg using total
  refine ⟨g,funext (fun a => hs _ _ _ (hg (g a)) (hc _ _ (hg a))),?_⟩
  ext ⟨a,b⟩
  rw [graphMem]
  exact ⟨fun h => hs _ _ _ (hg a) h,fun e => e ▸ hg a⟩

private theorem full (hg : g ∘ g = f) : graphOf g ∈ roots f := by
  obtain ⟨u,hu,sub⟩ := growFull ((Finset.univ : Finset S).sort (· ≤ ·)) hg
    (Finset.empty_subset _)
  obtain ⟨k,_,rfl⟩ := sound (f := f) hu
  have e : g = k := funext fun a => graphMem.mp (sub ((graphMem (x := a)).mpr rfl))
  rw [e]
  exact hu

end OMA.S_mo_388671_c2

open OMA.S_mo_388671_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_388671_c2.main := by
  intro S inst dec f
  constructor
  · intro r
    exact ⟨sound,fun ⟨g,hg,e⟩ => e.symm ▸ full hg⟩
  · rw [hasRoot, decide_eq_true_eq]
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨g,hg,_⟩ := sound hu
      exact ⟨g,hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨_,full hg⟩
