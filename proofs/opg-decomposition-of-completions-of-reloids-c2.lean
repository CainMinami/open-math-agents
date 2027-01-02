import OMAStatements.S_opg_decomposition_of_completions_of_reloids_c2

open OMA.S_opg_decomposition_of_completions_of_reloids_c2

namespace ReLoidProof

variable {A B C X I : Type}

lemma liftMem (c : X → I) {f : Filter X} {t : Set X} (h : t ∈ f) :
    t ∈ fiberJoin c f := fun _ => ⟨t,h,fun _ hx _ => hx⟩

lemma single (c : X → Unit) (f : Filter X) : fiberJoin c f = f := by
  apply Filter.ext
  intro t
  refine ⟨fun h => ?_, liftMem c⟩
  obtain ⟨r,hr,k⟩ := h ()
  exact f.sets_of_superset hr (fun x hx => k x hx rfl)

lemma full (c : X → I) : fiberJoin c ⊤ = ⊤ := by
  apply Filter.ext
  intro t
  refine ⟨fun h => ?_, liftMem c⟩
  apply Filter.mem_top.mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨r,hr,k⟩ := h (c x)
  have er := Filter.mem_top.mp hr
  subst r
  exact k x (Set.mem_univ _) rfl

lemma rows (f : ReLoid A B) (g : ReLoid B C) :
    compl (compose g (compl f)) = compl (compose g f) := by
  apply Filter.ext
  intro t
  constructor
  · intro h a
    obtain ⟨u,⟨r,hr,s,hs,k⟩,l⟩ := h a
    obtain ⟨q,hq,m⟩ := hr a
    refine ⟨relComp s q, ⟨q,hq,s,hs,Set.Subset.rfl⟩, ?_⟩
    rintro p ⟨b,hb,hc⟩ e
    exact l p (k ⟨b,m (p.1,b) hb e,hc⟩) e
  · intro h a
    obtain ⟨u,⟨r,hr,s,hs,k⟩,l⟩ := h a
    exact ⟨u,⟨r,liftMem Prod.fst hr,s,hs,k⟩,l⟩

lemma cols (f : ReLoid A B) (g : ReLoid B C) :
    coCompl (compose (coCompl g) f) = coCompl (compose g f) := by
  apply Filter.ext
  intro t
  constructor
  · intro h c
    obtain ⟨u,⟨r,hr,s,hs,k⟩,l⟩ := h c
    obtain ⟨q,hq,m⟩ := hs c
    refine ⟨relComp q r, ⟨r,hr,q,hq,Set.Subset.rfl⟩, ?_⟩
    rintro p ⟨b,hb,hc⟩ e
    exact l p (k ⟨b,hb,m (b,p.2) hc e⟩) e
  · intro h c
    obtain ⟨u,⟨r,hr,s,hs,k⟩,l⟩ := h c
    exact ⟨u,⟨r,hr,s,liftMem Prod.snd hs,k⟩,l⟩

def F : ReLoid ℕ Unit := Filter.map (fun n => (n,())) Filter.atTop
def G : ReLoid Unit ℕ := Filter.map (fun n => ((),n)) Filter.atTop
def U : ReLoid ℕ Unit := ⊤
def V : ReLoid Unit ℕ := ⊤

lemma cf : coCompl F = F := single Prod.snd F
lemma cg : compl G = G := single Prod.fst G
lemma cu : coCompl U = U := single Prod.snd U
lemma cv : compl V = V := single Prod.fst V
lemma fu : compl U = U := full Prod.fst
lemma fv : coCompl V = V := full Prod.snd

/- 通过单点复合。每列可以独立选择左侧尾集，但整个矩形不能统一避开对角线。 -/
def D : Set (ℕ × ℕ) := {p | p.1 ≠ p.2}

lemma leftTail (i : ℕ) : {p | i < p.1} ∈ F := by
  exact Filter.eventually_gt_atTop i

lemma rightTail (i : ℕ) : {p | i < p.2} ∈ G := by
  exact Filter.eventually_gt_atTop i

lemma colD : D ∈ coCompl (compose V F) := by
  intro i
  refine ⟨_,⟨_,leftTail i,_,V.univ_sets,Set.Subset.rfl⟩,?_⟩
  rintro p ⟨b,h,_⟩ rfl
  exact ne_of_gt h

lemma rowD : D ∈ compl (compose G U) := by
  intro i
  refine ⟨_,⟨_,U.univ_sets,_,rightTail i,Set.Subset.rfl⟩,?_⟩
  rintro p ⟨b,_,h⟩ rfl
  exact ne_of_lt h

lemma noCol : coCompl (compose V F) ≠ compose V F := by
  intro e
  obtain ⟨r,hr,s,hs,k⟩ := (show D ∈ compose V F from e ▸ colD)
  change ∀ᶠ n : ℕ in Filter.atTop, (n,()) ∈ r at hr
  obtain ⟨n,hn⟩ := hr.exists
  have es := Filter.mem_top.mp hs
  subst s
  exact (k (show (n,n) ∈ relComp Set.univ r from ⟨(),hn,Set.mem_univ _⟩)) rfl

lemma noRow : compl (compose G U) ≠ compose G U := by
  intro e
  obtain ⟨r,hr,s,hs,k⟩ := (show D ∈ compose G U from e ▸ rowD)
  change ∀ᶠ n : ℕ in Filter.atTop, ((),n) ∈ s at hs
  obtain ⟨n,hn⟩ := hs.exists
  have er := Filter.mem_top.mp hr
  subst r
  exact (k (show (n,n) ∈ relComp s Set.univ from ⟨(),Set.mem_univ _,hn⟩)) rfl

lemma separate : coCompl (compose V F) ≠ compl (compose V F) := by
  intro e
  have h : (∅ : Set (ℕ × ℕ)) ∈ compl (compose V F) := by
    intro i
    refine ⟨_,⟨_,leftTail i,_,V.univ_sets,Set.Subset.rfl⟩,?_⟩
    rintro p ⟨b,hb,_⟩ rfl
    exact (lt_irrefl p.1 hb).elim
  rw [← e] at h
  obtain ⟨t,⟨r,hr,s,hs,k⟩,l⟩ := h 0
  change ∀ᶠ n : ℕ in Filter.atTop, (n,()) ∈ r at hr
  obtain ⟨n,hn⟩ := hr.exists
  have es := Filter.mem_top.mp hs
  subst s
  exact l (n,0) (k ⟨(),hn,Set.mem_univ _⟩) rfl

end ReLoidProof
open ReLoidProof

theorem OMA.solution : type_of% @OMA.S_opg_decomposition_of_completions_of_reloids_c2.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ _ _ => rows,fun _ _ _ => cols⟩
  · intro h
    have e := h ℕ Unit ℕ U G cu
    rw [cg] at e
    exact noRow e
  · intro h
    have e := h ℕ Unit ℕ F V cv
    rw [cf] at e
    exact noCol e
  · intro h
    have e := h ℕ Unit ℕ F V cf
    rw [fv] at e
    exact noCol e
  · intro h
    have e := h ℕ Unit ℕ U G cg
    rw [fu] at e
    exact noRow e
  · intro h
    have e := h ℕ Unit ℕ F V
    rw [cv,cf] at e
    exact separate e
  · intro h
    have e := h ℕ Unit ℕ U G
    rw [cu,cg] at e
    exact noRow e
