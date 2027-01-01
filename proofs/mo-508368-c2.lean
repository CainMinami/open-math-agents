import OMAStatements.S_mo_508368_c2

open Finset Function OMA.S_mo_508368_c2

namespace LayerCount

variable {X : Type} [DecidableEq X] [Fintype X]

-- Outside U the map is frozen. Edges leaving U must land in A.
def Forest (k : ℕ) (U A : Finset X) :=
  {f : X → X // (∀ x, x ∉ U → f x = x) ∧
    (∀ x, x ∈ U → f x ∈ U ∨ f x ∈ A) ∧ (∀ x, f^[k] x ∉ U)}

instance (k : ℕ) (U A : Finset X) : Finite (Forest k U A) := by
  unfold Forest
  infer_instance

variable {U A T : Finset X} {k : ℕ}

omit [Fintype X] in
private theorem shorten (f g : X → X)
    (hf : ∀ x, x ∉ U → f x = x)
    (step : ∀ x, f x ∈ U ↔ x ∈ U \ T)
    (hg : ∀ x, g x = if x ∈ T then x else f x) (i : ℕ) (x : X) :
    f^[i+1] x ∈ U ↔ g^[i] x ∈ U \ T := by
  induction i generalizing x with
  | zero => simpa using step x
  | succ i ih =>
    rw [iterate_succ_apply f (i+1), iterate_succ_apply g i, hg]
    by_cases h : x ∈ T
    · have ho : f x ∉ U := fun hx => (mem_sdiff.mp ((step x).mp hx)).2 h
      simp only [if_pos h, iterate_fixed (hf _ ho), ho]
      rw [iterate_fixed (show g x = x by rw [hg, if_pos h])]
      simp [h]
    · rw [if_neg h, ih]

abbrev Pieces (k : ℕ) (U A : Finset X) :=
  Σ t : ↥U.powerset, (↥t.val → ↥A) × Forest k (U \ t.val) t.val

def glue (t : ↥U.powerset) (p : ↥t.val → ↥A)
    (g : Forest k (U \ t.val) t.val) (x : X) : X :=
  if h : x ∈ t.val then (p ⟨x,h⟩).val else g.val x

omit [Fintype X] in
private theorem glue_step (ha : Disjoint U A) (t : ↥U.powerset)
    (p : ↥t.val → ↥A) (g : Forest k (U \ t.val) t.val) (x : X) :
    glue t p g x ∈ U ↔ x ∈ U \ t.val := by
  have ht := mem_powerset.mp t.property
  by_cases h : x ∈ t.val
  · have hn : (p ⟨x,h⟩).val ∉ U :=
      disjoint_left.mp ha.symm (p ⟨x,h⟩).property
    simp [glue, h, hn]
  · simp only [glue, dif_neg h]
    by_cases hu : x ∈ U
    · have hv := mem_sdiff.mpr ⟨hu,h⟩
      exact iff_of_true ((g.property.2.1 x hv).elim (fun a => (mem_sdiff.mp a).1) (fun a => ht a)) hv
    · rw [g.property.1 x (by simp [hu])]
      simp [hu]

def join (ha : Disjoint U A) (z : Pieces k U A) : Forest (k+1) U A := by
  obtain ⟨t,p,g⟩ := z
  have ht := mem_powerset.mp t.property
  have hf : ∀ x, x ∉ U → glue t p g x = x := by
    intro x hx
    have hn : x ∉ t.val := fun h => hx (ht h)
    simp [glue, hn, g.property.1 x (by simp [hx])]
  refine ⟨glue t p g, hf, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ t.val
    · right
      simpa only [glue, dif_pos h] using (p ⟨x,h⟩).property
    · exact Or.inl ((glue_step ha t p g x).mpr (mem_sdiff.mpr ⟨hx,h⟩))
  · have hg : ∀ x, g.val x = if x ∈ t.val then x else glue t p g x := by
      intro x
      by_cases h : x ∈ t.val
      · rw [if_pos h, g.property.1 x (by simp [h])]
      · simp [glue,h]
    exact fun x hx => g.property.2.2 x ((shorten _ _ hf (glue_step ha t p g) hg k x).mp hx)

omit [Fintype X] in
private theorem inj (ha : Disjoint U A) : Injective (join (k := k) ha) := by
  rintro ⟨t,p,g⟩ ⟨s,q,b⟩ he
  have e : glue t p g = glue s q b := congrArg Subtype.val he
  have ets : t = s := by
    apply Subtype.ext
    ext x
    have h := glue_step ha t p g x
    rw [e, glue_step ha s q b x] at h
    have ht := mem_powerset.mp t.property
    have hs := mem_powerset.mp s.property
    by_cases hx : x ∈ U
    · simpa [hx] using not_congr h.symm
    · exact iff_of_false (fun a => hx (ht a)) (fun a => hx (hs a))
  subst s
  have ep : p = q := by
    funext x
    apply Subtype.ext
    simpa [glue, x.property] using congrFun e x.val
  have eg : g = b := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ t.val
    · rw [g.property.1 x (by simp [h]), b.property.1 x (by simp [h])]
    · simpa [glue,h] using congrFun e x
  rw [ep, eg]

omit [Fintype X] in
private theorem surj (ha : Disjoint U A) : Surjective (join (k := k) ha) := by
  rintro ⟨f,hf,hp,hi⟩
  let T := U.filter (fun x => f x ∉ U)
  let t : ↥U.powerset := ⟨T, mem_powerset.mpr (filter_subset _ _)⟩
  have step : ∀ x, f x ∈ U ↔ x ∈ U \ T := by
    intro x
    by_cases h : x ∈ U
    · simp [T,h]
    · simp [T,h,hf x h]
  have pa : ∀ x ∈ T, f x ∈ A := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact (hp x h).resolve_left h'
  let p : ↥t.val → ↥A := fun x => ⟨f x.val, pa _ x.property⟩
  let g : X → X := fun x => if x ∈ T then x else f x
  have hg : ∀ x, g x = if x ∈ T then x else f x := fun x => rfl
  have gb : ∀ x, x ∉ U \ T → g x = x := by
    intro x hx
    by_cases h : x ∈ T
    · simp [g,h]
    · simp [g,h,hf x (fun a => hx (mem_sdiff.mpr ⟨a,h⟩))]
  have gp : ∀ x, x ∈ U \ T → g x ∈ U \ T ∨ g x ∈ T := by
    intro x hx
    rw [hg, if_neg (mem_sdiff.mp hx).2]
    by_cases h : f x ∈ T
    · exact Or.inr h
    · exact Or.inl (mem_sdiff.mpr ⟨(step x).mpr hx,h⟩)
  let b : Forest k (U \ T) T :=
    ⟨g, gb, gp, fun x hx => hi x ((shorten f g hf step hg k x).mpr hx)⟩
  refine ⟨⟨t,p,b⟩, ?_⟩
  apply Subtype.ext
  change glue t p b = f
  funext x
  by_cases h : x ∈ T <;> simp [glue,t,p,b,g,h]

private theorem count (k : ℕ) (U A : Finset X) (ha : Disjoint U A) :
    Nat.card (Forest k U A) = layers k U.card A.card := by
  induction k generalizing U A with
  | zero =>
    rw [layers]
    split
    next h =>
      have hu := card_eq_zero.mp h
      subst U
      let e : Forest 0 ∅ A :=
        ⟨id, fun _ _ => rfl, by simp, by simp⟩
      have : Unique (Forest 0 ∅ A) :=
        ⟨⟨e⟩, fun f => Subtype.ext (funext fun x => f.property.1 x (notMem_empty _))⟩
      simp
    next h =>
      have : IsEmpty (Forest 0 U A) := ⟨fun f =>
        h (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr f.property.2.2))⟩
      simp
  | succ k ih =>
    let e := Equiv.ofBijective (join (k := k) ha) ⟨inj ha, surj ha⟩
    rw [Nat.card_congr e.symm]
    change Nat.card (Σ t : ↥U.powerset, (↥t.val → ↥A) × Forest k (U \ t.val) t.val) = _
    rw [Nat.card_sigma]
    let w := fun T : Finset X => A.card ^ T.card * layers k (U.card - T.card) T.card
    calc
      _ = ∑ t : ↥U.powerset, w t.val := by
        apply sum_congr rfl
        intro t _
        have hd : Disjoint (U \ t.val) t.val :=
          disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
        rw [Nat.card_prod, ih _ _ hd, card_sdiff_of_subset (mem_powerset.mp t.property)]
        simp [w, Nat.card_eq_fintype_card]
      _ = ∑ T ∈ U.powerset, w T := sum_finset_coe w _
      _ = _ := by
        rw [sum_powerset, layers]
        apply sum_congr rfl
        intro j _
        calc
          _ = ∑ _T ∈ powersetCard j U, A.card ^ j * layers k (U.card - j) j := by
            apply sum_congr rfl
            intro T h
            simp only [w, (mem_powersetCard.mp h).2]
          _ = _ := by rw [sum_const, card_powersetCard, smul_eq_mul, mul_assoc]

abbrev Rooted (X : Type) [DecidableEq X] [Fintype X] (k : ℕ) :=
  Σ r : X, Forest k ({r} : Finset X)ᶜ {r}

private theorem reaches (r : X) (f : Forest k ({r} : Finset X)ᶜ {r}) (x : X) :
    f.val^[k] x = r := by
  simpa using f.property.2.2 x

def forget (z : Rooted X k) :
    {f : X → X // (Set.range (f^[k])).encard = 1} := by
  obtain ⟨r,f⟩ := z
  have : Nonempty X := ⟨r⟩
  exact ⟨f.val, Set.encard_eq_one.mpr ⟨r, Set.range_eq_singleton (reaches r f)⟩⟩

private theorem uniqueRoot : Injective (forget (X := X) (k := k)) := by
  rintro ⟨r,f⟩ ⟨s,g⟩ h
  have e : f.val = g.val := congrArg Subtype.val h
  have hrs : r = s := by
    have hr := reaches r f r
    rw [e] at hr
    exact hr.symm.trans (reaches s g r)
  subst s
  rw [show f = g from Subtype.ext e]

private theorem hasRoot : Surjective (forget (X := X) (k := k)) := by
  rintro ⟨f,h⟩
  obtain ⟨r,hr⟩ := Set.encard_eq_one.mp h
  have c : ∀ x, f^[k] x = r := by
    intro x
    have hx : f^[k] x ∈ Set.range (f^[k]) := ⟨x,rfl⟩
    rwa [hr, Set.mem_singleton_iff] at hx
  have fix : f r = r := by
    calc
      f r = f (f^[k] r) := congrArg f (c r).symm
      _ = f^[k] (f r) := by rw [← iterate_succ_apply' f k r, iterate_succ_apply f k r]
      _ = r := c _
  have hf : ∀ x, x ∉ ({r} : Finset X)ᶜ → f x = x := by
    simpa using fix
  have hp : ∀ x, x ∈ ({r} : Finset X)ᶜ →
      f x ∈ ({r} : Finset X)ᶜ ∨ f x ∈ ({r} : Finset X) := by
    intro x _
    simp only [mem_compl]
    exact (Classical.em _).symm
  exact ⟨⟨r, ⟨f,hf,hp,by simp [c]⟩⟩, rfl⟩

end LayerCount

open LayerCount

theorem OMA.solution : type_of% @OMA.S_mo_508368_c2.main := by
  intro n k _ _
  let e := Equiv.ofBijective (forget (X := Fin n) (k := k)) ⟨uniqueRoot, hasRoot⟩
  rw [Nat.card_congr e.symm]
  change Nat.card (Σ r : Fin n, Forest k ({r} : Finset (Fin n))ᶜ {r}) = _
  rw [Nat.card_sigma]
  calc
    _ = ∑ _r : Fin n, layers k (n - 1) 1 := by
      apply sum_congr rfl
      intro r _
      rw [LayerCount.count _ _ _ disjoint_compl_left]
      simp [card_compl]
    _ = _ := by simp
