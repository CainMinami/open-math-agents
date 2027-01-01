import OMAStatements.S_opg_generalized_path_connectedness_in_proximity_spaces_c2

open Set OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2

namespace TwoLines

abbrev Plane := ℝ × Bool

def μ : Endofuncoid Plane where
  rel X Y := (closure X ∩ closure Y).Nonempty
  empty_left := by simp
  empty_right := by simp
  union_left := by
    intro I J Y
    rw [closure_union, union_inter_distrib_right, Set.union_nonempty]
  union_right := by
    intro X I J
    rw [closure_union, inter_union_distrib_left, Set.union_nonempty]

theorem proximity : IsSeparatedProximity μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro X Y ⟨p,h,k⟩
    exact ⟨p,k,h⟩
  · rintro X Y ⟨p,h,k⟩
    exact ⟨p,subset_closure h,subset_closure k⟩
  · intro x y h
    change (closure ({x} : Set Plane) ∩ closure {y}).Nonempty at h
    rw [closure_singleton, closure_singleton] at h
    obtain ⟨p,hx,hy⟩ := h
    exact (show p = x from hx).symm.trans hy
  · intro X Y h
    have sub : closure X ⊆ (closure Y)ᶜ := fun p hp hq => h ⟨p,hp,hq⟩
    obtain ⟨V,ho,hv,hc⟩ := normal_exists_closure_subset isClosed_closure
      isClosed_closure.isOpen_compl sub
    refine ⟨Vᶜ, ?_, ?_⟩
    · rintro ⟨p,hp,hq⟩
      rw [ho.isClosed_compl.closure_eq] at hq
      exact hq (hv hp)
    · rw [compl_compl]
      rintro ⟨p,hp,hq⟩
      exact hc hp hq

theorem disconnected : ¬ ConnectedRegarding μ univ := by
  intro h
  have hc (i : Bool) : IsClosed {p : Plane | p.2 = i} :=
    isClosed_eq continuous_snd continuous_const
  obtain ⟨p,hp,hq⟩ := h {p | p.2 = false} {p | p.2 = true}
    ⟨(0,false),rfl⟩ ⟨(0,true),rfl⟩ (by
      ext x
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      cases x.2 <;> simp)
  rw [(hc false).closure_eq] at hp
  rw [(hc true).closure_eq] at hq
  exact Bool.false_ne_true ((show p.2 = false from hp).symm.trans hq)

/- A cut splitting either horizontal line has touching closures. -/
lemma splitLine {X Y : Set Plane} (cov : X ∪ Y = univ)
    {x y : Plane} (hx : x ∈ X) (hy : y ∈ Y) (eq : x.2 = y.2) : μ.rel X Y := by
  by_contra h
  let f : ℝ → Plane := fun t => (t,x.2)
  have pc := isPreconnected_range (f := f) (continuous_id.prodMk continuous_const)
  have sub : range f ⊆ (closure Y)ᶜ ∪ (closure X)ᶜ := by
    intro p _
    by_cases he : p ∈ closure Y
    · exact Or.inr (fun k => h ⟨p,k,he⟩)
    · exact Or.inl he
  obtain ⟨p,_,hp,hq⟩ := pc _ _ isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl sub
    ⟨x,⟨x.1,rfl⟩,fun k => h ⟨x,subset_closure hx,k⟩⟩
    ⟨y,⟨y.1,Prod.ext rfl eq⟩,fun k => h ⟨y,k,subset_closure hy⟩⟩
  rcases (show p ∈ X ∪ Y by rw [cov]; trivial) with k | k
  · exact hq (subset_closure k)
  · exact hp (subset_closure k)

open scoped Classical

noncomputable def key (a b p : Plane) : ℕ ×ₗ (ℝ ×ₗ Bool) :=
  toLex (if p = a then 0 else if p = b then 2 else 1, toLex p)

lemma ordered (a b : Plane) (P : Set Plane) :
    IsStrictTotalOrder P (fun x y : P => key a b x < key a b y) where
  trichotomous x y h k := by
    have e := le_antisymm (le_of_not_gt k) (le_of_not_gt h)
    exact Subtype.ext (congrArg (fun z : ℕ ×ₗ (ℝ ×ₗ Bool) => ofLex (ofLex z).2) e)
  irrefl x := lt_irrefl _
  trans _ _ _ := lt_trans

theorem paths : OrderedPathCondition μ univ := by
  intro a _ b _
  by_cases e : a = b
  · subst b
    refine ⟨{a}, fun x y => key a a x < key a a y, subset_univ _, ordered _ _ _,
      rfl, rfl, ?_, ?_, ?_⟩
    · exact fun x hx hn => (hn hx).elim
    · exact fun x hx hn => (hn hx).elim
    · rintro X Y ⟨x,hx⟩ ⟨y,hy⟩ cov _ cut
      have ex : x = a := mem_singleton_iff.mp (cov ▸ (show x ∈ X ∪ Y from Or.inl hx) : x ∈ ({a} : Set Plane))
      have ey : y = a := mem_singleton_iff.mp (cov ▸ (show y ∈ X ∪ Y from Or.inr hy) : y ∈ ({a} : Set Plane))
      subst x
      subst y
      exact (lt_irrefl _ (cut a hx a hy)).elim
  have first (x : Plane) (hx : x ≠ a) : key a b a < key a b x := by
    apply Prod.Lex.left
    by_cases k : x = b <;> simp [hx, k, Ne.symm e]
  have last (x : Plane) (hx : x ≠ b) : key a b x < key a b b := by
    apply Prod.Lex.left
    by_cases k : x = a <;> simp [Ne.symm e, hx, k, e]
  refine ⟨univ, fun x y => key a b x < key a b y, subset_univ _, ordered _ _ _,
    mem_univ _, mem_univ _, fun x _ => first x, fun x _ => last x, ?_⟩
  rintro X Y ⟨x,hx⟩ ⟨y,hy⟩ cov _ cut
  have cover (p : Plane) : p ∈ X ∨ p ∈ Y := show p ∈ X ∪ Y by rw [cov]; trivial
  have ha : a ∈ X := by
    rcases cover a with h | h
    · exact h
    · by_cases k : x = a
      · exact k ▸ hx
      · exact (not_lt_of_ge (first x k).le (cut x hx a h)).elim
  have hb : b ∈ Y := by
    rcases cover b with h | h
    · by_cases k : y = b
      · exact k ▸ hy
      · exact (not_lt_of_ge (last y k).le (cut b h y hy)).elim
    · exact h
  obtain ⟨l,hl⟩ := exists_lt (min a.1 b.1)
  obtain ⟨r,hr⟩ := exists_gt (max a.1 b.1)
  obtain ⟨la,lb⟩ := lt_min_iff.mp hl
  obtain ⟨ra,rb⟩ := max_lt_iff.mp hr
  rcases cover (l,b.2) with h | h
  · exact splitLine cov h hb rfl
  rcases cover (r,a.2) with k | k
  · have less : key a b (l,b.2) < key a b (r,a.2) := by
      have h₁ : (l,b.2) ≠ a := fun z => la.ne (congrArg Prod.fst z)
      have h₂ : (l,b.2) ≠ b := fun z => lb.ne (congrArg Prod.fst z)
      have h₃ : (r,a.2) ≠ a := fun z => ra.ne' (congrArg Prod.fst z)
      have h₄ : (r,a.2) ≠ b := fun z => rb.ne' (congrArg Prod.fst z)
      simp only [key, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (la.trans ra))
    exact (not_lt_of_ge less.le (cut _ k _ h)).elim
  · exact splitLine cov ha k rfl

theorem counterexample : ∃ ν : Endofuncoid Plane, IsSeparatedProximity ν ∧
    OrderedPathCondition ν univ ∧ ¬ ConnectedRegarding ν univ :=
  ⟨μ, proximity, paths, disconnected⟩

end TwoLines

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2.main) := by
  intro h
  obtain ⟨ν, _, hp, hn⟩ := TwoLines.counterexample
  exact hn ((h _ ν univ).mpr hp)
