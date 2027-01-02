import OMAStatements.S_mo_236941_c2

namespace OMA.S_mo_236941_c2
variable {G : Type} [Group G] {S : Finset G} {H K : Subgroup G}
  {a b c : G ⧸ H} {m n : ℕ}

private theorem weaken (h : Reach S H m a b) (l : m ≤ n) : Reach S H n a b := by
  obtain ⟨w,d,p,e⟩ := h
  exact ⟨w,d.trans l,p,e⟩

private theorem chain (h : Reach S H m a b) (k : Reach S H n b c) :
    Reach S H (m+n) a c := by
  obtain ⟨u,d,p,rfl⟩ := h
  obtain ⟨v,e,q,rfl⟩ := k
  refine ⟨v ++ u, by simp only [List.length_append]; omega, ?_, by rw [List.prod_append,mul_smul]⟩
  exact fun s hs => (List.mem_append.mp hs).elim (q s) (p s)

private theorem invLetters (sym : ∀ s ∈ S, s⁻¹ ∈ S) {w : List G}
    (p : ∀ s ∈ w, s ∈ S) :
    ∀ s ∈ (w.map (fun x => x⁻¹)).reverse, s ∈ S := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
  exact sym t (p t ht)

private theorem back (sym : ∀ s ∈ S, s⁻¹ ∈ S) (h : Reach S H m a b) :
    Reach S H m b a := by
  obtain ⟨u,d,p,rfl⟩ := h
  exact ⟨_, by simpa using d, invLetters sym p, by rw [← List.prod_inv_reverse,inv_smul_smul]⟩

private theorem edge (h : a = b ∨ ∃ s ∈ S, s • a = b) : Reach S H 1 a b := by
  rcases h with rfl | ⟨s,hs,rfl⟩
  · exact ⟨[],by simp,by simp,by simp⟩
  · exact ⟨[s],by simp,by simpa,by simp⟩

private theorem ball (S : Finset G) (r : ℕ) :
    ∃ T : Finset G, ∀ w : List G, w.length ≤ r → (∀ s ∈ w, s ∈ S) → w.prod ∈ T := by
  classical
  induction r with
  | zero =>
    refine ⟨{1}, ?_⟩
    intro w hw _
    simp at hw
    simp [hw]
  | succ r ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨insert 1 (Finset.image₂ (· * ·) S T), ?_⟩
    rintro (_ | ⟨s,w⟩) d p
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_image₂.mpr
        ⟨s,p s (by simp),w.prod,hT w (by simpa using d)
          (fun t ht => p t (List.mem_cons_of_mem _ ht)),by simp⟩)

private theorem bound (sym : ∀ s ∈ S, s⁻¹ ∈ S) (gen : Subgroup.closure (S : Set G) = ⊤)
    (T : Finset G) : ∃ D : ℕ, ∀ t ∈ T, ∃ w : List G,
      w.length ≤ D ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = t := by
  have allWords (t : G) : ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = t := by
    have ht : t ∈ Subgroup.closure (S : Set G) := by simp [gen]
    induction ht using Subgroup.closure_induction with
    | mem x hx => exact ⟨[x],by simpa using hx,by simp⟩
    | one => exact ⟨[],by simp,by simp⟩
    | mul x y _ _ ix iy =>
      obtain ⟨u,p,rfl⟩ := ix
      obtain ⟨v,q,rfl⟩ := iy
      exact ⟨u ++ v,fun s hs => (List.mem_append.mp hs).elim (p s) (q s),List.prod_append⟩
    | inv x _ ix =>
      obtain ⟨u,p,rfl⟩ := ix
      exact ⟨_,invLetters sym p,(List.prod_inv_reverse u).symm⟩
  choose w p e using allWords
  exact ⟨T.sup (fun t => (w t).length),fun t ht => ⟨w t,Finset.le_sup (f := fun t => (w t).length) ht,p t,e t⟩⟩

private theorem liftPath {R : G ⧸ H → G ⧸ K → Prop} {T : Finset G} {D : ℕ}
    (total : ∀ x, ∃ y, R x y) (ctrl : LocalControl S H K R T)
    (bd : ∀ t ∈ T, ∃ w : List G, w.length ≤ D ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = t)
    {y z : G ⧸ K} (ha : R a y) (hb : R b z) (h : Reach S H m a b) :
    Reach S K (D*m+D) y z := by
  have step {x x' u v} (p : R x u) (q : R x' v)
      (e : x = x' ∨ ∃ s ∈ S, s • x = x') : Reach S K D u v := by
    obtain ⟨t,ht,et⟩ := ctrl x x' u v p q e
    obtain ⟨w,d,f,rfl⟩ := bd t ht
    exact ⟨w,d,f,et⟩
  obtain ⟨w,d,p,rfl⟩ := h
  apply weaken (m := D*w.length+D) _ (Nat.add_le_add_right (Nat.mul_le_mul_left D d) D)
  clear d
  induction w generalizing z with
  | nil =>
    simp only [List.length_nil,mul_zero,zero_add]
    exact step ha hb (.inl (by simp))
  | cons s w ih =>
    obtain ⟨u,hu⟩ := total (w.prod • a)
    have h₁ := ih (fun t ht => p t (List.mem_cons_of_mem _ ht)) hu
    have h₂ := step hu hb (.inr ⟨s,p s (by simp),by rw [List.prod_cons,mul_smul]⟩)
    simpa only [List.length_cons,Nat.mul_succ] using chain h₁ h₂

private theorem sufficient (sym : ∀ s ∈ S, s⁻¹ ∈ S) (gen : Subgroup.closure (S : Set G) = ⊤)
    (R : G ⧸ H → G ⧸ K → Prop) (T : Finset G)
    (left : ∀ x, ∃ y, R x y) (right : ∀ y, ∃ x, R x y)
    (forw : LocalControl S H K R T) (rev : LocalControl S K H (fun y x => R x y) T) :
    QI S H K := by
  have tot := left
  choose f hf using tot
  obtain ⟨D,bd⟩ := bound sym gen T
  have le (r : ℕ) : D*r+D ≤ (D+1)*r+D := by rw [add_mul,one_mul]; omega
  refine ⟨f,D+1,D,by omega,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := right y
    have e : Reach S H 0 x x := ⟨[],by simp,by simp,by simp⟩
    exact ⟨x,by simpa using liftPath left forw bd (hf x) hx e⟩
  · intro r x x' h
    exact weaken (liftPath left forw bd (hf x) (hf x') h) (le r)
  · intro r x x' h
    exact weaken (liftPath (R := fun y x => R x y) right rev bd (hf x) (hf x') h) (le r)

private theorem extractMove {T : Finset G}
    (bt : ∀ w : List G, w.length ≤ n → (∀ s ∈ w, s ∈ S) → w.prod ∈ T)
    (h : Reach S H m a b) (l : m ≤ n) : ∃ t ∈ T, t • a = b := by
  obtain ⟨w,d,p,e⟩ := h
  exact ⟨_,bt w (d.trans l) p,e⟩

private theorem exampleControl (N : Subgroup G) (hn : N.Normal) (hH : H ≤ N)
    (T : Finset G) (ht : ∀ n ∈ N, ∀ s : G, s = 1 ∨ s ∈ S → n*s ∈ T)
    (a b : G) (e : (a : G ⧸ H) = (b : G ⧸ H) ∨
      ∃ s ∈ S, s • (a : G ⧸ H) = (b : G ⧸ H)) :
    ∃ t ∈ T, t • (a : G ⧸ K) = (b : G ⧸ K) := by
  have ex : ∃ s : G, (s = 1 ∨ s ∈ S) ∧ ((s*a : G) : G ⧸ H) = (b : G ⧸ H) := by
    rcases e with h | ⟨s,hs,he⟩
    · exact ⟨1,.inl rfl,by simpa using h⟩
    · exact ⟨s,.inr hs,he⟩
  obtain ⟨s,hs,he⟩ := ex
  have hn' := hn.conj_mem _ (hH (QuotientGroup.eq.mp he)) (s*a)
  rw [← mul_assoc, mul_inv_cancel, one_mul] at hn'
  refine ⟨_,ht _ hn' s hs,?_⟩
  change (((b * (s*a)⁻¹ * s * a : G)) : G ⧸ K) = _
  rw [mul_assoc,inv_mul_cancel_right]

end OMA.S_mo_236941_c2

open OMA.S_mo_236941_c2

theorem OMA.solution : type_of% @OMA.S_mo_236941_c2.main := by
  classical
  intro G inst S H K sym gen
  constructor
  · constructor
    · rintro ⟨f,A,B,_,dense,up,down⟩
      obtain ⟨T,bt⟩ := ball S ((B+(A*1+B)+B) + (A*(B+1+B)+B))
      refine ⟨fun x y => Reach S K B (f x) y,T,?_,dense,?_,?_⟩
      · exact fun x => ⟨f x,[],by simp,by simp,by simp⟩
      · intro x x' y y' p q e
        exact extractMove bt (chain (chain (back sym p) (up 1 x x' (edge e))) q)
          (Nat.le_add_right _ _)
      · intro y y' x x' p q e
        exact extractMove bt (down _ x x' (chain (chain p (edge e)) (back sym q)))
          (Nat.le_add_left _ _)
    · rintro ⟨R,T,l,r,u,v⟩
      exact sufficient sym gen R T l r u v
  · intro N hn fin hH hK
    let F := (Set.toFinite (N : Set G)).toFinset
    let T := Finset.image₂ (· * ·) F (insert 1 S)
    have ht : ∀ n ∈ N, ∀ s : G, s = 1 ∨ s ∈ S → n*s ∈ T := by
      intro n hn' s hs
      exact Finset.mem_image₂.mpr ⟨n,by simpa [F] using hn',s,Finset.mem_insert.mpr hs,rfl⟩
    apply sufficient sym gen (fun x y => ∃ a : G, (a : G ⧸ H) = x ∧ (a : G ⧸ K) = y) T
    · intro x
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨_,a,rfl,rfl⟩
    · intro y
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨_,a,rfl,rfl⟩
    · rintro x x' y y' ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ e
      exact exampleControl N hn hH T ht a b e
    · rintro y y' x x' ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ e
      exact exampleControl N hn hK T ht a b e
