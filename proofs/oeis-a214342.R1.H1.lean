import OMAReductions.R_oeis_a214342_R1

open OMA.S_oeis_a214342 Finset

private theorem boundary {p : ℕ} (V : Finset ℕ)
    (root : p ∈ V) (y : ℕ) (hy : y ∈ descendants p) (outside : y ∉ V) :
    ∃ u ∈ V, ∃ v ∉ V, Step u v := by
  change Relation.TransGen Step p y at hy
  induction hy with
  | single h => exact ⟨p, root, _, outside, h⟩
  | @tail u v _ h ih =>
    by_cases hu : u ∈ V
    · exact ⟨u,hu,v,outside,h⟩
    · exact ih hu

private theorem outside_node (p k : ℕ) (hk : k ≤ 36)
    (bad : ¬ ((descendants p).Finite ∧ (descendants p).ncard ≤ 35))
    (V : Finset ℕ) (hV : V.card ≤ k) (hp : p ∈ V) (hpos : 1 ≤ p) :
    ∃ u ∈ V, ∃ v ∉ V, Step u v := by
  classical
  by_contra hnone
  apply bad
  have sub : descendants p ⊆ ↑(V.erase p) := by
    intro y hy
    have hg : p < y := by
      have hh : Relation.TransGen Step p y := hy
      clear hy
      induction hh with
      | single h => obtain ⟨_,d,_,he⟩ := h; omega
      | tail _ h ih => obtain ⟨_,d,_,he⟩ := h; omega
    exact mem_erase.mpr ⟨hg.ne', Classical.byContradiction fun neg => hnone (boundary V hp y hy neg)⟩
  refine ⟨(finite_toSet _).subset sub,(Set.ncard_le_ncard sub (finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, card_erase_of_mem hp]
  omega

private theorem grow (p : ℕ) (hp : p.Prime)
    (bad : ¬ ((descendants p).Finite ∧ (descendants p).ncard ≤ 35))
    (k : ℕ) (hk : k ≤ 36) :
    ∃ S : Finset (ℕ × ℕ), S.card = k+1 ∧ (1,0) ∈ S ∧
      (∀ u ∈ S, u.2 < u.1 ∧ ∃ e ≤ k, u.1 = 10^e) ∧
      (∀ u ∈ S, u ≠ (1,0) → ∃ v ∈ S, ∃ d : ℕ, d ≤ 9 ∧ u = (10*v.1,10*v.2+d)) ∧
      ∀ u ∈ S, (u.1*p+u.2).Prime := by
  induction k with
  | zero =>
    refine ⟨{(1,0)},rfl,by simp,?_,?_,?_⟩
    · intro u hu
      rw [mem_singleton.mp hu]
      exact ⟨by decide,0,le_rfl,rfl⟩
    · simp
    · simp [hp]
  | succ k ih =>
    obtain ⟨S,sc,sr,sb,st,sp⟩ := ih (by omega)
    let f := fun u : ℕ × ℕ => u.1*p+u.2
    have small : (S.image f).card ≤ k+1 := card_image_le.trans sc.le
    have root : p ∈ S.image f := mem_image.mpr ⟨(1,0),sr,by simp [f]⟩
    obtain ⟨x,hx,y,hy,py,d,hd,e⟩ := outside_node p _ hk bad _ small root hp.pos
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    let w := (10*u.1,10*u.2+d)
    have fw : f w = y := by rw [e]; dsimp [f,w]; ring
    have hw : w ∉ S := fun h => hy (mem_image.mpr ⟨_,h,fw⟩)
    refine ⟨insert w S,by rw [card_insert_of_notMem hw,sc],mem_insert_of_mem sr,?_,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · obtain ⟨lt,i,hi,ei⟩ := sb u hu
        exact ⟨by dsimp [w]; omega,i+1,by omega,by dsimp [w]; rw [ei,pow_succ,mul_comm]⟩
      obtain ⟨lt,i,hi,ei⟩ := sb z h
      exact ⟨lt,i,by omega,ei⟩
    · intro z hz hn
      rcases mem_insert.mp hz with rfl|h
      · exact ⟨u,mem_insert_of_mem hu,d,hd,rfl⟩
      obtain ⟨v,hv,he⟩ := st z h hn
      exact ⟨v,mem_insert_of_mem hv,he⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · change (f w).Prime
        rwa [fw]
      exact sp z h

private theorem small_cert (p : ℕ) (W : List (ℕ × List ℕ)) (root : p ∈ W.map Prod.fst)
    (hsize : W.length ≤ 35)
    (cert : ∀ u ∈ W, ∀ d : Fin 10, 10*u.1 + d.val ∈ W.map Prod.fst ∨
      (let z := u.2[d.val]?.getD 0
       1 < z ∧ z < 10*u.1 + d.val ∧ (10*u.1 + d.val) % z = 0)) :
    (descendants p).Finite ∧ (descendants p).ncard ≤ 35 := by
  let V := (W.map Prod.fst).toFinset
  have step (x y : ℕ) (hx : x ∈ V) (h : Step x y) : y ∈ V := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨prime,d,hd,rfl⟩ := h
    rcases cert u hu ⟨d,by omega⟩ with ha|ha
    · exact List.mem_toFinset.mpr ha
    dsimp only at ha
    obtain ⟨gt,lt,rem⟩ := ha
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero rem) with he|he <;> omega
  have sub : descendants p ⊆ ↑V := by
    intro y hy
    change Relation.TransGen Step p y at hy
    induction hy with
    | single h => exact step _ _ (List.mem_toFinset.mpr root) h
    | tail _ h ih => exact step _ _ ih h
  refine ⟨(finite_toSet _).subset sub,(Set.ncard_le_ncard sub (finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  apply (W.map Prod.fst).toFinset_card_le.trans
  rw [List.length_map]; exact hsize

private theorem closed23 : (descendants 23).Finite ∧ (descendants 23).ncard ≤ 35 := by
  apply small_cert 23
    [(23,[2,3,2,0,2,5,2,3,2,0]),
     (233,[2,3,2,0,2,5,2,3,2,0]),
     (239,[2,3,2,0,2,5,2,3,2,0]),
     (2333,[2,3,2,0,2,5,2,3,2,0]),
     (2339,[2,3,2,149,2,5,2,3,2,0]),
     (2393,[2,3,2,7,2,5,2,3,2,37]),
     (2399,[2,3,2,0,2,5,2,3,2,103]),
     (23333,[2,3,2,353,2,5,2,3,2,19]),
     (23339,[2,3,2,17,2,5,2,3,2,31]),
     (23399,[2,3,2,0,2,5,2,3,2,211]),
     (23993,[2,3,2,0,2,5,2,3,2,7]),
     (233993,[2,3,2,0,2,5,2,3,2,7]),
     (239933,[2,3,2,0,2,5,2,3,2,19]),
     (2339933,[2,3,2,691,2,5,2,3,2,0]),
     (2399333,[2,3,2,7,2,5,2,3,2,179]),
     (23399339,[2,3,2,193,2,5,2,3,2,173])]
    (by decide) (by decide)
  decide +kernel

private theorem closed29 : (descendants 29).Finite ∧ (descendants 29).ncard ≤ 35 := by
  apply small_cert 29
    [(29,[2,3,2,0,2,5,2,3,2,13]),
     (293,[2,3,2,7,2,5,2,3,2,0]),
     (2939,[2,3,2,7,2,5,2,3,2,0]),
     (29399,[2,3,2,7,2,5,2,3,2,0]),
     (293999,[2,3,2,7,2,5,2,3,2,0]),
     (2939999,[2,3,2,7,2,5,2,3,2,0]),
     (29399999,[2,3,2,7,2,5,2,3,2,29])]
    (by decide) (by decide)
  decide +kernel

private theorem closed31 : (descendants 31).Finite ∧ (descendants 31).ncard ≤ 35 := by
  apply small_cert 31
    [(31,[2,0,2,0,2,3,2,0,2,11]),
     (311,[2,3,2,11,2,5,2,3,2,0]),
     (313,[2,31,2,13,2,3,2,0,2,43]),
     (317,[2,3,2,19,2,5,2,3,2,11]),
     (3119,[2,3,2,0,2,5,2,3,2,7]),
     (3137,[2,3,2,137,2,5,2,3,2,0]),
     (31193,[2,3,2,17,2,5,2,3,2,47]),
     (31379,[2,3,2,167,2,5,2,3,2,311])]
    (by decide) (by decide)
  decide +kernel

private theorem closed37 : (descendants 37).Finite ∧ (descendants 37).ncard ≤ 35 := by
  apply small_cert 37
    [(37,[2,7,2,0,2,3,2,13,2,0]),
     (373,[2,7,2,0,2,3,2,37,2,0]),
     (379,[2,17,2,0,2,3,2,0,2,29]),
     (3733,[2,7,2,37,2,3,2,0,2,0]),
     (3739,[2,139,2,61,2,3,2,0,2,149]),
     (3793,[2,83,2,7,2,3,2,59,2,11]),
     (3797,[2,3,2,13,2,5,2,3,2,163]),
     (37337,[2,3,2,7,2,5,2,3,2,0]),
     (37339,[2,67,2,0,2,3,2,101,2,13]),
     (37397,[2,3,2,367,2,5,2,3,2,47]),
     (373379,[2,3,2,7,2,5,2,3,2,0]),
     (373393,[2,17,2,7,2,3,2,19,2,11]),
     (3733799,[2,3,2,7,2,5,2,3,2,0]),
     (37337999,[2,3,2,7,2,5,2,3,2,23])]
    (by decide) (by decide)
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a214342_R1.H1 := by
  intro p h hp bad
  have high : 37 < p := by
    by_contra! hlo
    have cases : p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
      revert hp; interval_cases p <;> decide
    apply bad
    rcases cases with rfl|rfl|rfl|rfl
    · exact closed23
    · exact closed29
    · exact closed31
    · exact closed37
  obtain ⟨S,sc,sr,sb,st,sp⟩ := grow p hp bad 36 le_rfl
  exact ⟨S,sc,sr,sb,st,sp,high⟩

