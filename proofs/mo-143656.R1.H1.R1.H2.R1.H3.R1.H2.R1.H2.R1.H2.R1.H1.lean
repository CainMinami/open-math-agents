import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k L T E N P r S K Row X Sep critical sep v hv f pf C xc row
    w x y _ _ _ _ _ _ _ a b c d _ _ _ _ ab ad bd ac bc cd sa sb sc sd D U h hu ph B
  have original := xc
  obtain ⟨vc, kc, outside, _, counts⟩ := xc
  have ds : D.card = 3 := by simp [D, ab, ad, bd]
  have cn : c ∉ D := by simp [D, Ne.symm ac, Ne.symm bc, cd]
  have dd : d ∈ D := by simp [D]
  let g := fun z => if z ∈ U then h z else f z
  have onB (p) (_hp : p ∈ C) (z) (hz : z ∈ B p) : z ∈ U := by
    obtain ⟨hz', out, eq⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hz').1,out⟩,eq.symm ▸ dd⟩
  have sub (p) (hp : p ∈ C) : (B p).image h ⊆ D := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact hu z (onB p hp z hz)
  have size (p) (hp : p ∈ C) : (B p).card = 2 := counts p hp d sd
  have miss (p) (hp : p ∈ C) : ∃ i ∈ D, i ∉ (B p).image h := by
    by_contra! bad
    have le := card_le_card (show D ⊆ (B p).image h from fun i hi => bad i hi)
    have := card_image_le (s := B p) (f := h)
    rw [size p hp] at this
    omega
  have symmE {p q} (e : E p q) : E q p := by
    obtain ⟨i,hi⟩ := e
    exact ⟨i,hi.symm⟩
  have inU (z) (zt : z ∈ T) (zo : z ∉ C) (zd : g z ∈ D) : z ∈ U := by
    by_contra no
    apply no
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zt,zo⟩,by simpa [g,no] using zd⟩
  have proper (p) (pt : p ∈ T) (po : p ∉ C) (q) (qt : q ∈ T) (qo : q ∉ C)
      (ne : p ≠ q) (e : E p q) : g p ≠ g q := by
    intro eq
    by_cases hd : g p ∈ D
    · have pu := inU p pt po hd
      have qu := inU q qt qo (eq ▸ hd)
      exact ph pu qu ne e (by simpa [g,pu,qu] using eq)
    · have outU (z) (hz : g z ∉ D) : z ∉ U := fun zu =>
        hz (by simpa [g,zu] using hu z zu)
      have pu := outU p hd
      have qu := outU q (eq ▸ hd)
      exact pf (mem_erase.mpr ⟨fun h : p = v => po (h.symm ▸ vc),pt⟩)
        (mem_erase.mpr ⟨fun h : q = v => qo (h.symm ▸ vc),qt⟩) ne e
        (by simpa [g,pu,qu] using eq)
  have freeC (p) (pc : p ∈ C) (z) (zt : z ∈ T) (zo : z ∉ C) (e : E p z) :
      g z ≠ c := by
    by_cases zu : z ∈ U
    · exact fun eq => cn (eq ▸ (show g z ∈ D by simpa [g,zu] using hu z zu))
    · simp only [g, if_neg zu]
      exact fun eq => outside p pc z zt zo e (eq.symm ▸ sc)
  have freeD (p) (pc : p ∈ C) (i) (id' : i ∈ D) (mi : i ∉ (B p).image h)
      (z) (zt : z ∈ T) (zo : z ∉ C) (e : E p z) : g z ≠ i := by
    intro eq
    have zu := inU z zt zo (eq.symm ▸ id')
    have fz := (mem_filter.mp zu).2
    have no := outside p pc z zt zo e
    have zd : f z = d := by
      simp only [D,mem_insert,mem_singleton] at fz
      rcases fz with h'|h'|h'
      · exact (no (h'.symm ▸ sa)).elim
      · exact (no (h'.symm ▸ sb)).elim
      · exact h'
    apply mi
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zt,
      fun eq => zo (eq.symm ▸ pc),e⟩,zo,zd⟩,by simpa [g,zu] using eq⟩
  -- If two lists differ, assign two distinct missing colors. Use c at
  -- a third vertex and leave the last one uncolored.
  have transfer (p) (pc : p ∈ C) (q) (qc : q ∈ C) :
      (B q).image h ⊆ (B p).image h := by
    intro i iq
    by_contra ip
    have pq : p ≠ q := by rintro rfl; contradiction
    have di := sub q qc iq
    obtain ⟨j,dj,jq⟩ := miss q qc
    have ij : i ≠ j := by rintro rfl; contradiction
    have ic : i ≠ c := fun eq => cn (eq ▸ di)
    have jc : j ≠ c := fun eq => cn (eq ▸ dj)
    have two : ((C.erase p).erase q).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm,qc⟩),card_erase_of_mem pc,kc.2.1]
    obtain ⟨z,t,zt,rest⟩ := card_eq_two.mp two
    have zr : z ∈ (C.erase p).erase q := by simp [rest]
    have tr : t ∈ (C.erase p).erase q := by simp [rest]
    simp only [mem_erase] at zr tr
    have zc := zr.2.2
    have tc := tr.2.2
    let F := fun l => if l ∈ C then (if l = p then i else if l = q then j else c) else g l
    have fp : F p = i := by simp [F,pc]
    have fq : F q = j := by simp [F,qc,pq.symm]
    have fz : F z = c := by simp [F,zc,zr.2.1,zr.1]
    have parts (l) (lc : l ∈ C) (lt : l ≠ t) : l = p ∨ l = q ∨ l = z := by
      by_cases lp : l = p
      · exact Or.inl lp
      by_cases lq : l = q
      · exact Or.inr (Or.inl lq)
      have hl := mem_erase.mpr ⟨lq,mem_erase.mpr ⟨lp,lc⟩⟩
      simp only [rest,mem_insert,mem_singleton] at hl
      exact Or.inr (Or.inr (hl.resolve_right lt))
    have cross (l) (lc : l ∈ C) (lt : l ≠ t) (u) (ut : u ∈ T) (uo : u ∉ C)
        (e : E l u) : F l ≠ F u := by
      have fu : F u = g u := if_neg uo
      rw [fu]
      rcases parts l lc lt with rfl|rfl|rfl
      · rw [fp]; exact (freeD _ pc _ di ip u ut uo e).symm
      · rw [fq]; exact (freeD _ qc _ dj jq u ut uo e).symm
      · rw [fz]; exact (freeC _ zc u ut uo e).symm
    have good : P t F := by
      intro l hl u hu' ne e
      obtain ⟨lt,lt'⟩ := mem_erase.mp hl
      obtain ⟨ut,ut'⟩ := mem_erase.mp hu'
      by_cases lc : l ∈ C <;> by_cases uc : u ∈ C
      · rcases parts l lc lt with rfl|rfl|rfl <;>
          rcases parts u uc ut with rfl|rfl|rfl <;>
          first | exact (ne rfl).elim | (simp only [fp, fq, fz]; first | exact ij | exact ic | exact jc | exact ij.symm | exact ic.symm | exact jc.symm)
      · exact cross l lc lt u ut' uc e
      · exact (cross u uc ut l lt' lc (symmE e)).symm
      · simpa only [F,if_neg lc,if_neg uc] using proper l lt' lc u ut' uc ne e
    -- Only z has color c among the neighbors of t. Thus the new
    -- critical clique contains both z and t, forcing equality by separation.
    have single : c ∈ S t F := by
      refine mem_filter.mpr ⟨mem_univ _,card_eq_one.mpr ⟨z,?_⟩⟩
      ext l
      simp only [N,mem_filter,mem_singleton]
      constructor
      · rintro ⟨⟨lt,ne,e⟩,eq⟩
        by_cases lc : l ∈ C
        · rcases parts l lc ne with rfl|rfl|rfl
          · exact (ic (fp.symm.trans eq)).elim
          · exact (jc (fq.symm.trans eq)).elim
          · rfl
        · exact (freeC t tc l lt lc e (by simpa only [F,if_neg lc] using eq)).elim
      · rintro rfl
        exact ⟨⟨kc.1 zc,zt,kc.2.2 _ tc _ zc zt.symm⟩,fz⟩
    obtain ⟨Q,hQ⟩ := critical t (kc.1 tc) F good
    have zQ : z ∈ Q := by
      by_contra no
      exact hQ.2.2.1 t hQ.1 z (kc.1 zc) no (kc.2.2 _ tc _ zc zt.symm) (fz.symm ▸ single)
    have same : C = Q := by
      by_contra no
      have le := (sep v hv f pf C Q original hQ.2.1 no).1 row
      exact zt (card_le_one.mp le z (mem_inter.mpr ⟨zc,zQ⟩) t (mem_inter.mpr ⟨tc,hQ.1⟩))
    rw [← same] at hQ
    have si : i ∈ S t F := fp ▸ (hQ.2.2.2.1 p pc).resolve_left tr.2.1.symm
    obtain ⟨u,ub,ui⟩ := mem_image.mp iq
    have eq : F u = i := by simp [F,(mem_filter.mp ub).2.1,g,onB q qc u ub,ui]
    obtain ⟨un,uo,_⟩ := mem_filter.mp ub
    obtain ⟨ut,_,e⟩ := mem_filter.mp un
    exact hQ.2.2.1 q qc u ut uo e (eq.symm ▸ si)
  -- A common nonempty image of at most two colors is either a singleton
  -- or the complement of a singleton in D.
  have common (p) (pc : p ∈ C) : (B p).image h = (B v).image h :=
    Subset.antisymm (transfer v vc p pc) (transfer p pc v vc)
  by_cases small : ((B v).image h).card ≤ 1
  · have nz : (B v).Nonempty := card_pos.mp (by rw [size v vc]; decide)
    obtain ⟨t,tm⟩ := nz.image h
    exact Or.inl ⟨t,sub v vc tm,fun p pc q qb =>
      card_le_one.mp small _ (common p pc ▸ mem_image_of_mem h qb) _ tm⟩
  · obtain ⟨t,td,tm⟩ := miss v vc
    right
    refine ⟨t,td,fun p pc => ?_⟩
    rw [common p pc]
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_erase.mpr ⟨fun eq => tm (eq ▸ hi),sub v vc hi⟩
    · rw [card_erase_of_mem td,ds]
      omega


