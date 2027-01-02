import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Reduction benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1 of step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2
-- Credit: @SimonkingCat

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

-- The tiling conventions are those of @nlhoahiep. The connected-growth
-- formulation and the Fin.snoc extension below follow @mrjohnson27,
-- https://github.com/lefttosolve2/open-math-agents/pull/424231.
-- We prove sharp footprint bounds for arbitrary sets of seven and eight
-- full vertices. At eight cells every full vertex must be accounted for.
-- In larger systems isolate a sealed component or produce an eighth
-- connected center. H1, H2 and H3 still ask for energy comparisons.

def H1 : Prop :=
  let V := ℤ × ℤ × Bool
  ∀ H, IsBenzenoid H → H.card = 8 →
    ∀ f : Fin 7 → V, Function.Injective f → (∀ i, cellsOf (f i) ⊆ H) →
    (∀ j : Fin 7, 0 < j.val → ∃ i : Fin 7, i.val < j.val ∧
      f i ≠ f j ∧ 2 ≤ (cellsOf (f i) ∩ cellsOf (f j)).card) →
    (∀ z : V, cellsOf z ⊆ H → z ∈ Set.range f) →
    ∀ θ : V → V → ℝ, (∀ u v, θ v u = -θ u v) →
    (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

def H2 : Prop :=
  let V := ℤ × ℤ × Bool
  ∀ H, IsBenzenoid H → 9 ≤ H.card →
    ∀ f : Fin 7 → V, Function.Injective f → (∀ i, cellsOf (f i) ⊆ H) →
    (∀ j : Fin 7, 0 < j.val → ∃ i : Fin 7, i.val < j.val ∧
      f i ≠ f j ∧ 2 ≤ (cellsOf (f i) ∩ cellsOf (f j)).card) →
    (∀ i z, cellsOf z ⊆ H → z ∉ Set.range f → (cellsOf (f i) ∩ cellsOf z).card ≤ 1) →
    ∀ θ : V → V → ℝ, (∀ u v, θ v u = -θ u v) →
    (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

def H3 : Prop :=
  let V := ℤ × ℤ × Bool
  ∀ H, IsBenzenoid H → 9 ≤ H.card →
    ∀ f : Fin 8 → V, Function.Injective f → (∀ i, cellsOf (f i) ⊆ H) →
    (∀ j : Fin 8, 0 < j.val → ∃ i : Fin 8, i.val < j.val ∧
      f i ≠ f j ∧ 2 ≤ (cellsOf (f i) ∩ cellsOf (f j)).card) →
    ∀ θ : V → V → ℝ, (∀ u v, θ v u = -θ u v) →
    (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

open Finset

-- One extra site in every occupied row and one above them all.
lemma row_cover (S T : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ)
    (h₁ : ∀ p ∈ S, ∃ q ∈ T, f q = f p ∧ g p < g q)
    : S.image f ⊆ ((T \ S).image f) := by
  intro y hy
  obtain ⟨a,ha,hfa⟩ := mem_image.mp hy
  obtain ⟨p,hp,hmax⟩ := (S.filter fun w => f w = y).exists_max_image g
    ⟨a,mem_filter.mpr ⟨ha,hfa⟩⟩
  obtain ⟨hs',he⟩ := mem_filter.mp hp
  obtain ⟨q,hq,hf,hg⟩ := h₁ p hs'
  have eq := hf.trans he
  exact mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hq,fun h =>
    hg.not_ge (hmax q (mem_filter.mpr ⟨h,eq⟩))⟩,eq⟩

lemma escape (S T : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ) (hs : S.Nonempty)
    (h₁ : ∀ p ∈ S, ∃ q ∈ T, f q = f p ∧ g p < g q)
    (h₂ : ∀ p ∈ S, ∃ q ∈ T, f p < f q) :
    (S.image f).card + 1 ≤ ((T \ S).image f).card := by
  obtain ⟨b,hb,ht⟩ := S.exists_max_image f hs
  obtain ⟨z,hz,hgt⟩ := h₂ b hb
  have hz' : f z ∉ S.image f := by
    intro h
    obtain ⟨w,hw,he⟩ := mem_image.mp h
    exact (ht w hw).not_gt (he.symm ▸ hgt)
  rw [← card_insert_of_notMem hz']
  apply card_le_card
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_image_of_mem f (mem_sdiff.mpr ⟨hz,fun h => hz' (mem_image_of_mem f h)⟩)
  · exact row_cover S T f g h₁ hy

-- Four translates of the same unit triangle occupy at least eight sites.
-- A smaller footprint forces a full rectangle with two rows and two
-- columns. Both sites in the top row have different northern neighbors.
lemma four_triangles (S T : Finset (ℤ × ℤ)) (h : 4 ≤ S.card)
    (hsub : S ⊆ T)
    (hx : ∀ p ∈ S, (p.1 + 1,p.2) ∈ T)
    (hy : ∀ p ∈ S, (p.1,p.2 + 1) ∈ T) :
    S.card + 4 ≤ T.card := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have rx := escape S T Prod.fst Prod.snd hs
    (fun p hp => ⟨_,hy p hp,rfl,lt_add_one _⟩)
    (fun p hp => ⟨_,hx p hp,lt_add_one _⟩)
  have ry := escape S T Prod.snd Prod.fst hs
    (fun p hp => ⟨_,hx p hp,rfl,lt_add_one _⟩)
    (fun p hp => ⟨_,hy p hp,lt_add_one _⟩)
  have sx : ((T \ S).image Prod.fst).card ≤ (T \ S).card := card_image_le
  have sy : ((T \ S).image Prod.snd).card ≤ (T \ S).card := card_image_le
  have sd := card_sdiff_add_card_eq_card hsub
  by_contra ht
  have px : (S.image Prod.fst).card ≤ 2 := by omega
  have py : (S.image Prod.snd).card ≤ 2 := by omega
  have sb : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) :=
    fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  have b := card_le_card sb
  rw [card_product] at b
  have y2 : (S.image Prod.snd).card = 2 := by
    have := Nat.mul_le_mul_right (S.image Prod.snd).card px
    omega
  have x2 : (S.image Prod.fst).card = 2 := by rw [y2] at b; omega
  have eq := eq_of_subset_of_card_le sb (by rw [card_product,x2,y2]; exact h)
  have inj : Set.InjOn Prod.snd (↑(T \ S) : Set (ℤ × ℤ)) :=
    card_image_iff.mp (by omega)
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image Prod.snd hs
  have top : ∀ x ∈ S.image Prod.fst, (x,p.2+1) ∈ T \ S := by
    intro x xmem
    have hxp : (x,p.2) ∈ S := by
      rw [eq]
      exact mem_product.mpr ⟨xmem,mem_image.mpr ⟨p,hp,rfl⟩⟩
    exact mem_sdiff.mpr ⟨hy _ hxp,fun hn => (lt_add_one p.2).not_ge (hmax _ hn)⟩
  have small : (S.image Prod.fst).card ≤ 1 := by
    apply card_le_one.mpr
    intro x ax y ay
    exact congrArg Prod.fst (inj (top x ax) (top y ay) rfl)
  omega

-- The two orientations are related by reflection of both coordinates.
lemma oriented_sets (H : Finset (ℤ × ℤ)) (K : Finset (ℤ × ℤ × Bool))
    (h : ∀ v ∈ K, cellsOf v ⊆ H) :
    ∃ S D : Finset (ℤ × ℤ), S.card + D.card = K.card ∧
      (∀ p ∈ S, p ∈ H ∧ (p.1+1,p.2) ∈ H ∧ (p.1,p.2+1) ∈ H) ∧
      (∀ p ∈ D, p ∈ H.image Neg.neg ∧ (p.1+1,p.2) ∈ H.image Neg.neg ∧ (p.1,p.2+1) ∈ H.image Neg.neg) := by
  let up := fun v : ℤ × ℤ × Bool => v.2.2 = true
  let U := K.filter up
  let D := K.filter (fun v => ¬ up v)
  have count : U.card + D.card = K.card := card_filter_add_card_filter_not up
  let a := fun v : ℤ × ℤ × Bool => (v.1,v.2.1)
  have ab : ∀ v ∈ U, v.2.2 = true := fun _ hv => (mem_filter.mp hv).2
  have ai : Set.InjOn a (↑U : Set (ℤ × ℤ × Bool)) := by
    intro u u0 v v0 e
    have e' : u.1 = v.1 ∧ u.2.1 = v.2.1 := by simpa [a] using e
    exact Prod.ext e'.1
      (Prod.ext e'.2 ((ab _ u0).trans (ab _ v0).symm))
  have hh : ∀ p ∈ U.image a, p ∈ H ∧ (p.1+1,p.2) ∈ H ∧ (p.1,p.2+1) ∈ H := by
    intro p hp
    obtain ⟨⟨x,y,b⟩,hv,rfl⟩ := mem_image.mp hp
    have hb : b = true := ab _ hv
    subst b
    have ht := h _ (mem_filter.mp hv).1
    exact ⟨ht (by simp [cellsOf,a]),ht (by simp [cellsOf,a]),ht (by simp [cellsOf,a])⟩
  let S₀ := U.image a
  have hsize : S₀.card = U.card := card_image_iff.mpr ai
  suffices ∃ B : Finset (ℤ × ℤ), B.card = D.card ∧
      ∀ p ∈ B, p ∈ H.image Neg.neg ∧ (p.1+1,p.2) ∈ H.image Neg.neg ∧ (p.1,p.2+1) ∈ H.image Neg.neg by
    obtain ⟨B,be,bt⟩ := this
    exact ⟨S₀,B,by rwa [hsize,be],hh,bt⟩
  · let a := fun v : ℤ × ℤ × Bool => (-(v.1+1),-(v.2.1+1))
    have db : ∀ v ∈ D, v.2.2 = false := by
      intro v hv
      exact Bool.eq_false_iff.mpr (mem_filter.mp hv).2
    have ai : Set.InjOn a (↑D : Set (ℤ × ℤ × Bool)) := by
      intro u u0 v v0 e
      have e' : u.1 = v.1 ∧ u.2.1 = v.2.1 := by simpa [a] using e
      exact Prod.ext e'.1 (Prod.ext e'.2 ((db _ u0).trans (db _ v0).symm))
    let T := H.image (fun p => -p)
    have hh : ∀ p ∈ D.image a, p ∈ T ∧ (p.1+1,p.2) ∈ T ∧ (p.1,p.2+1) ∈ T := by
      intro p hp
      obtain ⟨⟨x,y,b⟩,hv,rfl⟩ := mem_image.mp hp
      have hb : b = false := db _ hv
      subst b
      have ht := h _ (mem_filter.mp hv).1
      refine ⟨mem_image.mpr ⟨(x+1,y+1),ht (by simp [cellsOf]),rfl⟩,
        mem_image.mpr ⟨(x,y+1),ht (by simp [cellsOf]),?_⟩,
        mem_image.mpr ⟨(x+1,y),ht (by simp [cellsOf]),?_⟩⟩
      · change (-x,-(y+1)) = (-(x+1)+1,-(y+1))
        simp
      · change (-(x+1),-y) = (-(x+1),-(y+1)+1)
        simp
    exact ⟨D.image a,card_image_iff.mpr ai,hh⟩

lemma growth (S H : Finset (ℤ × ℤ)) (hs : 4 ≤ S.card)
    (hh : ∀ p ∈ S, p ∈ H ∧ (p.1+1,p.2) ∈ H ∧ (p.1,p.2+1) ∈ H) :
    S.card + 4 ≤ H.card :=
  four_triangles S H hs (fun _ hp => (hh _ hp).1)
    (fun _ hp => (hh _ hp).2.1) (fun _ hp => (hh _ hp).2.2)

lemma seven_centers (H : Finset (ℤ × ℤ)) (K : Finset (ℤ × ℤ × Bool))
    (hk : 7 ≤ K.card) (h : ∀ v ∈ K, cellsOf v ⊆ H) : 8 ≤ H.card := by
  obtain ⟨S,D,c,u,d⟩ := oriented_sets H K h
  by_cases hu : 4 ≤ S.card
  · have := growth S H hu u
    omega
  · have := (growth D _ (by omega) d).trans card_image_le
    omega

lemma no_tip (H : Finset (ℤ × ℤ)) (K : Finset (ℤ × ℤ × Bool))
    (hk : 8 ≤ K.card) (h : ∀ v ∈ K, cellsOf v ⊆ H) (ht : H.card ≤ 8)
    (p : ℤ × ℤ) (hp : p ∈ H) (v : ℤ × ℤ × Bool)
    (tip : ∀ w ∈ K, p ∈ cellsOf w → w = v) : False := by
  have h7 : 7 ≤ (K.erase v).card := by
    by_cases hv : v ∈ K
    · rw [card_erase_of_mem hv]
      omega
    · rw [erase_eq_of_notMem hv]; omega
  have hh : 8 ≤ (H.erase p).card := by
    apply seven_centers _ _ h7
    intro w hw r hr
    obtain ⟨hn,hw'⟩ := mem_erase.mp hw
    exact mem_erase.mpr ⟨fun e => hn (tip w hw' (e ▸ hr)),h w hw' hr⟩
  rw [card_erase_of_mem hp] at hh
  omega

-- If a maximal line cannot be a singleton, the spare cells occupy
-- at most three lines, including that maximal one.
lemma narrow (S T : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ)
    (h : 4 ≤ S.card) (ht : T.card ≤ 8) (hs : S ⊆ T)
    (h₁ : ∀ p ∈ S, ∃ q ∈ T, f q = f p ∧ g p < g q)
    (h₂ : ∀ p ∈ S, ∃ q ∈ T, f p < f q)
    (htip : ∀ p ∈ T, (∀ q ∈ T, f q ≤ f p) →
      (∀ q ∈ T, f q = f p → q = p) → False) :
    (S.image f).card ≤ 2 ∧ ((S.image f).card = 2 →
      ∀ p ∈ S, (∀ q ∈ S, f p ≤ f q) → ∀ q ∈ T, f p ≤ f q) := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,hp,hm⟩ := T.exists_max_image f (ne.mono hs)
  have ext : ∀ q, f q = f p → q ∉ S := by
    intro q e hq
    obtain ⟨r,hr,hg⟩ := h₂ q hq
    exact (hm _ hr).not_gt (e ▸ hg)
  have hm' : f p ∉ S.image f := by
    intro hx
    obtain ⟨q,hq,eq⟩ := mem_image.mp hx
    exact ext q eq hq
  have c : ((T \ S).image f).card ≤ 3 := by
    by_contra hc
    have := card_sdiff_add_card_eq_card hs
    have t : ((T \ S).image f).card ≤ (T \ S).card := card_image_le
    have inj : Set.InjOn f (↑(T \ S) : Set (ℤ × ℤ)) := card_image_iff.mp (by omega)
    exact htip p hp hm fun q hq eq =>
      inj (mem_sdiff.mpr ⟨hq,ext q eq⟩) (mem_sdiff.mpr ⟨hp,ext p rfl⟩) eq
  have sub : insert (f p) (S.image f) ⊆ (T \ S).image f :=
    insert_subset (mem_image_of_mem f (mem_sdiff.mpr ⟨hp,ext p rfl⟩)) (row_cover S T f g h₁)
  have k := card_le_card sub
  rw [card_insert_of_notMem hm'] at k
  refine ⟨by omega,?_⟩
  intro two a ha low b hb
  have full := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem hm']; omega)
  by_cases hbs : b ∈ S
  · exact low b hbs
  have here : f b ∈ insert (f p) (S.image f) := by
    rw [full]
    exact mem_image_of_mem f (mem_sdiff.mpr ⟨hb,hbs⟩)
  rcases mem_insert.mp here with e|e
  · rw [e]; exact hm _ (hs ha)
  · obtain ⟨q,hq,r⟩ := mem_image.mp e
    rw [← r]; exact low _ hq

lemma three_mem {H : Finset (ℤ × ℤ)} {a b c : ℤ × ℤ}
    (h : ({a,b,c} : Finset (ℤ × ℤ)) ⊆ H) : a ∈ H ∧ b ∈ H ∧ c ∈ H :=
  ⟨h (by simp), h (by simp), h (by simp)⟩

-- Eight centers force nine cells, without any connectivity assumption.
lemma eight_centers (H : Finset (ℤ × ℤ)) (K : Finset (ℤ × ℤ × Bool))
    (hk : 8 ≤ K.card) (h : ∀ v ∈ K, cellsOf v ⊆ H) : 9 ≤ H.card := by
  by_contra hn
  have ht : H.card ≤ 8 := by omega
  obtain ⟨S,D,c,u,d⟩ := oriented_sets H K h
  have hs : 4 ≤ S.card := by
    by_contra hh
    have := (growth D _ (by omega) d).trans card_image_le
    omega
  have sub : S ⊆ H := fun _ hp => (u _ hp).1
  have nx := narrow S H Prod.fst Prod.snd hs ht sub
    (fun p hp => ⟨_,(u p hp).2.2,rfl,lt_add_one _⟩)
    (fun p hp => ⟨_,(u p hp).2.1,lt_add_one _⟩)
  have ny := narrow S H Prod.snd Prod.fst hs ht sub
    (fun p hp => ⟨_,(u p hp).2.1,rfl,lt_add_one _⟩)
    (fun p hp => ⟨_,(u p hp).2.2,lt_add_one _⟩)
  have tx : ∀ p ∈ H, (∀ q ∈ H, q.1 ≤ p.1) → (∀ q ∈ H, q.1 = p.1 → q = p) → False := by
    rintro ⟨x,y⟩ hp hm hu
    have lim : ∀ a b : ℤ, (a,b) ∈ H → a ≤ x ∧ (a = x → b = y) :=
      fun a b hab => ⟨hm _ hab,fun e => congrArg Prod.snd (hu _ hab e)⟩
    apply no_tip H K hk h ht (x,y) hp (x-1,y,true)
    rintro ⟨a,b,t⟩ hw hi
    have hf := h _ hw
    cases t <;> simp [cellsOf] at hi ⊢ <;> unfold cellsOf at hf
    · obtain ⟨h1,h2,h3⟩ := three_mem hf
      have l1 := lim _ _ h1
      have l2 := lim _ _ h2
      have l3 := lim _ _ h3
      omega
    · obtain ⟨h1,h2,h3⟩ := three_mem hf
      have l1 := lim _ _ h1
      have l2 := lim _ _ h2
      have l3 := lim _ _ h3
      omega
  have ty : ∀ p ∈ H, (∀ q ∈ H, q.2 ≤ p.2) → (∀ q ∈ H, q.2 = p.2 → q = p) → False := by
    rintro ⟨x,y⟩ hp hm hu
    have lim : ∀ a b : ℤ, (a,b) ∈ H → b ≤ y ∧ (b = y → a = x) :=
      fun a b hab => ⟨hm _ hab,fun e => congrArg Prod.fst (hu _ hab e)⟩
    apply no_tip H K hk h ht (x,y) hp (x,y-1,true)
    rintro ⟨a,b,t⟩ hw hi
    have hf := h _ hw
    cases t <;> simp [cellsOf] at hi ⊢ <;> unfold cellsOf at hf
    · obtain ⟨h1,h2,h3⟩ := three_mem hf
      have l1 := lim _ _ h1
      have l2 := lim _ _ h2
      have l3 := lim _ _ h3
      omega
    · obtain ⟨h1,h2,h3⟩ := three_mem hf
      have l1 := lim _ _ h1
      have l2 := lim _ _ h2
      have l3 := lim _ _ h3
      omega
  obtain ⟨px,mx⟩ := nx tx
  obtain ⟨py,my⟩ := ny ty
  have sb : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) :=
    fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  have b := card_le_card sb
  rw [card_product] at b
  have y2 : (S.image Prod.snd).card = 2 := by
    have := Nat.mul_le_mul_right (S.image Prod.snd).card px
    omega
  have x2 : (S.image Prod.fst).card = 2 := by rw [y2] at b; omega
  have eq := eq_of_subset_of_card_le sb (by rw [card_product,x2,y2]; exact hs)
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,hp,hx⟩ := S.exists_min_image Prod.fst ne
  obtain ⟨q,hq,hy⟩ := S.exists_min_image Prod.snd ne
  have corner : (p.1,q.2) ∈ S := by
    rw [eq]
    exact mem_product.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,mem_image.mpr ⟨q,hq,rfl⟩⟩
  have lim : ∀ a b : ℤ, (a,b) ∈ H → p.1 ≤ a ∧ q.2 ≤ b :=
    fun a b hab => ⟨mx x2 _ hp hx _ hab,my y2 _ hq hy _ hab⟩
  apply no_tip H K hk h ht (p.1,q.2) (sub corner) (p.1,q.2,true)
  rintro ⟨a,b,t⟩ hw hi
  have hf := h _ hw
  cases t <;> simp [cellsOf] at hi ⊢ <;> unfold cellsOf at hf
  · obtain ⟨h1,h2,h3⟩ := three_mem hf
    have l1 := lim _ _ h1
    have l2 := lim _ _ h2
    omega
  · obtain ⟨h1,h2,h3⟩ := three_mem hf
    have l1 := lim _ _ h1
    omega

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 H hb _ _ _ _ _ _ _ _ _ h7 θ hs hbd
  obtain ⟨f,hf,hfull,hconn⟩ := h7
  have size : 8 ≤ H.card := by
    apply seven_centers H (univ.image f)
    · rw [card_image_of_injective _ hf]
      simp
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hfull i
  have extend (z : ℤ × ℤ × Bool) (hz : cellsOf z ⊆ H) (hout : z ∉ Set.range f) :
      Function.Injective (Fin.snoc (α := fun _ => ℤ × ℤ × Bool) f z) ∧
      (∀ j, cellsOf (Fin.snoc (α := fun _ => ℤ × ℤ × Bool) f z j) ⊆ H) ∧ 9 ≤ H.card := by
    have hg := Fin.snoc_injective_of_injective hf hout
    have ft : ∀ j, cellsOf (Fin.snoc (α := fun _ => ℤ × ℤ × Bool) f z j) ⊆ H := by
      intro j
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hz
      | cast j => simpa using hfull j
    refine ⟨hg,ft,eight_centers H (univ.image (Fin.snoc (α := fun _ => ℤ × ℤ × Bool) f z)) ?_ ?_⟩
    · rw [card_image_of_injective _ hg]
      simp
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact ft i
  by_cases small : H.card = 8
  · refine h1 H hb small f hf hfull hconn ?_ θ hs hbd
    intro z hz
    by_contra hout
    have := (extend z hz hout).2.2
    omega
  have big : 9 ≤ H.card := by omega
  by_cases closed : ∀ i z, cellsOf z ⊆ H → z ∉ Set.range f →
      (cellsOf (f i) ∩ cellsOf z).card ≤ 1
  · exact h2 H hb big f hf hfull hconn closed θ hs hbd
  push Not at closed
  obtain ⟨i,z,hz,hout,hlink⟩ := closed
  obtain ⟨hg,ft,hsize⟩ := extend z hz hout
  refine h3 H hb hsize (Fin.snoc (α := fun _ => ℤ × ℤ × Bool) f z) hg ft ?_ θ hs hbd
  intro j hj
  induction j using Fin.lastCases with
  | last =>
    refine ⟨i.castSucc,by simp,?_⟩
    rw [Fin.snoc_castSucc,Fin.snoc_last]
    exact ⟨fun he => hout ⟨i,he⟩,by omega⟩
  | cast j =>
    obtain ⟨k,hk,hkq⟩ := hconn j (by simpa using hj)
    refine ⟨k.castSucc,by simpa using hk,?_⟩
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    exact hkq

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
