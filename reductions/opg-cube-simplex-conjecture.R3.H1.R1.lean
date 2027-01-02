import OMAReductions.R_opg_cube_simplex_conjecture_R3

-- Reduction opg-cube-simplex-conjecture.R3.H1.R1 of step opg-cube-simplex-conjecture.R3.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_cube_simplex_conjecture_R3_H1_R1

open OMA.S_opg_cube_simplex_conjecture

-- Flags start with an edge at index 0 and a polygon at index 1.
-- They stay at the whole polytope after reaching its dimension.
-- H1 asks for a positive fraction of triangular starts at a single
-- dimension q. The proof transfers that fraction to every higher
-- dimension by conditioning on the part of the flag from q upwards.

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ q c : ℕ, r ≤ q ∧
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ P (z i) ∧ dim (z i) = min (i+1) (dim P)}
    dim P = q → (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard

-- A jump for e occurs when a new triangle through e enters the flag.
-- H2 takes a family of triangles in each sufficiently large face.
-- Each participating edge has its own flag with many jumps using that
-- same family. The conclusion asks for a pyramid with an arbitrary
-- base of dimension at least m.

def H2 : Prop :=
  ∀ m c : ℕ, 1 ≤ m → 2 ≤ c → ∃ d : ℕ,
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    d ≤ dim P →
    (∀ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty → IsExposed ℝ P G → c ≤ dim G →
      let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
        ∀ i, (z i).Nonempty ∧ IsExposed ℝ G (z i) ∧ dim (z i) = min (i+1) (dim G)}
      ∃ K : Set (Set (EuclideanSpace ℝ (Fin n))), K.Nonempty ∧
        (∀ T ∈ K, (Set.extremePoints ℝ T).ncard = 3 ∧ ∃ f ∈ L, f 1 = T) ∧
        ∀ e, (∃ g ∈ L, g 1 ∈ K ∧ g 0 = e) → ∃ f ∈ L, f 0 = e ∧
          dim G - 1 < c * {i : ℕ | i < dim G - 1 ∧
            ∃ T ∈ K, e ⊆ T ∧ T ⊆ f (i+1) ∧ ¬ T ⊆ f i}.ncard) →
    ∃ (M : Finset (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
      (h : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (a : ℝ),
      m ≤ dim (convexHull ℝ (M : Set (EuclideanSpace ℝ (Fin n)))) ∧ h v < a ∧
      (∀ y ∈ M, h y = a) ∧ IsExposed ℝ P
        (convexHull ℝ (insert v (M : Set (EuclideanSpace ℝ (Fin n)))))

variable {n : ℕ}

-- Finite face lemmas, pivot, positive_mod, saturated, pos_ne and
-- exposed_slice from reductions/opg-cube-simplex-conjecture.R3.lean
-- by @MonMothma1ABY. Face transitivity from R2 by @TheBeems.
private lemma hull_dim (S : Set (EuclideanSpace ℝ (Fin n))) :
    dim (convexHull ℝ S) = dim S := by
  unfold dim
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
private lemma lift_exposed {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    {F G : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F)
    (hg : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G := by
  classical
  intro hne
  obtain ⟨x, hx⟩ := hne
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  have hxf : x ∈ F := hg.subset hx
  have hxp : x ∈ P := hf.subset hxf
  obtain ⟨f, ef⟩ := hf ⟨x, hxf⟩
  obtain ⟨g, eg⟩ := hg ⟨x, hx⟩
  have fm : ∀ y ∈ P, f y ≤ f x := by
    rw [ef] at hxf
    exact hxf.2
  have gm : ∀ y ∈ F, g y ≤ g x := by
    rw [eg] at hx
    exact hx.2
  have face (y) (hy : y ∈ P) (h : f x ≤ f y) : y ∈ F := by
    rw [ef]
    exact ⟨hy, fun z hz => (fm z hz).trans h⟩
  obtain ⟨c, hc⟩ := (S.finite_toSet.image (fun y => (g y - g x) / (f x - f y))).bddAbove
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := c • f + g
  have leval (y) : l y = c * f y + g y := rfl
  have upper : ∀ y ∈ P, l y ≤ l x := by
    have cv : Convex ℝ {y | l y ≤ l x} :=
      convex_halfSpace_le l.toLinearMap.isLinear (l x)
    have sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | l y ≤ l x} := by
      intro y hy
      have hyp : y ∈ P := subset_convexHull ℝ _ hy
      change l y ≤ l x
      rw [leval, leval]
      rcases (fm y hyp).lt_or_eq with h | h
      · have bound : (g y - g x) / (f x - f y) ≤ c := hc ⟨y, hy, rfl⟩
        have hh := (div_le_iff₀ (sub_pos.mpr h)).mp bound
        linarith only [hh]
      · rw [h]
        linarith only [gm y (face y hyp h.ge)]
    exact fun _ hy => convexHull_min sub cv hy
  refine ⟨l + f, ?_⟩
  ext y
  change y ∈ G ↔ y ∈ P ∧ ∀ z ∈ P, l z + f z ≤ l y + f y
  constructor
  · intro hy
    have hyf := hg.subset hy
    have hyp : y ∈ P := hf.subset hyf
    have fe : f y = f x := by
      rw [ef] at hyf
      exact le_antisymm (fm y hyp) (hyf.2 x hxp)
    have ge : g y = g x := by
      rw [eg] at hy
      exact le_antisymm (gm y hyf) (hy.2 x hxf)
    refine ⟨hyp, fun z hz => ?_⟩
    have eq : l y = l x := by rw [leval, leval, fe, ge]
    rw [eq, fe]
    exact add_le_add (upper z hz) (fm z hz)
  · rintro ⟨hy, high⟩
    have atx := high x hxp
    have fe : f y = f x := le_antisymm (fm y hy) (by linarith only [atx, upper y hy])
    have ge : g x ≤ g y := by
      rw [leval, leval, fe] at atx
      linarith only [atx]
    rw [eg]
    exact ⟨face y hy fe.ge, fun z hz => (gm z hz).trans ge⟩
private lemma face_vertices (S : Finset (EuclideanSpace ℝ (Fin n)))
    {F : Set (EuclideanSpace ℝ (Fin n))} (_hne : F.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)),
      (T : Set (EuclideanSpace ℝ (Fin n))) = Set.extremePoints ℝ F ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) = F := by
  classical
  have hf : (Set.extremePoints ℝ F).Finite :=
    S.finite_toSet.subset (he.isExtreme.extremePoints_subset_extremePoints.trans
      extremePoints_convexHull_subset)
  have hc : IsCompact F := he.isCompact (S.finite_toSet.isCompact_convexHull ℝ)
  have hv : Convex ℝ F := he.convex (convex_convexHull ℝ _)
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_⟩
  rw [hf.coe_toFinset, ← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints hc hv

private lemma pivot (S T : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (f g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (D : ℝ)
    (hf : ∀ y ∈ S, f y ≤ f x + D)
    (ht : ∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + D)
    (hg : ∀ y ∈ T, g y = g x) (hz : ∃ z ∈ S, g x < g z) :
    ∃ f' : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ y ∈ S, f' y ≤ f' x + D) ∧
      (∀ y ∈ T, f' y = f' x + D) ∧ (∃ z ∈ S, z ∉ T ∧ f' z = f' x + D) ∧
      ∃ a : ℝ, 0 ≤ a ∧ ∀ y, f' y = f y + a * g y := by
  classical
  let U := S.filter (fun y => g x < g y)
  let q := fun y => (f x + D - f y) / (g y - g x)
  obtain ⟨z, hzs, hz⟩ := hz
  obtain ⟨u, hu, hmin⟩ := U.exists_min_image q ⟨z, Finset.mem_filter.mpr ⟨hzs,hz⟩⟩
  obtain ⟨hus, hgu⟩ := Finset.mem_filter.mp hu
  have hq : 0 ≤ q u := div_nonneg (sub_nonneg.mpr (hf u hus)) (sub_nonneg.mpr hgu.le)
  let f' : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := f + q u • g
  have eval (y) : f' y = f y + q u * g y := rfl
  refine ⟨f', ?_, ?_, ⟨u, hus, fun h => hgu.ne (hg u h).symm, ?_⟩, q u, hq, eval⟩
  · intro y hy
    rw [eval, eval]
    rcases lt_or_ge (g x) (g y) with h | h
    · have h' := (le_div_iff₀ (sub_pos.mpr h)).mp
        (show q u ≤ (f x + D - f y) / (g y - g x) from
          hmin y (Finset.mem_filter.mpr ⟨hy,h⟩))
      linarith only [h']
    · linarith only [mul_le_mul_of_nonneg_left h hq, hf y hy]
  · intro y hy
    rw [eval, eval, hg y hy, ((ht y).mp hy).2]
    ring
  · rw [eval, eval]
    have e : q u * (g u - g x) = f x + D - f u := div_mul_cancel₀ _ (sub_pos.mpr hgu).ne'
    linarith only [e]

private lemma exp_dim {P A B : Set (EuclideanSpace ℝ (Fin n))}
    (ha : A.Nonempty) (ea : IsExposed ℝ P A) (hb : B ⊆ P)
    (hab : A ⊆ B) (hba : ¬ B ⊆ A) : dim A < dim B := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨f,ef⟩ := ea ⟨x,hx⟩
  have hx' := hx
  rw [ef] at hx'
  have ker : vectorSpan ℝ A ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change f (y - x) = 0
    rw [map_sub,sub_eq_zero]
    rw [ef] at hy
    exact le_antisymm (hx'.2 y hy.1) (hy.2 x hx'.1)
  by_contra! le
  have eq := Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hab) le
  rw [eq] at ker
  apply hba
  intro y hy
  have e : f (y - x) = 0 := ker (vsub_mem_vectorSpan ℝ hy (hab hx))
  rw [map_sub,sub_eq_zero] at e
  rw [ef]
  exact ⟨hb hy,fun z hz => (hx'.2 z hz).trans e.ge⟩

private lemma exp_meet {P A B D : Set (EuclideanSpace ℝ (Fin n))}
    (ha : A.Nonempty) (ea : IsExposed ℝ P A)
    (eb : IsExposed ℝ P B) (ed : IsExposed ℝ P D)
    (ab : A ⊆ B) (ad : A ⊆ D) (db : dim B = dim A + 1) (dd : dim D = dim A + 1)
    (h : ¬ B ∩ D ⊆ A) : B = D := by
  have hi : A ⊆ B ∩ D := Set.subset_inter ab ad
  have ne := ha.mono hi
  have ei : IsExposed ℝ P (B ∩ D) := eb.inter ed
  have lt := exp_dim ha ea (Set.inter_subset_left.trans eb.subset) hi h
  apply Set.Subset.antisymm
  · by_contra hn
    have := exp_dim ne ei eb.subset Set.inter_subset_left
      (fun sub => hn (sub.trans Set.inter_subset_right))
    omega
  · by_contra hn
    have := exp_dim ne ei ed.subset Set.inter_subset_right
      (fun sub => hn (sub.trans Set.inter_subset_left))
    omega

-- Tilt a supporting form for A away from B until it gains another
-- maximizer in C. This gives a second intermediate face with the
-- prescribed intersection. The dimension inequalities force its rank.
private lemma exchange (S : Finset (EuclideanSpace ℝ (Fin n)))
    {A B C : Set (EuclideanSpace ℝ (Fin n))}
    (ha : A.Nonempty)
    (ea : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) A)
    (eb : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) B)
    (ec : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) C)
    (ab : A ⊆ B) (bc : B ⊆ C) (db : dim B = dim A + 1) (dc : dim C = dim B + 1) :
    ∃ D : Set (EuclideanSpace ℝ (Fin n)), A ⊆ D ∧ D ⊆ C ∧ dim D = dim B ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) D ∧ B ∩ D ⊆ A := by
  classical
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨x,hx⟩ := ha
  have xb := ab hx
  have xc := bc xb
  obtain ⟨U,-,eU⟩ := face_vertices S ⟨x,xc⟩ ec
  have uc : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ C :=
    eU ▸ subset_convexHull ℝ (U : Set (EuclideanSpace ℝ (Fin n)))
  have cu : ¬ (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ B := by
    intro h
    have le := convexHull_min h (eb.convex (convex_convexHull ℝ _))
    rw [eU] at le
    have := Set.Subset.antisymm le bc
    rw [this] at dc
    omega
  obtain ⟨z,hz,hzb⟩ := Set.not_subset.mp cu
  obtain ⟨f,ef⟩ := ea ⟨x,hx⟩
  obtain ⟨g,eg⟩ := eb ⟨x,xb⟩
  have mf : ∀ y ∈ P, f y ≤ f x := by rw [ef] at hx; exact hx.2
  have mg : ∀ y ∈ P, g y ≤ g x := by rw [eg] at xb; exact xb.2
  have fa (y) (hy : y ∈ P) : y ∈ A ↔ f y = f x := by
    rw [ef]
    exact ⟨fun h => le_antisymm (mf y hy) (h.2 x (ea.subset hx)),
      fun h => ⟨hy,fun u hu => (mf u hu).trans h.ge⟩⟩
  have gb (y) (hy : y ∈ P) : y ∈ B ↔ g y = g x := by
    rw [eg]
    exact ⟨fun h => le_antisymm (mg y hy) (h.2 x (eb.subset xb)),
      fun h => ⟨hy,fun u hu => (mg u hu).trans h.ge⟩⟩
  let T := U.filter (fun y => y ∈ A)
  have up : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ P := uc.trans ec.subset
  have ht (y) : y ∈ T ↔ y ∈ U ∧ f y = f x + 0 := by
    rw [Finset.mem_filter,add_zero]
    exact and_congr_right fun hy => fa y (up hy)
  have gz : g z < g x := (mg z (up hz)).lt_of_ne (fun e => hzb ((gb z (up hz)).mpr e))
  obtain ⟨q,hq,-,⟨u,hu,hnu,eu⟩,a,-,ev⟩ := pivot U T x f (-g) 0
    (by simpa using (fun y (hy : y ∈ U) => mf y (up hy))) ht
    (fun y hy => congrArg Neg.neg ((gb y (up (Finset.mem_filter.mp hy).1)).mp
      (ab (Finset.mem_filter.mp hy).2))) ⟨z,hz,neg_lt_neg gz⟩
  simp only [add_zero] at hq eu
  have upper : C ⊆ {y | q y ≤ q x} := by
    rw [← eU]
    exact convexHull_min (fun y hy => hq y hy) (convex_halfSpace_le q.toLinearMap.isLinear _)
  let D := {y | y ∈ C ∧ ∀ z ∈ C, q z ≤ q y}
  have ed : IsExposed ℝ P D := lift_exposed S ec (fun _ => ⟨q,rfl⟩)
  have sub : D ⊆ C := fun _ hy => hy.1
  have tie (y) (hy : y ∈ B) : q y = q x ↔ y ∈ A := by
    rw [fa y (eb.subset hy), ev, ev, neg_apply,
      neg_apply, (gb y (eb.subset hy)).mp hy]
    exact add_left_inj _
  have ad : A ⊆ D := fun y hy =>
    ⟨bc (ab hy),fun z hz => le_trans (upper hz) ((tie y (ab hy)).mpr hy).ge⟩
  have inter : B ∩ D ⊆ A := fun y hy =>
    (tie y hy.1).mp (le_antisymm (upper (bc hy.1)) (hy.2.2 x xc))
  have du : u ∈ D := ⟨uc hu,fun z hz => le_trans (upper hz) eu.ge⟩
  have lo := exp_dim ⟨x,hx⟩ ea ed.subset ad
    (fun h => hnu (Finset.mem_filter.mpr ⟨hu,h du⟩))
  have hi := exp_dim ⟨x,ad hx⟩ ed ec.subset sub (fun h => by
    have e := Set.Subset.antisymm ab (fun y hy => inter ⟨hy,h (bc hy)⟩)
    rw [e] at db
    omega)
  exact ⟨D,ad,sub,by omega,ed,inter⟩

private lemma flag_other (S : Finset (EuclideanSpace ℝ (Fin n)))
    {L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n)))}
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))})
    (f : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hf : f ∈ L) (i : ℕ)
    (hi : i + 3 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ g ∈ L, (∀ j, j ≠ i+1 → g j = f j) ∧ f (i+1) ∩ g (i+1) ⊆ f i := by
  classical
  rw [hl] at hf ⊢
  obtain ⟨mf,hf⟩ := hf
  obtain ⟨na,ea,da⟩ := hf i
  obtain ⟨-,eb,db⟩ := hf (i+1)
  obtain ⟨-,ec,dc⟩ := hf (i+2)
  obtain ⟨D,ad,dc',dd,ed,hs⟩ := exchange S na ea eb ec
    (mf (Nat.le_succ _)) (mf (Nat.le_succ _)) (by omega) (by omega)
  let g := Function.update f (i+1) D
  have gn : ∀ j, j ≠ i+1 → g j = f j := fun _ h => Function.update_of_ne h _ _
  have ge : g (i+1) = D := Function.update_self _ _ _
  refine ⟨g, ⟨?_,?_⟩,gn,by rw [ge]; exact hs⟩
  · apply monotone_nat_of_le_succ
    intro j
    by_cases h : j = i
    · subst j
      rw [ge,gn i (by omega)]
      exact ad
    by_cases h' : j = i+1
    · subst j
      rw [ge,gn (i+1+1) (by omega)]
      exact dc'
    rw [gn j h', gn (j+1) (by omega)]
    exact mf (Nat.le_succ _)
  · intro j
    by_cases h : j = i+1
    · subst j
      rw [ge]
      exact ⟨na.mono ad,ed,dd.trans db⟩
    rw [gn j h]
    exact hf j

-- Given a jump at i, leave the flag alone if i+1 is also a jump.
-- Otherwise switch the intermediate face. All marked faces already
-- present at the upper rank were contained in the original middle
-- face, so the switch removes the first jump and creates the second.
private lemma move_one (S : Finset (EuclideanSpace ℝ (Fin n)))
    (L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))})
    (M : Set (EuclideanSpace ℝ (Fin n)) → Set (Set (EuclideanSpace ℝ (Fin n))))
    (J : (ℕ → Set (EuclideanSpace ℝ (Fin n))) → ℕ → Prop)
    (hj : ∀ f i, J f i ↔ ∃ T ∈ M (f 0), T ⊆ f (i+1) ∧ ¬ T ⊆ f i)
    (i : ℕ) (hi : i + 3 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (f : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hf : f ∈ L) (hfi : J f i) :
    ∃ g ∈ L, J g (i+1) ∧ (∀ j, j ≠ i+1 → g j = f j) ∧
      (J g i → g = f) ∧ (g ≠ f → ¬ J f (i+1)) := by
  by_cases h : J f (i+1)
  · exact ⟨f,hf,h,fun _ _ => rfl, fun _ => rfl,fun h' => (h' rfl).elim⟩
  obtain ⟨g,hg,eq,cut⟩ := flag_other S hl f hf i hi
  have ez := eq 0 (by omega)
  have ei := eq i (by omega)
  have et := eq (i+2) (by omega)
  rw [hl] at hf
  refine ⟨g,hg,?_,eq,?_,fun _ => h⟩
  · obtain ⟨T,hT,sT,nT⟩ := (hj f i).mp hfi
    rw [hj,ez,et]
    exact ⟨T,hT,sT.trans (hf.1 (Nat.le_succ _)),fun sub =>
      nT ((Set.subset_inter sT sub).trans cut)⟩
  · intro hjg
    exfalso
    rw [hj,ez,ei] at hjg
    rw [hl] at hg
    obtain ⟨T,hT,sT,nT⟩ := hjg
    apply h
    rw [hj]
    exact ⟨T,hT,(sT.trans (hg.1 (Nat.le_succ _))).trans et.le,
      fun sub => nT ((Set.subset_inter sub sT).trans cut)⟩

-- The two cases are distinguished by whether the image jumps at i.
-- The switched flag determines its old middle face by exp_meet.
open Classical in
private lemma jump_mono (S : Finset (EuclideanSpace ℝ (Fin n)))
    (L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))})
    (M : Set (EuclideanSpace ℝ (Fin n)) → Set (Set (EuclideanSpace ℝ (Fin n))))
    (J : (ℕ → Set (EuclideanSpace ℝ (Fin n))) → ℕ → Prop)
    (hj : ∀ f i, J f i ↔ ∃ T ∈ M (f 0), T ⊆ f (i+1) ∧ ¬ T ⊆ f i)
    (i : ℕ) (hi : i + 3 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (V : Finset (ℕ → Set (EuclideanSpace ℝ (Fin n)))) (hv : ∀ f, f ∈ V ↔ f ∈ L) :
    (V.filter (fun f => J f i)).card ≤ (V.filter (fun f => J f (i+1))).card := by
  classical
  have move (f) (hf : f ∈ V.filter (fun f => J f i)) :=
    move_one S L hl M J hj i hi f ((hv f).mp (Finset.mem_filter.mp hf).1) (Finset.mem_filter.mp hf).2
  choose! u h using move
  refine Finset.card_le_card_of_injOn u (fun f hf =>
    Finset.mem_filter.mpr ⟨(hv _).mpr (h f hf).1,(h f hf).2.1⟩) ?_
  intro f hf g hg eq
  obtain ⟨-, -, ef, ff, nf⟩ := h f hf
  obtain ⟨-, -, eg, gg, ng⟩ := h g hg
  obtain ⟨hf', hfi⟩ := Finset.mem_filter.mp hf
  obtain ⟨hg', hgi⟩ := Finset.mem_filter.mp hg
  have e (j) (hj' : j ≠ i+1) : f j = g j := by rw [← ef j hj', ← eg j hj',eq]
  by_cases same : u g = g
  · rw [same] at eq
    exact (ff (eq.symm ▸ hgi)).symm.trans eq
  have af := (hv _).mp hf'
  have ag := (hv _).mp hg'
  rw [hl] at af ag
  funext j
  by_cases ej : j = i+1
  · subst j
    have ei := e i (by omega)
    have et := e (i+2) (by omega)
    obtain ⟨T,hT,sT,nT⟩ := (hj f i).mp hfi
    have stg : T ⊆ g (i+1) := by
      by_contra hs
      apply ng same
      rw [hj,← e 0 (by omega),← et]
      exact ⟨T,hT,sT.trans (af.1 (Nat.le_succ _)),hs⟩
    refine exp_meet (af.2 i).1 (af.2 i).2.1 (af.2 (i+1)).2.1
      (ag.2 (i+1)).2.1 (af.1 (Nat.le_succ _)) (by rw [ei]; exact ag.1 (Nat.le_succ _))
      ?_ ?_ (fun sub => nT ((Set.subset_inter sT stg).trans sub))
    · rw [(af.2 _).2.2,(af.2 _).2.2]; omega
    · rw [(ag.2 _).2.2,(af.2 _).2.2]; omega
  exact e j ej

private lemma finite_flags (S : Finset (EuclideanSpace ℝ (Fin n)))
    (L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))}) :
    L.Finite := by
  classical
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  let U := {F : Set (EuclideanSpace ℝ (Fin n)) | F.Nonempty ∧ IsExposed ℝ P F}
  have ue : U.Finite := by
    apply ((S.powerset.finite_toSet).image
      (fun T : Finset (EuclideanSpace ℝ (Fin n)) =>
        convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))))).subset
    intro F hf
    obtain ⟨T,ht,et⟩ := face_vertices S hf.1 hf.2
    refine ⟨T,Finset.mem_powerset.mpr ?_,et⟩
    change (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S : Set (EuclideanSpace ℝ (Fin n)))
    rw [ht]
    exact hf.2.isExtreme.extremePoints_subset_extremePoints.trans extremePoints_convexHull_subset
  let t := fun _ : Fin (dim P) => U
  have ht := Set.Finite.pi' (t := t) (fun _ => ue)
  rw [hl]
  refine Set.Finite.of_injOn (f := fun (f : ℕ → Set (EuclideanSpace ℝ (Fin n))) (i : Fin (dim P)) => f i.val) ?_ ?_ ht
  · intro f hf i
    exact ⟨(hf.2 i.val).1,(hf.2 i.val).2.1⟩
  intro f hf g hg eq
  funext i
  by_cases hi : i < dim P
  · exact congrFun eq ⟨i,hi⟩
  have top (F : Set (EuclideanSpace ℝ (Fin n))) (hn : F.Nonempty) (he : IsExposed ℝ P F)
      (hd : dim F = min (i+1) (dim P)) : F = P := by
    refine Set.Subset.antisymm he.subset ?_
    by_contra h
    have := exp_dim hn he (Set.Subset.refl P) he.subset h
    omega
  exact (top _ (hf.2 i).1 (hf.2 i).2.1 (hf.2 i).2.2).trans
    (top _ (hg.2 i).1 (hg.2 i).2.1 (hg.2 i).2.2).symm

-- Each later rank therefore contributes at least as many jumps as
-- the first rank. The marked sets may depend on the initial edge.
private lemma count_jumps (S : Finset (EuclideanSpace ℝ (Fin n)))
    (L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))})
    (M : Set (EuclideanSpace ℝ (Fin n)) → Set (Set (EuclideanSpace ℝ (Fin n))))
    (J : (ℕ → Set (EuclideanSpace ℝ (Fin n))) → ℕ → Prop)
    (hj : ∀ f i, J f i ↔ ∃ T ∈ M (f 0), T ⊆ f (i+1) ∧ ¬ T ⊆ f i)
    (d : ℕ) (hd : d + 1 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) :
    d * {f ∈ L | J f 0}.ncard ≤ ∑ i ∈ Finset.range d, {f ∈ L | J f i}.ncard := by
  classical
  let V := (finite_flags S L hl).toFinset
  have hv (f) : f ∈ V ↔ f ∈ L := Set.Finite.mem_toFinset _
  have cnt (i) : {f ∈ L | J f i}.ncard = (V.filter (fun f => J f i)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp only [Finset.mem_coe,Finset.mem_filter,hv,Set.mem_ofPred_eq]
  have base (i) (h : i < d) : {f ∈ L | J f 0}.ncard ≤ {f ∈ L | J f i}.ncard := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine (ih (by omega)).trans ?_
      rw [cnt,cnt]
      exact jump_mono S L hl M J hj i (by omega) V hv
  calc
    _ = ∑ _i ∈ Finset.range d, {f ∈ L | J f 0}.ncard := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i hi => base i (Finset.mem_range.mp hi))

private lemma fiber_bound {α β : Type} {L : Set α} (hL : L.Finite)
    (tail : α → β) (T : α → Prop) (c : ℕ)
    (h : ∀ f ∈ L, {g ∈ L | tail g = tail f}.ncard ≤
      c * {g ∈ L | tail g = tail f ∧ T g}.ncard) :
    L.ncard ≤ c * {g ∈ L | T g}.ncard := by
  classical
  let V := hL.toFinset
  let W := V.filter T
  let I := V.image tail
  have tv : Set.MapsTo tail (V : Set α) (I : Set β) :=
    fun _ hx => Finset.mem_image_of_mem _ hx
  have tw : Set.MapsTo tail (W : Set α) (I : Set β) :=
    fun _ hx => tv (Finset.mem_filter.mp hx).1
  have he : {g ∈ L | T g} = (W : Set α) := by ext; simp [W,V]
  rw [he,Set.ncard_coe_finset,Set.ncard_eq_toFinset_card L hL]
  change V.card ≤ c * W.card
  rw [Finset.card_eq_sum_card_fiberwise tv,Finset.card_eq_sum_card_fiberwise tw,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hj
  have e1 : {g ∈ L | tail g = tail f} = (↑(V.filter fun g => tail g = tail f) : Set α) := by
    ext; simp [V]
  have e2 : {g ∈ L | tail g = tail f ∧ T g} =
      (↑(W.filter fun g => tail g = tail f) : Set α) := by
    ext; simp [W,V,and_assoc,and_left_comm,and_comm]
  simpa only [e1,e2,Set.ncard_coe_finset] using h f (by simpa [V] using hf)

private lemma full_rank {P F : Set (EuclideanSpace ℝ (Fin n))}
    (hn : F.Nonempty) (he : IsExposed ℝ P F) (hd : dim F = dim P) :
    F = P := by
  refine Set.Subset.antisymm he.subset ?_
  by_contra h
  exact hd.not_lt (exp_dim hn he (Set.Subset.refl _) he.subset h)

-- A flag with prescribed tail from position b restricts to a flag
-- inside f b. Conversely concatenate any such flag with the tail.
private lemma tail_count (S : Finset (EuclideanSpace ℝ (Fin n)))
    (L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))})
    (b : ℕ) (hb : 1 ≤ b) (hd : b+1 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (f : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hf : f ∈ L)
    (W : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hw : W = {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ (f b) (z i) ∧ dim (z i) = min (i+1) (dim (f b))})
    (T : Set (EuclideanSpace ℝ (Fin n)) → Prop) :
    {g ∈ L | (fun i => g (max i b)) = (fun i => f (max i b)) ∧ T (g 1)}.ncard =
    {g ∈ W | T (g 1)}.ncard := by
  classical
  let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
  let E := EuclideanSpace ℝ (Fin n)
  let restrict := fun (g : ℕ → Set E) (i : ℕ) => g (min i b)
  rw [hl] at hf ⊢
  rw [hw]
  have df : dim (f b) = b+1 := (hf.2 b).2.2.trans (min_eq_left hd)
  have high {g : ℕ → Set E} (e : (fun i => g (max i b)) = (fun i => f (max i b)))
      (i : ℕ) (hi : b ≤ i) : g i = f i := by
    simpa [max_eq_left hi] using congrFun e i
  refine Set.ncard_congr (fun g _ => restrict g) ?_ ?_ ?_
  · rintro g ⟨⟨mg,ag⟩,eg,tg⟩
    have eq := high eg b le_rfl
    refine ⟨⟨mg.comp (monotone_id.min monotone_const),?_⟩,?_⟩
    · intro i
      obtain ⟨hn,he,di⟩ := ag (min i b)
      refine ⟨hn,he.mono (hf.2 b).2.1.subset ?_,?_⟩
      · rw [← eq]
        exact mg (min_le_right _ _)
      · rw [di,df]; omega
    · simpa only [restrict,min_eq_left hb] using tg
  · rintro g h ⟨-,eg,-⟩ ⟨-,eh,-⟩ e
    funext i
    rcases le_total i b with u|u
    · simpa only [restrict,min_eq_left u] using congrFun e i
    · exact (high eg i u).trans (high eh i u).symm
  · rintro g ⟨⟨mg,ag⟩,tg⟩
    have top (i) (hi : b ≤ i) : g i = f b :=
      full_rank (ag i).1 (ag i).2.1 (by rw [(ag i).2.2,df]; omega)
    let h := fun i => if i ≤ b then g i else f i
    have lo (i) (u : i ≤ b) : h i = g i := if_pos u
    have up (i) (u : b ≤ i) : h i = f i := by
      rcases u.eq_or_lt with e|e
      · subst i
        exact (lo b le_rfl).trans (top b le_rfl)
      · exact if_neg e.not_ge
    refine ⟨h,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
    · intro i j hij
      by_cases u : j ≤ b
      · rw [lo i (hij.trans u),lo j u]; exact mg hij
      have uj : b ≤ j := by omega
      rw [up j uj]
      rcases le_total i b with v|v
      · rw [lo i v]
        exact (ag i).2.1.subset.trans (hf.1 uj)
      · rw [up i v]; exact hf.1 hij
    · intro i
      rcases le_total i b with v|v
      · rw [lo i v]
        refine ⟨(ag i).1,lift_exposed S (hf.2 b).2.1 (ag i).2.1,?_⟩
        rw [(ag i).2.2,df]; omega
      · rw [up i v]; exact hf.2 i
    · funext i; exact up _ (le_max_right _ _)
    · rw [lo 1 hb]; exact tg
    · funext i
      change h (min i b) = g i
      rw [lo _ (min_le_right _ _)]
      rcases le_total i b with u|u
      · rw [min_eq_left u]
      · rw [min_eq_right u,top b le_rfl,top i u]

private lemma positive_mod (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) (h : w ∉ W) :
    ∃ g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), W ≤ g.toLinearMap.ker ∧ 0 < g w := by
  obtain ⟨g₀,hz₀,hg₀⟩ := Submodule.exists_le_ker_of_notMem h
  rcases hz₀.lt_or_gt with hneg|hpos
  · refine ⟨(-g₀).toContinuousLinearMap, ?_, neg_pos.mpr hneg⟩
    intro v hv
    change -g₀ v = 0
    rw [show g₀ v = 0 from hg₀ hv, neg_zero]
  · exact ⟨g₀.toContinuousLinearMap,hg₀,hpos⟩

private lemma saturated (S : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), ∃ f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ y ∈ S, f y ≤ f x + 1) ∧ (∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + 1) ∧
      vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ≤ vectorSpan ℝ (insert x (T : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  let C := S.powerset.filter fun T => ∃ f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
    (∀ y ∈ S, f y ≤ f x + 1) ∧ (∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + 1)
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      0, by simp, by simp⟩⟩
  obtain ⟨T,ht,hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨-,f,hf,hT⟩ := Finset.mem_filter.mp ht
  refine ⟨T,f,hf,hT,?_⟩
  let W := vectorSpan ℝ (insert x (T : Set (EuclideanSpace ℝ (Fin n))))
  suffices h : ∀ y ∈ S, y - x ∈ W by
    by_cases hn : S.Nonempty
    · obtain ⟨a,ha⟩ := hn
      rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from ha)]
      apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      change b - a ∈ W
      simpa only [sub_sub_sub_cancel_right] using W.sub_mem (h b hb) (h a ha)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn, vectorSpan_empty]
  intro z hz
  by_contra h
  obtain ⟨g,hg,hgz⟩ := positive_mod W (z - x) h
  have gT : ∀ y ∈ T, g y = g x := by
    intro y hy
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hg (vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem x hy) (Set.mem_insert _ _))
  have gz : g x < g z := by
    rw [map_sub] at hgz
    exact sub_pos.mp hgz
  obtain ⟨f', hf', hT', ⟨u, hu, hut, hu'⟩, -⟩ := pivot S T x f g 1 hf hT gT ⟨z,hz,gz⟩
  let U := S.filter (fun y => f' y = f' x + 1)
  have Uc : U ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), f', hf', fun _ => Finset.mem_filter⟩
  apply (hmax U Uc).not_gt
  exact Finset.card_lt_card ⟨fun y hy => Finset.mem_filter.mpr ⟨((hT y).mp hy).1, hT' y hy⟩,
    fun h => hut (h (Finset.mem_filter.mpr ⟨hu,hu'⟩))⟩

private lemma pos_ne (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hp : 0 < dim (S : Set (EuclideanSpace ℝ (Fin n)))) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty] at hp
  rw [dim, vectorSpan_empty, finrank_bot] at hp
  omega

private lemma exposed_slice (S T : Finset (EuclideanSpace ℝ (Fin n)))
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (hub : ∀ y ∈ S, f y ≤ c) (ht : ∀ y, y ∈ T ↔ y ∈ S ∧ f y = c) :
    IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  have sub : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) := fun y hy => ((ht y).mp hy).1
  have upper : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | f y ≤ c} :=
    convexHull_min (fun y hy => hub y hy) (convex_halfSpace_le f.toLinearMap.isLinear c)
  have eq : convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | f y = c} :=
    convexHull_min (fun y hy => ((ht y).mp hy).2) (convex_hyperplane f.toLinearMap.isLinear c)
  rintro ⟨z,hz⟩
  refine ⟨f, Set.ext fun y => ?_⟩
  constructor
  · intro hy
    exact ⟨convexHull_mono sub hy, fun u hu => (show f u ≤ c from upper hu).trans
      (show f y = c from eq hy).ge⟩
  · rintro ⟨hy,hm⟩
    have fy := le_antisymm (show f y ≤ c from upper hy)
      ((show f z = c from eq hz).ge.trans (hm z (convexHull_mono sub hz)))
    obtain ⟨w, hn, ho, hw⟩ := Finset.mem_convexHull'.mp hy
    have he : ∑ u ∈ S, w u * f u = ∑ u ∈ S, w u * c := by
      rw [← Finset.sum_mul, ho, one_mul, ← fy, ← hw, map_sum]
      simp
    have zero : ∀ u ∈ S, u ∉ T → w u = 0 := by
      intro u hu h
      by_contra ne
      exact (ne_of_lt (Finset.sum_lt_sum
        (fun v hv => mul_le_mul_of_nonneg_left (hub v hv) (hn v hv))
        ⟨u, hu, mul_lt_mul_of_pos_left ((hub u hu).lt_of_ne
          (fun e => h ((ht u).mpr ⟨hu,e⟩))) ((hn u hu).lt_of_ne (Ne.symm ne))⟩)) he
    have sub' : T ⊆ S := sub
    refine Finset.mem_convexHull'.mpr ⟨w, fun u hu => hn u (sub' hu), ?_, ?_⟩
    · exact (Finset.sum_subset sub' zero).trans ho
    · exact (Finset.sum_subset sub' (fun u hu hn' => by rw [zero u hu hn', zero_smul])).trans hw

private lemma flags_exist (d : ℕ) (hd : 1 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hs : dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) = d) :
    ({z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (z i) ∧ dim (z i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))}).Nonempty := by
  classical
  induction d, hd using Nat.le_induction generalizing S with
  | base =>
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    have hn := pos_ne S (by rw [← hull_dim,hs]; decide)
    obtain ⟨x,hx⟩ := hn
    refine ⟨fun _ => P,monotone_const, fun i =>
      ⟨⟨x,subset_convexHull ℝ _ hx⟩,IsExposed.refl _,?_⟩⟩
    change dim P = min (i+1) (dim P)
    have h : dim P = 1 := hs
    omega
  | succ d hd ih =>
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    have dp : dim P = d+1 := hs
    rw [hull_dim] at hs
    obtain ⟨x,hx⟩ := pos_ne S (by omega)
    obtain ⟨T,f,hf,ht,span⟩ := saturated S x
    let F := (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))))
    have ef : IsExposed ℝ P F := exposed_slice S T f (f x + 1) hf ht
    have up : dim (S : Set (EuclideanSpace ℝ (Fin n))) ≤
        dim (T : Set (EuclideanSpace ℝ (Fin n))) + 1 :=
      (Submodule.finrank_mono span).trans (finrank_vectorSpan_insert_le_set ℝ _ _)
    have df : dim F = dim (T : Set (EuclideanSpace ℝ (Fin n))) := hull_dim _
    obtain ⟨t,ht'⟩ := pos_ne T (by omega)
    have ne : F.Nonempty := ⟨t,subset_convexHull ℝ _ ht'⟩
    have xp : x ∈ P := subset_convexHull ℝ _ hx
    have lt : dim F < dim P := by
      apply exp_dim ne ef (Set.Subset.refl P) ef.subset
      intro h
      have flat : F ⊆ {y | f y = f x + 1} :=
        convexHull_min (fun y hy => ((ht y).mp hy).2) (convex_hyperplane f.toLinearMap.isLinear _)
      have : f x = f x + 1 := flat (h xp)
      linarith
    have df' : dim F = d := by omega
    obtain ⟨g,mg,hg⟩ := ih T df'
    let z := fun i => if i < d then g i else P
    refine ⟨z,?_,?_⟩
    · intro i j hij
      dsimp only [z]
      split_ifs with h h' h'
      · exact mg hij
      · exact (hg i).2.1.subset.trans ef.subset
      · omega
      · exact le_rfl
    · intro i
      by_cases u : i < d
      · simp only [z,if_pos u]
        refine ⟨(hg i).1,lift_exposed S ef (hg i).2.1,?_⟩
        change dim (g i) = min (i+1) (dim P)
        have e : dim (g i) = min (i+1) (dim F) := (hg i).2.2
        omega
      · simp only [z,if_neg u]
        refine ⟨⟨x,xp⟩,IsExposed.refl _,?_⟩
        change dim P = min (i+1) (dim P)
        omega

-- Deleting a single edge deletes at most eight flags over a given tail:
-- the first face is determined by a subset of three vertices.
private lemma deletion (S : Finset (EuclideanSpace ℝ (Fin n)))
    (L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))})
    (K : Set (Set (EuclideanSpace ℝ (Fin n))))
    (tri : ∀ T ∈ K, (Set.extremePoints ℝ T).ncard = 3)
    (e : Set (EuclideanSpace ℝ (Fin n))) :
    {f ∈ L | f 1 ∈ K ∧ ∃ g ∈ L, g 1 = f 1 ∧ g 0 = e}.ncard ≤
    8 * {f ∈ L | f 1 ∈ K ∧ f 0 = e}.ncard := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let U := {f ∈ L | f 1 ∈ K ∧ ∃ g ∈ L, g 1 = f 1 ∧ g 0 = e}
  have fin := finite_flags S L hl
  have fu : U.Finite := fin.subset (fun _ h => h.1)
  let tail := fun (f : ℕ → Set E) (i : ℕ) => f (i+1)
  have le : {f ∈ U | f 0 = e} ⊆ {f ∈ L | f 1 ∈ K ∧ f 0 = e} :=
    fun _ h => ⟨h.1.1,h.1.2.1,h.2⟩
  refine le_trans (fiber_bound fu tail (fun f => f 0 = e) 8 ?_)
    (Nat.mul_le_mul_left _ (Set.ncard_le_ncard le (fin.subset (fun _ h => h.1))))
  intro f hf
  obtain ⟨hf',ht,g,hg,hg1,hg0⟩ := hf
  have c3 := tri _ ht
  have fe : (Set.extremePoints ℝ (f 1)).Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  have small : {u ∈ U | tail u = tail f}.ncard ≤ 8 := by
    have sub : {u ∈ U | tail u = tail f}.ncard ≤
        (𝒫 (Set.extremePoints ℝ (f 1))).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun u => Set.extremePoints ℝ (u 0)) ?_ ?_ fe.powerset
      · rintro u ⟨⟨hu,-⟩,hu'⟩
        rw [hl] at hu
        have eq : u 1 = f 1 := congrFun hu' 0
        rw [← eq]
        exact ((hu.2 0).2.1.mono (hu.2 1).2.1.subset (hu.1 (by decide : 0 ≤ 1))).isExtreme.extremePoints_subset_extremePoints
      · rintro u ⟨⟨hu,-⟩,u'⟩ v ⟨⟨hv,-⟩,v'⟩ eq
        rw [hl] at hu hv
        funext j
        cases j with
        | zero =>
          obtain ⟨A,ha,ea⟩ := face_vertices S (hu.2 0).1 (hu.2 0).2.1
          obtain ⟨B,hb,eb⟩ := face_vertices S (hv.2 0).1 (hv.2 0).2.1
          change Set.extremePoints ℝ (u 0) = Set.extremePoints ℝ (v 0) at eq
          rw [← ea,← eb,ha,hb,eq]
        | succ j => exact congrFun (u'.trans v'.symm) j
    rw [Set.ncard_powerset _ fe,c3] at sub
    exact sub
  let h := Function.update f 0 e
  have eq : h 0 = e := Function.update_self _ _ _
  have es (i : ℕ) : h (i+1) = f (i+1) := Function.update_of_ne (Nat.succ_ne_zero i) _ _
  have nh : h ∈ L := by
    rw [hl] at hf' hg ⊢
    refine ⟨monotone_nat_of_le_succ ?_,?_⟩
    · intro j
      cases j with
      | zero => rw [eq,es,← hg1,← hg0]; exact hg.1 (Nat.le_succ _)
      | succ j => rw [es (j+1),es j]; exact hf'.1 (Nat.le_succ _)
    · intro j
      cases j with
      | zero => rw [eq,← hg0]; exact hg.2 _
      | succ j => rw [es]; exact hf'.2 _
  have hh : h ∈ U := ⟨nh,by rw [es]; exact ht,h,nh,rfl,eq⟩
  have pos : 1 ≤ {a ∈ U | tail a = tail f ∧ a 0 = e}.ncard :=
    (Set.ncard_pos (fu.subset (fun _ h => h.1))).mpr ⟨h,hh,funext es,eq⟩
  exact small.trans (by omega)

-- Take a minimal collection of edges whose internal triangles still
-- support a large enough number of flags. Each retained edge must
-- itself be frequent as the first edge of such flags.
private lemma prune (S : Finset (EuclideanSpace ℝ (Fin n)))
    (L : Set (ℕ → Set (EuclideanSpace ℝ (Fin n))))
    (hl : L = {f : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone f ∧
      ∀ i, (f i).Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (f i) ∧
      dim (f i) = min (i+1) (dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))})
    (c : ℕ) (hn : L.Nonempty)
    (low : L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard) :
    ∃ K : Set (Set (EuclideanSpace ℝ (Fin n))), K.Nonempty ∧
      (∀ T ∈ K, (Set.extremePoints ℝ T).ncard = 3 ∧ ∃ f ∈ L, f 1 = T) ∧
      ∀ e, (∃ f ∈ L, f 1 ∈ K ∧ f 0 = e) →
        {f ∈ L | f 0 = e}.ncard < 8 * (c+1) * {f ∈ L | f 1 ∈ K ∧ f 0 = e}.ncard := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have fin := finite_flags S L hl
  let allE := fin.toFinset.image (fun f => f 0)
  let A := fun (B : Finset (Set E)) => {f ∈ L | f 0 ∈ B}
  let K := fun (B : Finset (Set E)) =>
    {T : Set E | (Set.extremePoints ℝ T).ncard = 3 ∧ (∃ f ∈ L, f 1 = T) ∧
      ∀ g ∈ L, g 1 = T → g 0 ∈ B}
  let U := fun (B : Finset (Set E)) => {f ∈ L | f 1 ∈ K B}
  let C := allE.powerset.filter (fun B => (A B).ncard < (c+1) * (U B).ncard)
  have non : C.Nonempty := by
    have ae (f) (hf : f ∈ L) : f 0 ∈ allE :=
      Finset.mem_image.mpr ⟨f,fin.mem_toFinset.mpr hf,rfl⟩
    have sub : {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3} ⊆ U allE :=
      fun f h => ⟨h.1,h.2,⟨f,h.1,rfl⟩,fun g hg _ => ae g hg⟩
    have u := low.trans (Nat.mul_le_mul_left c (Set.ncard_le_ncard sub (fin.subset (fun _ h => h.1))))
    have pos := (Set.ncard_pos fin).mpr hn
    have aa : (A allE).ncard ≤ L.ncard := Set.ncard_le_ncard (fun _ h => h.1) fin
    refine ⟨allE,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),?_⟩⟩
    have : 0 < (U allE).ncard := Nat.pos_of_mul_pos_left (pos.trans_le u)
    rw [add_mul,one_mul]
    omega
  obtain ⟨B,hB,minB⟩ := C.exists_min_image Finset.card non
  obtain ⟨sb,good⟩ := Finset.mem_filter.mp hB
  have nu : 0 < (U B).ncard := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt good)
  obtain ⟨f,hf⟩ := (Set.ncard_pos (fin.subset (show U B ⊆ L from fun _ h => h.1))).mp nu
  refine ⟨K B,⟨f 1,hf.2⟩,fun _ h => ⟨h.1,h.2.1⟩,?_⟩
  rintro e ⟨g,hg,hg1,rfl⟩
  have ge : g 0 ∈ B := hg1.2.2 g hg rfl
  let D := B.erase (g 0)
  have minD : (c+1) * (U D).ncard ≤ (A D).ncard := by
    by_contra! h
    have m := minB D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp sb)),h⟩)
    exact (Finset.card_erase_lt_of_mem ge).not_ge m
  let V := {f ∈ L | f 0 = g 0}
  have add : (A D).ncard + V.ncard ≤ (A B).ncard := by
    have dis : Disjoint (A D) V := Set.disjoint_left.mpr (fun _ h h' =>
      (Finset.mem_erase.mp h.2).1 h'.2)
    rw [← Set.ncard_union_eq dis (fin.subset (fun _ h => h.1)) (fin.subset (fun _ h => h.1))]
    refine Set.ncard_le_ncard ?_ (fin.subset (fun _ h => h.1))
    rintro a (h|h)
    · exact ⟨h.1,(Finset.mem_erase.mp h.2).2⟩
    · exact ⟨h.1,h.2.symm ▸ ge⟩
  let W := {f ∈ L | f 1 ∈ K B ∧ ∃ z ∈ L, z 1 = f 1 ∧ z 0 = g 0}
  have lost : (U B).ncard ≤ (U D).ncard + W.ncard := by
    refine le_trans (Set.ncard_le_ncard ?_ ((fin.subset (show U D ⊆ L from fun _ h => h.1)).union
      (fin.subset (show W ⊆ L from fun _ h => h.1)))) (Set.ncard_union_le _ _)
    rintro a ⟨ha,ha'⟩
    by_cases h : ∃ z ∈ L, z 1 = a 1 ∧ z 0 = g 0
    · exact Or.inr ⟨ha,ha',h⟩
    · exact Or.inl ⟨ha,ha'.1,ha'.2.1,fun z hz ez => Finset.mem_erase.mpr
        ⟨fun e => h ⟨z,hz,ez,e⟩,ha'.2.2 z hz ez⟩⟩
  have de := deletion S L hl (K B) (fun _ h => h.1) (g 0)
  have mult := Nat.mul_le_mul_left (c+1) (lost.trans (Nat.add_le_add_left de _))
  rw [mul_add,← mul_assoc, Nat.mul_comm (c+1) 8] at mult
  change V.ncard < _
  omega

private lemma many_events {α : Type} (V : Set α) (hv : V.Finite) (b d : ℕ)
    (R : α → ℕ → Prop)
    (h : d * V.ncard < b * (∑ i ∈ Finset.range d, {f ∈ V | R f i}.ncard)) :
    ∃ f ∈ V, d < b * {i : ℕ | i < d ∧ R f i}.ncard := by
  classical
  let F := hv.toFinset
  have cnt (i) : {f ∈ V | R f i}.ncard = ∑ f ∈ F, if R f i then 1 else 0 := by
    rw [← Finset.card_filter,← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [F]
  have cnt' (f) : {i : ℕ | i < d ∧ R f i}.ncard =
      ∑ i ∈ Finset.range d, if R f i then 1 else 0 := by
    rw [← Finset.card_filter,← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  by_contra! no
  apply h.not_ge
  simp_rw [cnt]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ _f ∈ F, d := Finset.sum_le_sum (fun f hf => by
      rw [← cnt']; exact no f (hv.mem_toFinset.mp hf))
    _ = _ := by rw [Set.ncard_eq_toFinset_card V hv]; simp [F,mul_comm]

-- Apply the rank count separately for each edge left by pruning.
-- Only triangles of the retained family through that edge are marked.
private lemma long_chains (S : Finset (EuclideanSpace ℝ (Fin n))) (c b : ℕ)
    (hb : 8 * (c+1) ≤ b) :
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ P (z i) ∧ dim (z i) = min (i+1) (dim P)}
    2 ≤ dim P → L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard →
    ∃ K : Set (Set (EuclideanSpace ℝ (Fin n))), K.Nonempty ∧
        (∀ T ∈ K, (Set.extremePoints ℝ T).ncard = 3 ∧ ∃ f ∈ L, f 1 = T) ∧
        ∀ e, (∃ g ∈ L, g 1 ∈ K ∧ g 0 = e) → ∃ f ∈ L, f 0 = e ∧
          dim P - 1 < b * {i : ℕ | i < dim P - 1 ∧
            ∃ T ∈ K, e ⊆ T ∧ T ⊆ f (i+1) ∧ ¬ T ⊆ f i}.ncard := by
  classical
  intro P L hd low
  have ln : L.Nonempty := flags_exist (dim P) (by omega) S rfl
  have fin := finite_flags S L rfl
  obtain ⟨K,nk,kt,pr⟩ := prune S L rfl c ln low
  refine ⟨K,nk,kt,?_⟩
  intro e he
  let V := {f ∈ L | f 0 = e}
  let E := EuclideanSpace ℝ (Fin n)
  let R := fun (f : ℕ → Set E) (i : ℕ) =>
    ∃ T ∈ K, e ⊆ T ∧ T ⊆ f (i+1) ∧ ¬ T ⊆ f i
  let M := fun x : Set E => {T | x = e ∧ T ∈ K ∧ e ⊆ T}
  let J := fun (f : ℕ → Set E) (i : ℕ) => f 0 = e ∧ R f i
  have jj (f) (i) : J f i ↔ ∃ T ∈ M (f 0), T ⊆ f (i+1) ∧ ¬ T ⊆ f i := by
    constructor
    · rintro ⟨eq,T,t,s,u,v⟩
      exact ⟨T,⟨eq,t,s⟩,u,v⟩
    · rintro ⟨T,⟨eq,t,s⟩,u,v⟩
      exact ⟨eq,T,t,s,u,v⟩
  have st : {f ∈ L | f 1 ∈ K ∧ f 0 = e} ⊆ {f ∈ L | J f 0} := by
    rintro f ⟨hf,t,eq⟩
    have sub : f 0 ⊆ f 1 := hf.1 (by decide : 0 ≤ 1)
    have d1 : dim (f 1) = 2 := (hf.2 1).2.2.trans (min_eq_left hd)
    have d0 : dim (f 0) = 1 := (hf.2 0).2.2.trans (min_eq_left (by omega))
    refine ⟨hf,eq,f 1,t,eq ▸ sub,Set.Subset.refl _,?_⟩
    intro u
    rw [Set.Subset.antisymm sub u] at d0
    omega
  have ve : V.ncard < b * {f ∈ L | J f 0}.ncard :=
    (pr e he).trans_le (Nat.mul_le_mul hb (Set.ncard_le_ncard st (fin.subset (fun _ h => h.1))))
  have bound : (dim P - 1) * V.ncard <
      b * (∑ i ∈ Finset.range (dim P - 1), {f ∈ V | R f i}.ncard) := by
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ve (by omega : 0 < dim P - 1)) ?_
    rw [mul_left_comm]
    refine Nat.mul_le_mul_left b ((count_jumps S L rfl M J jj (dim P - 1)
      (by change dim P - 1 + 1 ≤ dim P; omega)).trans ?_)
    apply Finset.sum_le_sum
    intro i _
    exact Set.ncard_le_ncard (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
      (fin.subset (fun _ h => h.1.1))
  obtain ⟨f,⟨hf,eq⟩,long⟩ := many_events V (fin.subset (fun _ h => h.1)) b (dim P - 1) R bound
  exact ⟨f,hf,eq,long⟩

private lemma dense_lift (r q c : ℕ) (hr : 2 ≤ r) (hq : r ≤ q)
    (low : ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ P (z i) ∧ dim (z i) = min (i+1) (dim P)}
    dim P = q → (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard)
    (S : Finset (EuclideanSpace ℝ (Fin n))) :
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ P (z i) ∧ dim (z i) = min (i+1) (dim P)}
    q ≤ dim P → (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard := by
  classical
  intro P L hd cover
  let b := q - 1
  have hb : 1 ≤ b := by omega
  have hb' : b+1 = q := by omega
  let E := EuclideanSpace ℝ (Fin n)
  let test := fun T : Set E => (Set.extremePoints ℝ T).ncard = 3
  let tail := fun (g : ℕ → Set E) (i : ℕ) => g (max i b)
  apply fiber_bound (finite_flags S L rfl) tail (fun f => test (f 1)) c
  intro f hf
  let W := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ (f b) (z i) ∧ dim (z i) = min (i+1) (dim (f b))}
  have fiber := tail_count S L rfl b hb (hb'.le.trans hd) f hf W rfl
  have all : {g ∈ L | tail g = tail f}.ncard = W.ncard := by
    have idW : {g | g ∈ W} = W := by ext; rfl
    simpa only [tail,and_true,idW] using fiber (fun _ => True)
  rw [all]
  change W.ncard ≤ c * {g ∈ L | (fun i => g (max i b)) = (fun i => f (max i b)) ∧ test (g 1)}.ncard
  rw [fiber test]
  have eq : dim (f b) = q := (hf.2 b).2.2.trans (by rw [hb',min_eq_left hd])
  obtain ⟨U,-,eu⟩ := face_vertices S (hf.2 b).1 (hf.2 b).2.1
  have hu := low n U
  dsimp only at hu
  rw [eu] at hu
  exact hu eq (fun R hn he => cover R hn (lift_exposed S (hf.2 b).2.1 he))

private lemma exposed_base (S M : Finset (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (h : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (hv : h v < c) (hm : ∀ y ∈ M, h y = c)
    (hp : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (insert v (M : Set (EuclideanSpace ℝ (Fin n))))))
    : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (M : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  rw [← Finset.coe_insert] at hp
  apply lift_exposed S hp
  apply exposed_slice (insert v M) M h c
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hv.le
    · exact (hm _ hy).le
  · intro y
    rw [Finset.mem_insert]
    exact ⟨fun hy => ⟨Or.inr hy,hm y hy⟩,fun h' =>
      h'.1.resolve_left (fun e => hv.ne (e ▸ h'.2))⟩

-- In a pyramid, the cone on any nonempty exposed face of the base adds
-- at most one vertex. Adapted from cone_simplex of @MonMothma1ABY in R3.
private lemma one_more (S M : Finset (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (h : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (hv : h v < c) (hm : ∀ y ∈ M, h y = c)
    (hp : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (insert v (M : Set (EuclideanSpace ℝ (Fin n))))))
    {F : Set (EuclideanSpace ℝ (Fin n))} (hn : F.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (M : Set (EuclideanSpace ℝ (Fin n)))) F) :
    ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G ∧ dim F < dim G ∧
      (Set.extremePoints ℝ G).ncard ≤ (Set.extremePoints ℝ F).ncard + 1 := by
  classical
  have ep := exposed_base S M h c hv hm hp
  obtain ⟨T,ht,et⟩ := face_vertices M hn he
  have hT : T ⊆ M := by
    intro y hy
    have hext : y ∈ Set.extremePoints ℝ F := by rw [← ht]; exact hy
    exact extremePoints_convexHull_subset (he.isExtreme.extremePoints_subset_extremePoints hext)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨f,ef⟩ := he ⟨x,hx⟩
  have hm₀ : ∀ y ∈ M, f y ≤ f x := by
    rw [ef] at hx
    exact fun y hy => hx.2 y (subset_convexHull ℝ _ hy)
  let a := (f v - f x) / (c - h v)
  have ea : a * (c - h v) = f v - f x := div_mul_cancel₀ _ (sub_pos.mpr hv).ne'
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := f + a • h
  have ev (y) : g y = f y + a * h y := rfl
  let U := insert v M
  let W := U.filter (fun y => g y = g v)
  have ub : ∀ y ∈ U, g y ≤ g v := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le_rfl
    rw [ev,ev,hm y hy]
    linarith only [hm₀ y hy, ea]
  have eW := exposed_slice U W g (g v) ub (fun _ => Finset.mem_filter)
  have eq : convexHull ℝ (W : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (insert v (T : Set (EuclideanSpace ℝ (Fin n)))) := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro y hy
      obtain ⟨hu,eg⟩ := Finset.mem_filter.mp hy
      rcases Finset.mem_insert.mp hu with e | hy
      · exact subset_convexHull ℝ _ (Set.mem_insert_iff.mpr (Or.inl e))
      rw [ev, ev, hm y hy] at eg
      have e : f y = f x := by linarith only [eg, ea]
      apply convexHull_mono (Set.subset_insert _ _)
      rw [et, ef]
      rw [ef] at hx
      exact ⟨subset_convexHull ℝ _ hy, fun z hz => (hx.2 z hz).trans e.ge⟩
    · apply convexHull_mono
      intro y hy
      rcases Set.mem_insert_iff.mp hy with e | hy
      · subst y
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,rfl⟩
      have hy' : y ∈ F := by rw [← et]; exact subset_convexHull ℝ _ hy
      have hyM := hT hy
      rw [ef] at hy' hx
      have e := le_antisymm (hm₀ y hyM) (hy'.2 x hx.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hyM, ?_⟩
      rw [ev, ev, hm y hyM]
      linarith only [e, ea]
  rw [eq, show (U : Set (EuclideanSpace ℝ (Fin n))) = insert v (M : Set (EuclideanSpace ℝ (Fin n))) by simp [U]] at eW
  let G := convexHull ℝ (insert v (T : Set (EuclideanSpace ℝ (Fin n))))
  have eG : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G := lift_exposed S hp eW
  have vG : v ∈ G := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have sub : F ⊆ G := by
    rw [← et]
    exact convexHull_mono (Set.subset_insert v _)
  refine ⟨G,⟨v,vG⟩,eG,exp_dim ⟨x,hx⟩ (lift_exposed S ep he) eG.subset sub ?_,?_⟩
  · intro hsub
    have flat : convexHull ℝ (M : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | h y = c} :=
      convexHull_min (fun y hy => hm y hy) (convex_hyperplane h.toLinearMap.isLinear c)
    exact hv.ne (flat (he.subset (hsub vG)))
  · rw [← ht]
    exact (Set.ncard_le_ncard extremePoints_convexHull_subset (T.finite_toSet.insert v)).trans
      (Set.ncard_insert_le v _)

private lemma linear_lt_exp (r : ℕ) (hr : 2 ≤ r) :
    (2*r+2)*r + 1 < 2^(2*r+2) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show 2*(r+1)+2 = 2*r+2+2 by omega, pow_add]
    nlinarith

-- The cover passes to every pyramid base. This lets us iterate
-- without assuming that any base is a simplex or has few vertices.
private lemma tower (r q c : ℕ) (hr : 2 ≤ r) (hq : r ≤ q)
    (low : ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ P (z i) ∧ dim (z i) = min (i+1) (dim P)}
    dim P = q → (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    L.ncard ≤ c * {f ∈ L | (Set.extremePoints ℝ (f 1)).ncard = 3}.ncard)
    (up : H2)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ d : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    d ≤ dim P → (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧ IsExposed ℝ P F ∧
      k ≤ dim F ∧ (Set.extremePoints ℝ F).ncard ≤ k+1 := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1,?_⟩
    intro n S P hd _
    let p := (Set.extremePoints ℝ P).ncard + 1
    have hp : 1 ≤ p := by unfold p; omega
    have small : (Set.extremePoints ℝ P).ncard < 2^p :=
      lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
    obtain ⟨F,hf,ef,df,cf⟩ := OMA.R_opg_cube_simplex_conjecture_R3.few_vertices_simplex
      p hp 0 S (by simpa only [pow_zero] using hd) small
    exact ⟨F,hf,ef,df.ge,cf.le⟩
  | succ k hk ih =>
    obtain ⟨m,ih⟩ := ih
    let b := max q (8 * (c+1))
    have bq : q ≤ b := le_max_left _ _
    have bc : 8 * (c+1) ≤ b := le_max_right _ _
    obtain ⟨d,hd⟩ := up (m+1) b (by omega) (by omega)
    refine ⟨d,?_⟩
    intro n S P hdim cover
    have rich (G : Set (EuclideanSpace ℝ (Fin n))) (ng : G.Nonempty)
        (eg : IsExposed ℝ P G) (dg : b ≤ dim G) :
        let L := {z : ℕ → Set (EuclideanSpace ℝ (Fin n)) | Monotone z ∧
      ∀ i, (z i).Nonempty ∧ IsExposed ℝ G (z i) ∧ dim (z i) = min (i+1) (dim G)}
        ∃ K : Set (Set (EuclideanSpace ℝ (Fin n))), K.Nonempty ∧
        (∀ T ∈ K, (Set.extremePoints ℝ T).ncard = 3 ∧ ∃ f ∈ L, f 1 = T) ∧
        ∀ e, (∃ g ∈ L, g 1 ∈ K ∧ g 0 = e) → ∃ f ∈ L, f 0 = e ∧
          dim G - 1 < b * {i : ℕ | i < dim G - 1 ∧
            ∃ T ∈ K, e ⊆ T ∧ T ⊆ f (i+1) ∧ ¬ T ⊆ f i}.ncard := by
      obtain ⟨U,-,eu⟩ := face_vertices S ng eg
      have hU := dense_lift r q c hr hq low U
      have mark := long_chains U c b bc
      dsimp only at hU mark
      rw [eu] at hU mark
      have hn := hU (bq.trans dg) (fun R nn ee => cover R nn (lift_exposed S eg ee))
      exact mark (by omega) hn
    obtain ⟨M,v,h,a,dm,hv,hm,hp⟩ := hd n S hdim rich
    have em := exposed_base S M h a hv hm hp
    obtain ⟨F,nf,ef,df,cf⟩ := ih n M (le_trans (Nat.le_succ m) dm)
      (fun R nn ee => cover R nn (lift_exposed S em ee))
    obtain ⟨G,ng,eg,dg,cg⟩ := one_more S M h a hv hm hp nf ef
    exact ⟨G,ng,eg,by omega,by omega⟩

theorem main : H1 → H2 → OMA.R_opg_cube_simplex_conjecture_R3.H1 := by
  intro dn up r hr
  obtain ⟨q,c,hq,low⟩ := dn r hr
  have hk : 1 ≤ (2*r+2)*r := Nat.mul_pos (by omega) (by omega)
  obtain ⟨d,hd⟩ := tower r q c hr hq low up ((2*r+2)*r) hk
  refine ⟨d,?_⟩
  intro n S P hdim cover
  obtain ⟨F,nf,ef,df,cf⟩ := hd n S hdim cover
  exact ⟨F,2*r+2,nf,ef,df,cf.trans_lt (linear_lt_exp r hr)⟩

end OMA.R_opg_cube_simplex_conjecture_R3_H1_R1
