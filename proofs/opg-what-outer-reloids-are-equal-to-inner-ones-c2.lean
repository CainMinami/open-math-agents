import OMAStatements.S_opg_what_outer_reloids_are_equal_to_inner_ones_c2

/-!
The key map sends a joint ultrafilter in the contact spectrum to its two
marginals. Under equality every nonempty open set contains a nonempty
open union of fibers. Apply this inside small inverse images of intervals.
Baire's theorem then gives simultaneous constancy on the fibers through
a dense set of points for any given sequence of continuous functions.

Conversely, apply the criterion to indicators of clopen sets. If a
majorizing relation is missing from a linked product, its complement
gives a nonempty clopen set. A whole fiber in that set forces the
complement to contain a contacting rectangle, a contradiction.

On countable sets, compare the two coordinates after numbering them.
The comparison is determined by the marginals only if one is principal,
and then the joint ultrafilter itself is uniquely determined.
-/

open Filter Set Topology
open OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones_c2

namespace ContactProof

variable {A B : Type} {f : Funcoid A B}

/- Each contacting pair extends to linked ultrafilters. First extend one
coordinate by taking the filter dual to the ideal of noncontacting sets.
In the second coordinate retain contact with every set of the first filter. -/
private lemma grill (P : Set A → Prop) (h0 : ¬ P ∅)
    (hu : ∀ S T, P (S ∪ T) ↔ P S ∨ P T) {X : Set A} (hx : P X) :
    ∃ u : Ultrafilter A, X ∈ u ∧ ∀ S ∈ u, P S := by
  have mono : ∀ {S T}, S ⊆ T → P S → P T := by
    intro S T h hs
    simpa only [union_eq_right.mpr h] using (hu S T).mpr (.inl hs)
  let F : Filter A := {
    sets := {S | ¬ P (X ∩ Sᶜ)}
    univ_sets := by simpa using h0
    sets_of_superset := fun h st h' => h (mono (inter_subset_inter_right X (compl_subset_compl.mpr st)) h')
    inter_sets := by
      intro S T hs ht
      change ¬ P (X ∩ (S ∩ T)ᶜ)
      rw [compl_inter, inter_union_distrib_left, hu]
      exact fun h => h.elim hs ht }
  have : F.NeBot := by
    rw [Filter.neBot_iff, ne_eq, ← empty_mem_iff_bot]
    change ¬ ¬ P (X ∩ (∅ : Set A)ᶜ)
    simpa using hx
  obtain ⟨u, huF⟩ := Ultrafilter.exists_le F
  refine ⟨u, huF (show X ∈ F from ?_), ?_⟩
  · change ¬ P (X ∩ Xᶜ)
    rwa [inter_compl_self]
  · intro S hs
    by_contra hn
    have hc : Sᶜ ∈ F := by
      change ¬ P (X ∩ Sᶜᶜ)
      rw [compl_compl]
      exact fun h => hn (mono inter_subset_right h)
    exact Ultrafilter.compl_mem_iff_notMem.mp (huF hc) hs

private lemma left_mono {S T : Set A} {Y : Set B} (h : S ⊆ T) (hs : f.contact S Y) :
    f.contact T Y := by
  simpa only [union_eq_right.mpr h] using (f.union_left S T Y).mpr (.inl hs)

private lemma right_mono {X : Set A} {S T : Set B} (h : S ⊆ T) (hs : f.contact X S) :
    f.contact X T := by
  simpa only [union_eq_right.mpr h] using (f.union_right X S T).mpr (.inl hs)

private lemma extend_contact {X : Set A} {Y : Set B} (h : f.contact X Y) :
    ∃ u : Ultrafilter A, X ∈ u ∧ ∃ v : Ultrafilter B, Y ∈ v ∧ Linked f u v := by
  obtain ⟨u, hx, hu⟩ := grill (fun S => f.contact S Y) (f.empty_left Y)
    (fun S T => f.union_left S T Y) h
  let P := fun T => ∀ S ∈ u, f.contact S T
  have h0 : ¬ P ∅ := fun hp => f.empty_right X (hp X hx)
  have hU : ∀ T V, P (T ∪ V) ↔ P T ∨ P V := by
    intro T V
    constructor
    · intro hp
      by_cases ht : P T
      · exact .inl ht
      right
      unfold P at ht
      push Not at ht
      obtain ⟨S, hs, hn⟩ := ht
      intro Z hz
      have hi : S ∩ Z ∈ u := inter_mem hs hz
      rcases (f.union_right _ _ _).mp (hp _ hi) with ht' | hv
      · exact (hn (left_mono inter_subset_left ht')).elim
      · exact left_mono inter_subset_right hv
    · rintro (hp | hp) S hs
      · exact right_mono subset_union_left (hp S hs)
      · exact right_mono subset_union_right (hp S hs)
  obtain ⟨v, hy, hv⟩ := grill P h0 hU (X := Y) hu
  exact ⟨u, hx, v, hy, fun S hs T ht => hv T ht S hs⟩

private lemma marg_eq {w : Ultrafilter (A × B)} {u : Ultrafilter A} {v : Ultrafilter B}
    (h : (w : Filter (A × B)) ≤ (u : Filter A) ×ˢ (v : Filter B)) :
    marginals w = (u,v) := by
  obtain ⟨hl, hr⟩ := Filter.le_prod.mp h
  exact Prod.ext (Ultrafilter.eq_of_le hl) (Ultrafilter.eq_of_le hr)

private lemma joint_le (w : Ultrafilter (A × B)) :
    (w : Filter (A × B)) ≤ ((marginals w).1 : Filter A) ×ˢ ((marginals w).2 : Filter B) :=
  le_prod_map_fst_snd

private lemma in_space {w : Ultrafilter (A × B)} {u : Ultrafilter A} {v : Ultrafilter B}
    (h : (w : Filter (A × B)) ≤ (u : Filter A) ×ˢ (v : Filter B)) (hl : Linked f u v) :
    w ∈ spectrum f := by
  change Linked f (marginals w).1 (marginals w).2
  rw [marg_eq h]
  exact hl

private lemma le_major {s : Set (A × B)} (h : Majorizes f s) : outer f ≤ 𝓟 s := by
  unfold outer
  exact iInf_le (fun R : {R : Set (A × B) // Majorizes f R} => 𝓟 R.val) ⟨s,h⟩

private lemma outer_le_inner (f : Funcoid A B) : outer f ≤ inner f := by
  refine Filter.le_iff_ultrafilter.mpr fun w hw => ?_
  have hl : Linked f (marginals w).1 (marginals w).2 := by
    intro X hx Y hy
    by_contra hn
    have hmaj : Majorizes f (X ×ˢ Y)ᶜ := by
      intro S T hc
      by_contra h
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr
        (show S ≠ ∅ from fun e => f.empty_left T (e ▸ hc))
      obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr
        (show T ≠ ∅ from fun e => f.empty_right S (e ▸ hc))
      apply hn
      have hsub : S ×ˢ T ⊆ X ×ˢ Y := by
        rintro ⟨i,j⟩ ⟨hi,hj⟩
        exact not_not.mp fun hn' => h ⟨i, hi, j, hj, hn'⟩
      exact right_mono (fun j hj => (hsub (show (a,j) ∈ S ×ˢ T from ⟨ha,hj⟩)).2)
        (left_mono (fun i hi => (hsub (show (i,b) ∈ S ×ˢ T from ⟨hi,hb⟩)).1) hc)
    have hc : (X ×ˢ Y)ᶜ ∈ w :=
      le_principal_iff.mp (hw.trans (le_major hmaj))
    exact Ultrafilter.compl_mem_iff_notMem.mp hc (joint_le w (prod_mem_prod hx hy))
  exact (joint_le w).trans (le_iSup_of_le ⟨marginals w, hl⟩ le_rfl)

private lemma rectangle (he : inner f = outer f) (w : spectrum f)
    {s : Set (A × B)} (hs : s ∈ w.val) :
    ∃ X Y, f.contact X Y ∧ X ×ˢ Y ⊆ s := by
  by_contra hn
  have hmaj : Majorizes f sᶜ := by
    intro X Y hc
    by_contra h
    apply hn
    refine ⟨X, Y, hc, ?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact not_not.mp fun h' => h ⟨a, ha, b, hb, h'⟩
  have hw : (w.val : Filter (A × B)) ≤ inner f :=
    (joint_le w.val).trans (le_iSup_of_le ⟨marginals w.val, w.property⟩ le_rfl)
  rw [he] at hw
  exact Ultrafilter.compl_mem_iff_notMem.mp
    (show sᶜ ∈ w.val from le_principal_iff.mp (hw.trans (le_major hmaj))) hs

private def patch (f : Funcoid A B) (s : Set (A × B)) : Set (spectrum f) :=
  {w | s ∈ w.val}

private lemma patch_clopen (f : Funcoid A B) (s : Set (A × B)) : IsClopen (patch f s) :=
  ⟨(ultrafilter_isClosed_basic s).preimage continuous_subtype_val,
   (ultrafilter_isOpen_basic s).preimage continuous_subtype_val⟩

private lemma marg_mem {w : Ultrafilter (A × B)} {X : Set A} {Y : Set B}
    (h : X ×ˢ Y ∈ w) :
    X ∈ ((marginals w).1 : Filter A) ∧ Y ∈ ((marginals w).2 : Filter B) := by
  change Prod.fst ⁻¹' X ∈ (w : Filter (A × B)) ∧ Prod.snd ⁻¹' Y ∈ (w : Filter (A × B))
  exact ⟨mem_of_superset h (fun _ hi => hi.1), mem_of_superset h (fun _ hi => hi.2)⟩

private lemma spectrum_closed (f : Funcoid A B) : IsClosed (spectrum f) := by
  rw [isClosed_iff_frequently]
  intro w hw X hx Y hy
  have hxy : X ×ˢ Y ∈ w := joint_le w (prod_mem_prod hx hy)
  obtain ⟨v, hv, hvxy⟩ := (hw.and_eventually
    ((ultrafilter_isOpen_basic _).eventually_mem hxy)).exists
  exact hv X (marg_mem hvxy).1 Y (marg_mem hvxy).2

private lemma patch_nonempty {X : Set A} {Y : Set B} (h : f.contact X Y) :
    (patch f (X ×ˢ Y)).Nonempty := by
  obtain ⟨u, hx, v, hy, hl⟩ := extend_contact h
  obtain ⟨w, hw⟩ := Ultrafilter.exists_le ((u : Filter A) ×ˢ (v : Filter B))
  exact ⟨⟨w, in_space hw hl⟩, hw (prod_mem_prod hx hy)⟩

/- Under equality every nonempty open set contains a nonempty open set
that is a union of whole fibers of the marginal map. -/
private lemma refine_open (he : inner f = outer f)
    {U : Set (spectrum f)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set (spectrum f), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ w ∈ V, ∀ v : spectrum f, marginals v.val = marginals w.val → v ∈ V := by
  obtain ⟨T, ht, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨w, hw⟩ := hne
  obtain ⟨_, ⟨s, rfl⟩, hs, hsub⟩ :=
    ultrafilterBasis_is_basis.exists_subset_of_mem_open (show w.val ∈ T from hw) ht
  obtain ⟨X,Y,hc,hxy⟩ := rectangle he w hs
  refine ⟨patch f (X ×ˢ Y), (patch_clopen _ _).isOpen, patch_nonempty hc, ?_, ?_⟩
  · intro v hv
    exact hsub (show s ∈ (v.val : Filter (A × B)) from mem_of_superset hv hxy)
  · intro p hp q eq
    have h : X ×ˢ Y ∈ (p.val : Filter (A × B)) := hp
    apply joint_le q.val
    rw [eq]
    exact prod_mem_prod (marg_mem h).1 (marg_mem h).2

private lemma small_oscillation (he : inner f = outer f)
    {g : spectrum f → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    Dense (interior {w : spectrum f | ∀ v : spectrum f,
      marginals v.val = marginals w.val → dist (g v) (g w) < ε}) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  have hb := (Metric.isOpen_ball (x := g x) (ε := ε / 2)).preimage hg
  obtain ⟨V,hv,⟨w,hw⟩,hs,hf⟩ := refine_open he (ho.inter hb)
    ⟨x,hx,Metric.mem_ball_self (half_pos hε)⟩
  refine ⟨w, (hs hw).1, mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (hv.mem_nhds hw) ?_)⟩
  intro p hp q hq
  have h₁ : dist (g q) (g x) < ε / 2 := (hs (hf p hp q hq)).2
  have h₂ : dist (g p) (g x) < ε / 2 := (hs hp).2
  linarith [dist_triangle_right (g q) (g p) (g x)]

private lemma generic (he : inner f = outer f)
    (g : ℕ → spectrum f → ℝ) (hg : ∀ n, Continuous (g n)) :
    Dense {w : spectrum f | Determined f g w} := by
  have : CompactSpace (spectrum f) := isCompact_iff_compactSpace.mp (spectrum_closed f).isCompact
  let V := fun i : ℕ × ℕ => interior {w : spectrum f | ∀ v : spectrum f,
    marginals v.val = marginals w.val → dist (g i.1 v) (g i.1 w) < 1 / ((i.2 : ℝ) + 1)}
  have hd : ∀ i, Dense (V i) := fun i => small_oscillation he (hg i.1) (by positivity)
  refine (dense_iInter_of_isOpen (f := V) (fun _ => isOpen_interior) hd).mono ?_
  intro w hw v h n
  by_contra hn
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
  exact (not_lt_of_ge hk.le) (interior_subset (mem_iInter.mp hw (n,k)) v h)

private def Decides (s : Set (A × B)) (w : spectrum f) : Prop :=
  ∀ v : spectrum f, marginals v.val = marginals w.val → (s ∈ v.val ↔ s ∈ w.val)

private lemma dense_decides
    (hd : ∀ g : ℕ → spectrum f → ℝ, (∀ n, Continuous (g n)) →
      Dense {w : spectrum f | Determined f g w}) (s : Set (A × B)) :
    Dense {w : spectrum f | Decides s w} := by
  classical
  let g := (patch f s).indicator (fun _ => (1 : ℝ))
  have hg : Continuous g := (patch_clopen f s).continuous_indicator continuous_const
  refine (hd (fun _ => g) (fun _ => hg)).mono ?_
  intro w hw v he
  have eq : g v = g w := hw v he 0
  change v ∈ patch f s ↔ w ∈ patch f s
  by_cases hv : v ∈ patch f s <;> by_cases hp : w ∈ patch f s <;>
    simp [g, hv, hp] at eq ⊢

private lemma product_mem {s : Set (A × B)} {w : spectrum f} (h : Decides s w)
    (hs : s ∈ w.val) :
    s ∈ ((marginals w.val).1 : Filter A) ×ˢ ((marginals w.val).2 : Filter B) := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro v hv
  exact (h ⟨v, in_space hv w.property⟩ (marg_eq hv)).mpr hs

private lemma equality_of_dense (hd : ∀ s : Set (A × B), Dense {w : spectrum f | Decides s w}) :
    inner f = outer f := by
  refine le_antisymm (le_iInf fun R => ?_) (outer_le_inner f)
  apply iSup_le
  rintro ⟨⟨u,v⟩,hl⟩
  rw [le_principal_iff, Filter.mem_iff_ultrafilter]
  intro p hp
  by_contra hn
  have hne : (patch f R.valᶜ).Nonempty :=
    ⟨⟨p, in_space hp hl⟩, Ultrafilter.compl_mem_iff_notMem.mpr hn⟩
  obtain ⟨w,hw,hs⟩ := (hd R.valᶜ).exists_mem_open (patch_clopen _ _).isOpen hne
  obtain ⟨X,hx,Y,hy,hxy⟩ := Filter.mem_prod_iff.mp (product_mem hw hs)
  obtain ⟨a,ha,b,hb,hab⟩ := R.property X Y (w.property X hx Y hy)
  exact hxy (show (a,b) ∈ X ×ˢ Y from ⟨ha,hb⟩) hab

private lemma unique_joint {w v : Ultrafilter (A × B)} (hp : HasPrincipalMarginal w)
    (he : marginals v = marginals w) : v = w := by
  have hw := joint_le w
  have hv := joint_le v
  rw [he] at hv
  rcases hp with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [ha, Ultrafilter.coe_pure, pure_prod, ← Ultrafilter.coe_map] at hv hw
    exact (Ultrafilter.eq_of_le hv).trans (Ultrafilter.eq_of_le hw).symm
  · rw [hb, Ultrafilter.coe_pure, prod_pure, ← Ultrafilter.coe_map] at hv hw
    exact (Ultrafilter.eq_of_le hv).trans (Ultrafilter.eq_of_le hw).symm

/- A single comparison distinguishes two possible couplings whenever both
marginals are free. In either monochromatic rectangle one side is finite. -/
private lemma comparison {i : A → ℕ} {j : B → ℕ} (hi : Function.Injective i)
    (hj : Function.Injective j) {w : spectrum f}
    (hw : Decides {p : A × B | i p.1 ≤ j p.2} w) : HasPrincipalMarginal w.val := by
  let s := {p : A × B | i p.1 ≤ j p.2}
  rcases w.val.mem_or_compl_mem s with h | h
  · obtain ⟨X,hx,Y,hy,hsub⟩ := Filter.mem_prod_iff.mp (product_mem hw h)
    obtain ⟨b,hb⟩ := Filter.nonempty_of_mem hy
    have hfin : X.Finite := ((Set.finite_Iic (j b)).preimage hi.injOn).subset
      (fun a ha => hsub (show (a,b) ∈ X ×ˢ Y from ⟨ha,hb⟩))
    obtain ⟨a,_,he⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hx
    exact .inl ⟨a,he⟩
  · have hc : Decides sᶜ w := by
      intro v he
      rw [Ultrafilter.compl_mem_iff_notMem, Ultrafilter.compl_mem_iff_notMem]
      exact not_congr (hw v he)
    obtain ⟨X,hx,Y,hy,hsub⟩ := Filter.mem_prod_iff.mp (product_mem hc h)
    obtain ⟨a,ha⟩ := Filter.nonempty_of_mem hx
    have hfin : Y.Finite := ((Set.finite_Iic (i a)).preimage hj.injOn).subset
      (fun b hb => (lt_of_not_ge (show ¬ i a ≤ j b from
        hsub (show (a,b) ∈ X ×ˢ Y from ⟨ha,hb⟩))).le)
    obtain ⟨b,_,he⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hy
    exact .inr ⟨b,he⟩

end ContactProof

open ContactProof

theorem OMA.solution : type_of% @OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones_c2.main := by
  intro A B f
  refine ⟨⟨generic, fun hd => equality_of_dense (dense_decides hd)⟩, ?_⟩
  intro hA hB
  constructor
  · intro he
    obtain ⟨i,hi⟩ := Countable.exists_injective_nat A
    obtain ⟨j,hj⟩ := Countable.exists_injective_nat B
    exact (dense_decides (generic he) {p : A × B | i p.1 ≤ j p.2}).mono
      (fun _ hw => comparison hi hj hw)
  · intro hd
    apply equality_of_dense
    intro s
    refine hd.mono ?_
    intro w hp v he
    rw [unique_joint hp he]

