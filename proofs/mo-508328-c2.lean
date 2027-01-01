import OMAStatements.S_mo_508328_c2

open Filter SimpleGraph
namespace OMA.S_mo_508328_c2
variable {V : Type} {G : SimpleGraph V}

lemma near_add {r s t : Ray G} {p q} (h : Near G r s p) (k : Near G s t q) :
    Near G r t (p+q) := by
  intro i
  obtain ⟨j,w,a⟩ := h i
  obtain ⟨l,u,b⟩ := k j
  exact ⟨l,w.append u, by rw [Walk.length_append]; exact Nat.add_le_add a b⟩

lemma equivD (G : SimpleGraph V) : Equivalence (DRel G) := by
  constructor
  · intro r
    have h : Near G r r 0 := fun i => ⟨i,.nil,le_rfl⟩
    exact ⟨0,h,h⟩
  · rintro r s ⟨p,h,k⟩
    exact ⟨p,k,h⟩
  · rintro r s t ⟨p,a,b⟩ ⟨q,c,d⟩
    exact ⟨_,near_add a c, Nat.add_comm q p ▸ near_add d b⟩

lemma traceOpen (U : Set (DFiber G)) (hu : U ⊆ Set.range (point G)) :
    BoundaryOpen G U ↔ ∃ W, (fiberTop G).IsOpen W ∧ U = W ∩ Set.range (point G) := by
  classical
  constructor
  · intro h
    refine ⟨U, ?_, (Set.inter_eq_self_of_subset_left hu).symm⟩
    intro r hr
    by_contra! hn
    choose s hs bad using hn
    have e := h r s hr (by
      intro f hf
      refine ⟨id,strictMono_id,fun N => ?_⟩
      filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk i hi
      exact hs _ i (hi.trans hk))
    obtain ⟨k,hk⟩ := e.exists
    exact bad k hk
  · rintro ⟨W,hW,rfl⟩ r s hr hs
    obtain ⟨N,hN⟩ := hW r hr.1
    by_contra hn
    have hf : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, point G (s (f k)) ∉ W ∩ Set.range (point G) :=
      extraction_of_frequently_atTop (not_eventually.mp hn)
    obtain ⟨f,hf,bad⟩ := hf
    obtain ⟨g,_,hg⟩ := hs f hf
    obtain ⟨k,hk⟩ := (hg N).exists
    exact bad _ ⟨hN _ hk,_,rfl⟩

lemma escapes (r : Ray G) {S : Set V} (h : S.Finite) :
    ∀ᶠ n in atTop, r.val n ∉ S := by
  obtain ⟨b,hb⟩ := (h.preimage r.property.1.injOn).bddAbove
  filter_upwards [eventually_gt_atTop b] with i hi using fun a => hi.not_ge (hb a)

lemma tailCode (r : Ray G) (c : Cut G) {N : ℕ}
    (h : ∀ i ≥ N, r.val i ∉ c.exc) : code G r c ↔ c.side (r.val N) := by
  have a : ∀ i ≥ N, c.side (r.val N) ↔ c.side (r.val i) := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact Iff.rfl
    | succ i hi ih => exact ih.trans (c.stable (r.property.2 i) (h i hi) (h _ (by omega)))
  constructor
  · intro e
    obtain ⟨i,hi,ei⟩ := ((eventually_ge_atTop N).and e).exists
    exact (a i hi).mpr ei
  · exact fun e => (eventually_ge_atTop N).mono fun i hi => (a i hi).mp e

variable [G.LocallyFinite]

lemma thick (S : Set V) (h : S.Finite) (p : ℕ) :
    ∃ T : Set V, T.Finite ∧ ∀ {x y : V} (w : G.Walk x y), w.length ≤ p → y ∈ S → x ∈ T := by
  induction p with
  | zero =>
    refine ⟨S,h,?_⟩
    intro x y w hw hy
    cases w with
    | nil => exact hy
    | cons => simp at hw
  | succ p ih =>
    obtain ⟨T,ht,k⟩ := ih
    refine ⟨T ∪ ⋃ v ∈ T, G.neighborSet v,
      ht.union (ht.biUnion fun v _ => Set.toFinite _),?_⟩
    intro x y w hw hy
    cases w with
    | nil => exact Or.inl (k .nil (Nat.zero_le _) hy)
    | cons a w =>
      rw [Walk.length_cons] at hw
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,k w (by omega) hy,a.symm⟩)

lemma transfer (c : Cut G) (p : ℕ) :
    ∃ T : Set V, T.Finite ∧ ∀ {x y : V} (w : G.Walk x y), w.length ≤ p → x ∉ T →
      (c.side x ↔ c.side y) := by
  obtain ⟨T,hT,k⟩ := thick (G := G) _ c.exc.finite_toSet p
  refine ⟨T,hT,?_⟩
  intro x y w hw hx
  have aux : ∀ {z} (u : G.Walk x z), u.length ≤ p → z ∉ c.exc :=
    fun u hu hz => hx (k u hu hz)
  clear hx k
  induction w generalizing p with
  | nil => exact Iff.rfl
  | cons a w ih =>
    rw [Walk.length_cons] at hw
    refine (c.stable a (aux .nil (Nat.zero_le _)) (aux (.cons a .nil) ?_)).trans
      (ih (p := w.length) le_rfl ?_)
    · simp; omega
    · intro z u hu
      exact aux (.cons a u) (by rw [Walk.length_cons]; omega)

lemma nearCode {r s : Ray G} {p} (h : Near G r s p) (c : Cut G) :
    code G s c → code G r c := by
  intro hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  obtain ⟨T,ht,k⟩ := thick (G := G) _ ((Set.finite_Iio N).image s.val) p
  obtain ⟨A,ha,l⟩ := transfer c p
  unfold code
  filter_upwards [escapes r ht, escapes r ha] with i hi hj
  obtain ⟨j,w,hw⟩ := h i
  exact (l w hw hj).mpr (hN j (le_of_not_gt fun e => hi (k w hw ⟨j,e,rfl⟩)))


omit [G.LocallyFinite] in
lemma connectedRay (r : Ray G) (i : ℕ) : G.Reachable (r.val 0) (r.val i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact ih.trans (r.property.2 i).reachable

omit [G.LocallyFinite] in
lemma radial {a x y : V} (h : G.Adj x y) :
    G.dist a y ≤ G.dist a x + 1 := by
  simpa only [G.dist_eq_one_iff_adj.mpr h] using h.reachable.dist_triangle_right a

omit [G.LocallyFinite] in
lemma advance {x z : V} (h : G.Reachable x z) (ne : x ≠ z) :
    ∃ y ∈ G.neighborSet x, G.dist x z = 1 + G.dist y z := by
  obtain ⟨w,hw⟩ := h.exists_walk_length_eq_dist
  cases w with
  | nil => exact (ne rfl).elim
  | @cons x y z e w =>
    refine ⟨y,e,?_⟩
    have t := e.reachable.dist_triangle_left z
    rw [G.dist_eq_one_iff_adj.mpr e] at t
    rw [Walk.length_cons] at hw
    have l := G.dist_le w
    omega

omit [G.LocallyFinite] in
lemma beyond (c : Cut G) (a : V) :
    ∃ N : ℕ, ∀ x, N ≤ G.dist a x → x ∉ c.exc := by
  obtain ⟨b,hb⟩ := (c.exc.finite_toSet.image (G.dist a)).bddAbove
  exact ⟨b+1,fun x h hx => (Nat.not_succ_le_self b) (h.trans (hb ⟨x,hx,rfl⟩))⟩

omit [G.LocallyFinite] in
lemma alongShortest (c : Cut G) (a : V) {N : ℕ}
    (h : ∀ x, N ≤ G.dist a x → x ∉ c.exc)
    {x z : V} (w : G.Walk x z) (hx : N ≤ G.dist a x)
    (eq : G.dist a z = G.dist a x + w.length) : c.side x ↔ c.side z := by
  induction w with
  | nil => exact Iff.rfl
  | @cons x y z e w ih =>
    rw [Walk.length_cons] at eq
    have l := w.reachable.dist_triangle_right a
    have b := G.dist_le w
    have d := radial (a := a) e
    have hy : N ≤ G.dist a y := by omega
    exact (c.stable e (h x hx) (h y hy)).trans (ih hy (by omega))

omit [G.LocallyFinite] in
lemma buildGeo (a : V) (P : ℕ → V → Prop) (start : P 0 a)
    (step : ∀ n x, P n x → ∃ y, G.Adj x y ∧ P (n+1) y)
    (dist : ∀ n x, P n x → G.dist a x = n) :
    ∃ s : Geo G, s.val.val 0 = a ∧ ∀ n, P n (s.val.val n) := by
  let next (n : ℕ) (x : {x // P n x}) : {y // P (n+1) y} :=
    ⟨(step n x.val x.property).choose,(step n x.val x.property).choose_spec.2⟩
  let f : ∀ n, {x // P n x} := Nat.rec ⟨a,start⟩ next
  have d (n) := dist n (f n).val (f n).property
  have inj : Function.Injective (fun n => (f n).val) := by
    intro i j hij
    exact (d i).symm.trans ((congrArg (G.dist a) hij).trans (d j))
  exact ⟨⟨⟨fun n => (f n).val, inj, fun n =>
    (step n (f n).val (f n).property).choose_spec.1⟩,d⟩,rfl,fun n => (f n).property⟩

/- 沿趋向给定端的顶点取最短路。局部有限性保证每一步有一个邻点
在同一超滤子下仍可延伸为最短路。-/
lemma represent (r : Ray G) (a : V) (ha : G.Reachable a (r.val 0)) :
    ∃ s : Geo G, s.val.val 0 = a ∧ toEnd G s.val = toEnd G r := by
  let P (n : ℕ) (x : V) := G.Reachable a x ∧ G.dist a x = n ∧
    ∀ᶠ k in hyperfilter ℕ, G.dist a (r.val k) = n + G.dist x (r.val k)
  have ini : P 0 a := ⟨.refl _,G.dist_self,Eventually.of_forall fun k => by simp⟩
  have step : ∀ n x, P n x → ∃ y, G.Adj x y ∧ P (n+1) y := by
    rintro n x ⟨ax,dx,hx⟩
    have ev : ∀ᶠ k in hyperfilter ℕ, ∃ y ∈ G.neighborSet x,
        G.dist x (r.val k) = 1 + G.dist y (r.val k) := by
      filter_upwards [(escapes r (Set.finite_singleton x)).filter_mono Nat.hyperfilter_le_atTop]
        with k hk
      exact advance (ax.symm.trans (ha.trans (connectedRay r k))) (fun e => hk e.symm)
    obtain ⟨y,e,hy⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.toFinite (G.neighborSet x))).mp ev
    change G.Adj x y at e
    have ay := ax.trans e.reachable
    refine ⟨y,e,ay,?_,?_⟩
    · obtain ⟨k,hk,he⟩ := (hx.and hy).exists
      have t := ay.dist_triangle_left (r.val k)
      have b := radial (a := a) e
      omega
    · filter_upwards [hx,hy] with k hk he
      omega
  obtain ⟨s,hs,hp⟩ := buildGeo a P ini step (fun _ _ h => h.2.1)
  refine ⟨s,hs,Subtype.ext ?_⟩
  funext c
  apply propext
  obtain ⟨N,hN⟩ := beyond c a
  obtain ⟨M,hM⟩ := eventually_atTop.mp (escapes r c.exc.finite_toSet)
  change code G s.val c ↔ code G r c
  rw [tailCode s.val c (N := N) (fun i hi => hN _ (by rw [(hp i).2.1]; exact hi))]
  obtain ⟨k,hk,ke⟩ := (((eventually_ge_atTop M).filter_mono
    Nat.hyperfilter_le_atTop).and (hp N).2.2).exists
  rw [tailCode r c (N := k) (fun i hi => hM i (hk.trans hi))]
  obtain ⟨w,hw⟩ := ((hp N).1.symm.trans
    (ha.trans (connectedRay r k))).exists_walk_length_eq_dist
  exact alongShortest c a hN w (hp N).2.1.ge (by rw [hw,(hp N).2.1,ke])

omit [G.LocallyFinite] in
lemma cutPrefix (r : Geo G) (c : Cut G) :
    ∃ N, ∀ s : Geo G, (∀ i ≤ N, s.val.val i = r.val.val i) →
      (code G s.val c ↔ code G r.val c) := by
  obtain ⟨N,hN⟩ := beyond c (r.val.val 0)
  refine ⟨N,?_⟩
  intro s e
  have h (t : Geo G) (ht : t.val.val 0 = r.val.val 0) :
      code G t.val c ↔ c.side (t.val.val N) := by
    apply tailCode
    intro i hi
    apply hN
    rw [← ht,t.property]
    exact hi
  rw [h s (e 0 (Nat.zero_le _)),h r rfl,e N le_rfl]

/- 固定起点的测地射线族的紧性，以超滤子的形式使用。-/
lemma limitGeo {I : Type} (u : Ultrafilter I) (a : V) (s : I → Geo G)
    (ha : ∀ i, (s i).val.val 0 = a) :
    ∃ r : Geo G, ∀ N : ℕ, ∀ᶠ i in u, ∀ n ≤ N, (s i).val.val n = r.val.val n := by
  let P (n : ℕ) (x : V) := ∀ᶠ i in u, (s i).val.val n = x
  have step : ∀ n x, P n x → ∃ y, G.Adj x y ∧ P (n+1) y := by
    intro n x hx
    have h : ∀ᶠ i in u, ∃ y ∈ G.neighborSet x, (s i).val.val (n+1) = y := by
      filter_upwards [hx] with i hi
      exact ⟨_,hi ▸ (s i).val.property.2 n,rfl⟩
    exact (Ultrafilter.eventually_exists_mem_iff (Set.toFinite (G.neighborSet x))).mp h
  have d : ∀ n x, P n x → G.dist a x = n := by
    intro n x hx
    obtain ⟨i,hi⟩ := hx.exists
    rw [← hi,← ha i,(s i).property]
  obtain ⟨r,_,hr⟩ := buildGeo a P (Eventually.of_forall ha) step d
  refine ⟨r,fun N => ?_⟩
  exact (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => hr n

omit [G.LocallyFinite] in
def compCut (G : SimpleGraph V) (a : V) : Cut G where
  side := G.Reachable a
  exc := ∅
  stable := fun e _ _ => ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩

lemma fromRoot (a : V) (x : Ends G) (hx : x.val (compCut G a)) :
    ∃ s : Geo G, s.val.val 0 = a ∧ toEnd G s.val = x := by
  rcases x with ⟨_,r,rfl⟩
  change ∀ᶠ i in atTop, G.Reachable a (r.val i) at hx
  obtain ⟨i,hi⟩ := hx.exists
  exact represent r a (hi.trans (connectedRay r i).symm)

lemma quotientEnds (q : DFiber G → Ends G) (hq : ∀ r, q (project G r) = toEnd G r) :
    @Topology.IsQuotientMap _ _ (fiberTop G) (endTop G) q := by
  classical
  let _ := endTop G
  refine ⟨⟨TopologicalSpace.ext ?_⟩,?_⟩
  · funext U
    apply propext
    change (endTop G).IsOpen U ↔ (fiberTop G).IsOpen (q ⁻¹' U)
    have qp (s : Geo G) : q (point G s) = toEnd G s.val := hq _
    constructor
    · intro ho r hr
      change q (point G r) ∈ U at hr
      rw [qp] at hr
      obtain ⟨F,hF⟩ := ho _ hr
      choose N hN using cutPrefix r
      refine ⟨F.sup N,?_⟩
      intro s hs
      change q (point G s) ∈ U
      rw [qp]
      exact hF _ (fun c hc => hN c s (fun i hi =>
        hs i (hi.trans (Finset.le_sup (f := N) hc))))
    · intro ho x hx
      rcases x with ⟨_,r,rfl⟩
      let a := r.val 0
      have hc : code G r (compCut G a) := Eventually.of_forall (connectedRay r)
      by_contra! bad
      have witnesses (F : Finset (Cut G)) : ∃ s : Geo G, s.val.val 0 = a ∧
          toEnd G s.val ∉ U ∧ ∀ c ∈ F, code G s.val c ↔ code G r c := by
        obtain ⟨y,hy,hn⟩ := bad (insert (compCut G a) F)
        obtain ⟨s,hs,rfl⟩ := fromRoot a y ((hy _ (Finset.mem_insert_self ..)).mpr hc)
        exact ⟨s,hs,hn,fun c h => hy c (Finset.mem_insert_of_mem h)⟩
      choose s hs hn he using witnesses
      let u := Ultrafilter.of (atTop : Filter (Finset (Cut G)))
      obtain ⟨t,ht⟩ := limitGeo u a s hs
      have eq : toEnd G t.val = toEnd G r := by
        apply Subtype.ext
        funext c
        apply propext
        obtain ⟨N,hN⟩ := cutPrefix t c
        have ev : ∀ᶠ F : Finset (Cut G) in u, c ∈ F :=
          ((eventually_ge_atTop ({c} : Finset (Cut G))).mono
            (fun F h => h (Finset.mem_singleton_self c))).filter_mono (Ultrafilter.of_le _)
        obtain ⟨F,hF,hcF⟩ := ((ht N).and ev).exists
        exact (hN (s F) hF).symm.trans (he F c hcF)
      have hmem : q (point G t) ∈ U := by rw [qp,eq]; exact hx
      obtain ⟨N,hN⟩ := ho t hmem
      obtain ⟨F,hF⟩ := (ht N).exists
      have hm : q (point G (s F)) ∈ U := hN (s F) hF
      rw [qp] at hm
      exact hn F hm
  · rintro ⟨_,r,rfl⟩
    exact ⟨project G r,hq r⟩

lemma endProjection (G : SimpleGraph V) [G.LocallyFinite] :
    ∃ q : DFiber G → Ends G, (∀ r, q (project G r) = toEnd G r) ∧
      @Topology.IsQuotientMap _ _ (fiberTop G) (endTop G) q := by
  have h : ∀ r s, DRel G r s → toEnd G r = toEnd G s := by
    rintro r s ⟨p,a,b⟩
    apply Subtype.ext
    funext c
    exact propext ⟨nearCode b c, nearCode a c⟩
  exact ⟨Quot.lift (toEnd G) h, fun _ => rfl, quotientEnds _ (fun _ => rfl)⟩

end OMA.S_mo_508328_c2

namespace OMA.S_mo_508328_c2
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)

lemma mapNear {r s : Ray G} {p} (h : Near G r s p) :
    Near H (rayMap e r) (rayMap e s) p := by
  intro n
  obtain ⟨m,w,hw⟩ := h n
  exact ⟨m,w.map e.toHom,(Walk.length_map e.toHom w).le.trans hw⟩

def mapFiber : DFiber G → DFiber H :=
  Quot.lift (fun r => project H (rayMap e r)) (by
    rintro r s ⟨p,h,k⟩
    exact Quot.sound (r := DRel H) ⟨p,mapNear e h,mapNear e k⟩)

lemma mapInv : Function.LeftInverse (mapFiber e.symm) (mapFiber e) := by
  intro x
  induction x using Quot.inductionOn with
  | _ r =>
    change project G (rayMap e.symm (rayMap e r)) = project G r
    apply congrArg (project G)
    exact Subtype.ext (funext fun n => e.symm_apply_apply _)

lemma mapDist {x y : V} (h : G.Reachable x y) : H.dist (e x) (e y) ≤ G.dist x y := by
  obtain ⟨w,hw⟩ := h.exists_walk_length_eq_dist
  exact (H.dist_le (w.map e.toHom)).trans (by rw [Walk.length_map,hw])

def mapGeo (r : Geo G) : Geo H :=
  ⟨rayMap e r.val,by
    intro n
    change H.dist (e (r.val.val 0)) (e (r.val.val n)) = n
    have h := mapDist e (connectedRay r.val n)
    have k := mapDist e.symm (connectedRay (rayMap e r.val) n)
    change G.dist (e.symm (e (r.val.val 0))) (e.symm (e (r.val.val n))) ≤
      H.dist (e (r.val.val 0)) (e (r.val.val n)) at k
    rw [e.symm_apply_apply,e.symm_apply_apply] at k
    exact (le_antisymm h k).trans (r.property n)⟩

lemma contMap : Continuous (mapFiber e) := by
  apply continuous_def.mpr
  intro U h r hr
  obtain ⟨N,hN⟩ := h (mapGeo e r) hr
  exact ⟨N,fun s hs => hN (mapGeo e s) (fun i hi => congrArg e (hs i hi))⟩

def inducedHomeo : DFiber G ≃ₜ DFiber H :=
  ⟨⟨mapFiber e,mapFiber e.symm,mapInv e,mapInv e.symm⟩,contMap e,contMap e.symm⟩

end OMA.S_mo_508328_c2

open OMA.S_mo_508328_c2

theorem OMA.solution : type_of% @OMA.S_mo_508328_c2.main := by
  intro V G
  exact ⟨equivD G, traceOpen, fun _ => endProjection G,
    fun _ _ e => ⟨inducedHomeo e,fun _ => rfl⟩⟩
