import OMAStatements.S_mo_508328_c2

namespace OMA.S_mo_508328_c2
open Filter
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

lemma near_add {r s t : Ray G} {p q} (h : Near G r s p) (k : Near G s t q) :
    Near G r t (p+q) := fun i =>
  let ⟨j,w,a⟩ := h i
  let ⟨l,u,b⟩ := k j
  ⟨l,w.append u,(w.length_append u).trans_le (add_le_add a b)⟩

lemma escapes (r : Ray G) {S : Set V} (h : S.Finite) : ∀ᶠ n in atTop, r.val n ∉ S :=
  Nat.cofinite_eq_atTop ▸ (h.preimage r.property.1.injOn).eventually_cofinite_notMem

lemma connectedRay (r : Ray G) (i : ℕ) : G.Reachable (r.val 0) (r.val i) :=
  i.rec (.refl _) fun i h => h.trans (r.property.2 i).reachable

lemma stay (c : Cut G) (f : ℕ → V) {N M} (h : N ≤ M) (ha : ∀ i < M, G.Adj (f i) (f (i+1)))
    (he : ∀ i, N ≤ i → i ≤ M → f i ∉ c.exc) : c.side (f N) ↔ c.side (f M) := by
  induction M,h using Nat.le_induction with
  | base => rfl
  | succ M h ih =>
    exact (ih (fun i _ => ha i (by omega)) fun i h _ => he i h (by omega)).trans
      (c.stable (ha M (by omega)) (he M h (by omega)) (he _ (by omega) le_rfl))

lemma tailCode (r : Ray G) (c : Cut G) {N : ℕ} (h : ∀ i ≥ N, r.val i ∉ c.exc) :
    code G r c ↔ c.side (r.val N) :=
  (eventually_congr ((eventually_ge_atTop N).mono fun _ hi =>
    (stay c r.val hi (fun j _ => r.property.2 j) fun j hj _ => h j hj).symm)).trans eventually_const

lemma geoCode (c : Cut G) (a : V) : ∃ N, (∀ x, N ≤ G.dist a x → x ∉ c.exc) ∧
    ∀ t : Geo G, t.val.val 0 = a → (code G t.val c ↔ c.side (t.val.val N)) := by
  have h x (hx : c.exc.sup (G.dist a) < G.dist a x) : x ∉ c.exc :=
    fun m => hx.not_ge (Finset.le_sup m)
  exact ⟨_,h,fun t ht => tailCode _ _ fun i hi => h _ (hi.trans_eq (ht ▸ t.property i).symm)⟩

variable (e : G ≃g H)

lemma mapNear {r s : Ray G} {p} (h : Near G r s p) : Near H (rayMap e r) (rayMap e s) p :=
  fun n =>
  let ⟨m,w,hw⟩ := h n
  ⟨m,w.map e.toHom,(w.length_map _).trans_le hw⟩

def mapFiber : DFiber G → DFiber H :=
  Quot.map (rayMap e) fun _ _ ⟨p,h,k⟩ => ⟨p,mapNear e h,mapNear e k⟩

lemma mapInv : Function.LeftInverse (mapFiber e.symm) (mapFiber e) := by
  rintro ⟨r⟩
  exact congrArg (project G) (Subtype.ext (funext fun _ => e.symm_apply_apply _))

lemma mapDist {x y : V} (h : G.Reachable x y) : H.dist (e x) (e y) ≤ G.dist x y :=
  let ⟨w,hw⟩ := h.exists_walk_length_eq_dist
  (H.dist_le (w.map e.toHom)).trans_eq ((w.length_map _).trans hw)

def mapGeo (r : Geo G) : Geo H :=
  ⟨rayMap e r.val,fun n => ((mapDist e (connectedRay r.val n)).trans_eq (r.property n)).antisymm
    ((r.property n).symm.trans_le (by
      simpa using mapDist e.symm ((connectedRay r.val n).map e.toHom)))⟩

lemma contMap : Continuous (mapFiber e) :=
  continuous_def.mpr fun _ h r hr =>
    let ⟨N,hN⟩ := h (mapGeo e r) hr
    ⟨N,fun s hs => hN (mapGeo e s) fun i hi => congrArg e (hs i hi)⟩

variable [G.LocallyFinite]

lemma thick (S : Set V) (h : S.Finite) (p : ℕ) :
    {x | ∃ y ∈ S, ∃ w : G.Walk x y, w.length ≤ p}.Finite := by
  induction p with
  | zero => exact h.subset fun x ⟨y,hy,w,hw⟩ => by cases w <;> simp_all
  | succ p ih =>
    refine (h.union (ih.biUnion fun v _ => (G.neighborSet v).toFinite)).subset
      fun x ⟨y,hy,w,hw⟩ => ?_
    cases w with
    | nil => exact .inl hy
    | cons a w => exact .inr (Set.mem_biUnion ⟨y,hy,w,by simpa using hw⟩ a.symm)

lemma nearCode {r s : Ray G} {p} (h : Near G r s p) (c : Cut G) (hs : code G s c) :
    code G r c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [escapes r (thick (G := G) _ ((Set.finite_Iio N).image s.val) p),
    escapes r (thick (G := G) _ c.exc.finite_toSet p)] with i hi hj
  obtain ⟨j,w,hw⟩ := h i
  have := stay c w.getVert w.length.zero_le (fun _ => w.adj_getVert_succ)
    fun k _ _ hk => hj ⟨_,hk,w.take k,(w.take_length k).trans_le (inf_le_of_right_le hw)⟩
  simp at this
  exact this.2 (hN j (le_of_not_gt fun e => hi ⟨_,⟨j,e,rfl⟩,w,hw⟩))

lemma limitGeo {I : Type} (u : Ultrafilter I) (a : V) (f : I → ℕ → V) (h0 : ∀ i, f i 0 = a)
    (h : ∀ n, ∀ᶠ i in u, G.Adj (f i n) (f i (n+1)) ∧ G.dist a (f i n) = n) :
    ∃ r : Geo G, r.val.val 0 = a ∧ ∀ N, ∀ᶠ i in u, ∀ n ≤ N, f i n = r.val.val n := by
  have g n : ∃ v, ∀ᶠ i in u, f i n = v := by
    induction n with
    | zero => exact ⟨a,.of_forall h0⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      have m : ∀ᶠ i in u, ∃ x ∈ G.neighborSet v, f i (n+1) = x :=
        (hv.and (h n)).mono fun i hi => ⟨_,hi.1 ▸ hi.2.1,rfl⟩
      exact ((Ultrafilter.eventually_exists_mem_iff (G.neighborSet v).toFinite).mp m).imp
        fun _ => And.right
  choose v hv using g
  have d n : G.dist a (v n) = n := by
    obtain ⟨i,hi,hj⟩ := ((hv n).and (h n)).exists
    exact hi ▸ hj.2
  have z : v 0 = a := by
    obtain ⟨i,hi⟩ := (hv 0).exists
    exact hi.symm.trans (h0 i)
  refine ⟨⟨⟨v,fun i j e => by rw [← d i,e,d j],fun n => ?_⟩,fun n => z.symm ▸ d n⟩,z,
    fun N => (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => hv n⟩
  obtain ⟨i,hi,hj,hk⟩ := ((hv n).and ((hv (n+1)).and (h n))).exists
  exact hi ▸ hj ▸ hk.1

lemma represent (r : Ray G) (a : V) (ha : G.Reachable a (r.val 0)) :
    ∃ s : Geo G, s.val.val 0 = a ∧ code G s.val = code G r := by
  choose w hw using fun k => (ha.trans (connectedRay r k)).exists_walk_length_eq_dist
  have long n : ∀ᶠ k in hyperfilter ℕ, n < (w k).length :=
    ((escapes r (thick (G := G) _ (Set.finite_singleton a) n)).filter_mono
      Nat.hyperfilter_le_atTop).mono fun k hk => not_le.mp fun h =>
        hk ⟨a,rfl,(w k).reverse,by simpa⟩
  have d k n (hn : n ≤ (w k).length) : G.dist a ((w k).getVert n) = n := by
    have h1 := G.dist_le ((w k).take n)
    have h2 := ((w k).take n).reachable.dist_triangle_left (r.val k)
    have h3 := G.dist_le ((w k).drop n)
    simp at h1 h3
    have := hw k
    omega
  obtain ⟨s,hs,hp⟩ := limitGeo (hyperfilter ℕ) a (fun k => (w k).getVert)
    (fun k => (w k).getVert_zero) fun n =>
    (long n).mono fun k h => ⟨(w k).adj_getVert_succ h,d k n h.le⟩
  refine ⟨s,hs,funext fun c => propext ?_⟩
  obtain ⟨N,hN,h⟩ := geoCode (G := G) c a
  obtain ⟨M,hM⟩ := eventually_atTop.mp (escapes r c.exc.finite_toSet)
  obtain ⟨k,⟨hk,hl⟩,e⟩ := ((((eventually_ge_atTop M).filter_mono
    Nat.hyperfilter_le_atTop).and (long N)).and (hp N)).exists
  refine (h s hs).trans (.trans ?_ (tailCode r c fun i hi => hM i (hk.trans hi)).symm)
  rw [← e N le_rfl]
  simpa using stay c (w k).getVert hl.le (fun _ => (w k).adj_getVert_succ)
    fun i hi h => hN _ ((d k i h).symm ▸ hi)

end OMA.S_mo_508328_c2

open Filter OMA.S_mo_508328_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_508328_c2.main := by
  intro V G
  refine ⟨⟨fun _ => ⟨0,fun i => ⟨i,.nil,le_rfl⟩,fun i => ⟨i,.nil,le_rfl⟩⟩,
      fun ⟨p,h,k⟩ => ⟨p,k,h⟩,
      fun ⟨p,a,b⟩ ⟨q,c,d⟩ => ⟨_,near_add a c,Nat.add_comm q p ▸ near_add d b⟩⟩,
    fun U hu => ⟨fun h => ⟨U,fun r hr => ?_,(Set.inter_eq_self_of_subset_left hu).symm⟩,?_⟩,
    fun _ => ⟨Quot.lift (toEnd G) fun _ _ ⟨_,a,b⟩ =>
      Subtype.ext (funext fun c => propext ⟨nearCode b c,nearCode a c⟩),fun _ => rfl,?_⟩,
    fun _ _ e => ⟨⟨⟨mapFiber e,mapFiber e.symm,mapInv e,mapInv e.symm⟩,contMap e,contMap e.symm⟩,
      fun _ => rfl⟩⟩
  · by_contra! hn
    choose s hs bad using hn
    obtain ⟨k,hk⟩ := (h r s hr fun f hf => ⟨id,strictMono_id,fun N =>
      (hf.tendsto_atTop.eventually_ge_atTop N).mono fun _ hk i hi => hs _ i (hi.trans hk)⟩).exists
    exact bad k hk
  · rintro ⟨W,hW,rfl⟩ r s hr hs
    obtain ⟨N,hN⟩ := hW r hr.1
    by_contra hn
    obtain ⟨f,hf,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    obtain ⟨g,_,hg⟩ := hs f hf
    obtain ⟨k,hk⟩ := (hg N).exists
    exact bad _ ⟨hN _ hk,_,rfl⟩
  · let _ := endTop G
    refine ⟨.of_isOpen_preimage_iff_isOpen fun U => ⟨fun ho x hx => ?_,fun ho r hr => ?_⟩,
      fun ⟨_,r,rfl⟩ => ⟨project G r,rfl⟩⟩
    · obtain ⟨_,r,rfl⟩ := x
      classical
      by_contra! bad
      let k : Cut G := ⟨G.Reachable (r.val 0),∅,fun e _ _ =>
        ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩⟩
      have wit (F : Finset (Cut G)) : ∃ s : Geo G, s.val.val 0 = r.val 0 ∧ toEnd G s.val ∉ U ∧
          ∀ c ∈ F, code G s.val c ↔ code G r c := by
        obtain ⟨⟨_,t,rfl⟩,hy,hn⟩ := bad (insert k F)
        obtain ⟨i,hi⟩ := ((hy k (F.mem_insert_self k)).mpr (.of_forall (connectedRay r))).exists
        obtain ⟨s,hs,e⟩ := represent t _ (hi.trans (connectedRay t i).symm)
        exact ⟨s,hs,(Subtype.ext e : toEnd G _ = toEnd G _) ▸ hn,
          fun c h => e ▸ hy c (Finset.mem_insert_of_mem h)⟩
      choose s hs hn he using wit
      let u := Ultrafilter.of (atTop : Filter (Finset (Cut G)))
      obtain ⟨t,ht0,ht⟩ := limitGeo u _ (fun F => (s F).val.val) hs
        fun n => .of_forall fun F => ⟨(s F).val.property.2 n,hs F ▸ (s F).property n⟩
      have eq : toEnd G t.val = toEnd G r := by
        refine Subtype.ext (funext fun c => propext ?_)
        obtain ⟨N,_,h⟩ := geoCode (G := G) c (r.val 0)
        obtain ⟨F,hF,hc⟩ := ((ht N).and ((eventually_ge_atTop {c}).filter_mono
          (Ultrafilter.of_le _))).exists
        exact (h t ht0).trans (hF N le_rfl ▸ (h (s F) (hs F)).symm.trans
          (he F c (hc (Finset.mem_singleton_self c))))
      obtain ⟨N,hN⟩ := ho t (show toEnd G _ ∈ U from eq ▸ hx)
      obtain ⟨F,hF⟩ := (ht N).exists
      exact hn F (hN (s F) hF)
    · obtain ⟨F,hF⟩ := ho _ hr
      choose N _ h using fun c => geoCode (G := G) c (r.val.val 0)
      exact ⟨F.sup N,fun s hs => hF _ fun c hc =>
        (h c s (hs 0 (Nat.zero_le _))).trans (hs (N c) (Finset.le_sup hc) ▸ (h c r rfl).symm)⟩
