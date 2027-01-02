import OMAStatements.S_mo_346048_c2

open OMA.S_mo_346048_c2 IsLocalRing Submodule

namespace Reconstruction

section FiniteModules

variable {R S M N : Type} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

private theorem chain_below [PreValuationRing R]
    (x : M) {U V : Submodule R M} (hU : U ≤ R ∙ x) (hV : V ≤ R ∙ x) :
    U ≤ V ∨ V ≤ U := by
  by_contra! h
  obtain ⟨u, hu, hu'⟩ := SetLike.not_le_iff_exists.mp h.1
  obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.mp h.2
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp (hU hu)
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp (hV hv)
  rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact hv' (by rw [mul_comm, mul_smul]; exact U.smul_mem c hu)
  · exact hu' (by rw [mul_comm, mul_smul]; exact V.smul_mem c hv)

private theorem map_point [PreValuationRing R] [Finite N]
    (e : Submodule R M ≃o Submodule S N) (x : M) :
    ∃ y : N, e (R ∙ x) = S ∙ y := by
  let U := e (R ∙ x)
  obtain ⟨y, hy, hmax⟩ := (Set.toFinite (U : Set N)).exists_maximalFor
    (fun z => S ∙ z) _ ⟨0, U.zero_mem⟩
  refine ⟨y, le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr hy)⟩
  intro z hz
  rw [← span_singleton_le_iff_mem]
  have le (w : N) (hw : w ∈ U) : e.symm (S ∙ w) ≤ R ∙ x :=
    e.symm_apply_le.mpr ((span_singleton_le_iff_mem _ _).mpr hw)
  rcases chain_below x (le z hz) (le y hy) with h | h
  · exact e.symm.le_iff_le.mp h
  · exact hmax hz (e.symm.le_iff_le.mp h)

private def diagrams (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ι : Type) :=
  Set.range fun v : ι → M => fun i (J : Set ι) => v i ∈ span R (v '' J)

private theorem transport [PreValuationRing R] [Finite N]
    (e : Submodule R M ≃o Submodule S N) (ι : Type) :
    diagrams R M ι ⊆ diagrams S N ι := by
  rintro _ ⟨v, rfl⟩
  choose w hw using fun i => map_point e (v i)
  refine ⟨w, ?_⟩
  funext i J
  apply propext
  change w i ∈ span S (w '' J) ↔ v i ∈ span R (v '' J)
  rw [← span_singleton_le_iff_mem, ← span_singleton_le_iff_mem (v i),
    Set.image_eq_range, Set.image_eq_range v, span_range_eq_iSup, span_range_eq_iSup,
    ← e.le_iff_le, e.map_iSup]
  simp only [hw]

/- 取遍第一个有限模的所有向量作为一组。实现同一张表的向量组
   把每个子模送到相应向量的张成空间，并反射包含关系。 -/
private theorem embed (h : diagrams R M M ⊆ diagrams S N M) :
    Nonempty (Submodule R M ↪o Submodule S N) := by
  obtain ⟨w, hw⟩ := h (Set.mem_range_self (f := fun v : M → M =>
    fun i (J : Set M) => v i ∈ span R (v '' J)) id)
  have key (x : M) (U : Submodule R M) : w x ∈ span S (w '' (U : Set M)) ↔ x ∈ U := by
    have hx := congrFun (congrFun hw x) (U : Set M)
    simpa only [id_eq, Set.image_id', span_eq] using Iff.of_eq hx
  refine ⟨OrderEmbedding.ofMapLEIff (fun U => span S (w '' (U : Set M))) ?_⟩
  intro U V
  exact ⟨fun hUV x hx => (key x V).mp (hUV ((key x U).mpr hx)),
    fun hUV => span_mono (Set.image_mono hUV)⟩

private theorem reindex {k : ℕ} (e : M ≃ Fin k)
    (h : diagrams R M (Fin k) ⊆ diagrams S N (Fin k)) :
    diagrams R M M ⊆ diagrams S N M := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := h (Set.mem_range_self (f := fun u : Fin k → M =>
    fun i (J : Set (Fin k)) => u i ∈ span R (u '' J)) (v ∘ e.symm))
  refine ⟨w ∘ e, ?_⟩
  funext i J
  have hx := congrFun (congrFun hw (e i)) (e '' J)
  simpa [Set.image_image, Function.comp_def] using hx

private theorem finite_classification [PreValuationRing R] [PreValuationRing S]
    [Finite M] [Finite N] {k : ℕ} (hm : Nat.card M = k) (hn : Nat.card N = k) :
    Nonempty (Submodule R M ≃o Submodule S N) ↔
      diagrams R M (Fin k) = diagrams S N (Fin k) := by
  constructor
  · rintro ⟨e⟩
    exact Set.Subset.antisymm (transport e _) (transport e.symm _)
  · intro h
    obtain ⟨f⟩ := embed (reindex (Finite.equivFinOfCardEq hm) h.le)
    obtain ⟨g⟩ := embed (reindex (Finite.equivFinOfCardEq hn) h.ge)
    have hc := le_antisymm (Nat.card_le_card_of_injective f f.injective)
      (Nat.card_le_card_of_injective g g.injective)
    exact ⟨OrderIso.ofSurjective f ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, hc⟩).surjective⟩

end FiniteModules

section Filtration

variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

private def layer (R M : Type) [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] (n : ℕ) : Submodule R M := maximalIdeal R ^ n • (⊤ : Submodule R M)

private theorem layer_anti : Antitone (layer R M) :=
  fun _ _ h => smul_mono_left (Ideal.pow_le_pow_right h)

private theorem layer_zero : layer R M 0 = ⊤ := by
  rw [layer, pow_zero, Ideal.one_eq_top, Submodule.top_smul]

private theorem layer_succ (n : ℕ) :
    layer R M (n+1) = maximalIdeal R • layer R M n := by
  rw [layer, pow_succ', Submodule.mul_smul, layer]

private theorem finite_layer [IsNoetherianRing R] [Module.Finite R M]
    [Finite (ResidueField R)] (n : ℕ) : Finite (M ⧸ layer R M n) := by
  have : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  let _ : Unique (M ⧸ (⊤ : Submodule R M)) := (unique_quotient_iff_eq_top.mpr rfl).some
  exact finite_quotient_smul _ Module.Finite.fg_top

private theorem vanishing [IsNoetherianRing R] [Module.Finite R M] [IsArtinian R M] :
    ∃ n, layer R M n ≤ ⊥ := by
  let F : ℕ →o (Submodule R M)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (layer R M n), fun _ _ h => layer_anti (R := R) (M := M) h⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes F
  have he : layer R M n = layer R M (n+1) := hn _ (Nat.le_succ n)
  rw [layer_succ] at he
  exact ⟨n, (eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _)
    he.le (maximalIdeal_le_jacobson _)).le⟩

private theorem exhausted [IsNoetherianRing R] [Module.Finite R M]
    [Finite (ResidueField R)] (P : Submodule R M) :
    IsFiniteLength R (M ⧸ P) ↔ ∃ n, layer R M n ≤ P := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  constructor
  · rintro ⟨_, hA⟩
    obtain ⟨n, hbot⟩ := vanishing (R := R) (M := M ⧸ P)
    refine ⟨n, ?_⟩
    rw [← P.ker_mkQ, ← comap_bot, ← map_le_iff_le_comap, layer, map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr P.mkQ_surjective]
    exact hbot
  · rintro ⟨n, hn⟩
    have := finite_layer (R := R) (M := M) n
    have := Finite.of_surjective _ (factor_surjective hn)
    exact ⟨inferInstance, isArtinian_of_finite⟩

private theorem radical_eq :
    Module.jacobson R M = maximalIdeal R • (⊤ : Submodule R M) := by
  apply le_antisymm
  · let _ := Ideal.Quotient.field (maximalIdeal R)
    let U := maximalIdeal R • (⊤ : Submodule R M)
    let f : M →ₛₗ[Ideal.Quotient.mk (maximalIdeal R)] (M ⧸ U) :=
      { toFun := U.mkQ
        map_add' := map_add U.mkQ
        map_smul' := fun _ _ => rfl }
    have hk : LinearMap.ker f = U := U.ker_mkQ
    exact (IsSemisimpleModule.jacobson_le_ker R _ M _ f).trans hk.le
  · rw [← ringJacobson_eq_maximalIdeal]
    exact Ring.jacobson_smul_top_le R M

private theorem layer_rad (U : Submodule R M) :
    (Module.jacobson R U).map U.subtype = maximalIdeal R • U := by
  rw [radical_eq, map_smul'', Submodule.map_top, range_subtype]

private theorem rad_cover {U V : Submodule R M} (h : V ⋖ U) :
    maximalIdeal R • U ≤ V := by
  obtain ⟨W, hw⟩ := U.mapIic.surjective ⟨V, h.le⟩
  have hc := (U.mapIic.isCoatom_iff W).mp (by rw [hw, Set.Iic.isCoatom_iff]; exact h)
  have eq : W.map U.subtype = V := congrArg Subtype.val hw
  rw [← layer_rad, ← eq]
  exact map_mono (sInf_le (show W ∈ {Z : Submodule R U | IsCoatom Z} from hc))

private theorem le_rad {U X : Submodule R M} (hle : X ≤ U)
    (h : ∀ V, V ⋖ U → X ≤ V) : X ≤ maximalIdeal R • U := by
  obtain ⟨W, hw⟩ := U.mapIic.surjective ⟨X, hle⟩
  have eq : W.map U.subtype = X := congrArg Subtype.val hw
  rw [← layer_rad, ← eq, map_le_map_iff_of_injective U.injective_subtype]
  refine le_sInf fun V hv => ?_
  have hc := (U.mapIic.isCoatom_iff V).mpr hv
  rw [← U.mapIic.le_iff_le, hw]
  exact h _ (Set.Iic.isCoatom_iff.mp hc)

variable {S N : Type} [CommRing S] [IsLocalRing S] [AddCommGroup N] [Module S N]
  {s : Set (Submodule R M)} {t : Set (Submodule S N)}

private theorem cover_subtype {α : Type} [PartialOrder α] {u : Set α}
    (hu : IsUpperSet u) {x y : u} : x.val ⋖ y.val ↔ x ⋖ y := by
  refine Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ u)) ?_
  have eq : Set.range (OrderEmbedding.subtype (· ∈ u)) = u := by
    ext a
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  rw [eq]
  exact hu.ordConnected

private theorem step_le (hs : IsUpperSet s) (ht : IsUpperSet t) (e : s ≃o t)
    {x y : s} (hx : x.val = maximalIdeal R • y.val)
    (hm : maximalIdeal S • (e y).val ∈ t) :
    (e x).val ≤ maximalIdeal S • (e y).val := by
  apply le_rad
  · exact e.monotone (show x.val ≤ y.val by rw [hx]; exact smul_le_right)
  intro V hv
  let v : t := ⟨V, ht (rad_cover hv) hm⟩
  have hc : v ⋖ e y := (cover_subtype ht).mp hv
  have h' : e.symm v ⋖ y := by simpa using (apply_covBy_apply_iff e.symm).mpr hc
  change e x ≤ v
  rw [← e.le_symm_apply]
  change x.val ≤ _
  rw [hx]
  exact rad_cover ((cover_subtype hs).mpr h')

private theorem preserve_layer (hs : IsUpperSet s) (ht : IsUpperSet t) (e : s ≃o t)
    {n : ℕ} (a : layer R M n ∈ s) (b : layer S N n ∈ t) :
    e ⟨layer R M n, a⟩ = ⟨layer S N n, b⟩ := by
  induction n with
  | zero =>
    apply le_antisymm
    · change _ ≤ layer S N 0
      conv_rhs => rw [layer_zero]
      exact le_top
    · rw [← e.symm_apply_le]
      change _ ≤ layer R M 0
      conv_rhs => rw [layer_zero]
      exact le_top
  | succ n ih =>
    let x : s := ⟨layer R M n, hs (layer_anti (Nat.le_succ n)) a⟩
    let y : t := ⟨layer S N n, ht (layer_anti (Nat.le_succ n)) b⟩
    have he : e x = y := ih x.property y.property
    have he' := e.symm_apply_eq.mpr he.symm
    apply le_antisymm
    · have hm : maximalIdeal S • (e x).val ∈ t := by
        rw [he]
        exact layer_succ (R := S) (M := N) n ▸ b
      have h := step_le hs ht e (x := ⟨_, a⟩) (y := x) (layer_succ n) hm
      rw [he] at h
      change _ ≤ layer S N (n+1)
      conv_rhs => rw [layer_succ]
      exact h
    · rw [← e.symm_apply_le]
      have hm : maximalIdeal R • (e.symm y).val ∈ s := by
        rw [he']
        exact layer_succ (R := R) (M := M) n ▸ a
      have h := step_le ht hs e.symm (x := ⟨_, b⟩) (y := y) (layer_succ n) hm
      rw [he'] at h
      change _ ≤ layer R M (n+1)
      conv_rhs => rw [layer_succ]
      exact h

end Filtration

section Assembly

open Filter

variable {R S M N : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

private def pieces (R M : Type) [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] : Set (Submodule R M) := {P | ∃ n, layer R M n ≤ P}

private theorem upwards : IsUpperSet (pieces R M) := by
  rintro U V h ⟨n, hn⟩
  exact ⟨n, hn.trans h⟩

private def restrictAt {s : Set (Submodule R M)} {t : Set (Submodule S N)}
    (hs : IsUpperSet s) (ht : IsUpperSet t) (e : s ≃o t) (n : ℕ)
    (a : layer R M n ∈ s) (b : layer S N n ∈ t) :
    Set.Ici (layer R M n) ≃o Set.Ici (layer S N n) :=
  let i : Set.Ici (layer R M n) → s := fun x => ⟨x.val, hs x.property a⟩
  let j : Set.Ici (layer S N n) → t := fun x => ⟨x.val, ht x.property b⟩
  have he : e ⟨layer R M n, a⟩ = ⟨layer S N n, b⟩ :=
    preserve_layer hs ht e a b
  { toFun := fun x => ⟨(e (i x)).val, show (⟨layer S N n, b⟩ : t) ≤ e (i x)
      from he ▸ e.monotone (show (⟨layer R M n, a⟩ : s) ≤ i x from x.property)⟩
    invFun := fun y => ⟨(e.symm (j y)).val, show (⟨layer R M n, a⟩ : s) ≤ e.symm (j y)
      from e.le_symm_apply.mpr (by rw [he]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (congrArg (fun z : s => z.val) (e.symm_apply_apply (i x)))
    right_inv := fun y => Subtype.ext (congrArg (fun z : t => z.val) (e.apply_symm_apply (j y)))
    map_rel_iff' := fun {x y} => e.le_iff_le (x := i x) (y := i y) }

/- 每个固定子模在更深层同构下的像都留在同一个有限区间内。
   用同一超滤子同时选出所有像和逆像。 -/
private theorem select_images [IsNoetherianRing S] [Finite (ResidueField S)] [Module.Finite S N]
    (E : ∀ n, Set.Ici (layer R M n) ≃o Set.Ici (layer S N n)) (x : pieces R M) :
    ∃ y : pieces S N, ∀ᶠ n in (hyperfilter ℕ).toFilter,
      ∃ h : layer R M n ≤ x.val, (E n ⟨x.val, h⟩).val = y.val := by
  obtain ⟨k, hk⟩ := x.property
  have := finite_layer (R := S) (M := N) k
  have : Finite (Set.Ici (layer S N k)) :=
    Finite.of_injective _ (layer S N k).comapMkQRelIso.symm.injective
  have h : ∀ᶠ n in (hyperfilter ℕ).toFilter, ∃ y : Set.Ici (layer S N k),
      ∃ hx : layer R M n ≤ x.val, (E n ⟨x.val, hx⟩).val = y.val := by
    filter_upwards [(eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop] with n hn
    have ha : layer R M n ≤ layer R M k := layer_anti hn
    have hb : layer S N n ≤ layer S N k := layer_anti hn
    have he := preserve_layer (isUpperSet_Ici _) (isUpperSet_Ici _) (E n)
      (n := k) ha hb
    have hx := ha.trans hk
    have le : (⟨layer S N k, hb⟩ : Set.Ici (layer S N n)) ≤ E n ⟨x.val, hx⟩ := by
      rw [← he]
      exact (E n).monotone hk
    exact ⟨⟨_, le⟩, hx, rfl⟩
  obtain ⟨y, hy⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨⟨y.val, k, y.property⟩, hy⟩

private theorem assemble [IsNoetherianRing R] [Finite (ResidueField R)] [Module.Finite R M]
    [IsNoetherianRing S] [Finite (ResidueField S)] [Module.Finite S N]
    (E : ∀ n, Set.Ici (layer R M n) ≃o Set.Ici (layer S N n)) :
    Nonempty (pieces R M ≃o pieces S N) := by
  choose f hf using select_images E
  have hle (x y : pieces R M) : f x ≤ f y ↔ x ≤ y := by
    obtain ⟨n, ⟨a, ha⟩, b, hb⟩ := ((hf x).and (hf y)).exists
    change (f x).val ≤ (f y).val ↔ _
    rw [← ha, ← hb]
    exact (E n).le_iff_le
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := select_images (fun n => (E n).symm) y
    obtain ⟨n, ⟨a, ha⟩, b, hb⟩ := ((hf x).and hx).exists
    have he : E n ⟨x.val, a⟩ = ⟨y.val, b⟩ := ((E n).symm_apply_eq.mp (Subtype.ext hb)).symm
    exact ⟨x, Subtype.ext (ha.symm.trans (congrArg Subtype.val he))⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hle) onto⟩

end Assembly

section Coordinates

variable {R : Type} [CommRing R] [IsLocalRing R]

private theorem tables_eq (A : Type) [CommRing A] (d k : ℕ) :
    tables A d k = diagrams A (Fin d → A) (Fin k) := by
  classical
  unfold tables diagrams
  congr 1
  funext v i J
  rw [Set.image_eq_range, mem_span_range_iff_exists_fun]

omit [IsLocalRing R] in
private theorem chain_ring [PreValuationRing R] (I : Ideal R) :
    PreValuationRing (R ⧸ I) := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, hc⟩ := PreValuationRing.cond' x y
  exact ⟨Ideal.Quotient.mk I c, by simp only [← map_mul]; exact hc.imp (congrArg _) (congrArg _)⟩

private def coordinates (R : Type) [CommRing R] [IsLocalRing R] (d n : ℕ) :
    Submodule (R ⧸ maximalIdeal R ^ n) (Fin d → R ⧸ maximalIdeal R ^ n) ≃o
      Set.Ici (layer R (Fin d → R) n) := by
  let I := maximalIdeal R ^ n
  let f : (Fin d → R) →ₛₗ[Ideal.Quotient.mk I] (Fin d → R ⧸ I) :=
    { toFun := fun x i => Ideal.Quotient.mk I (x i)
      map_add' := by intros; ext; exact map_add _ _ _
      map_smul' := by intros; ext; exact map_mul _ _ _ }
  have hf : Function.Surjective f := by
    intro y
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    exact ⟨x, funext hx⟩
  have hk : f.ker = layer R (Fin d → R) n := by
    apply le_antisymm
    · intro x hx
      have hx' := LinearMap.mem_ker.mp hx
      have h (i : Fin d) : x i ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx' i)
      rw [pi_eq_sum_univ' x]
      exact sum_mem fun i _ => smul_mem_smul (h i) mem_top
    · apply smul_le.mpr
      intro a ha x _
      rw [LinearMap.mem_ker, map_smulₛₗ, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  exact
    { toFun := fun P => ⟨P.comap f, hk.ge.trans f.ker_le_comap⟩
      invFun := fun U => U.val.map f
      left_inv := map_comap_eq_of_surjective hf
      right_inv := fun U => Subtype.ext (comap_map_eq_self (hk.le.trans U.property))
      map_rel_iff' := comap_le_comap_iff_of_surjective hf }

private theorem residue_interval (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ) :
    Nonempty (Submodule (ResidueField R) (Fin d → ResidueField R) ≃o
      Set.Ici (layer R (Fin d → R) 1)) := by
  have h := coordinates R d 1
  rw [pow_one] at h
  exact ⟨h⟩

private theorem recover_card {k l : Type} [Field k] [Field l] [Finite k] [Finite l]
    {d : ℕ} (hd : 2 ≤ d) (e : Submodule k (Fin d → k) ≃o Submodule l (Fin d → l)) :
    Nat.card k = Nat.card l := by
  let f : Projectivization k (Fin d → k) ≃ Projectivization l (Fin d → l) :=
    (Projectivization.equivSubmodule k _).trans
      ((e.toEquiv.subtypeEquiv (fun U => by
        change Module.finrank k U = 1 ↔ Module.finrank l (e U) = 1
        rw [← Submodule.isAtom_iff_finrank_eq_one, ← Submodule.isAtom_iff_finrank_eq_one,
          e.isAtom_iff])).trans (Projectivization.equivSubmodule l _).symm)
  have hc := Nat.card_congr f
  rw [Projectivization.card_of_finrank k _ (show Module.finrank k (Fin d → k) = d by simp),
    Projectivization.card_of_finrank l _ (show Module.finrank l (Fin d → l) = d by simp)] at hc
  have hstrict : StrictMono (fun q : ℕ => ∑ i ∈ Finset.range d, q ^ i) := by
    intro a b hab
    exact Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hab.le i)
      ⟨1, Finset.mem_range.mpr hd, by simpa using hab⟩
  exact hstrict.injective hc

end Coordinates

section Classification

variable {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

private theorem count_vectors (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (d n : ℕ) : Nat.card (Fin d → R ⧸ maximalIdeal R ^ n) =
      (Nat.card (ResidueField R) ^ n) ^ d := by
  rw [Nat.card_fun, Nat.card_fin]
  exact congrArg (fun x : ℕ => x ^ d)
    (cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field R) (i := n))

private theorem small_rank (d : ℕ) (hd : d ≤ 1) :
    Nonempty (Lattices R d ≃o Lattices S d) := by
  have h : Nonempty (Submodule R (Fin d → R) ≃o Submodule S (Fin d → S)) := by
    interval_cases d
    · exact ⟨{ toFun := fun _ => ⊤
               invFun := fun _ => ⊤
               left_inv := fun _ => Subsingleton.elim _ _
               right_inv := fun _ => Subsingleton.elim _ _
               map_rel_iff' := fun {x y} => iff_of_true le_rfl (Subsingleton.elim x y).le }⟩
    · let e := (IsDiscreteValuationRing.idealOrderIsoENat R).trans
        (IsDiscreteValuationRing.idealOrderIsoENat S).symm
      exact ⟨(orderIsoMapComap (LinearEquiv.funUnique (Fin 1) R R)).trans
        (e.trans (orderIsoMapComap (LinearEquiv.funUnique (Fin 1) S S)).symm)⟩
  obtain ⟨e⟩ := h
  exact ⟨{ toEquiv := e.toEquiv.subtypeEquiv (fun U => by
             change IsFiniteLength R (_ ⧸ U) ↔ IsFiniteLength S (_ ⧸ e U)
             rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, Module.length_quotient,
               Module.length_quotient, Order.coheight_orderIso])
           map_rel_iff' := fun {x y} => e.le_iff_le (x := x.val) (y := y.val) }⟩

variable [Finite (ResidueField R)] [Finite (ResidueField S)]

private theorem finite_ring (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] (n : ℕ) : Finite (R ⧸ maximalIdeal R ^ n) :=
  IsLocalRing.finite_quotient_iff.mpr ⟨n, le_rfl⟩

private theorem classify_level (d n : ℕ) (hq : Nat.card (ResidueField R) = Nat.card (ResidueField S)) :
    Nonempty (Set.Ici (layer R (Fin d → R) n) ≃o Set.Ici (layer S (Fin d → S) n)) ↔
    profile R d n (Nat.card (ResidueField R)) = profile S d n (Nat.card (ResidueField R)) := by
  have := finite_ring R n
  have := finite_ring S n
  have := chain_ring (maximalIdeal R ^ n)
  have := chain_ring (maximalIdeal S ^ n)
  have hs := count_vectors S d n
  rw [← hq] at hs
  unfold profile
  rw [tables_eq, tables_eq, ← finite_classification (count_vectors R d n) hs]
  exact ⟨fun ⟨e⟩ => ⟨(coordinates R d n).trans (e.trans (coordinates S d n).symm)⟩,
    fun ⟨e⟩ => ⟨(coordinates R d n).symm.trans (e.trans (coordinates S d n))⟩⟩

private def toPieces (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] (d : ℕ) : Lattices R d ≃o pieces R (Fin d → R) :=
  OrderIso.setCongr {U | IsFiniteLength R ((Fin d → R) ⧸ U)} _ (Set.ext exhausted)

theorem classify (d : ℕ) :
    Nonempty (Lattices R d ≃o Lattices S d) ↔
      d ≤ 1 ∨ (Nat.card (ResidueField R) = Nat.card (ResidueField S) ∧
        ∀ n : ℕ, 2 ≤ n → profile R d n (Nat.card (ResidueField R)) =
          profile S d n (Nat.card (ResidueField R))) := by
  constructor
  · rintro ⟨e⟩
    by_cases hd : d ≤ 1
    · exact Or.inl hd
    let f := (toPieces R d).symm.trans (e.trans (toPieces S d))
    have h (n : ℕ) := restrictAt upwards upwards f n ⟨n, le_rfl⟩ ⟨n, le_rfl⟩
    obtain ⟨a⟩ := residue_interval R d
    obtain ⟨b⟩ := residue_interval S d
    have hq := recover_card (d := d) (by omega) (a.trans ((h 1).trans b.symm))
    exact Or.inr ⟨hq, fun n _ => (classify_level d n hq).mp ⟨h n⟩⟩
  · rintro (hd | ⟨hq, ht⟩)
    · exact small_rank d hd
    have h (n : ℕ) : Nonempty (Set.Ici (layer R (Fin d → R) n) ≃o
        Set.Ici (layer S (Fin d → S) n)) := by
      obtain ⟨e⟩ := (classify_level d (max 2 n) hq).mpr (ht _ (le_max_left _ _))
      exact ⟨restrictAt (isUpperSet_Ici _) (isUpperSet_Ici _) e n
        (layer_anti (le_max_right 2 n)) (layer_anti (le_max_right 2 n))⟩
    obtain ⟨e⟩ := assemble (fun n => (h n).some)
    exact ⟨(toPieces R d).trans (e.trans (toPieces S d).symm)⟩

end Classification
end Reconstruction

open ValuativeRel in
theorem OMA.solution : type_of% @OMA.S_mo_346048_c2.main := by
  intro p hp K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d
  exact Reconstruction.classify (R := 𝒪[K]) (S := 𝒪[L]) d
