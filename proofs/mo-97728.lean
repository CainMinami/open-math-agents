import OMAStatements.S_mo_97728

/-!
# Central invariance without amenability

Starting from the free group on two generators, we embed each countable stage
in a wreath product where disjoint commuting copies of every finite tuple
can be conjugated onto the diagonal copy on any nonempty finite union of
blocks. The limit therefore realizes combinatorial lines as two-sided
translates. Hales–Jewett produces a monochromatic translate of every finite
tuple. Taking the ultralimit of the finite membership requirements gives
one mean satisfying central invariance for every bounded function. The
embedded free group supplies a uniform obstruction to the Følner condition.
-/

section

open OMA.S_mo_97728 CategoryTheory Limits Filter Function Equiv SemidirectProduct

namespace CentralRamsey

abbrev Stage := {G : GrpCat.{0} // Countable G}

instance (H : Stage) : Countable H.1 := H.2

/-- Every combinatorial line on a finite list of old group elements becomes one two-sided translate. -/
def Lifts (H K : Type) [Group H] [Group K] (ι : H →* K) : Prop :=
  ∀ (α : Type) [Finite α] (a : α → H) (m : ℕ), ∃ P : (Fin m → α) → K,
    ∀ l : Combinatorics.Subspace Unit α (Fin m), ∃ x y : K, ∀ i, P (l fun _ => i) = x * ι (a i) * y

/-- Relabel the pairs so the zeroth row maps onto exactly the selected rows. -/
theorem shuffle (s : List Bool) (hs : true ∈ s) :
    ∃ e : Perm (ℕ × ℕ), ∀ u, s.getD (e u).1 false ↔ u.1 = 0 := by
  have h (p : ℕ × ℕ → Prop) (a : ℕ) (h : ∀ n, p (a, n)) : Infinite {u // p u} :=
    .of_injective (fun n => ⟨(a, n), h n⟩) fun _ _ h => by simpa using h
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hs
  have := h (·.1 = 0) 0 fun _ => rfl
  have := h (s.getD ·.1 false) a fun _ => by simp [ha]
  have := h (¬·.1 = 0) 1 fun _ => one_ne_zero
  have := h (¬s.getD ·.1 false) s.length fun _ => by simp
  obtain ⟨f⟩ : Nonempty ({u : ℕ × ℕ // u.1 = 0} ≃ {u : ℕ × ℕ // s.getD u.1 false}) :=
    nonempty_equiv_of_countable
  obtain ⟨g⟩ : Nonempty ({u : ℕ × ℕ // ¬u.1 = 0} ≃ {u : ℕ × ℕ // ¬s.getD u.1 false}) :=
    nonempty_equiv_of_countable
  refine ⟨f.subtypeCongr g, fun u => ?_⟩
  by_cases hu : u.1 = 0
  · simpa [subtypeCongr, hu] using (f _).2
  · simpa [subtypeCongr, hu] using (g _).2

/-- Every countable group embeds in one realizing all finite combinatorial lines. -/
theorem exists_extension (H : Stage) :
    ∃ (K : Stage) (ι : H.1 →* K.1), Injective ι ∧ Lifts H.1 K.1 ι := by
  choose σ hσ using shuffle
  let g : List H.1 ⊕ {s : List Bool // true ∈ s} → (ℕ × ℕ → H.1) ⋊[mulAutArrow] Perm (ℕ × ℕ) :=
    Sum.elim (fun L => inl fun u => L.getD u.1 1) fun s => inr (σ _ s.2)
  let K := (FreeGroup.lift g).range
  have hg k : g k ∈ K := ⟨.of k, FreeGroup.lift_apply_of⟩
  have : Countable K := (Set.countable_range (FreeGroup.lift g)).to_subtype
  refine ⟨⟨.of K, this⟩, .mk' (fun c => ⟨_, hg (.inl [c])⟩) fun c d => Subtype.ext ?_,
    fun c d h => congrFun (inl_injective (congrArg Subtype.val h)) (0, 0), fun α _ a m => ?_⟩
  · refine (congrArg _ (funext fun ⟨k, _⟩ => ?_)).trans (map_mul ..)
    cases k <;> simp
  · refine ⟨fun v => ⟨_, hg (.inl (.ofFn (a ∘ v)))⟩, fun l => ?_⟩
    obtain ⟨j, hj⟩ := l.proper ()
    let s := List.ofFn fun j => (l.idxFun j).isRight
    have hs : true ∈ s := List.mem_ofFn.2 ⟨j, by simp [hj]⟩
    let h : K := ⟨_, hg (.inr ⟨s, hs⟩)⟩
    refine ⟨⟨_, hg (.inl (.ofFn fun j => (l.idxFun j).elim a 1))⟩ * h, h⁻¹, fun i => Subtype.ext ?_⟩
    change inl _ = inl _ * inr (σ s hs) * inl _ * (inr (σ s hs))⁻¹
    rw [mul_assoc (inl _), mul_assoc (inl _), ← map_inv, ← inl_aut, ← map_mul]
    refine congrArg _ (funext fun u => ?_)
    have h0 := hσ s hs ((σ s hs).symm u)
    rw [apply_symm_apply] at h0
    have h1 (k) : [a i].getD k 1 = if k = 0 then a i else 1 := by cases k <;> simp
    change _ = _ * [a i].getD ((σ s hs).symm u).1 1
    rw [h1, ← if_congr h0 rfl rfl]
    by_cases hu : u.1 < m <;> simp [s, hu]
    cases h : l.idxFun ⟨u.1, hu⟩ <;> simp [Combinatorics.Subspace.apply_def, h]

/-- Four free translations cannot have arbitrarily small boundary on one finite set.
The proof works simultaneously in all right cosets of the embedded free group. -/
theorem not_folner_of_free {G : Type} [Group G] (f : FreeGroup Bool →* G) (hf : Injective f) :
    ¬ Folner G := by
  classical
  intro hF
  obtain ⟨T, hT, -⟩ := f.range.exists_isComplement_right 1
  let u x := (MonoidHom.ofInjective hf).symm (hT.equiv x).1
  have hu g x : u (f g * x) = g * u x := by
    change (MonoidHom.ofInjective hf).symm (hT.equiv (MonoidHom.ofInjective hf g * x)).1 = _
    rw [hT.equiv_mul_left]
    exact (map_mul ..).trans (by simp [u])
  let s p := f (FreeGroup.mk [p])
  let o x := !((u x).toWord.headD (true, true)).1
  let e (z : Bool × G) := s (o z.2, z.1) * z.2
  have he b x : u (e (b, x)) ∈ FreeGroup.startsWith (o x, b) := by
    rw [hu]
    apply FreeGroup.startsWith_mk_mul
    cases h : (u x).toWord <;> simp [FreeGroup.startsWith, o, h, Prod.ext_iff]
  have hinj : Injective e := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have hb := he b y
    rw [← h] at hb
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj ((he a x).symm.trans hb))
    simp only [e, h1] at h
    rw [mul_left_cancel h]
  obtain ⟨F, -, hb⟩ := hF (Finset.univ.image s) (1/4) (by norm_num)
  let D p := F.image (s p * ·) \ F
  have hD p : ((D p).card : ℝ) < 1/4 * F.card := by
    simpa [D, ← Set.ncard_coe_finset] using hb (s p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have h1 := Finset.card_le_card_of_injOn e (s := Finset.univ ×ˢ F) (t := F ∪ Finset.univ.biUnion D)
    (fun z hz => by
      by_cases h : e z ∈ F
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ (o z.2, z.1),
          Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_product.1 hz).2, h⟩⟩))
    hinj.injOn
  have h2 := (Nat.cast_le (α := ℝ)).2 <| h1.trans <|
    (Finset.card_union_le ..).trans <| Nat.add_le_add_left Finset.card_biUnion_le _
  simp [Fintype.sum_prod_type] at h2
  linarith [hD (true, true), hD (true, false), hD (false, true), hD (false, false)]

end CentralRamsey

open CentralRamsey

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97728.main) :=
  by
  classical
  intro hall
  choose K e hinj hline using exists_extension
  let H : ℕ → Stage :=
    Nat.rec ⟨.of (FreeGroup Bool), inferInstanceAs (Countable (FreeGroup Bool))⟩ fun _ => K
  let F := Functor.ofSequence (X := fun n => (H n).1) fun n => GrpCat.ofHom (e (H n))
  have := HasColimit.mk ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit F⟩
  let t n : (H n).1 →* ↑(colimit F) := (colimit.ι F n).hom
  have hw {i j} (h : i ≤ j) (x) : t j (F.map (homOfLE h) x) = t i x :=
    ConcreteCategory.congr_hom (colimit.w F (homOfLE h)) x
  have hrep := Concrete.colimit_exists_rep F
  have : Countable ↑(colimit F) := Set.countable_univ_iff.1 <|
    (Set.countable_iUnion fun n => @Set.countable_range _ _ (H n).2 (t n)).mono
      fun a _ => Set.mem_iUnion.2 (hrep a)
  have ht : Injective (t 0) := fun x y h => by
    obtain ⟨k, f, g, hk⟩ := Concrete.colimit_exists_of_rep_eq F (i := 0) (j := 0) x y h
    have hm (n : ℕ) : Injective (F.map (homOfLE n.zero_le)) := by
      induction n with
      | zero => exact fun _ _ h => by simpa using h
      | succ n ih =>
        rw [show homOfLE (n+1).zero_le = homOfLE n.zero_le ≫ homOfLE n.le_succ from rfl, F.map_comp]
        simp only [F, Functor.ofSequence_map_homOfLE_succ]
        exact (hinj _).comp ih
    exact hm k hk
  have hG : Lifts (colimit F : GrpCat) (colimit F : GrpCat) (.id _) := fun α _ a m => by
    obtain ⟨k, hk⟩ := (eventually_all.2 fun i => show ∀ᶠ k in atTop, a i ∈ (t k).range by
      obtain ⟨j, x, h⟩ := hrep (a i)
      filter_upwards [eventually_ge_atTop j] with k hk using ⟨_, (hw hk x).trans h⟩).exists
    choose b hb using hk
    obtain ⟨P, hP⟩ := hline (H k) α b m
    refine ⟨fun v => t (k+1) (P v), fun l => ?_⟩
    obtain ⟨x, y, h⟩ := hP l
    have hsucc z : t (k+1) (e (H k) z) = t k z := by
      have := hw k.le_succ z
      simp [F] at this
      exact this
    exact ⟨t (k+1) x, t (k+1) y, fun i => by simp [h, hsucc, hb]⟩
  refine not_folner_of_free (t 0) ht (hall _ fun f _ => ?_)
  have hex (i : Finset (↑(colimit F) × Set ↑(colimit F))) : ∃ w : ↑(colimit F) × ↑(colimit F),
      ∀ q ∈ i, w.1 * q.1 * w.2 ∈ q.2 ↔ w.1 * w.2 ∈ q.2 := by
    obtain ⟨m, hm⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension_fin (Option i) (i → Prop) Unit
    obtain ⟨P, hP⟩ := hG _ (fun o : Option i => o.elim 1 (·.1.1)) m
    obtain ⟨l, c, hc⟩ := hm fun v q => P v ∈ q.1.2
    obtain ⟨x, y, h⟩ := hP l
    have hc' (o : Option i) : (fun q : i => x * o.elim 1 (·.1.1) * y ∈ q.1.2) = c := by
      have := hc fun _ => o
      simp only [h] at this
      exact this
    exact ⟨(x, y), fun q hq => by
      simpa using (congrFun ((hc' (some ⟨q, hq⟩)).trans (hc' none).symm) ⟨q, hq⟩).to_iff⟩
  choose w hw using hex
  let v := Ultrafilter.of (atTop : Filter (Finset (↑(colimit F) × Set ↑(colimit F))))
  have hlim (h : _ → ℝ) (hh : Bdd h) : Tendsto (h ∘ w) v (nhds (limUnder ↑v (h ∘ w))) := by
    obtain ⟨C, hC⟩ := hh
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (v.map (h ∘ w))
      (mem_map.2 <| univ_mem' fun _ => abs_le.1 (hC _))
    exact tendsto_nhds_limUnder ⟨x, hx⟩
  refine ⟨fun h => limUnder ↑v (h ∘ w), ⟨fun f g hf hg => ((hlim f hf).add (hlim g hg)).limUnder_eq,
    fun c f hf => ((hlim f hf).const_mul c).limUnder_eq,
    fun f hf h => ge_of_tendsto' (hlim f hf) fun _ => h _, tendsto_const_nhds.limUnder_eq⟩, fun g => ?_⟩
  have : map (fun i => (w i).1 * g * (w i).2) v = map (fun i => (w i).1 * (w i).2) v := by
    ext B
    exact eventually_congr <| Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop {(g, B)}))
      fun i hi => hw i _ (hi (Finset.mem_singleton_self _))
  exact congrArg (fun l => lim (map f l)) this

end
