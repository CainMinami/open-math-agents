import OMAStatements.S_mo_219726_c2

namespace OMA.S_mo_219726_c2

open MvPolynomial
variable {k : Type} [Field k] {n m : ℕ}

private def tp (u : Ultrafilter (Point k n)) : Stone k n :=
  ⟨traceType u, u, rfl⟩

private lemma realizes {A : Set (Point k n)} (h : Definable k A)
    (u : Ultrafilter (Point k n)) : tp u ∈ basic A ↔ A ∈ u :=
  and_iff_right h

private lemma represented (p : Stone k n) : ∃ u, p = tp u := by
  obtain ⟨u, hu⟩ := p.property
  exact ⟨u, Subtype.ext hu.symm⟩

private lemma reflects {A B : Set (Point k n)} (ha : Definable k A)
    (hb : Definable k B) : basic A ⊆ basic B ↔ A ⊆ B := by
  constructor
  · intro h x hx
    exact Ultrafilter.mem_pure.mp ((realizes hb (pure x)).mp
      (h ((realizes ha (pure x)).mpr (Ultrafilter.mem_pure.mpr hx))))
  · intro h p hp
    obtain ⟨u, rfl⟩ := represented p
    exact (realizes hb u).mpr (Filter.mem_of_superset (f := ↑u) ((realizes ha u).mp hp) h)

private lemma liftImage {X Y : Type 1} (f : X → Y) (A : Set X)
    (v : Ultrafilter Y) (h : f '' A ∈ v) :
    ∃ u : Ultrafilter X, A ∈ u ∧ u.map f = v := by
  let g : A → Y := fun a => f a.val
  have : (Filter.comap g (v : Filter Y)).NeBot := by
    apply Filter.comap_neBot_iff.mpr
    intro t ht
    obtain ⟨y, hy, x, hx, rfl⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem_iff.mpr ⟨ht, h⟩ : t ∩ f '' A ∈ (v : Filter Y))
    exact ⟨⟨x, hx⟩, hy⟩
  let w := Ultrafilter.of (Filter.comap g (v : Filter Y))
  refine ⟨w.map Subtype.val, Ultrafilter.mem_map.mpr ?_, ?_⟩
  · exact Filter.mem_of_superset (f := (w : Filter A)) Filter.univ_mem (fun (a : A) _ => a.property)
  · rw [Ultrafilter.map_map]
    apply Ultrafilter.eq_of_le
    rw [Ultrafilter.coe_map]
    exact Filter.map_le_iff_le_comap.mpr (Ultrafilter.of_le _)

private lemma project (i : Fin n ↪ Fin m) {A : Set (Point k m)} (ha : Definable k A) :
    basic (restrictVars i '' A) = {q | ∃ p ∈ basic A, projectsTo i p q} := by
  have hd := Definable.existsVars i ha
  ext q
  obtain ⟨v, rfl⟩ := represented q
  constructor
  · intro h
    obtain ⟨u, hu, huv⟩ := liftImage _ _ v ((realizes hd v).mp h)
    refine ⟨tp u, (realizes ha u).mpr hu, ?_⟩
    intro B hb
    change tp v ∈ basic B ↔ tp u ∈ basic (restrictVars i ⁻¹' B)
    rw [realizes hb, realizes (Definable.substVars i hb), ← huv, Ultrafilter.mem_map]
  · rintro ⟨p, hp, hproj⟩
    apply (hproj _ hd).mpr
    exact reflects ha (Definable.substVars i hd) |>.mpr
      (fun x hx => ⟨x, hx, rfl⟩) hp

private lemma onLocus (I : Ideal (Poly k n)) (p : Point k n) :
    p ∈ locus I ↔ I ≤ RingHom.ker (aeval p.x : Poly k n →ₐ[k] p.R) := by
  rfl

private lemma finiteEquations (I : Ideal (Poly k n)) : Definable k (locus I) := by
  obtain ⟨E, hE⟩ := Ideal.fg_of_isNoetherianRing I
  have heq : locus I = zeros (E : Set (Poly k n)) := by
    ext p
    rw [onLocus, ← hE, Ideal.span_le]
    rfl
  rw [heq]
  exact Definable.equations E

private lemma detects (I : Ideal (Poly k n)) (f : Poly k n) :
    (∀ p ∈ locus I, aeval p.x f = 0) ↔ f ∈ I := by
  let q := Ideal.Quotient.mkₐ k I
  let p : Point k n := {R := Poly k n ⧸ I, x := fun i => q (X i)}
  have he : (aeval p.x : Poly k n →ₐ[k] p.R) = q :=
    MvPolynomial.algHom_ext (fun i => aeval_X p.x i)
  constructor
  · intro h
    have hp : p ∈ locus I := by
      intro g hg
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hg
    have hf := h p hp
    rw [he] at hf
    exact Ideal.Quotient.eq_zero_iff_mem.mp hf
  · exact fun hf _ hp => hp f hf

private lemma orderLaw (I J : Ideal (Poly k n)) :
    basic (locus I) ⊆ basic (locus J) ↔ J ≤ I := by
  rw [reflects (finiteEquations I) (finiteEquations J)]
  exact ⟨fun h f hf => (detects I f).mp (fun _ hp => h hp f hf),
    fun h _ hp f hf => hp f (h hf)⟩

private lemma doublePoint (K : Type) [Field K] :
    ∃ I : Ideal (Poly K 1), ¬ IsReduced (Poly K 1 ⧸ I) := by
  let x : Poly K 1 := X 0
  let I : Ideal (Poly K 1) := Ideal.span {x ^ 2}
  refine ⟨I, ?_⟩
  rw [← Ideal.isRadical_iff_quotient_reduced]
  intro h
  have hx : x ∈ I.radical := ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩
  have hd : x ^ 2 ∣ x := Ideal.mem_span_singleton.mp (h hx)
  have hu : x ∣ 1 := (mul_dvd_mul_iff_left (show x ≠ 0 from X_ne_zero _)).mp
    (by simpa [pow_two] using hd)
  have hz := map_dvd (aeval (fun _ : Fin 1 => (0 : K))) hu
  simp [x] at hz

private lemma envelope (i : Fin n ↪ Fin m) (I : Ideal (Poly k m)) (J : Ideal (Poly k n)) :
    basic (restrictVars i '' locus I) ⊆ basic (locus J) ↔
      J ≤ Ideal.comap (rename i : Poly k n →ₐ[k] Poly k m) I := by
  rw [reflects (Definable.existsVars i (finiteEquations I)) (finiteEquations J)]
  have he (p : Point k m) (f : Poly k n) :
      aeval (restrictVars i p).x f = aeval p.x (rename i f) := by
    have eq : (aeval (restrictVars i p).x : Poly k n →ₐ[k] p.R) =
        (aeval p.x).comp (rename i) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [restrictVars]
    exact DFunLike.congr_fun eq f
  constructor
  · intro h f hf
    apply (detects I (rename i f)).mp
    intro p hp
    rw [← he]
    exact h ⟨p, hp, rfl⟩ f hf
  · rintro h _ ⟨p, hp, rfl⟩ f hf
    rw [he]
    exact hp _ (h hf)

end OMA.S_mo_219726_c2

open OMA.S_mo_219726_c2

theorem OMA.solution : type_of% @OMA.S_mo_219726_c2.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_, doublePoint K, fun _ _ => envelope⟩
  · intro n A B ha hb
    refine ⟨?_, ?_, ?_, reflects ha hb⟩
    · rw [← compl_compl (A ∪ B), Set.compl_union]
      exact (ha.neg.conj hb.neg).neg
    · ext p
      obtain ⟨u, rfl⟩ := represented p
      rw [realizes ha.neg, Set.mem_compl_iff, realizes ha, Ultrafilter.compl_mem_iff_notMem]
    · ext p
      obtain ⟨u, rfl⟩ := represented p
      rw [realizes (ha.conj hb), Set.mem_inter_iff, realizes ha, realizes hb]
      exact Filter.inter_mem_iff (f := (u : Filter (Point K n)))
  · intro n m i A ha
    exact ⟨Definable.existsVars i ha, project i ha⟩
  · intro n I J
    refine ⟨finiteEquations I, orderLaw I J, ?_, ?_⟩
    · ext p
      rw [Set.mem_inter_iff, onLocus, onLocus, onLocus, sup_le_iff]
    · rw [← Ideal.isRadical_iff_quotient_reduced, ← Ideal.radical_eq_iff]
      exact not_congr ⟨fun e => by rw [e], fun e => le_antisymm
        ((orderLaw I I.radical).mp (subset_of_eq e.symm))
        ((orderLaw I.radical I).mp (subset_of_eq e))⟩
