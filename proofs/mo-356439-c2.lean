import OMAStatements.S_mo_356439_c2

namespace OMA.S_mo_356439_c2
variable {X A B : Type} [TopologicalSpace X] [Ring A] [Ring B]
  (S : Sections X A)

private theorem weighted {I : Type} (w b : I → A)
    (hw : LocallyFinite (fun i => {x | S.germ x (w i) ≠ 0})) :
    ∃ a, ∀ x (s : Finset I), (∀ i, S.germ x (w i) ≠ 0 → i ∈ s) →
      S.germ x a = ∑ i ∈ s, S.germ x (w i * b i) := by
  have sub : ∀ i, {x | S.germ x (w i * b i) ≠ 0} ⊆ {x | S.germ x (w i) ≠ 0} := by
    intro i x h e
    apply h
    rw [map_mul, e, zero_mul]
  obtain ⟨a, ha⟩ := S.glue I (fun i => w i * b i) (hw.subset sub)
  exact ⟨a, fun x s hs => ha x s fun i hi => hs i (sub i hi)⟩

private def localIdeal {K : Type} [Fintype K] (g : K → A) (x : X) : Ideal A where
  carrier := {a | ∃ h : K → A, S.germ x a = S.germ x (∑ k, h k * g k)}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun k => u k + v k, ?_⟩
    simp only [add_mul, Finset.sum_add_distrib, map_add, hu, hv]
  smul_mem' := by
    rintro a b ⟨u, hu⟩
    refine ⟨fun k => a * u k, ?_⟩
    change S.germ x (a * b) = _
    rw [map_mul, hu, ← map_mul, Finset.mul_sum]
    simp only [mul_assoc]

private theorem patch (hp : Partitions S) {K : Type} [Fintype K] (g : K → A)
    (a : A) (ha : ∀ x, a ∈ localIdeal S g x) :
    ∃ h : K → A, a = ∑ k, h k * g k := by
  classical
  change ∀ x, ∃ h : K → A, S.germ x a = S.germ x (∑ k, h k * g k) at ha
  choose h hh using ha
  obtain ⟨w, hw, hsub, hone⟩ := hp
    (fun i => {x | S.germ x a = S.germ x (∑ k, h i k * g k)})
    (fun i => S.locality _ _) hh
  choose b hb using fun k => weighted S w (fun i => h i k) hw
  refine ⟨b, S.sep _ _ fun x => ?_⟩
  let s := (hw.point_finite x).toFinset
  have hs : ∀ i, S.germ x (w i) ≠ 0 → i ∈ s :=
    fun i hi => by simpa only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hi
  calc
    S.germ x a = S.germ x 1 * S.germ x a := by rw [map_one, one_mul]
    _ = ∑ i ∈ s, S.germ x (w i) * S.germ x a := by
      rw [hone x s hs, Finset.sum_mul]
    _ = ∑ i ∈ s, ∑ k, S.germ x (w i * h i k) * S.germ x (g k) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have e : S.germ x a = S.germ x (∑ k, h i k * g k) :=
        hsub i x (by simpa only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hi)
      rw [e, map_sum, Finset.mul_sum]
      simp only [map_mul, mul_assoc]
    _ = S.germ x (∑ k, b k * g k) := by
      rw [Finset.sum_comm, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hb k x s hs, Finset.sum_mul]

private theorem normals (j : A →+* B) (he : Embedded S j) (hc : ColoredBumps S) :
    ∃ (d n : ℕ) (g : Fin d × Fin n → A), (∀ k, j (g k) = 0) ∧
      ∀ x a, j a = 0 → a ∈ localIdeal S g x := by
  classical
  obtain ⟨hl, n, hn⟩ := he
  choose U u ho hx hj hd using hn
  obtain ⟨d, w, hw, hs, hdis, hcov⟩ := hc U ho hx
  choose g hg using fun c k => weighted S (w c) (fun i => u i k) (hw c)
  have single (c : Fin d) (k : Fin n) (x i : X) (hi : S.germ x (w c i) ≠ 0) :
      S.germ x (g c k) = S.germ x (w c i * u i k) := by
    rw [hg c k x {i} (fun l hl' => Finset.mem_singleton.mpr (hdis c x l i hl' hi)),
      Finset.sum_singleton]
  refine ⟨d, n, fun z => g z.1 z.2, ?_, ?_⟩
  · rintro ⟨c, k⟩
    apply hl
    intro x
    by_cases h : ∃ i, S.germ x (w c i) ≠ 0
    · obtain ⟨i, hi⟩ := h
      exact ⟨w c i * u i k, by rw [map_mul, hj, mul_zero], single c k x i hi⟩
    · refine ⟨0, map_zero j, ?_⟩
      change S.germ x (g c k) = _
      rw [hg c k x ∅ (fun i hi => (h ⟨i, hi⟩).elim), Finset.sum_empty, map_zero]
  · intro x a ha
    obtain ⟨c, i, hi, hi'⟩ := hcov x
    obtain ⟨v, hv⟩ := hd i x (hs c i x hi') a ha
    refine ⟨fun z => if z.1 = c then v z.2 else 0, ?_⟩
    rw [hv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp only [if_true, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, single c k x i hi', map_mul, hi, one_mul]
    · intro b _ hbc
      simp [hbc]
    · simp

end OMA.S_mo_356439_c2

open OMA.S_mo_356439_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_356439_c2.main := by
  classical
  intro X Y M N L _ _ _ _ _ S T j ψ p he hc hp hψ I f hf hlf
  obtain ⟨d, n, g, hj, hg⟩ := normals S j he hc
  have incl (y : Y) : Ideal.map ψ (RingHom.ker j) ≤ localIdeal T (ψ ∘ g) y := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu⟩ := hg (p y) a ha
    refine ⟨fun k => ψ (u k), ?_⟩
    simpa only [map_sum, map_mul, Function.comp_apply] using hψ y _ _ hu
  obtain ⟨a, ha⟩ := T.glue I f hlf
  refine ⟨a, ha, ?_⟩
  have loc (y : Y) : a ∈ localIdeal T (ψ ∘ g) y := by
    let s := (hlf.point_finite y).toFinset
    have h := (localIdeal T (ψ ∘ g) y).sum_mem (t := s) (f := f)
      (fun i _ => incl y (hf i))
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    rw [ha y s (fun i hi => by simpa only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hi), ← map_sum]
    exact hv
  obtain ⟨b, hb⟩ := patch T hp (ψ ∘ g) a loc
  rw [hb]
  apply Ideal.sum_mem
  intro k _
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ψ (show g k ∈ RingHom.ker j from hj k))
