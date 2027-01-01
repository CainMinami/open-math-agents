import OMAStatements.S_mo_110295_c2

namespace OMA.S_mo_110295_c2
open PrimeSpectrum

variable {R : Type} [CommRing R]

private def point (p : PrimeSpectrum R) : ClosedPrime (PrimeSpectrum R) where
  sets := {Z | IsClosed Z ∧ p ∈ Z}
  closed _ h := h.1
  univ_mem := ⟨isClosed_univ, Set.mem_univ _⟩
  empty_not_mem h := h.2
  upward h hc hs := ⟨hc, hs h.2⟩
  inter_mem h k := ⟨h.1.inter k.1, h.2, k.2⟩
  prime h k a := a.2.imp (fun b => ⟨h, b⟩) (fun b => ⟨k, b⟩)

private theorem single (p : PrimeSpectrum R) (f : R) :
    p ∈ zeroLocus ({f} : Set R) ↔ f ∈ p.asIdeal := by
  rw [mem_zeroLocus, Set.singleton_subset_iff]
  rfl

private def equations (F : ClosedPrime (PrimeSpectrum R)) : Ideal R where
  carrier := {f | zeroLocus ({f} : Set R) ∈ F.sets}
  zero_mem' := by
    change zeroLocus ({0} : Set R) ∈ F.sets
    rw [zeroLocus_singleton_zero]
    exact F.univ_mem
  add_mem' := by
    intro a b ha hb
    apply F.upward (F.inter_mem ha hb) (isClosed_zeroLocus _)
    intro p hp
    exact (single p _).mpr (p.asIdeal.add_mem ((single p a).mp hp.1) ((single p b).mp hp.2))
  smul_mem' := by
    intro a b hb
    apply F.upward hb (isClosed_zeroLocus _)
    intro p hp
    exact (single p _).mpr (p.asIdeal.mul_mem_left a ((single p b).mp hp))

private def retractPt (F : ClosedPrime (PrimeSpectrum R)) : PrimeSpectrum R :=
  ⟨equations F, by
    constructor
    · rw [Ideal.ne_top_iff_one]
      change zeroLocus ({1} : Set R) ∉ F.sets
      rw [zeroLocus_singleton_one]
      exact F.empty_not_mem
    · intro a b h
      change zeroLocus ({a * b} : Set R) ∈ F.sets at h
      rw [zeroLocus_singleton_mul] at h
      exact F.prime (isClosed_zeroLocus _) (isClosed_zeroLocus _) h⟩

private theorem point_cont : Continuous (point (R := R)) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨Z, hZ, rfl⟩
  convert hZ.isOpen_compl using 1
  ext p
  change (¬ (IsClosed Z ∧ p ∈ Z)) ↔ p ∉ Z
  simp [hZ]

private theorem retract_cont : Continuous (retractPt (R := R)) := by
  apply isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨f, rfl⟩
  change IsOpen {F : ClosedPrime (PrimeSpectrum R) | zeroLocus ({f} : Set R) ∉ F.sets}
  exact TopologicalSpace.GenerateOpen.basic _ ⟨_, isClosed_zeroLocus _, rfl⟩

private theorem common (F : ClosedPrime (PrimeSpectrum R)) (Z : Set (PrimeSpectrum R))
    (hZ : Z ∈ F.sets) : retractPt F ∈ Z := by
  obtain ⟨s, rfl⟩ := (isClosed_iff_zeroLocus Z).mp (F.closed Z hZ)
  apply (mem_zeroLocus _ _).mpr
  intro f hf
  change zeroLocus ({f} : Set R) ∈ F.sets
  apply F.upward hZ (isClosed_zeroLocus _)
  intro p hp
  exact (single p f).mpr ((mem_zeroLocus p s).mp hp hf)

private theorem principal_iff (F : ClosedPrime (PrimeSpectrum R)) :
    point (retractPt F) = F ↔ Principal F := by
  constructor
  · intro h
    let p := retractPt F
    suffices Principal (point p) by exact h ▸ this
    refine ⟨closure {p}, ⟨isClosed_closure, subset_closure (Set.mem_singleton p)⟩, ?_⟩
    intro W hW
    exact closure_minimal (Set.singleton_subset_iff.mpr hW.2) hW.1
  · rintro ⟨Z, hZ, least⟩
    have eq : (point (retractPt F)).sets = F.sets := by
      ext W
      constructor
      · rintro ⟨hc, hp⟩
        obtain ⟨s, rfl⟩ := (isClosed_iff_zeroLocus W).mp hc
        apply F.upward hZ hc
        intro q hq
        apply (mem_zeroLocus q s).mpr
        intro f hf
        have h : zeroLocus ({f} : Set R) ∈ F.sets := (mem_zeroLocus _ _).mp hp hf
        exact (single q f).mp (least _ h hq)
      · exact fun h => ⟨F.closed W h, common F W h⟩
    revert eq
    generalize point (retractPt F) = G
    cases F
    cases G
    simp

private def coord (n : ℕ) : PrimeSpectrum (ℕ → ℚ) :=
  ⟨RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ℚ) n), RingHom.ker_isPrime _⟩

open Filter

private def along (u : Ultrafilter ℕ) : ClosedPrime (PrimeSpectrum (ℕ → ℚ)) where
  sets := {Z | IsClosed Z ∧ coord ⁻¹' Z ∈ u.toFilter}
  closed _ h := h.1
  univ_mem := ⟨isClosed_univ, univ_mem⟩
  empty_not_mem h := empty_notMem u.toFilter h.2
  upward h hc hs := ⟨hc, mem_of_superset h.2 (Set.preimage_mono hs)⟩
  inter_mem h k := ⟨h.1.inter k.1, inter_mem h.2 k.2⟩
  prime {Z W} h k a := by
    have b : coord ⁻¹' Z ∪ coord ⁻¹' W ∈ u := a.2
    exact (Ultrafilter.union_mem_iff.mp b).imp (fun c => ⟨h, c⟩) (fun c => ⟨k, c⟩)

private theorem no_least : ¬ Principal (along (hyperfilter ℕ)) := by
  rintro ⟨Z, hZ, least⟩
  obtain ⟨n, hn⟩ := nonempty_of_mem hZ.2
  let f : ℕ → ℚ := fun m => if m = n then 1 else 0
  let W := zeroLocus ({f} : Set (ℕ → ℚ))
  have test (m : ℕ) : coord m ∈ W ↔ m ≠ n := by
    unfold W
    rw [single]
    change f m = 0 ↔ m ≠ n
    simp [f]
  have hw : W ∈ (along (hyperfilter ℕ)).sets := by
    refine ⟨isClosed_zeroLocus _, ?_⟩
    have he : coord ⁻¹' W = ({n} : Set ℕ)ᶜ := Set.ext test
    rw [he]
    exact (Set.finite_singleton n).compl_mem_hyperfilter
  exact (test n).mp (least W hw hn) rfl

end OMA.S_mo_110295_c2

open OMA.S_mo_110295_c2 PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_110295_c2.main := by
  refine ⟨?_, along (Filter.hyperfilter ℕ), no_least⟩
  intro R inst
  refine ⟨point, retractPt, point_cont, retract_cont, ?_, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, principal_iff⟩
  intro p
  apply PrimeSpectrum.ext
  ext f
  change (IsClosed (zeroLocus ({f} : Set R)) ∧ p ∈ zeroLocus ({f} : Set R)) ↔ f ∈ p.asIdeal
  rw [single, and_iff_right (isClosed_zeroLocus _)]
