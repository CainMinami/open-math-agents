import OMAStatements.S_mo_439675_c2

open Finset OMA.S_mo_439675_c2

private theorem below {F : Family} {s : Finset ℕ} (hs : s ∈ F) :
    ∃ a ∈ minima F, a ⊆ s := by
  obtain ⟨a, ha, hc⟩ := exists_min_image (F.filter fun b => b ⊆ s) card
    ⟨s, mem_filter.mpr ⟨hs, Subset.rfl⟩⟩
  obtain ⟨haf, has⟩ := mem_filter.mp ha
  refine ⟨a, mem_filter.mpr ⟨haf, ?_⟩, has⟩
  intro b hb hba
  have e := eq_of_subset_of_card_le hba (hc b (mem_filter.mpr ⟨hb, hba.trans has⟩))
  exact e.ge

private theorem common {x y n : ℕ} (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n) :
    Nat.gcd x y ≠ 1 ↔ ∃ p ∈ y.primeFactors, p ∈ x.primeFactors := by
  have x0 : x ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hx).1
  have y0 : y ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hy).1
  rw [Ne, ← Nat.coprime_iff_gcd_eq_one, Nat.Prime.not_coprime_iff_dvd]
  simp only [Nat.mem_primeFactors, x0, y0, ne_eq, not_false_eq_true, and_true]
  grind

private theorem describe {A : Family} {n x : ℕ}
    (h : A = minima (transversals n A)) (hx : x ∈ Icc 1 n) :
    x ∈ generated n A ↔ hits A x.primeFactors := by
  classical
  constructor
  · intro hg
    obtain ⟨a, ha, sub⟩ := (mem_filter.mp hg).2
    rw [h] at ha
    have hit : hits A a := (mem_filter.mp (mem_filter.mp ha).1).2
    intro b hb
    obtain ⟨p, hp, hp'⟩ := hit b hb
    exact ⟨p, hp, sub hp'⟩
  · intro hit
    have ht : x.primeFactors ∈ transversals n A :=
      mem_filter.mpr ⟨mem_image_of_mem _ hx, hit⟩
    obtain ⟨a, ha, sub⟩ := below ht
    exact mem_filter.mpr ⟨hx, a, h.symm ▸ ha, sub⟩

theorem OMA.solution : type_of% @OMA.S_mo_439675_c2.main := by
  classical
  intro n S
  constructor
  · rintro ⟨sub, free, maximal⟩
    by_cases hn : n = 0
    · subst n
      left
      exact ⟨rfl, by simpa using sub⟩
    right
    by_cases one : 1 ∈ S
    · left
      refine ⟨by omega, Finset.ext fun x => ?_⟩
      rw [mem_singleton]
      exact ⟨fun hx => by_contra fun h => free x hx 1 one h (by simp), fun e => e.symm ▸ one⟩
    right
    let F := S.image Nat.primeFactors
    let A := minima F
    have test : ∀ x ∈ Icc 1 n, x ∈ S ↔ hits A x.primeFactors := by
      intro x hx
      constructor
      · intro xs a ha
        obtain ⟨y, ys, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
        apply (common hx (sub ys)).mp
        by_cases e : x = y
        · subst y
          simpa using (show x ≠ 1 from fun eq => one (eq ▸ xs))
        exact free x xs y ys e
      · intro hit
        have allY : ∀ y ∈ S, Nat.gcd x y ≠ 1 := by
          intro y ys
          obtain ⟨a, ha, le⟩ := below (show y.primeFactors ∈ F from mem_image_of_mem _ ys)
          obtain ⟨p, hp, hp'⟩ := hit a ha
          exact (common hx (sub ys)).mpr ⟨p, le hp, hp'⟩
        by_contra out
        apply maximal x hx out
        intro i hi j hj ne
        rcases mem_insert.mp hi with rfl | his <;> rcases mem_insert.mp hj with rfl | hj
        · exact False.elim (ne rfl)
        · exact allY _ hj
        · rw [Nat.gcd_comm]
          exact allY _ his
        · exact free _ his _ hj ne
    have eq : F = transversals n A := by
      ext a
      constructor
      · intro ha
        obtain ⟨x, xs, rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨mem_image_of_mem _ (sub xs), (test x (sub xs)).mp xs⟩
      · intro ha
        obtain ⟨hm, hit⟩ := mem_filter.mp ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
        exact mem_image_of_mem _ ((test x hx).mpr hit)
    have fixed : A = minima (transversals n A) := congrArg minima eq
    refine ⟨A, fixed, Finset.ext fun x => ?_⟩
    by_cases hx : x ∈ Icc 1 n
    · exact (test x hx).trans (describe fixed hx).symm
    · exact iff_of_false (fun h => hx (sub h)) (fun h => hx (mem_filter.mp h).1)
  · rintro (⟨rfl, rfl⟩ | ⟨hn, rfl⟩ | ⟨A, fixed, rfl⟩)
    · simp [CoprimeFree]
    · refine ⟨by simp [hn], by simp [CoprimeFree], ?_⟩
      intro x _ out free
      exact free x (by simp) 1 (by simp) (by simpa using out) (by simp)
    · have sub : generated n A ⊆ Icc 1 n := fun _ h => (mem_filter.mp h).1
      refine ⟨sub, ?_, ?_⟩
      · intro x hx y hy _
        obtain ⟨a, ha, le⟩ := (mem_filter.mp hy).2
        obtain ⟨p, hp, hp'⟩ := (describe fixed (sub hx)).mp hx a ha
        exact (common (sub hx) (sub hy)).mpr ⟨p, le hp, hp'⟩
      · intro x hx out free
        apply out
        apply (describe fixed hx).mpr
        intro a ha
        have hm := ha
        rw [fixed] at hm
        obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hm).1).1
        have yg : y ∈ generated n A := mem_filter.mpr ⟨hy, _, ha, Subset.rfl⟩
        exact (common hx hy).mp (free x (mem_insert_self ..) y (mem_insert_of_mem yg)
          (fun e => out (e.symm ▸ yg)))
