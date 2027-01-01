import OMAStatements.S_mo_331279_c2

namespace OMA.S_mo_331279_c2

private def lowerPaths : List ℕ → ℕ → Finset (List ℕ)
  | [], _ => {[]}
  | h :: x, a => (Finset.range (min h a + 1)).biUnion fun i =>
      (lowerPaths x i).image (List.cons i)

private theorem lower_mem (x y : List ℕ) (a : ℕ) :
    y ∈ lowerPaths x a ↔ (a :: y).IsChain (· ≥ ·) ∧ List.Forall₂ (· ≤ ·) y x := by
  induction x generalizing y a with
  | nil => cases y <;> simp [lowerPaths]
  | cons h x ih =>
    cases y with
    | nil => simp [lowerPaths]
    | cons j y =>
      simp [lowerPaths, List.isChain_cons_cons, List.forall₂_cons, ih,
        ge_iff_le]
      tauto

private theorem counts (x : List ℕ) (a : ℕ) : paths a x = profile x a := by
  have eq : {y : List ℕ | (a :: y).IsChain (· ≥ ·) ∧ List.Forall₂ (· ≤ ·) y x} =
      ↑(lowerPaths x a) := by ext y; exact (lower_mem x y a).symm
  unfold paths
  rw [eq, Set.ncard_coe_finset]
  clear eq
  induction x generalizing a with
  | nil => simp [lowerPaths, profile]
  | cons h x ih =>
    rw [lowerPaths, profile, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (by intro u v e; exact (List.cons.inj e).2), ih]
    · intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      intro z hi hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, _, e⟩ := Finset.mem_image.mp hj
      exact ne (List.cons.inj e).1.symm

private def better (a b : ℕ) (y x : List ℕ) : Prop :=
  profile y a < profile x a ∧ ∀ i ∈ Finset.Icc b a, profile y i ≤ profile x i

private theorem transBetter {a b : ℕ} {x y z : List ℕ}
    (h : better a b z y) (g : better a b y x) : better a b z x :=
  ⟨h.1.trans g.1, fun i hi => (h.2 i hi).trans (g.2 i hi)⟩

private theorem extendBetter {a b h : ℕ} {x y : List ℕ}
    (ha : h ≤ a) (g : better h 0 y x) : better a b (h :: y) (h :: x) := by
  constructor
  · simp only [profile, min_eq_left ha]
    apply Finset.sum_lt_sum
    · intro i hi
      exact g.2 i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩)
    · exact ⟨h, Finset.mem_range.mpr (Nat.lt_succ_self _), g.1⟩
  · intro i _
    simp only [profile]
    apply Finset.sum_le_sum
    intro j hj
    exact g.2 j (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (min_le_left _ _)⟩)

private theorem retained {a b : ℕ} {S : Finset (List ℕ)} {x : List ℕ} :
    x ∈ prune a b S ↔ x ∈ S ∧ ¬ ∃ y ∈ S, better a b y x := by
  simp only [prune, Finset.mem_filter, better]

private theorem coverPrune (a b : ℕ) (S : Finset (List ℕ)) (x : List ℕ) (hx : x ∈ S) :
    ∃ y ∈ prune a b S, y = x ∨ better a b y x := by
  classical
  let T := S.filter fun y => y = x ∨ better a b y x
  have hx' : x ∈ T := Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩
  obtain ⟨y, hy, hm⟩ := T.exists_min_image (fun z => profile z a) ⟨x, hx'⟩
  obtain ⟨ys, yx⟩ := Finset.mem_filter.mp hy
  refine ⟨y, retained.mpr ⟨ys, ?_⟩, yx⟩
  rintro ⟨z, hz, zy⟩
  apply (not_lt_of_ge (hm z (Finset.mem_filter.mpr ⟨hz, ?_⟩))) zy.1
  right
  rcases yx with rfl | h
  · exact zy
  · exact transBetter zy h

private theorem shape_cons {k a s h : ℕ} {x : List ℕ} :
    shape (k+1) a s (h :: x) ↔ h ∈ Finset.range (min a s + 1) ∧ shape k h (s-h) x := by
  simp only [shape, List.length_cons, List.sum_cons, List.isChain_cons_cons,
    Finset.mem_range, ge_iff_le, Nat.lt_succ_iff]
  grind

private theorem spec (k a s b : ℕ) :
    (∀ x ∈ frontier k a s b, shape k a s x) ∧
    (∀ x, shape k a s x → ∃ y ∈ frontier k a s b, y = x ∨ better a b y x) ∧
    (∀ x ∈ frontier k a s b, ∀ y ∈ frontier k a s b, ¬ better a b y x) := by
  induction k generalizing a s b with
  | zero =>
    by_cases hs : s = 0
    · subst s
      simp [frontier, shape, better]
    · simp [frontier, shape, hs, Ne.symm hs]
  | succ k ih =>
    let S := (Finset.range (min a s + 1)).biUnion fun h =>
      (frontier k h (s - h) 0).image (List.cons h)
    rw [frontier]
    change (∀ x ∈ prune a b S, _) ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h, hh, hi⟩ := Finset.mem_biUnion.mp (retained.mp hx).1
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      exact shape_cons.mpr ⟨hh, (ih h (s-h) 0).1 u hu⟩
    · intro x hx
      cases x with
      | nil => simp [shape] at hx
      | cons h u =>
        obtain ⟨hh, hu⟩ := shape_cons.mp hx
        obtain ⟨v, hv, g⟩ := (ih h (s-h) 0).2.1 u hu
        have hv' : h :: v ∈ S :=
          Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
        obtain ⟨y, hy, gy⟩ := coverPrune a b S _ hv'
        refine ⟨y, hy, ?_⟩
        rcases g with rfl | g
        · exact gy
        have ha := (Nat.le_of_lt_succ (Finset.mem_range.mp hh)).trans (min_le_left _ _)
        right
        rcases gy with rfl | gy
        · exact extendBetter ha g
        · exact transBetter gy (extendBetter ha g)
    · intro x hx y hy g
      exact (retained.mp hx).2 ⟨y, (retained.mp hy).1, g⟩

private theorem feasible (k a s : ℕ) : (∃ x, shape k a s x) ↔ s ≤ k * a := by
  induction k generalizing a s with
  | zero => simp [shape, eq_comm]
  | succ k ih =>
    rw [Nat.succ_mul]
    constructor
    · rintro ⟨_ | ⟨h,x⟩, hx⟩
      · simp [shape] at hx
      obtain ⟨hh, hx'⟩ := shape_cons.mp hx
      have ha := (Nat.le_of_lt_succ (Finset.mem_range.mp hh)).trans (min_le_left _ _)
      have ht := ((ih h (s-h)).mp ⟨x, hx'⟩).trans (Nat.mul_le_mul_left k ha)
      omega
    · intro hs
      have ht : s - min a s ≤ k * min a s := by
        rcases le_total a s with h | h
        · rw [min_eq_left h]
          omega
        · rw [min_eq_right h]
          omega
      obtain ⟨x, hx⟩ := (ih _ _).mpr ht
      exact ⟨min a s :: x, shape_cons.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hx⟩⟩

private theorem wins (k a s : ℕ) (x : List ℕ) :
    x ∈ frontier k a s a ↔ shape k a s x ∧
      ∀ y, shape k a s y → paths a x ≤ paths a y := by
  obtain ⟨sound, cover, sep⟩ := spec k a s a
  constructor
  · intro hx
    refine ⟨sound x hx, ?_⟩
    intro y hy
    rw [counts, counts]
    obtain ⟨z, hz, g⟩ := cover y hy
    have h : profile x a ≤ profile z a := by
      by_contra! lt
      apply sep x hx z hz
      refine ⟨lt, ?_⟩
      intro i hi
      obtain ⟨lo, up⟩ := Finset.mem_Icc.mp hi
      rw [le_antisymm up lo]
      exact lt.le
    rcases g with rfl | g
    · exact h
    · exact h.trans g.1.le
  · rintro ⟨hx, hm⟩
    obtain ⟨y, hy, g⟩ := cover x hx
    rcases g with rfl | g
    · exact hy
    have h := hm y (sound y hy)
    rw [counts, counts] at h
    exact (not_lt_of_ge h g.1).elim

end OMA.S_mo_331279_c2

open OMA.S_mo_331279_c2

theorem OMA.solution : type_of% @OMA.S_mo_331279_c2.main := by
  intro k a n hn
  unfold optimalShapes
  refine ⟨?_, wins k a (n-a)⟩
  obtain ⟨sound, cover, _⟩ := spec k a (n-a) a
  constructor
  · rintro ⟨x, hx⟩
    have h := (feasible k a (n-a)).mp ⟨x, sound x hx⟩
    omega
  · intro h
    obtain ⟨x, hx⟩ := (feasible k a (n-a)).mpr (by omega)
    obtain ⟨y, hy, _⟩ := cover x hx
    exact ⟨y, hy⟩
