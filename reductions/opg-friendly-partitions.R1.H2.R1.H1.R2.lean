import OMAReductions.R_opg_friendly_partitions_R1_H2_R1

-- Reduction opg-friendly-partitions.R1.H2.R1.H1.R2
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/175414
-- Cut identities adapted from @Air-crypto in the parent reduction.
-- Source: https://arxiv.org/abs/1706.07292
-- Compare Ma and Yang, Claims 2–6 and 10. We allow arbitrary four-cycles.

/-!
At odd degree 2h+1 minimize the cut over pairs of h-degenerate sides,
without prescribing sizes. Under failure of a friendly partition, the
weak vertices on opposite sides are all tight and completely joined.
Their exchanges preserve optimality. We split by whether some optimal
pair exposes a square of weak vertices. Otherwise each minimum cut
has a triangle or a four-cycle through a weak crossing edge. In both
cases, after a single weak move every core on the enlarged side must
contain the moved vertex and every formerly weak vertex of that side.
The remaining assertions ask for two disjoint cores under these
restrictions. A core here means any nonempty set of minimum internal
degree at least h+1, with no maximality requirement.
-/

namespace OMA.R_opg_friendly_partitions_R1_H2_R1_H1_R2

open OMA.S_opg_friendly_partitions SimpleGraph Finset

/-- A square of weak vertices occurs at some minimum. -/
def H1 : Prop := ∀ h : ℕ, 2 ≤ h → ∃ N : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  N ≤ Fintype.card V → G.IsRegularOfDegree (2*h+1) →
  let d (v : V) (A : Finset V) := ((G.neighborFinset v).filter fun w => w ∈ A).card
  let cut (A : Finset V) := ∑ v ∈ A, d v Aᶜ
  let core (A : Finset V) := A.Nonempty ∧ ∀ v ∈ A, h < d v A
  let peel (A : Finset V) := ∀ U ⊆ A, ¬ core U
  let P := fun A : Finset V => peel A ∧ peel Aᶜ ∧
    ∀ B : Finset V, peel B → peel Bᶜ → cut A ≤ cut B
  let W (A : Finset V) := A.filter fun v => d v A ≤ h
  let swap (A : Finset V) (x y : V) := insert y (A.erase x)
  (∀ A : Finset V, h ≤ A.card → A.card ≤ Aᶜ.card → A.card + h*(h+1) ≤ cut A) →
  (∀ A, P A → (W A).Nonempty ∧ ∀ x ∈ W A, ∀ y ∈ W Aᶜ,
    d x A = h ∧ G.Adj x y ∧ core (insert y A) ∧ P (swap A x y) ∧
        ∀ U ⊆ insert y A, core U → x ∈ U ∧ y ∈ U) →
  (∃ A, P A ∧ 2 ≤ (W A).card ∧ 2 ≤ (W Aᶜ).card) →
  ∃ U T, core U ∧ core T ∧ Disjoint U T

/-- Only stars occur. Each optimal cut exposes a triangle or a four-cycle
through an edge between weak vertices, in one of the two orientations. -/
def H2 : Prop := ∀ h : ℕ, 2 ≤ h → ∃ N : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  N ≤ Fintype.card V → G.IsRegularOfDegree (2*h+1) →
  let d (v : V) (A : Finset V) := ((G.neighborFinset v).filter fun w => w ∈ A).card
  let cut (A : Finset V) := ∑ v ∈ A, d v Aᶜ
  let core (A : Finset V) := A.Nonempty ∧ ∀ v ∈ A, h < d v A
  let peel (A : Finset V) := ∀ U ⊆ A, ¬ core U
  let P := fun A : Finset V => peel A ∧ peel Aᶜ ∧
    ∀ B : Finset V, peel B → peel Bᶜ → cut A ≤ cut B
  let W (A : Finset V) := A.filter fun v => d v A ≤ h
  let swap (A : Finset V) (x y : V) := insert y (A.erase x)
  (∀ A : Finset V, h ≤ A.card → A.card ≤ Aᶜ.card → A.card + h*(h+1) ≤ cut A) →
  (∀ A, P A → (W A).Nonempty ∧ ∀ x ∈ W A, ∀ y ∈ W Aᶜ,
    d x A = h ∧ G.Adj x y ∧ core (insert y A) ∧ P (swap A x y) ∧
        ∀ U ⊆ insert y A, core U → x ∈ U ∧ y ∈ U) →
  (∃ A, P A) →
  (∀ A, P A → (W A).card = 1 ∨ (W Aᶜ).card = 1) →
  let short (A : Finset V) := ∃ x ∈ W A, ∃ y ∈ W Aᶜ, ∃ u ∈ A, G.Adj x u ∧
    (G.Adj u y ∨ ∃ z ∈ W A, z ≠ x ∧ G.Adj u z)
  (∀ A, P A → short A ∨ short Aᶜ) →
  ∃ U T, core U ∧ core T ∧ Disjoint U T

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R1_H2_R1.H1 := by
  classical
  intro square star r hr ho
  obtain ⟨h,rfl⟩ := ho
  have hh : 2 ≤ h := by omega
  obtain ⟨N₁,sq⟩ := square h hh
  obtain ⟨N₂,st⟩ := star h hh
  refine ⟨N₁+N₂+1, ?_⟩
  intro V _ _ G _ size reg expan
  let d (v : V) (A : Finset V) := ((G.neighborFinset v).filter fun w => w ∈ A).card
  let cut (A : Finset V) := ∑ v ∈ A, d v Aᶜ
  let core (A : Finset V) := A.Nonempty ∧ ∀ v ∈ A, h < d v A
  let peel (A : Finset V) := ∀ U ⊆ A, ¬ core U
  let P := fun A : Finset V => peel A ∧ peel Aᶜ ∧
    ∀ B : Finset V, peel B → peel Bᶜ → cut A ≤ cut B
  let W (A : Finset V) := A.filter fun v => d v A ≤ h
  let swap (A : Finset V) (x y : V) := insert y (A.erase x)
  let mass (A : Finset V) := ∑ v ∈ A, d v A
  have degree_inside_mono (v : V) {A B : Finset V} (h : A ⊆ B) :
      d v A ≤ d v B := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, h (Finset.mem_filter.mp hw).2⟩

  have degree_halves (v : V) (A : Finset V) :
      d v A + d v Aᶜ = G.degree v := by
    simpa only [d, Finset.mem_compl, card_neighborFinset_eq_degree] using
      Finset.card_filter_add_card_filter_not (p := fun w => w ∈ A) (s := G.neighborFinset v)
  have degIn_eq_card_filter (v : V) (A : Finset V) :
      d v A = (A.filter fun w => G.Adj v w).card := by
    dsimp only [d]
    congr 1
    ext w
    simp [Finset.mem_filter, mem_neighborFinset, and_comm]

  have degIn_insert (u v : V) (A : Finset V) (hv : v ∉ A) :
      d u (insert v A) = d u A + if G.Adj u v then 1 else 0 := by
    simp only [degIn_eq_card_filter, Finset.filter_insert]
    by_cases h : G.Adj u v
    · simp [h, Finset.card_insert_of_notMem, hv]
    · simp [h]

  have mass_insert (v : V) (A : Finset V) (hv : v ∉ A) :
      mass (insert v A) = mass A + 2 * d v A := by
    dsimp only [mass]
    rw [Finset.sum_insert hv]
    simp_rw [degIn_insert _ v A hv, Finset.sum_add_distrib]
    have hsum : (∑ w ∈ A, if G.Adj w v then (1 : ℕ) else 0) = d v A := by
      rw [degIn_eq_card_filter, show (A.filter fun w => G.Adj v w).card =
        ∑ w ∈ A.filter (fun w => G.Adj v w), (1 : ℕ) by simp, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      exact if_congr (adj_comm G w v) rfl rfl
    rw [hsum]
    simp
    omega

  have mass_add_crossing (A : Finset V) (r : ℕ)
      (reg0 : G.IsRegularOfDegree r) :
      mass A + cut A = r * A.card := by
    dsimp only [mass, cut]
    rw [← Finset.sum_add_distrib]
    simp_rw [degree_halves _ A, show ∀ v, G.degree v = r from reg0]
    simp [Nat.mul_comm]

  have crossing_compl (A : Finset V) : cut Aᶜ = cut A := by
    dsimp only [cut]
    simp_rw [compl_compl, degIn_eq_card_filter, show ∀ s : Finset V, s.card = ∑ _ ∈ s, (1 : ℕ) by simp,
      Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    exact if_congr (adj_comm G w v) rfl rfl

  have bound : ∀ A : Finset V, h ≤ A.card → A.card ≤ Aᶜ.card →
      A.card + h*(h+1) ≤ cut A := by
    have e : (2*h+1-1)/2 = h := by omega
    change ∀ A : Finset V, (2*h+1-1)/2 ≤ A.card → A.card ≤ Aᶜ.card →
      1*A.card + (2*h+1-1)/2*((2*h+1-1)/2+1) ≤ cut A at expan
    simpa only [e, one_mul] using expan
  have add (A : Finset V) (x : V) (hx : x ∉ A) :
      cut (insert x A) + 2*d x A = cut A + (2*h+1) := by
    have h₁ := mass_add_crossing A _ reg
    have h₂ := mass_add_crossing (insert x A) _ reg
    rw [mass_insert _ _ hx, card_insert_of_notMem hx, Nat.mul_add, Nat.mul_one] at h₂
    omega
  have del (A : Finset V) (x : V) (hx : x ∈ A) :
      cut (A.erase x) + (2*h+1) = cut A + 2*d x A := by
    have he := insert_erase hx
    have q := add (A.erase x) x (notMem_erase _ _)
    have z := degIn_insert x x (A.erase x) (notMem_erase _ _)
    rw [he] at z q
    simp only [G.irrefl, if_false, Nat.add_zero] at z
    omega
  have comp (A : Finset V) (x : V) : (A.erase x)ᶜ = insert x Aᶜ := by
    ext z
    simp

  have halves (x : V) (A : Finset V) : d x A + d x Aᶜ = 2*h+1 :=
    (degree_halves x A).trans (reg x)
  have flip (A : Finset V) (ha : P A) : P Aᶜ := by
    refine ⟨ha.2.1, by rw [compl_compl]; exact ha.1, ?_⟩
    rw [crossing_compl]
    exact ha.2.2
  -- A maximum cut gives two peelable sides, even before minimization.
  have existsP : ∃ A, P A := by
    obtain ⟨C, _, maxC⟩ := exists_max_image (univ : Finset (Finset V)) cut univ_nonempty
    have p (A : Finset V) (he : cut A = cut C) : peel A := by
      intro U sub good
      obtain ⟨x,hx⟩ := good.1
      have h₁ := del A x (sub hx)
      have h₂ := maxC (A.erase x) (mem_univ _)
      have h₃ := (good.2 x hx).trans_le (degree_inside_mono x sub)
      omega
    let choices := univ.filter (fun A => peel A ∧ peel Aᶜ)
    have hc : C ∈ choices := mem_filter.mpr ⟨mem_univ _,p C rfl,p Cᶜ (crossing_compl C)⟩
    obtain ⟨A,ha,m⟩ := exists_min_image choices cut ⟨C,hc⟩
    obtain ⟨a,b⟩ := (mem_filter.mp ha).2
    exact ⟨A,a,b,fun B hb hb' => m B (mem_filter.mpr ⟨mem_univ _,hb,hb'⟩)⟩
  have weak (A : Finset V) (ha : P A) : (W A).Nonempty := by
    by_contra emp
    have ne : A.Nonempty := by
      by_contra hn
      have un : Aᶜ = univ := by rw [not_nonempty_iff_eq_empty.mp hn, compl_empty]
      apply ha.2.1 univ (by rw [un])
      refine ⟨card_pos.mp (by rw [card_univ]; omega), ?_⟩
      intro v _
      have hv := halves v univ
      have he : d v (univ : Finset V)ᶜ = 0 := by simp [d]
      omega
    apply ha.1 A (Subset.refl _) ⟨ne,?_⟩
    intro v hv
    exact lt_of_not_ge fun hle => emp ⟨v,mem_filter.mpr ⟨hv,hle⟩⟩
  -- Two disjoint cores can be frozen while minimizing the cut.
  have extend (U T : Finset V) (hu : core U) (ht : core T) (sep : Disjoint U T) :
      ∃ A : Finset V, IsFriendlyPartition G A := by
    let choices := univ.filter (fun A : Finset V => U ⊆ A ∧ T ⊆ Aᶜ)
    have hU : U ∈ choices := mem_filter.mpr ⟨mem_univ _,Subset.refl _,
      fun _ hw => mem_compl.mpr (fun hv => disjoint_left.mp sep hv hw)⟩
    obtain ⟨A,ha,minA⟩ := exists_min_image choices cut ⟨U,hU⟩
    obtain ⟨ua,ta⟩ := (mem_filter.mp ha).2
    refine ⟨A,hu.1.mono ua,ht.1.mono ta,?_⟩
    intro x
    have q := halves x A
    by_cases hx : x ∈ A
    · simp only [hx,iff_true, ← mem_compl]
      change d x Aᶜ ≤ d x A
      by_cases xu : x ∈ U
      · have := (hu.2 x xu).trans_le (degree_inside_mono x ua)
        omega
      have hmin := minA (A.erase x) (mem_filter.mpr ⟨mem_univ _,
        fun z hz => mem_erase.mpr ⟨by rintro rfl; contradiction,ua hz⟩,by
          rw [comp]; exact ta.trans (subset_insert _ _)⟩)
      have := del A x hx
      omega
    · simp only [hx,iff_false, ← mem_compl,compl_compl]
      change d x A ≤ d x Aᶜ
      by_cases xt : x ∈ T
      · have := (ht.2 x xt).trans_le (degree_inside_mono x ta)
        omega
      have hmin := minA (insert x A) (mem_filter.mpr ⟨mem_univ _,
        ua.trans (subset_insert _ _),fun z hz => mem_compl.mpr (by
          intro he
          rcases mem_insert.mp he with rfl|he
          · contradiction
          · exact mem_compl.mp (ta hz) he)⟩)
      have := add A x hx
      omega
  by_contra bad

  -- A vertex in two cores has a common neighbor there: two strict
  -- majorities of the same neighborhood always meet.
  have overlap (U T : Finset V) (hu : core U) (ht : core T) :
      ∃ a ∈ U, a ∈ T ∧ ∃ b ∈ U, b ∈ T ∧ G.Adj a b := by
    have ns : ¬ Disjoint U T := fun sep => bad (extend U T hu ht sep)
    obtain ⟨a,au,at'⟩ := not_disjoint_iff.mp ns
    let X := (G.neighborFinset a).filter fun b => b ∈ U
    let Y := (G.neighborFinset a).filter fun b => b ∈ T
    have ne : ¬ Disjoint X Y := by
      intro dis
      have sub : X ∪ Y ⊆ G.neighborFinset a :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have le := card_le_card sub
      rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree,reg a] at le
      change d a U + d a T ≤ 2*h+1 at le
      have := hu.2 a au
      have := ht.2 a at'
      omega
    obtain ⟨b,bx,by'⟩ := not_disjoint_iff.mp ne
    exact ⟨a,au,at',b,(mem_filter.mp bx).2,(mem_filter.mp by').2,
      (mem_neighborFinset _ _ _).mp (mem_filter.mp bx).1⟩
  -- A move out of a weak vertex must put a core on the opposite side.
  have birth (A : Finset V) (ha : P A) (x : V) (hx : x ∈ W A) :
      ∃ T ⊆ insert x Aᶜ, core T := by
    by_contra! no
    obtain ⟨ax,dx⟩ := mem_filter.mp hx
    have pe : peel (A.erase x) := fun _ sub => ha.1 _ (sub.trans (erase_subset _ _))
    have m := ha.2.2 (A.erase x) pe (by rw [comp]; exact no)
    have := del A x ax
    omega
  -- In fact EVERY new core on either side contains both pivots.
  have force (A : Finset V) (ha : P A) (x y : V) (hx : x ∈ W A) (hy : y ∈ W Aᶜ)
      (U : Finset V) (sub : U ⊆ insert y A) (hu : core U) :
      x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ d x A = h := by
    obtain ⟨T,st',ht⟩ := birth A ha x hx
    obtain ⟨a,au,at',b,bu,bt,e⟩ := overlap U T hu ht
    have loc (v : V) (u : v ∈ U) (t : v ∈ T) : v = x ∨ v = y := by
      rcases mem_insert.mp (sub u) with eq|av
      · exact Or.inr eq
      rcases mem_insert.mp (st' t) with eq|bv
      · exact Or.inl eq
      exact (mem_compl.mp bv av).elim
    have both : x ∈ U ∧ y ∈ U ∧ G.Adj x y := by
      rcases loc a au at' with rfl|rfl <;> rcases loc b bu bt with eq|eq
      all_goals first | exact (e.ne eq.symm).elim |
        subst b; first | exact ⟨au,bu,e⟩ | exact ⟨bu,au,e.symm⟩
    refine ⟨both.1,both.2.1,both.2.2,?_⟩
    have hi := (hu.2 x both.1).trans_le (degree_inside_mono x sub)
    rw [degIn_insert _ _ _ (mem_compl.mp (mem_filter.mp hy).1), if_pos both.2.2] at hi
    exact le_antisymm (mem_filter.mp hx).2 (by omega)
  have tight (A : Finset V) (ha : P A) (x y : V) (hx : x ∈ W A) (hy : y ∈ W Aᶜ) :
      G.Adj x y ∧ d x A = h := by
    obtain ⟨U,sub,hu⟩ := birth Aᶜ (flip A ha) y hy
    rw [compl_compl] at sub
    exact (force A ha x y hx hy U sub hu).2.2

  have reinforced (A : Finset V) (ha : P A) (y : V) (hy : y ∈ W Aᶜ) :
      core (insert y A) := by
    have ny := mem_compl.mp (mem_filter.mp hy).1
    refine ⟨insert_nonempty _ _,?_⟩
    intro z hz
    rw [degIn_insert z y A ny]
    rcases mem_insert.mp hz with rfl|az
    · have := halves z A
      have := (mem_filter.mp hy).2
      omega
    · by_cases lo : d z A ≤ h
      · obtain ⟨e,eq⟩ := tight A ha z y (mem_filter.mpr ⟨az,lo⟩) hy
        rw [if_pos e,eq]
        omega
      · omega
  have swapCompl (A : Finset V) (x y : V) (hx : x ∈ A) (hy : y ∈ Aᶜ) :
      (swap A x y)ᶜ = swap Aᶜ y x := by
    have ny := mem_compl.mp hy
    ext z
    by_cases zx : z = x
    · subst z
      have ne : x ≠ y := by rintro rfl; contradiction
      simp [swap,ne]
    by_cases zy : z = y
    · subst z
      simp [swap,zx]
    simp [swap,zx,zy]
  have swapped (A : Finset V) (ha : P A) (x y : V) (hx : x ∈ W A) (hy : y ∈ W Aᶜ) :
      peel (swap A x y) ∧ cut (swap A x y) = cut A ∧ y ∈ W (swap A x y) := by
    have ax := (mem_filter.mp hx).1
    have by' := (mem_filter.mp hy).1
    have ny := mem_compl.mp by'
    have ns : y ∉ A.erase x := fun hw => ny (mem_erase.mp hw).2
    obtain ⟨e,dx⟩ := tight A ha x y hx hy
    have dy := (tight Aᶜ (flip A ha) y x hy (by rwa [compl_compl])).2
    have r := degIn_insert y x (A.erase x) (notMem_erase _ _)
    rw [insert_erase ax, if_pos e.symm] at r
    have s := halves y A
    have k : d y (A.erase x) = h := by omega
    refine ⟨?_,?_,?_⟩
    · intro U sub hu
      have le : U ⊆ insert y A := sub.trans (insert_subset_insert y (erase_subset _ _))
      have xu := (force A ha x y hx hy U le hu).1
      rcases mem_insert.mp (sub xu) with eq|mx
      · exact e.ne eq
      · exact notMem_erase _ _ mx
    · have := del A x ax
      have := add (A.erase x) y ns
      change cut (insert y (A.erase x)) = cut A
      omega
    · refine mem_filter.mpr ⟨mem_insert_self _ _,?_⟩
      change d y (insert y (A.erase x)) ≤ h
      rw [degIn_insert y y _ ns, k]
      simp
  have stays (A : Finset V) (ha : P A) (x y : V) (hx : x ∈ W A) (hy : y ∈ W Aᶜ) :
      P (swap A x y) := by
    obtain ⟨p,eq,_⟩ := swapped A ha x y hx hy
    refine ⟨p,?_,?_⟩
    · rw [swapCompl A x y (mem_filter.mp hx).1 (mem_filter.mp hy).1]
      exact (swapped Aᶜ (flip A ha) y x hy (by rwa [compl_compl])).1
    · rw [eq]
      exact ha.2.2

  -- Find a neighbor of the weak set by peeling its complement within A.
  -- Unless we see a short cycle, this neighbor becomes weak in the swap.
  have sprout (A : Finset V) (ha : P A) :
      ∃ x ∈ W A, ∃ u ∈ A, G.Adj x u ∧ ∀ y ∈ W Aᶜ,
        G.Adj u y ∨ (∃ z ∈ W A, z ≠ x ∧ G.Adj u z) ∨ u ∈ W (swap A x y) := by
    obtain ⟨y₀,hy₀⟩ := weak Aᶜ (flip A ha)
    let R := A \ W A
    by_cases ne : R.Nonempty
    · have small : ∃ u ∈ R, d u R ≤ h := by
        by_contra! hc
        exact ha.1 R sdiff_subset ⟨ne,hc⟩
      obtain ⟨u,ur,du⟩ := small
      obtain ⟨ua,nu⟩ := mem_sdiff.mp ur
      have touch : ∃ x ∈ W A, G.Adj x u := by
        by_contra! no
        have le : d u A ≤ d u R := by
          apply card_le_card
          intro z hz
          obtain ⟨zu,za⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨zu,mem_sdiff.mpr ⟨za,fun w =>
            no z w ((mem_neighborFinset _ _ _).mp zu).symm⟩⟩
        exact nu (mem_filter.mpr ⟨ua,le.trans du⟩)
      obtain ⟨x,hx,e⟩ := touch
      refine ⟨x,hx,u,ua,e,?_⟩
      intro y hy
      by_cases uy : G.Adj u y
      · exact Or.inl uy
      right
      by_cases many : ∃ z ∈ W A, z ≠ x ∧ G.Adj u z
      · exact Or.inl many
      have le : d u (A.erase x) ≤ d u R := by
        apply card_le_card
        intro z hz
        obtain ⟨zu,ze⟩ := mem_filter.mp hz
        obtain ⟨zx,za⟩ := mem_erase.mp ze
        exact mem_filter.mpr ⟨zu,mem_sdiff.mpr ⟨za,fun w =>
          many ⟨z,w,zx,(mem_neighborFinset _ _ _).mp zu⟩⟩⟩
      have ny : y ∉ A.erase x := fun he => mem_compl.mp (mem_filter.mp hy).1 (mem_erase.mp he).2
      right
      refine mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,ua⟩),?_⟩
      change d u (insert y (A.erase x)) ≤ h
      rw [degIn_insert _ _ _ ny, if_neg uy,Nat.add_zero]
      exact le.trans du
    · obtain ⟨x,hx⟩ := weak A ha
      have pos : 0 < d x A := by rw [(tight A ha x y₀ hx hy₀).2]; omega
      obtain ⟨u,hu⟩ := card_pos.mp pos
      obtain ⟨e,ua⟩ := mem_filter.mp hu
      have wu : u ∈ W A := by
        by_contra no
        exact ne ⟨u,mem_sdiff.mpr ⟨ua,no⟩⟩
      exact ⟨x,hx,u,ua,(mem_neighborFinset _ _ _).mp e,
        fun y hy => Or.inl (tight A ha u y wu hy).1⟩

  have rules : ∀ A, P A → (W A).Nonempty ∧ ∀ x ∈ W A, ∀ y ∈ W Aᶜ,
      d x A = h ∧ G.Adj x y ∧ core (insert y A) ∧ P (swap A x y) ∧
        ∀ U ⊆ insert y A, core U → x ∈ U ∧ y ∈ U := by
    intro A ha
    refine ⟨weak A ha,?_⟩
    intro x hx y hy
    have t := tight A ha x y hx hy
    refine ⟨t.2,t.1,reinforced A ha y hy,stays A ha x y hx hy,?_⟩
    intro U sub hu
    have j := force A ha x y hx hy U sub hu
    exact ⟨j.1,j.2.1⟩
  suffices ∃ U T, core U ∧ core T ∧ Disjoint U T by
    obtain ⟨U,T,hu,ht,dis⟩ := this
    exact bad (extend U T hu ht dis)
  by_cases hit : ∃ A, P A ∧ 2 ≤ (W A).card ∧ 2 ≤ (W Aᶜ).card
  · exact sq V G (by omega) reg bound rules hit
  have stars (A : Finset V) (ha : P A) : (W A).card = 1 ∨ (W Aᶜ).card = 1 := by
    have := card_pos.mpr (weak A ha)
    have := card_pos.mpr (weak Aᶜ (flip A ha))
    by_contra hne
    exact hit ⟨A,ha,by omega,by omega⟩
  apply st V G (by omega) reg bound rules existsP stars
  intro A ha
  obtain ⟨x,hx,u,ua,xu,p⟩ := sprout A ha
  obtain ⟨y,hy,v,vb,yv,q⟩ := sprout Aᶜ (flip A ha)
  have ax := (mem_filter.mp hx).1
  have by' := (mem_filter.mp hy).1
  have hx' : x ∈ W Aᶜᶜ := by rwa [compl_compl]
  rcases p y hy with tri|cycle|wu
  · exact Or.inl ⟨x,hx,y,hy,u,ua,xu,Or.inl tri⟩
  · exact Or.inl ⟨x,hx,y,hy,u,ua,xu,Or.inr cycle⟩
  rcases q x hx' with tri|cycle|wv
  · exact Or.inr ⟨y,hy,x,hx',v,vb,yv,Or.inl tri⟩
  · exact Or.inr ⟨y,hy,x,hx',v,vb,yv,Or.inr cycle⟩
  -- Otherwise the exchanged pair exposes a square of weak vertices.
  have left : 1 < (W (swap A x y)).card := one_lt_card.mpr
    ⟨u,wu,y,(swapped A ha x y hx hy).2.2,fun eq => mem_compl.mp by' (eq ▸ ua)⟩
  have right : 1 < (W (swap A x y)ᶜ).card := by
    rw [swapCompl A x y ax by']
    exact one_lt_card.mpr ⟨v,wv,x,(swapped Aᶜ (flip A ha) y x hy hx').2.2,
      fun eq => mem_compl.mp vb (eq.symm ▸ ax)⟩
  exact (hit ⟨_,stays A ha x y hx hy,left,right⟩).elim

end OMA.R_opg_friendly_partitions_R1_H2_R1_H1_R2
