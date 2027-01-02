import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1_H1_R1

/-!
# A finite case of Vizing's domination conjecture

`GraphBits.orderTen` proves the conjectured bound against any finite graph
when the other graph has domination number four and order at most ten.
The proof only enumerates this factor. Both enumeration and discharge of
the cases are justified here by ordinary kernel reduction.

1. Charge two projections at a time. This uses Doublet's independent-set
   argument as presented in Shiwei Chen, Lemma 2.1,
   https://hexagonmath.org/pdf/2612.05891v1 .
2. For a leaf obstruction use a relative form of the Sun–Brešar theorem.
   The local proof adapts the Lean argument in the imported
   reduction. The global scheduling lemma is imported directly.
3. Maximize the closed neighborhood matrix in lexicographic order.
   A swap yields the ordering condition. Adding any missing edge yields
   three centers covering the graph, which gives a witness for that edge.
4. Enumerate these matrices with one bit per possible assignment. When
   storing the surviving assignments at lower indices, check for collisions
   and lost bits. The proposed widths and shifts need no correctness assumption.
5. For each graph except the five leaf labelings, verify a list of four or
   eight nested pairs against every subset of rows, again with one bit per
   possible subset. The ten-vertex case is split into 24 batches.

For the known small-order result see Mika Han, aiXiv:2611.03001. The
enumeration, charge search, verification code and leaf construction here
were developed separately.
-/

open SimpleGraph Finset
namespace PairedDomination
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Two layers of service. A column outside both layers must see a double
column, and a column outside the inner layer must see at least a single one. -/
theorem two (H : SimpleGraph β) (X Z : Finset β) (hx : X ⊆ Z)
    (h1 : ∀ y ∉ Z, ∃ z ∈ X, H.Adj y z)
    (h2 : ∀ y ∉ X, ∃ z ∈ Z, H.Adj y z) :
    2 * H.dominationNumber ≤ X.card + Z.card := by
  classical
  let U := Z.filter fun y => y ∉ X ∧ ∀ z ∈ X, ¬ H.Adj y z
  let S := U.powerset.filter fun I => ∀ y ∈ I, ∀ z ∈ I, ¬ H.Adj y z
  have hs : ∅ ∈ S := by simp [S]
  obtain ⟨I, hi, hmax⟩ := exists_max_image S Finset.card ⟨_, hs⟩
  obtain ⟨hiu, hind⟩ := mem_filter.mp hi
  have hsub : I ⊆ U := mem_powerset.mp hiu
  have hIZ : I ⊆ Z := hsub.trans (filter_subset _ _)
  have a : H.dominationNumber ≤ (X ∪ I).card := by
    apply dominationNumber_le_of_isDominating
    intro y
    by_cases hy : y ∈ X ∪ I
    · exact Or.inl hy
    right
    by_contra! he
    have hmiss (z) (hz : z ∈ X) : ¬ H.Adj y z :=
      he z (mem_union_left _ hz)
    have hz : y ∈ Z := by
      by_contra h
      obtain ⟨z, hz, ha⟩ := h1 y h
      exact hmiss z hz ha
    rw [mem_union, not_or] at hy
    have hyU : y ∈ U := mem_filter.mpr ⟨hz, hy.1, hmiss⟩
    have hI : insert y I ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hyU hsub), ?_⟩
      intro v hv w hw
      rcases mem_insert.mp hv with rfl | hvi <;> rcases mem_insert.mp hw with rfl | hwi
      · exact H.loopless.irrefl _
      · exact he _ (mem_union_right _ hwi)
      · exact fun h => he _ (mem_union_right _ hvi) h.symm
      · exact hind _ hvi _ hwi
    have := hmax _ hI
    rw [card_insert_of_notMem hy.2] at this
    omega
  have b : H.dominationNumber ≤ (Z \ I).card := by
    apply dominationNumber_le_of_isDominating
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨z, hz, had⟩ := h2 y (mem_filter.mp (hsub hy)).2.1
      exact .inr ⟨z, mem_sdiff.mpr ⟨hz, fun h => hind _ hy _ h had⟩, had⟩
    by_cases hz : y ∈ Z
    · exact .inl (mem_sdiff.mpr ⟨hz, hy⟩)
    obtain ⟨z, h, had⟩ := h1 y hz
    exact .inr ⟨z, mem_sdiff.mpr ⟨hx h, fun h' => (mem_filter.mp (hsub h')).2.1 h⟩, had⟩
  have := card_union_le X I
  have := card_sdiff_add_card_eq_card hIZ
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a9ceb3334d560fe2a3b1995d1de6cdfa1842898/reductions/VizingConjecture.vizing_conjecture.R3.H2.R2.H2.R1.lean (via LTS Wiki)
/- The following relative version of the local Sun–Brešar lemma adapts
the proof in the imported reduction R3.H2.R2.H2.R1.
Only the singleton types and a witness for every pair must be covered.
We use the original author's scheduling proof unchanged via its theorem. -/
namespace RelativeThree

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α) (a b c : α)

private def vzv : Fin 3 → α := ![a, b, c]

open Classical in
private noncomputable def vzτ (x : α) : Finset (Fin 3) :=
  if x = a then {0} else if x = b then {1} else if x = c then {2} else
    univ.filter fun i => G.Adj x (vzv a b c i)

open Classical in
private noncomputable def vzU (y : β) : Finset (Fin 3) :=
  univ.filter fun i => ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i}

open Classical in
private noncomputable def vzA (y : β) : Finset (Finset (Fin 3)) :=
  univ.filter fun S => S.card = min (W y).card 3 ∧ ∀ x ∈ W y, (S ∩ vzτ G a b c x).Nonempty

open Classical in
private noncomputable def vzL (y : β) : Finset (Finset (Fin 3)) :=
  (vzA G W a b c y).filter fun S => vzU G H W a b c y = ∅ ∨ (S ∩ vzU G H W a b c y).Nonempty

private def vzStatic (y : β) : Prop := ∃ S ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ S

private def vzLate (y : β) : Prop := ¬ vzStatic G H W a b c y ∧
  (((W y).card = 1 ∧ vzU G H W a b c y = univ ∧ ∀ y', H.Adj y y' → (W y').card ≤ 1) ∨
   ((W y).card = 2 ∧ (∀ x ∈ W y, x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧ (vzU G H W a b c y).card = 2 ∧
     ∀ y', H.Adj y y' → vzStatic G H W a b c y'))

open Classical in
private noncomputable def vzk (y : β) : Fin 3 :=
  if vzStatic G H W a b c y then 0 else if vzLate G H W a b c y then 2 else 1

private def vzGood (y y' : β) : Prop :=
  H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
    (∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s') ∧
    (vzk G H W a b c y' = 1 → ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s')

open Classical in
private noncomputable def vzw (y : β) : β :=
  if h : ∃ y', vzGood G H W a b c y y' then h.choose else y

lemma f3_two (T : Finset (Fin 3)) (k : Fin 3) (h0 : T ≠ ∅) (hk : k ∉ T)
    (h : ∀ i, i ≠ k → T ≠ {i}) : T = univ.erase k := by
  revert T k; decide

lemma f3_card2 (s : Finset (Fin 3)) (h : s.card = 2) : ∃ d, s = univ.erase d := by
  revert s; decide

lemma f3_erase_card (d : Fin 3) : (univ.erase d).card = 2 := by
  revert d; decide

lemma f3_meet (T : Finset (Fin 3)) (d : Fin 3) (h0 : T ≠ ∅) (h1 : T ≠ {d}) :
    (univ.erase d ∩ T).Nonempty := by
  revert T d; decide

lemma f3_meet2 (U : Finset (Fin 3)) (d : Fin 3) (h : 2 ≤ U.card) :
    (univ.erase d ∩ U).Nonempty := by
  revert U d; decide

lemma f3_le1 (U : Finset (Fin 3)) (h : U.card ≤ 1) :
    ∃ d1 d2, d1 ≠ d2 ∧ d1 ∉ U ∧ d2 ∉ U := by
  revert U; decide

lemma f3_third (e f g : Fin 3) (h1 : e ≠ f) (h2 : g ≠ e) (h3 : g ≠ f) (h4 : e ≠ 2)
    (h5 : g ≠ 2) : f = 2 := by
  revert e f g; decide

lemma f3_exists_third (e f : Fin 3) : ∃ g, g ≠ e ∧ g ≠ f := by
  revert e f; decide

lemma f3_cup1 (e : Fin 3) : ({e} ∪ univ.erase e : Finset (Fin 3)) = univ := by
  revert e; decide

lemma f3_inter (U U' : Finset (Fin 3)) (h : 2 ≤ U.card) (h' : 2 ≤ U'.card) :
    (U ∩ U').Nonempty := by
  revert U U'; decide

lemma f3_cup2 (d d' : Fin 3) (h : d ≠ d') : (univ.erase d ∪ univ.erase d' : Finset (Fin 3)) = univ := by
  revert d d'; decide

lemma f3_diff (U s : Finset (Fin 3)) (hU : U.card = 2) (h : (s ∩ U).Nonempty) :
    (U \ s).card ≤ 1 := by
  revert U s; decide

lemma f3_diff_univ (s : Finset (Fin 3)) (h : 2 ≤ s.card) : (univ \ s).card ≤ 1 := by
  revert s; decide

lemma f3_pick (c0 c1 c2 : Fin 3) (h0 : c0 ≠ 0) (h1 : c1 ≠ 1) (h2 : c2 ≠ 2) :
    ∃ d, ∀ i, i = d ∨ c0 = i ∨ c1 = i ∨ c2 = i := by
  revert c0 c1 c2; decide

variable {G a b c}

omit [Fintype α] in
lemma vz_no_pair (hG : G.dominationNumber = 3) (u u' : α) :
    ∃ z, z ≠ u ∧ ¬ G.Adj z u ∧ z ≠ u' ∧ ¬ G.Adj z u' := by
  by_contra hcon
  push Not at hcon
  have hdom : G.IsDominating (({u, u'} : Finset α) : Set α) := by
    intro z
    by_cases h1 : z = u
    · exact .inl (by simp [h1])
    by_cases h2 : G.Adj z u
    · exact .inr ⟨u, by simp, h2⟩
    by_cases h3 : z = u'
    · exact .inl (by simp [h3])
    exact .inr ⟨u', by simp, hcon z h1 h2 h3⟩
  have h := dominationNumber_le_of_isDominating G _ hdom
  have := card_le_two (a := u) (b := u')
  omega

variable (hG : G.dominationNumber = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
include hG hN

omit [Fintype α] [DecidableEq α] hG in
lemma vz_ca : c ≠ a ∧ c ≠ b ∧ ¬ G.Adj c a ∧ ¬ G.Adj c b := by
  have h := (hN c).not.2 (by simp)
  push Not at h
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

omit [Fintype α] in
lemma vz_ab : a ≠ b := by
  intro hab
  subst hab
  obtain ⟨z, h1, h2, h3, h4⟩ := vz_no_pair hG a c
  have := (hN z).2 h3
  tauto

omit [Fintype α] [DecidableEq α] hG in
lemma vz_cover (x : α) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : G.Adj x a ∨ G.Adj x b := by
  have := (hN x).2 hc
  tauto


omit [Fintype α] hG hN in
lemma vz_tau_a : vzτ G a b c a = {0} := by simp [vzτ]

lemma vz_tau_b : vzτ G a b c b = {1} := by simp [vzτ, (vz_ab hG hN).symm]

omit [Fintype α] hG in
lemma vz_tau_c : vzτ G a b c c = {2} := by
  have h := vz_ca hN
  simp [vzτ, h.1, h.2.1]

lemma vz_tau_v (i : Fin 3) : vzτ G a b c (vzv a b c i) = {i} := by
  fin_cases i
  · exact vz_tau_a
  · exact vz_tau_b hG hN
  · exact vz_tau_c hN

omit [Fintype α] hG hN in
lemma vz_tau_out {x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (i : Fin 3) :
    i ∈ vzτ G a b c x ↔ G.Adj x (vzv a b c i) := by
  simp [vzτ, ha, hb, hc]

omit [Fintype α] [DecidableEq α] hG hN in
lemma vz_I_or (x : α) : (∃ i, x = vzv a b c i) ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  by_cases ha : x = a
  · exact .inl ⟨0, ha⟩
  by_cases hb : x = b
  · exact .inl ⟨1, hb⟩
  by_cases hc : x = c
  · exact .inl ⟨2, hc⟩
  exact .inr ⟨ha, hb, hc⟩

lemma vz_tau_ne (x : α) : vzτ G a b c x ≠ ∅ := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN]; simp
  · intro h
    rcases vz_cover hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T2 {x : α} (h : vzτ G a b c x = {2}) : x = c := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    rw [singleton_inj.1 h]; rfl
  · exfalso
    rcases vz_cover hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T3 {x : α} {i j : Fin 3} (h : vzτ G a b c x = {i}) (hji : j ≠ i)
    (hadj : G.Adj x (vzv a b c j)) : x = vzv a b c i ∧ i ≠ 2 ∧ j ≠ 2 := by
  have hca := vz_ca hN
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    obtain rfl := singleton_inj.1 h
    refine ⟨rfl, ?_, ?_⟩
    · rintro rfl
      fin_cases j <;> simp_all [vzv, G.adj_comm]
    · rintro rfl
      fin_cases l <;> simp_all [vzv, G.adj_comm]
  · have := (vz_tau_out ha hb hc j).2 hadj
    rw [h, mem_singleton] at this
    exact (hji this).elim

lemma vz_T4 {i j : Fin 3} (hij : i ≠ j) (hadj : G.Adj (vzv a b c i) (vzv a b c j)) :
    ∃ u, u ≠ vzv a b c i ∧ vzτ G a b c u = {i} := by
  obtain ⟨-, hi2, hj2⟩ := vz_T3 hG hN (vz_tau_v hG hN i) hij.symm hadj
  have hca := vz_ca hN
  have hab := vz_ab hG hN
  have key : ∀ p q k : Fin 3, p ≠ q → p ≠ 2 → q ≠ 2 → G.Adj (vzv a b c p) (vzv a b c q) →
      k = 2 → ∃ u, u ≠ vzv a b c p ∧ vzτ G a b c u = {p} := by
    intro p q k hpq hp hq hadj' hk
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := vz_no_pair hG (vzv a b c q) (vzv a b c 2)
    have hzp : z ≠ vzv a b c p := by
      rintro rfl
      exact hz2 hadj'
    have hzI : z ≠ a ∧ z ≠ b ∧ z ≠ c := by
      fin_cases p <;> fin_cases q <;> simp_all [vzv]
    refine ⟨z, hzp, ?_⟩
    ext l
    rw [vz_tau_out hzI.1 hzI.2.1 hzI.2.2, mem_singleton]
    have hcov := vz_cover hN z hzI.1 hzI.2.1 hzI.2.2
    fin_cases p <;> fin_cases q <;> fin_cases l <;> simp_all [vzv]
  exact key i j 2 hij hi2 hj2 hadj rfl

end

private def Serves (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (x : α) : Prop :=
  ∀ y, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y'

private def Relax (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (a b c : α) : Prop :=
  (∀ x i, vzτ G a b c x = {i} → Serves G H W x) ∧
  ∀ u v, ∃ z, Serves G H W z ∧ z ≠ u ∧ ¬ G.Adj z u ∧ z ≠ v ∧ ¬ G.Adj z v

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {G : SimpleGraph α} {H : SimpleGraph β} {W : β → Finset α} {a b c : α}
  (hG : G.dominationNumber = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
  (hdom : Relax G H W a b c)

lemma vz_U_mem {i : Fin 3} {y : β} : i ∈ vzU G H W a b c y ↔
    ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i} := by
  simp [vzU]

lemma vz_U_W {i : Fin 3} {y : β} {x : α} (hi : i ∈ vzU G H W a b c y) (hx : x ∈ W y) :
    vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y (.inl rfl) x hx

lemma vz_U_nb {i : Fin 3} {y y' : β} {x : α} (hi : i ∈ vzU G H W a b c y) (h : H.Adj y y')
    (hx : x ∈ W y') : vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y' (.inr h) x hx

omit [Fintype β] [DecidableEq β] in
lemma vz_A_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzA G W a b c y ↔
    s.card = min (W y).card 3 ∧ ∀ x ∈ W y, (s ∩ vzτ G a b c x).Nonempty := by
  simp [vzA]

lemma vz_L_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzL G H W a b c y ↔
    s ∈ vzA G W a b c y ∧ (vzU G H W a b c y = ∅ ∨ (s ∩ vzU G H W a b c y).Nonempty) := by
  rw [vzL, mem_filter]

lemma vz_k0 {y : β} : vzk G H W a b c y = 0 ↔ vzStatic G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

lemma vz_k2 {y : β} : vzk G H W a b c y = 2 ↔ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all [vzLate]

lemma vz_k1 {y : β} : vzk G H W a b c y = 1 ↔
    ¬ vzStatic G H W a b c y ∧ ¬ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

include hdom in
lemma vz_D3a {i : Fin 3} {y : β} {u : α} (hi : i ∈ vzU G H W a b c y)
    (hu : vzτ G a b c u = {i}) : ∃ x ∈ W y, G.Adj u x := by
  rcases hdom.1 u i hu y with h | h | ⟨y', hy', h⟩
  · exact (vz_U_W hi h hu).elim
  · exact h
  · exact (vz_U_nb hi hy' h hu).elim

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
lemma vz_D3b {y : β} {z : α} (hs : Serves G H W z) (hz : ∀ x ∈ W y, z ≠ x ∧ ¬ G.Adj z x) :
    ∃ y', H.Adj y y' ∧ z ∈ W y' := by
  rcases hs y with h | ⟨x, hx, h⟩ | h
  · exact ((hz z h).1 rfl).elim
  · exact ((hz x hx).2 h).elim
  · exact h

omit [Fintype α] [DecidableEq α] in
lemma vz_two_cover (s : Finset α) (u0 : α) (h : s.card ≤ 2) :
    ∃ u u', ∀ x ∈ s, x = u ∨ x = u' := by
  classical
  rcases Nat.lt_or_ge s.card 2 with h1 | h1
  · rcases Nat.lt_or_ge s.card 1 with h0 | h0
    · refine ⟨u0, u0, fun x hx => ?_⟩
      have h0' : s.card = 0 := by omega
      rw [card_eq_zero.1 h0'] at hx
      simp at hx
    · obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : s.card = 1)
      exact ⟨u, u, fun x hx => by rw [hu] at hx; exact .inl (mem_singleton.1 hx)⟩
  · obtain ⟨u, u', -, hu⟩ := card_eq_two.1 (by omega : s.card = 2)
    refine ⟨u, u', fun x hx => ?_⟩
    rw [hu] at hx
    simpa using hx

include hdom in
omit [Fintype α] [Fintype β] [DecidableEq β] in
lemma vz_D3c {y : β} (h : (W y).card ≤ 2) : ∃ y', H.Adj y y' ∧ (W y').Nonempty := by
  obtain ⟨u, u', hu⟩ := vz_two_cover (W y) a h
  obtain ⟨z, hsz, h1, h2, h3, h4⟩ := hdom.2 u u'
  obtain ⟨y', hy', hz⟩ := vz_D3b hsz (y := y) (z := z) fun x hx => by
    rcases hu x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  exact ⟨y', hy', z, hz⟩

include hG hN hdom in
lemma vz_zlem {y : β} (k : Fin 3) (u : α) (hU : ∀ i, i ≠ k → i ∈ vzU G H W a b c y)
    (hW : ∀ x ∈ W y, x = u ∨ x = vzv a b c k) :
    ∃ y', H.Adj y y' ∧ ∃ z ∈ W y', vzτ G a b c z = univ.erase k := by
  obtain ⟨z, hsz, h1, h2, h3, h4⟩ := hdom.2 u (vzv a b c k)
  obtain ⟨y', hy', hz⟩ := vz_D3b hsz (y := y) (z := z) fun x hx => by
    rcases hW x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  refine ⟨y', hy', z, hz, ?_⟩
  have hne : ∀ i, i ≠ k → vzτ G a b c z ≠ {i} := fun i hi => vz_U_nb (hU i hi) hy' hz
  rcases vz_I_or (a := a) (b := b) (c := c) z with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · have hlk : l ≠ k := fun e => h3 (e ▸ rfl)
    exact (hne l hlk (vz_tau_v hG hN l)).elim
  · refine f3_two _ k (vz_tau_ne hG hN z) ?_ hne
    rw [vz_tau_out ha hb hc]
    exact h4


include hG hN hdom in
lemma vz_ns_size {y : β} (hns : ¬ vzStatic G H W a b c y) :
    1 ≤ (W y).card ∧ (W y).card ≤ 2 := by
  by_contra hcon
  apply hns
  rcases Nat.lt_or_ge (W y).card 1 with h0 | h3
  · have hW : W y = ∅ := card_eq_zero.1 (by omega)
    have hU : vzU G H W a b c y = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨x, hx, -⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
      simp [hW] at hx
    refine ⟨∅, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hW], by simp [hW]⟩, .inl hU⟩, by simp [hU]⟩
  · have h3 : 3 ≤ (W y).card := by omega
    refine ⟨univ, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp; omega, fun x _ => ?_⟩, ?_⟩, subset_univ _⟩
    · rw [univ_inter]
      exact nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · exact .inr (by rw [univ_inter]; exact nonempty_iff_ne_empty.2 hU)

include hG hN hdom in
lemma vz_ns1 {y : β} {x : α} (hns : ¬ vzStatic G H W a b c y) (hW : W y = {x}) :
    vzU G H W a b c y ⊆ vzτ G a b c x ∧ 2 ≤ (vzU G H W a b c y).card ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e} := by
  have hxW : x ∈ W y := by rw [hW]; exact mem_singleton_self x
  have hsub : vzU G H W a b c y ⊆ vzτ G a b c x := by
    intro i hi
    obtain ⟨x', hx', hadj⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
    rw [hW, mem_singleton] at hx'
    subst hx'
    have hne := vz_U_W hi hxW
    rcases vz_I_or (a := a) (b := b) (c := c) x' with ⟨j, rfl⟩ | ⟨ha, hb, hc⟩
    · have hji : j ≠ i := fun e => hne (e ▸ vz_tau_v hG hN j)
      obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hji.symm hadj
      obtain ⟨x'', hx'', hadj2⟩ := vz_D3a hdom hi hτu
      rw [hW, mem_singleton] at hx''
      subst hx''
      exact (hu (vz_T3 hG hN hτu hji hadj2).1).elim
    · exact (vz_tau_out ha hb hc i).2 hadj.symm
  have hm : (W y).card = 1 := by rw [hW]; rfl
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    apply hns
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 1 with h0 | h1
    · have hU : vzU G H W a b c y = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
      refine ⟨{e}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inl hU⟩,
        by simp [hU]⟩
      rw [hW, mem_singleton] at hx'
      subst hx'
      exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, he⟩⟩
    · obtain ⟨i, hi⟩ := card_eq_one.1 (by omega : (vzU G H W a b c y).card = 1)
      have hix : i ∈ vzτ G a b c x := hsub (by rw [hi]; exact mem_singleton_self i)
      refine ⟨{i}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ?_⟩,
        by rw [hi]⟩
      · rw [hW, mem_singleton] at hx'
        subst hx'
        exact ⟨i, mem_inter.2 ⟨mem_singleton_self i, hix⟩⟩
      · rw [hi]; simp
  refine ⟨hsub, h2, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨hA, hL⟩ := vz_L_mem.1 hs
    obtain ⟨hc, -⟩ := vz_A_mem.1 hA
    rw [hm] at hc
    obtain ⟨e, rfl⟩ := card_eq_one.1 hc
    rcases hL with hU | ⟨i, hi⟩
    · rw [hU] at h2; simp at h2
    · rw [mem_inter, mem_singleton] at hi
      obtain ⟨rfl, hi⟩ := hi
      exact ⟨i, hi, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ⟨e, by simp [he]⟩⟩
    rw [hW, mem_singleton] at hx'
    subst hx'
    exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hsub he⟩⟩

include hG hN hdom in
lemma vz_bad2 {y : β} {p q : α} {e f g : Fin 3} (hW : W y = {p, q})
    (hp : vzτ G a b c p = {e}) (hq : vzτ G a b c q = {f}) (hef : e ≠ f) (hge : g ≠ e)
    (hgf : g ≠ f) (hg : g ∈ vzU G H W a b c y) (hadj : G.Adj (vzv a b c g) p) : False := by
  obtain ⟨rfl, he2, hg2⟩ := vz_T3 hG hN hp hge hadj.symm
  have hf2 : f = 2 := f3_third e f g hef hge hgf he2 hg2
  subst hf2
  have hqc : q = vzv a b c 2 := vz_T2 hG hN hq
  obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hge hadj
  obtain ⟨x, hx, hux⟩ := vz_D3a hdom hg hτu
  rw [hW, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu (vz_T3 hG hN hτu hge.symm hux).1
  · rw [hqc] at hux
    exact hu (vz_T3 hG hN hτu hgf.symm hux).1

include hG hN hdom in
lemma vz_ns2 {y : β} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2) :
    2 ≤ (vzU G H W a b c y).card ∧
      (∀ i, i ∉ vzU G H W a b c y → ∃ p ∈ W y, vzτ G a b c p = {i}) ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ d ∈ vzU G H W a b c y, s = univ.erase d := by
  obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
  have hpW : p ∈ W y := by rw [hW]; simp
  have hqW : q ∈ W y := by rw [hW]; simp
  have hA : ∀ d, d ∈ vzU G H W a b c y → univ.erase d ∈ vzA G W a b c y := by
    intro d hd
    refine vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl, fun x hx => ?_⟩
    exact f3_meet _ d (vz_tau_ne hG hN x) (vz_U_W hd hx)
  have hP : ∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨ vzτ G a b c q = {d} := by
    intro d
    by_contra hcon
    push Not at hcon
    obtain ⟨hdU, hdp, hdq⟩ := hcon
    apply hns
    have hsub : vzU G H W a b c y ⊆ univ.erase d := fun i hi =>
      mem_erase.2 ⟨fun e => hdU (e ▸ hi), mem_univ i⟩
    refine ⟨univ.erase d, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl,
      fun x hx => ?_⟩, ?_⟩, hsub⟩
    · rw [hW, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdp
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdq
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hU
        exact .inr ⟨i, mem_inter.2 ⟨hsub hi, hi⟩⟩
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    obtain ⟨d1, d2, h12, h1, h2⟩ := f3_le1 (vzU G H W a b c y) (by omega)
    have key : ∀ (p q : α) (e f : Fin 3), W y = {p, q} → vzτ G a b c p = {e} →
        vzτ G a b c q = {f} → e ≠ f → (∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨
          vzτ G a b c q = {d}) → False := by
      intro p q e f hW' hp hq hef hP'
      obtain ⟨g, hge, hgf⟩ := f3_exists_third e f
      have hg : g ∈ vzU G H W a b c y := by
        rcases hP' g with h | h | h
        · exact h
        · exact (hge (singleton_inj.1 (h.symm.trans hp))).elim
        · exact (hgf (singleton_inj.1 (h.symm.trans hq))).elim
      obtain ⟨x, hx, hadj⟩ := vz_D3a hdom hg (vz_tau_v hG hN g)
      rw [hW', mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact vz_bad2 hG hN hdom hW' hp hq hef hge hgf hg hadj
      · rw [pair_comm] at hW'
        exact vz_bad2 hG hN hdom hW' hq hp hef.symm hgf hge hg hadj
    rcases hP d1 with h | hp1 | hq1
    · exact h1 h
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact h12 (singleton_inj.1 (hp1.symm.trans hp2))
      · exact key p q d1 d2 hW hp1 hq2 h12 hP
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact key p q d2 d1 hW hp2 hq1 h12.symm hP
      · exact h12 (singleton_inj.1 (hq1.symm.trans hq2))
  refine ⟨h2, fun i hi => ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rcases hP i with h | h | h
    · exact (hi h).elim
    · exact ⟨p, hpW, h⟩
    · exact ⟨q, hqW, h⟩
  · obtain ⟨hAs, -⟩ := vz_L_mem.1 hs
    obtain ⟨hc, hmeet⟩ := vz_A_mem.1 hAs
    rw [hm] at hc
    obtain ⟨d, rfl⟩ := f3_card2 s hc
    refine ⟨d, ?_, rfl⟩
    rcases hP d with h | h | h
    · exact h
    · have := hmeet p hpW
      rw [h] at this
      simp at this
    · have := hmeet q hqW
      rw [h] at this
      simp at this
  · rintro ⟨d, hd, rfl⟩
    exact vz_L_mem.2 ⟨hA d hd, .inr (f3_meet2 _ d h2)⟩


include hG hN hdom in
lemma vz_ns {y : β} (hns : ¬ vzStatic G H W a b c y) :
    2 ≤ (vzU G H W a b c y).card ∧
      (((W y).card = 1 ∧ ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e}) ∨
       ((W y).card = 2 ∧ ∀ s, s ∈ vzL G H W a b c y ↔
          ∃ d ∈ vzU G H W a b c y, s = univ.erase d)) := by
  obtain ⟨h1, h2⟩ := vz_ns_size hG hN hdom hns
  rcases Nat.lt_or_ge (W y).card 2 with hm | hm
  · obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : (W y).card = 1)
    obtain ⟨-, hU, hL⟩ := vz_ns1 hG hN hdom hns hx
    exact ⟨hU, .inl ⟨by omega, hL⟩⟩
  · obtain ⟨hU, -, hL⟩ := vz_ns2 hG hN hdom hns (by omega)
    exact ⟨hU, .inr ⟨by omega, hL⟩⟩

include hG hN hdom in
lemma vz_pair {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (h : ¬ ((W y).card = 1 ∧ (W y').card = 1)) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨hU', hc'⟩ := vz_ns hG hN hdom hy'
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩ <;> rcases hc' with ⟨hm', hL'⟩ | ⟨hm', hL'⟩
  · exact (h ⟨hm, hm'⟩).elim
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨{e}, (hL _).2 ⟨e, he.1, rfl⟩, univ.erase e, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [f3_cup1 e]; exact subset_univ _
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨univ.erase e, (hL _).2 ⟨e, he.1, rfl⟩, {e}, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [union_comm (univ.erase e), f3_cup1 e]; exact subset_univ _
  · obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
    obtain ⟨d', hd', hdd⟩ := exists_mem_ne (by omega : 1 < (vzU G H W a b c y').card) d
    refine ⟨univ.erase d, (hL _).2 ⟨d, hd, rfl⟩, univ.erase d', (hL' _).2 ⟨d', hd', rfl⟩, ?_⟩
    rw [f3_cup2 d d' hdd.symm]; exact subset_univ _

include hG hN hdom in
lemma vz_pair11 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (hm : (W y).card = 1) (hm' : (W y').card = 1)
    (hUU : vzU G H W a b c y' = vzU G H W a b c y) (h2 : (vzU G H W a b c y).card = 2) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨-, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hc'⟩ := vz_ns hG hN hdom hy'
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨-, hL'⟩ := hc'.resolve_right (fun h => by omega)
  obtain ⟨e, f, hef, hU⟩ := card_eq_two.1 h2
  refine ⟨{e}, (hL _).2 ⟨e, by simp [hU], rfl⟩, {f}, (hL' _).2 ⟨f, by simp [hUU, hU], rfl⟩, ?_⟩
  rw [hUU, union_self, hU]
  intro i hi
  simp at hi
  simp [hi]

include hG hN hdom in
lemma vz_adapt1 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (h : ∀ s' ∈ vzL G H W a b c y', (vzU G H W a b c y \ s').card ≤ 1) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨e, he, hall⟩ : ∃ e ∈ vzU G H W a b c y,
      ∀ i ∈ vzU G H W a b c y, i ∉ s' → i = e := by
    by_cases hne : (vzU G H W a b c y \ s').Nonempty
    · obtain ⟨e, he⟩ := hne
      refine ⟨e, (mem_sdiff.1 he).1, fun i hi his => ?_⟩
      exact card_le_one.1 (h s' hs') i (mem_sdiff.2 ⟨hi, his⟩) e he
    · obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
      refine ⟨e, he, fun i hi his => (hne ⟨i, mem_sdiff.2 ⟨hi, his⟩⟩).elim⟩
  refine ⟨{e}, (hL _).2 ⟨e, he, rfl⟩, fun i hi => ?_⟩
  by_cases his : i ∈ s'
  · exact mem_union_right _ his
  · rw [hall i hi his]; exact mem_union_left _ (mem_singleton_self e)

include hG hN hdom in
lemma vz_adapt2 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2)
    (h : ∀ s' ∈ vzL G H W a b c y', (s' ∩ vzU G H W a b c y).Nonempty) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_left (fun h => by omega)
  obtain ⟨d, hd⟩ := h s' hs'
  rw [mem_inter] at hd
  refine ⟨univ.erase d, (hL _).2 ⟨d, hd.2, rfl⟩, fun i hi => ?_⟩
  by_cases hid : i = d
  · rw [hid]; exact mem_union_right _ hd.1
  · exact mem_union_left _ (mem_erase.2 ⟨hid, mem_univ i⟩)

lemma vz_nlate {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hadj : H.Adj y y')
    (hl : vzLate G H W a b c y') :
    (W y').card = 1 ∧ vzU G H W a b c y' = univ ∧ (W y).card ≤ 1 := by
  rcases hl.2 with ⟨h1, h2, h3⟩ | ⟨-, -, -, h4⟩
  · exact ⟨h1, h2, h3 y hadj.symm⟩
  · exact (hy (h4 y hadj.symm)).elim

include hG hN hdom in
lemma vz_late_noI {y : β} (hl : vzLate G H W a b c y) (j : Fin 3) : vzv a b c j ∉ W y := by
  intro hj
  rcases hl.2 with ⟨h1, h2, -⟩ | ⟨-, h4, -, -⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 h1
    obtain ⟨hsub, -, -⟩ := vz_ns1 hG hN hdom hl.1 hx
    rw [hx, mem_singleton] at hj
    rw [h2, ← hj, vz_tau_v hG hN] at hsub
    have := card_le_card hsub
    simp at this
  · have := h4 _ hj
    fin_cases j <;> simp_all [vzv]

include hG hN hdom in
lemma vz_m1_eq {y : β} {z : α} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (hz : z ∈ W y) : W y = {z} ∧ vzU G H W a b c y ⊆ vzτ G a b c z := by
  obtain ⟨x, hx⟩ := card_eq_one.1 hm
  have : z = x := by rw [hx] at hz; exact mem_singleton.1 hz
  subst this
  exact ⟨hx, (vz_ns1 hG hN hdom hns hx).1⟩

include hG hN hdom in
lemma vz_exists_good {y : β} (hns : ¬ vzStatic G H W a b c y) (hnl : ¬ vzLate G H W a b c y) :
    ∃ y', vzGood G H W a b c y y' := by
  obtain ⟨hU2, hc⟩ := vz_ns hG hN hdom hns
  have hU3 : (vzU G H W a b c y).card ≤ 3 := by
    simpa using card_le_univ (vzU G H W a b c y)
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  have hk1 : ∀ y', vzk G H W a b c y' = 1 → ¬ vzStatic G H W a b c y' :=
    fun y' h => (vz_k1.1 h).1
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨k, hk⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom k x
        (fun i hi => by rw [hk]; exact mem_erase.2 ⟨hi, mem_univ i⟩)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      rw [← hk] at hτz
      have hsame : ¬ vzStatic G H W a b c y' → (W y').card = 1 →
          vzU G H W a b c y' = vzU G H W a b c y := by
        intro hns' hm'
        have hsub := (vz_m1_eq hG hN hdom hns' hm' hz).2
        rw [hτz] at hsub
        have h5 := (vz_ns hG hN hdom hns').1
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        exact eq_of_subset_of_card_le hsub h6
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => ?_⟩
      · obtain ⟨h1, h2', -⟩ := vz_nlate hns hadj hl
        have := hsame hl.1 h1
        rw [h2'] at this
        rw [← this] at h2
        simp at h2
      · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have := hmeet z hz
        rw [hτz] at this
        exact f3_diff _ _ (by omega) this
      · by_cases hm' : (W y').card = 1
        · exact vz_pair11 hG hN hdom hns (hk1 y' h1) hm hm' (hsame (hk1 y' h1) hm') (by omega)
        · exact vz_pair hG hN hdom hns (hk1 y' h1) fun h => hm' h.2
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hbig⟩ : ∃ y', H.Adj y y' ∧ 1 < (W y').card := by
        by_contra hcon
        push Not at hcon
        exact hnl ⟨hns, .inl ⟨hm, hUu, hcon⟩⟩
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).1; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        rw [hUu]
        exact f3_diff_univ _ (by omega)
  · rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      have hiU : i ∉ vzU G H W a b c y := by rw [hi]; simp
      by_cases hI : ∃ j, vzv a b c j ∈ W y
      · obtain ⟨j, hj⟩ := hI
        have hji : j = i := by
          by_contra hne
          have hjU : j ∈ vzU G H W a b c y := by rw [hi]; exact mem_erase.2 ⟨hne, mem_univ j⟩
          exact vz_U_W hjU hj (vz_tau_v hG hN j)
        subst hji
        obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
        obtain ⟨u, hu⟩ : ∃ u, ∀ x ∈ W y, x = u ∨ x = vzv a b c j := by
          rw [hW, mem_insert, mem_singleton] at hj
          rcases hj with hj | hj
          · exact ⟨q, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inr hj.symm
              · exact .inl rfl⟩
          · exact ⟨p, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inl rfl
              · exact .inr hj.symm⟩
        obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom j u
          (fun l hl => by rw [hi]; exact mem_erase.2 ⟨hl, mem_univ l⟩) hu
        rw [← hi] at hτz
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
          have := hmeet z hz
          rwa [hτz] at this
      · push Not at hI
        obtain ⟨y', hadj, hns'⟩ : ∃ y', H.Adj y y' ∧ ¬ vzStatic G H W a b c y' := by
          by_contra hcon
          push Not at hcon
          refine hnl ⟨hns, .inr ⟨hm, fun x hx => ⟨?_, ?_, ?_⟩, by omega, hcon⟩⟩
          · rintro rfl; exact hI 0 hx
          · rintro rfl; exact hI 1 hx
          · rintro rfl; exact hI 2 hx
        obtain ⟨p, hp, hτp⟩ := (vz_ns2 hG hN hdom hns hm).2.1 i hiU
        have hiU' : i ∉ vzU G H W a b c y' := fun h =>
          vz_U_mem.1 h y (.inr hadj.symm) p hp hτp
        have hsub : vzU G H W a b c y' ⊆ vzU G H W a b c y := fun e he => by
          rw [hi]
          exact mem_erase.2 ⟨fun h => hiU' (h ▸ he), mem_univ e⟩
        obtain ⟨hU2', hc'⟩ := vz_ns hG hN hdom hns'
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        have hUU : vzU G H W a b c y' = vzU G H W a b c y := eq_of_subset_of_card_le hsub h6
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · rcases hc' with ⟨-, hL'⟩ | ⟨-, hL'⟩
          · obtain ⟨e, he, rfl⟩ := (hL' s').1 hs'
            exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hUU ▸ he⟩⟩
          · obtain ⟨d, -, rfl⟩ := (hL' s').1 hs'
            exact f3_meet2 _ d (by omega)
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hne⟩ := vz_D3c hdom (y := y) (by omega)
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).2.2; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have : 0 < s'.card := by
          rw [hcard]
          have := card_pos.2 hne
          omega
        rw [hUu, inter_univ]
        exact card_pos.1 this


include hG hN hdom in
lemma vz_late_ok {y : β} (hl : vzLate G H W a b c y) (C : β → Finset (Fin 3))
    (hC : ∀ y', vzk G H W a b c y' ≠ 2 → C y' ∈ vzL G H W a b c y') :
    ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y') ∧
      (s ∈ vzL G H W a b c y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ vzk G H W a b c y'' ≠ 2 ∧ i ∈ C y'') := by
  have hns := hl.1
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  rcases hl.2 with ⟨hm, hUu, hnb⟩ | ⟨hm, -, hU2, hall⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    have hxW : x ∈ W y := by rw [hx]; exact mem_singleton_self x
    have hye : ∀ e : Fin 3, ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
        ∃ c', C y' = {c'} ∧ c' ≠ e := by
      intro e
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom e x
        (fun i _ => by rw [hUu]; exact mem_univ i)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      have hm' : (W y').card = 1 := le_antisymm (hnb y' hadj) (card_pos.2 ⟨z, hz⟩)
      have hk : vzk G H W a b c y' ≠ 2 := hk2 y' fun hl' => by
        have h1 := (vz_nlate hns hadj hl').2.1
        have h2 := (vz_m1_eq hG hN hdom hl'.1 hm' hz).2
        rw [h1, hτz] at h2
        have := card_le_card h2
        rw [f3_erase_card] at this
        simp at this
      obtain ⟨hcard, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' hk)).1
      rw [hm'] at hcard
      obtain ⟨c', hc'⟩ := card_eq_one.1 hcard
      refine ⟨y', hadj, hk, c', hc', fun hce => ?_⟩
      have := hmeet z hz
      rw [hc', hτz, hce] at this
      simp at this
    choose yy hadj hk cc hcc hne using hye
    obtain ⟨d, hd⟩ := f3_pick (cc 0) (cc 1) (cc 2) (hne 0) (hne 1) (hne 2)
    refine ⟨{d}, by rw [hm]; simp, fun i => ?_, .inl ?_⟩
    · have hcov : ∀ e, cc e = i → ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y' :=
        fun e he => ⟨yy e, hadj e, hk e, by rw [hcc e, he]; exact mem_singleton_self i⟩
      rcases hd i with h | h | h | h
      · exact .inl (by rw [h]; exact mem_singleton_self d)
      · exact .inr (hcov 0 h)
      · exact .inr (hcov 1 h)
      · exact .inr (hcov 2 h)
    · obtain ⟨-, -, hL⟩ := vz_ns1 hG hN hdom hns hx
      exact (hL _).2 ⟨d, by rw [hUu]; exact mem_univ d, rfl⟩
  · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) hU2
    have hL := ((vz_ns2 hG hN hdom hns hm).2.2)
    have hstat : ∀ y', H.Adj y y' → vzk G H W a b c y' ≠ 2 := fun y' hadj e => by
      have := vz_k0.2 (hall y' hadj)
      rw [this] at e
      exact absurd e (by decide)
    by_cases hα : ∃ y', H.Adj y y' ∧ ∃ d ∈ C y', d ≠ i
    · obtain ⟨y', hadj, d, hd, hdi⟩ := hα
      refine ⟨univ.erase d, by rw [hm, f3_erase_card], fun j => ?_, .inl ?_⟩
      · by_cases hjd : j = d
        · exact .inr ⟨y', hadj, hstat y' hadj, hjd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hjd, mem_univ j⟩)
      · exact (hL _).2 ⟨d, by rw [hi]; exact mem_erase.2 ⟨hdi, mem_univ d⟩, rfl⟩
    · push Not at hα
      refine ⟨univ.erase i, by rw [hm, f3_erase_card], fun j => ?_, .inr fun y' hadj j => ?_⟩
      · by_cases hji : j = i
        · subst hji
          obtain ⟨y', hadj, hne⟩ := vz_D3c hdom (y := y) (by omega)
          obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
          have : 0 < (C y').card := by
            rw [hcard]
            have := card_pos.2 hne
            omega
          obtain ⟨d, hd⟩ := card_pos.1 this
          exact .inr ⟨y', hadj, hstat y' hadj, hα y' hadj d hd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)
      · by_cases hji : j = i
        · subst hji
          by_cases hne : (C y').Nonempty
          · obtain ⟨d, hd⟩ := hne
            exact .inr (.inl (hα y' hadj d hd ▸ hd))
          · rw [not_nonempty_iff_eq_empty] at hne
            obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
            rw [hne, card_empty] at hcard
            have hW0 : W y' = ∅ := card_eq_zero.1 (by omega)
            rcases hdom.1 _ j (vz_tau_v hG hN j) y' with h | ⟨x', hx', -⟩ | ⟨y'', hadj'', h⟩
            · rw [hW0] at h; simp at h
            · rw [hW0] at hx'; simp at hx'
            · have hk'' : vzk G H W a b c y'' ≠ 2 := hk2 y'' fun hl'' =>
                vz_late_noI hG hN hdom hl'' j h
              obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y'' hk'')).1
              have := hmeet _ h
              rw [vz_tau_v hG hN] at this
              obtain ⟨d, hd⟩ := this
              rw [mem_inter, mem_singleton] at hd
              exact .inr (.inr ⟨y'', hadj'', hk'', hd.2 ▸ hd.1⟩)
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)

end

private theorem local_data (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (a b c : α) (hG : G.dominationNumber = 3)
    (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
    (hdom : Relax G H W a b c) :
    ∃ (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
      (∀ y, ∀ s ∈ L y, s.card ≤ (W y).card) ∧
      (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) ∧
      (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) ∧
      (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
        (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) ∧
      (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
        ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
          (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
          (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
            i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) := by
  refine ⟨vzL G H W a b c, vzU G H W a b c, vzk G H W a b c, vzw G H W a b c,
    fun y s hs => ?_, fun y i hi => ?_, fun y hy => vz_k0.1 hy, fun y hy => ?_,
    fun y hy C hC => vz_late_ok hG hN hdom (vz_k2.1 hy) C hC⟩
  · obtain ⟨hc, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    rw [hc]
    exact min_le_left _ _
  · rw [vz_U_mem] at hi
    push Not at hi
    obtain ⟨y', hy', x, hx, hτ⟩ := hi
    refine ⟨y', hy', fun s hs => ?_⟩
    obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    obtain ⟨d, hd⟩ := hmeet x hx
    rw [hτ, mem_inter, mem_singleton] at hd
    exact hd.2 ▸ hd.1
  · obtain ⟨hns, hnl⟩ := vz_k1.1 hy
    have hex := vz_exists_good hG hN hdom hns hnl
    have hw : vzw G H W a b c y = hex.choose := by simp [vzw, hex]
    rw [hw]
    exact hex.choose_spec

open OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1 in
theorem partialThree (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (a b c : α) (hG : G.dominationNumber = 3)
    (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
    (hdom : Relax G H W a b c) :
    3 * H.dominationNumber ≤ ∑ y, (W y).card := by
  obtain ⟨L, U, k, w, h1, h2, h3, h4, h5⟩ := local_data G H W a b c hG hN hdom
  obtain ⟨C, hc, h⟩ := ChildH1.OMA.vz3_lemB_aux H (fun y => (W y).card) L U k w h1 h2 h3 h4 h5
  exact VzSunB.three_mul_le_of_colouring H _ C hc h

end RelativeThree
end PairedDomination
/- Finite mask tests. -/
namespace GraphBits
abbrev V := Fin 10
abbrev Map := V → V → Nat

def every (f : V → Nat) : Nat :=
  (((f 0 &&& f 1) &&& (f 2 &&& f 3)) &&& f 4) &&&
    (((f 5 &&& f 6) &&& (f 7 &&& f 8)) &&& f 9)
def someV (f : V → Nat) : Nat :=
  (((f 0 ||| f 1) ||| (f 2 ||| f 3)) ||| f 4) |||
    (((f 5 ||| f 6) ||| (f 7 ||| f 8)) ||| f 9)

def mask (n : Nat) := (1 <<< n) - 1
def minus (m x : Nat) := m ^^^ (m &&& x)
def seen (m : Nat) (t : Nat) : Prop := m.testBit t = true

structure Tab where
  live : Nat
  G : Map

def width (a : Tab) (n : Nat) :=
  if a.live < 1 <<< n then n else a.live.log2 + 1

def dup (w : Nat) (a : Tab) (i j : V) : Tab :=
  let d := width a w
  let b := a.live <<< d
  ⟨a.live ||| b, fun x y =>
     if (x = i ∧ y = j) ∨ (y = i ∧ x = j) then b
     else (a.G x y &&& a.live) ||| ((a.G x y &&& a.live) <<< d)⟩

def extend (r : V) : Nat → Nat → Tab → Tab
  | 0, _, a => a
  | n+1, w, a =>
    if h : n < 10 ∧ r.val < n then
      extend r n (2*w) (dup w a r ⟨n,h.1⟩)
    else a

def shift (a : Tab) (v d : Nat) : Tab :=
  let m := a.live &&& v
  let s := a.live ^^^ m
  if (m >>> d) <<< d = m ∧ s &&& (m >>> d) = 0 then
    ⟨s ||| (m >>> d), fun i j =>
      (a.G i j &&& s) ||| ((a.G i j &&& m) >>> d)⟩
  else a

def parity : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | k+1, d, m => parity k (d*2) (m ^^^ (m <<< d))

def slide (k : Nat) : Nat → Nat → Nat → Tab → Tab
  | 0, _, _, a => a
  | n+1, d, m, a =>
    let p := parity k 1 m
    slide k n (d*2) (minus m p) (shift a p d)

def pack (k : Nat) (a : Tab) : Tab :=
  slide k k 1 ((mask (1 <<< k) ^^^ a.live) <<< 1) a

def clash (g : Map) (r : Nat) (i j k : V) : Nat :=
  if i < j ∧ k ≠ i ∧ k ≠ j ∧ (j.val < r ∨ k.val < r) then
    minus (minus (g j k) (g i k)) (someV fun l =>
       if l < k ∧ l ≠ i ∧ l ≠ j then minus (g i l) (g j l) else 0)
  else 0
def badLex (g : Map) (r : Nat) :=
  someV fun i => someV fun j => someV fun k => clash g r i j k

def badTriple (g : Map) (r : Nat) :=
  someV fun i => someV fun j => someV fun k =>
    if i < j ∧ j < k ∧ k.val < r then every fun x => g i x ||| g j x ||| g k x
    else 0

def check (r : Nat) (a : Tab) : Tab :=
  ⟨minus (minus a.live (badLex a.G r)) (badTriple a.G r), a.G⟩

def init : Tab := ⟨1, fun i j => if i = j then 1 else 0⟩
def next (i : V) (w k : Nat) (a : Tab) :=
  pack k (check (if i = 8 then 10 else i.val + 1) (extend i 10 w a))

theorem seen_and {m n t : Nat} : seen (m &&& n) t ↔ seen m t ∧ seen n t := by
  simp [seen]
theorem seen_or {m n t : Nat} : seen (m ||| n) t ↔ seen m t ∨ seen n t := by
  simp [seen]
theorem seen_zero {t : Nat} : ¬ seen 0 t := by simp [seen]
theorem seen_minus {m n t : Nat} : seen (minus m n) t ↔ seen m t ∧ ¬ seen n t := by
  simp only [seen, minus, Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit t <;> cases n.testBit t <;> decide
theorem seen_left {m n t : Nat} :
    seen (m <<< n) t ↔ n ≤ t ∧ seen m (t - n) := by
  simp [seen, Nat.testBit_shiftLeft]
theorem seen_right {m n t : Nat} :
    seen (m >>> n) t ↔ seen m (n + t) := by
  simp [seen, Nat.testBit_shiftRight]
theorem seen_every {f : V → Nat} {t : Nat} : seen (every f) t ↔ ∀ i, seen (f i) t := by
  simp only [every, seen_and]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2,h3⟩,h4⟩,⟨⟨h5,h6⟩,h7,h8⟩,h9⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨⟨⟨⟨h _, h _⟩, h _, h _⟩, h _⟩, ⟨⟨h _, h _⟩, h _, h _⟩, h _⟩
theorem seen_some {f : V → Nat} {t : Nat} : seen (someV f) t ↔ ∃ i, seen (f i) t := by
  simp only [someV, seen_or]
  constructor
  · rintro ((((h|h)|(h|h))|h)|(((h|h)|(h|h))|h)) <;> exact ⟨_, h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> simp_all

abbrev Rel := V → V → Prop
def holds (a : Tab) (E : Rel) (r : Nat) :=
  ∃ t, seen a.live t ∧ ∀ i j, i.val < r ∨ j.val < r ∨ i = j →
    (seen (a.G i j) t ↔ E i j)

theorem width_ok {a : Tab} {n t : Nat} (h : seen a.live t) : t < width a n := by
  have hl : a.live < 2 ^ width a n := by
    unfold width
    split
    · simpa only [Nat.one_shiftLeft] using ‹a.live < 1 <<< n›
    · exact Nat.lt_log2_self
  by_contra! ht
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (hl.trans_le
    (Nat.pow_le_pow_right (by decide) ht))).symm.trans h)

theorem shift_ok {a : Tab} {E : Rel} {r : Nat} (h : holds a E r) (v d : Nat) :
    holds (shift a v d) E r := by
  unfold shift
  dsimp only
  split
  · rename_i hc
    obtain ⟨t, ht, hm⟩ := h
    change _ ∧ (minus a.live v &&& ((a.live &&& v) >>> d)) = 0 at hc
    have excl (z) (h1 : seen (minus a.live v) z) (h2 : seen ((a.live &&& v) >>> d) z) : False := by
      have hh := seen_and.mpr ⟨h1,h2⟩
      rw [hc.2] at hh
      exact seen_zero hh
    by_cases hv : seen v t
    · have hmv := seen_and.mpr ⟨ht,hv⟩
      have hd : d ≤ t := (seen_left.mp (hc.1.symm ▸ hmv : seen (((a.live &&& v) >>> d) <<< d) t)).1
      have hpos : seen ((a.live &&& v) >>> d) (t-d) := seen_right.mpr (by rwa [Nat.add_sub_of_le hd])
      refine ⟨t-d, seen_or.mpr (.inr hpos), fun i j hij => ?_⟩
      change seen ((_ &&& minus a.live v) ||| ((_ &&& (a.live &&& v)) >>> d)) _ ↔ _
      rw [seen_or, seen_and, seen_right, Nat.add_sub_of_le hd, seen_and]
      exact ⟨fun he => (hm i j hij).mp (he.elim (fun x => (excl _ x.2 hpos).elim) And.left),
        fun he => .inr ⟨(hm i j hij).mpr he, hmv⟩⟩
    · have hs := seen_minus.mpr ⟨ht,hv⟩
      refine ⟨t, seen_or.mpr (.inl hs), fun i j hij => ?_⟩
      change seen ((_ &&& minus a.live v) ||| ((_ &&& (a.live &&& v)) >>> d)) _ ↔ _
      rw [seen_or, seen_and, seen_right, seen_and]
      exact ⟨fun he => (hm i j hij).mp (he.elim And.left (fun x =>
          (excl _ hs (seen_right.mpr x.2)).elim)),
        fun he => .inl ⟨(hm i j hij).mpr he, hs⟩⟩
  · exact h

theorem pack_ok {a : Tab} {E : Rel} {r : Nat} (h : holds a E r) (k : Nat) :
    holds (pack k a) E r := by
  suffices ∀ n d m a, holds a E r → holds (slide k n d m a) E r from this _ _ _ a h
  intro n
  induction n with
  | zero => exact fun _ _ _ hh => hh
  | succ n ih => exact fun _ _ _ hh => ih _ _ _ (shift_ok hh _ _)


structure Legal (N : Nat) (E : Rel) : Prop where
  refl : ∀ i, E i i
  sym : ∀ {i j}, E i j → E j i
  order : ∀ i j k, i < j → k ≠ i → k ≠ j → ¬ E i k → E j k →
    ∃ l, l < k ∧ l ≠ i ∧ l ≠ j ∧ E i l ∧ ¬ E j l
  pad : ∀ i j, N ≤ j.val → E i j → i = j
  triple : ∀ i j k, ∃ x : V, x.val < N ∧ ¬ E i x ∧ ¬ E j x ∧ ¬ E k x
  sat : ∀ i j : V, i.val < N → j.val < N → ¬ E i j →
    (∃ u v, ∀ x : V, x.val < N → x ≠ j → E i x ∨ E u x ∨ E v x) ∨
    (∃ u v, ∀ x : V, x.val < N → x ≠ i → E j x ∨ E u x ∨ E v x)

variable {N : Nat} {a : Tab} {E : Rel}

theorem dup_ok (h : Legal N E) (w t : Nat) (i j : V) (hp : seen a.live t) :
    ∃ s, seen (dup w a i j).live s ∧ ∀ x y,
      (seen (dup w a i j |>.G x y) s ↔
        if x = i ∧ y = j ∨ y = i ∧ x = j then E x y else seen (a.G x y) t) := by
  have ht := width_ok (n := w) hp
  let d := width a w
  have hlt : t < d := ht
  have large : ¬ seen a.live (d+t) := fun he => by
    have h' : d+t < d := width_ok he
    omega
  have had : seen (a.live <<< d) (d+t) := seen_left.mpr ⟨by omega, by simpa⟩
  by_cases hij : E i j
  · refine ⟨d+t, seen_or.mpr (.inr had), fun x y => ?_⟩
    simp only [dup]
    split
    · rename_i hm
      rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact iff_of_true had hij
      · exact iff_of_true had (h.sym hij)
    · unfold d at *
      simp only [seen_or, seen_and, seen_left, Nat.add_sub_cancel_left, large, hp,
        and_false, false_or, and_true, Nat.le_add_right, true_and]
  · refine ⟨t, seen_or.mpr (.inl hp), fun x y => ?_⟩
    simp only [dup]
    split
    · rename_i hm
      have hd : ¬ seen (a.live <<< d) t := fun hh => hlt.not_ge (seen_left.mp hh).1
      rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact iff_of_false hd hij
      · exact iff_of_false hd (fun he => hij (h.sym he))
    · simp only [seen_or, seen_and, seen_left, hp, ht.not_ge, and_true, false_and, or_false]

def exposed (r : V) (n : Nat) (x y : V) :=
  x.val < r.val ∨ y.val < r.val ∨ x = y ∨
    (x = r ∧ n ≤ y.val) ∨ (y = r ∧ n ≤ x.val)

theorem extend_ok (h : Legal N E) (r : V) (n w : Nat) (hn : n ≤ 10)
    (ha : ∃ t, seen a.live t ∧ ∀ i j, exposed r n i j → (seen (a.G i j) t ↔ E i j)) :
    holds (extend r n w a) E (if r = 8 then 10 else r.val + 1) := by
  induction n generalizing a w with
  | zero =>
    obtain ⟨t,ht,hm⟩ := ha
    refine ⟨t,ht,fun i j hij => hm i j ?_⟩
    unfold exposed
    split at hij <;> grind
  | succ n ih =>
    rw [extend]
    split
    · rename_i hk
      apply ih _ (by grind)
      obtain ⟨t,ht,hm⟩ := ha
      obtain ⟨s,hs,hg⟩ := dup_ok h w t r ⟨n,hk.1⟩ ht
      refine ⟨s,hs,fun i j hh => ?_⟩
      rw [hg]
      split
      · exact Iff.rfl
      · apply hm
        unfold exposed at *
        grind
    · obtain ⟨t,ht,hm⟩ := ha
      refine ⟨t,ht,fun i j hij => hm i j ?_⟩
      unfold exposed
      split at hij <;> grind

theorem check_ok {r : Nat} (h : Legal N E) (ha : holds a E r) : holds (check r a) E r := by
  obtain ⟨t,ht,hm⟩ := ha
  refine ⟨t, seen_minus.mpr ⟨seen_minus.mpr ⟨ht,?_⟩,?_⟩, hm⟩
  · intro hc
    simp only [badLex, seen_some] at hc
    obtain ⟨i,j,k,hc⟩ := hc
    unfold clash at hc
    split at hc
    · rename_i H
      obtain ⟨⟨hjk,hik⟩,hl⟩ := seen_minus.mp hc |>.imp_left seen_minus.mp
      obtain ⟨l,hlk,hli,hlj,hi,hj⟩ := h.order i j k H.1 H.2.1 H.2.2.1
        (fun hh => hik ((hm i k (by grind)).mpr hh)) ((hm j k (by grind)).mp hjk)
      apply hl
      refine seen_some.mpr ⟨l,?_⟩
      rw [if_pos ⟨hlk,hli,hlj⟩]
      exact seen_minus.mpr ⟨(hm i l (by grind)).mpr hi, fun hh => hj ((hm j l (by grind)).mp hh)⟩
    · exact seen_zero hc
  · intro hc
    simp only [badTriple, seen_some] at hc
    obtain ⟨i,j,k,hc⟩ := hc
    split at hc
    · obtain ⟨l,_,hi,hj,hk⟩ := h.triple i j k
      have hx := seen_every.mp hc l
      rw [seen_or, seen_or, hm i l (by grind), hm j l (by grind), hm k l (by grind)] at hx
      tauto
    · exact seen_zero hc

theorem next_ok (h : Legal N E) (i : V) (w k : Nat) (ha : holds a E i.val) :
    holds (next i w k a) E (if i = 8 then 10 else i.val + 1) := by
  apply pack_ok
  apply check_ok h
  apply extend_ok h i 10 w le_rfl
  obtain ⟨t,ht,hm⟩ := ha
  exact ⟨t,ht,fun x y hxy => hm x y (by unfold exposed at hxy; grind)⟩

def almost (N : Nat) (g : Map) (x i : V) :=
  someV fun u => someV fun v =>
    if u < v ∧ u ≠ i ∧ v ≠ i ∧ u ≠ x ∧ v ≠ x then
      every fun y => if y = x ∨ N ≤ y.val then g x x else g i y ||| (g u y ||| g v y)
    else 0

def forced (N : Nat) (g : Map) (i j : V) :=
  if i.val < N ∧ j.val < N then g i j ||| almost N g i j ||| almost N g j i else g i i

def critical (N : Nat) (a : Tab) (k : Nat) : Tab :=
  pack k ⟨a.live &&& (forced N a.G 8 9 &&& forced N a.G 6 7 &&&
    forced N a.G 4 5 &&& forced N a.G 2 3), a.G⟩

def saturated (N : Nat) (a : Tab) : Tab :=
  ⟨a.live &&& every (fun i => every fun j => if i < j then forced N a.G i j else a.live), a.G⟩

def crop (a : Tab) (s n : Nat) : Tab :=
  ⟨(a.live >>> s) &&& mask n, fun i j => (a.G i j >>> s) &&& mask n⟩

def start := next 3 947 16 (next 2 130 15 (next 1 10 12 (next 0 1 9 init)))

structure Batch where
  s : Nat
  n : Nat
  n₅ : Nat
  n₆ : Nat
  n₇ : Nat
  n₈ : Nat

def batch (a : Tab) (b : Batch) :=
  let b₄ := crop a b.s b.n
  let b₅ := next 4 b.n 16 b₄
  let b₆ := next 5 b.n₅ 18 b₅
  let b₇ := next 6 b.n₆ 19 b₆
  let b₈ := next 7 b.n₇ 19 b₇
  let b₉ := next 8 b.n₈ 19 b₈
  saturated 10 (critical 10 b₉ 18)

theorem almost_ok (h : Legal N E) {g : Map} {t : Nat}
    (hh : ∀ i j, seen (g i j) t ↔ E i j)
    (i x u v : V) (huv : u ≤ v) (hc : ∀ y : V, y.val < N → y ≠ x → E i y ∨ E u y ∨ E v y) :
    seen (almost N g x i) t := by
  have miss : ¬ E i x ∧ ¬ E u x ∧ ¬ E v x := by
    obtain ⟨y,hyN,h1,h2,h3⟩ := h.triple i u v
    have hy : y = x := by
      by_contra he
      exact (hc y hyN he).elim h1 (fun h' => h'.elim h2 h3)
    exact hy ▸ And.intro h1 ⟨h2,h3⟩
  have hu : u ≠ x := fun e => miss.2.1 (e ▸ h.refl _)
  have hv : v ≠ x := fun e => miss.2.2 (e ▸ h.refl _)
  have hpair (p q : V) (hh' : ∀ y : V, y.val < N → y ≠ x → E p y ∨ E q y) : False := by
    obtain ⟨y,hyN,h1,h2,h3⟩ := h.triple p q x
    exact (hh' y hyN fun e => h3 (e ▸ h.refl _)).elim h1 h2
  have ne : u ≠ v := fun e => hpair i v (by subst u; exact fun y yn hy => by simpa using hc y yn hy)
  have h1 : u ≠ i := by
    rintro rfl
    exact hpair u v (fun y yn hy => by have := hc y yn hy; tauto)
  have h2 : v ≠ i := by
    rintro rfl
    exact hpair v u (fun y yn hy => by have := hc y yn hy; tauto)
  unfold almost
  refine seen_some.mpr ⟨u, seen_some.mpr ⟨v,?_⟩⟩
  rw [if_pos ⟨lt_of_le_of_ne huv ne,h1,h2,hu,hv⟩]
  refine seen_every.mpr fun y => ?_
  split
  · exact (hh x x).mpr (h.refl x)
  · simpa only [seen_or, hh] using hc y (by grind) (by grind)

theorem forced_ok (h : Legal N E) {g : Map} {t : Nat}
    (hh : ∀ i j, seen (g i j) t ↔ E i j) (i j : V) :
    seen (forced N g i j) t := by
  have aux (x y) (he : ∃ u v, ∀ z : V, z.val < N → z ≠ x → E y z ∨ E u z ∨ E v z) :
      seen (almost N g x y) t := by
    obtain ⟨u,v,hc⟩ := he
    rcases le_total u v with hl | hl
    · exact almost_ok h hh y x u v hl hc
    · exact almost_ok h hh y x v u hl (fun z zn hz => by have := hc z zn hz; tauto)
  unfold forced
  split
  case isFalse => exact (hh i i).mpr (h.refl i)
  rename_i hijN
  rw [seen_or, seen_or]
  by_cases hij : E i j
  · exact .inl (.inl ((hh i j).mpr hij))
  rcases h.sat i j hijN.1 hijN.2 hij with h1 | h1
  · exact .inr (aux j i h1)
  · exact .inl (.inr (aux i j h1))

theorem sat_ok (h : Legal N E) (k : Nat) (ha : holds a E 10) :
    holds (saturated N (critical N a k)) E 10 := by
  have htest (b : Tab) (hb : holds b E 10) : holds (saturated N b) E 10 := by
    obtain ⟨t,ht,hm⟩ := hb
    exact show holds (saturated N b) E 10 from
      ⟨t,seen_and.mpr ⟨ht, seen_every.mpr fun i => seen_every.mpr fun j => by
        split
        · exact forced_ok h (fun i j => hm i j (.inl i.isLt)) i j
        · exact ht⟩,hm⟩
  apply htest
  apply pack_ok
  obtain ⟨t,ht,hm⟩ := ha
  have ok := forced_ok h (g := a.G) (t := t) (fun i j => hm i j (.inl i.isLt))
  exact ⟨t,seen_and.mpr ⟨ht,seen_and.mpr ⟨seen_and.mpr
    ⟨seen_and.mpr ⟨ok 8 9, ok 6 7⟩,ok 4 5⟩,ok 2 3⟩⟩,hm⟩

theorem start_ok (h : Legal N E) : holds start E 4 := by
  have h0 : holds init E 0 := by
    refine ⟨0,by simp [init,seen], ?_⟩
    intro i j hij
    have he : i = j := by grind
    subst j
    exact iff_of_true (by simp [init, seen]) (h.refl i)
  have h1 := next_ok h 0 1 9 h0
  have h2 := next_ok h 1 10 12 h1
  have h3 := next_ok h 2 130 15 h2
  exact next_ok h 3 947 16 h3

theorem seen_mask {n t : Nat} : seen (mask n) t ↔ t < n := by
  simp [mask, seen, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem batch_ok (h : Legal 10 E) (b : Batch) (ha : holds (crop a b.s b.n) E 4) :
    holds (batch a b) E 10 := by
  have h5 := next_ok h 4 b.n 16 ha
  have h6 := next_ok h 5 b.n₅ 18 h5
  have h7 := next_ok h 6 b.n₆ 19 h6
  have h8 := next_ok h 7 b.n₇ 19 h7
  have h9 := next_ok h 8 b.n₈ 19 h8
  exact sat_ok h 18 h9

def link (c : Nat) (i j : V) := c.testBit (i.val * 10 + j.val)
def ofCode (c : Nat) : Rel := fun i j => link c i j = true
def hit (a : Tab) (c : Nat) :=
  every fun i => every fun j =>
    if link c i j then a.G i j else minus a.live (a.G i j)
def listed (a : Tab) (cs : List Nat) :=
  minus a.live (cs.foldr (fun c m => hit a c ||| m) 0) = 0

theorem seen_fold (f : Nat → Nat) (cs : List Nat) (t : Nat) :
    seen (cs.foldr (fun c m => f c ||| m) 0) t ↔ ∃ c ∈ cs, seen (f c) t := by
  induction cs with
  | nil => simp [seen_zero]
  | cons c cs ih => simp [seen_or, ih]

theorem listed_ok {cs : List Nat} (ha : holds a E 10) (hl : listed a cs) :
    ∃ c ∈ cs, E = ofCode c := by
  obtain ⟨t,ht,hm⟩ := ha
  have hc : seen (cs.foldr (fun c m => hit a c ||| m) 0) t := by
    by_contra nh
    have hh := seen_minus.mpr ⟨ht,nh⟩
    unfold listed at hl
    rw [hl] at hh
    exact seen_zero hh
  obtain ⟨c,hc,hh⟩ := (seen_fold (hit a) cs t).mp hc
  refine ⟨c,hc,?_⟩
  funext i j
  apply propext
  have hs := seen_every.mp (seen_every.mp hh i) j
  rw [← hm i j (.inl i.isLt)]
  unfold ofCode
  split at hs
  · exact iff_of_true hs (by assumption)
  · exact iff_of_false (seen_minus.mp hs).2 (by assumption)

def covers (b : Batch) (t : Nat) := b.s ≤ t ∧ t < b.s + b.n

theorem crop_ok {t : Nat} (b : Batch) (hb : covers b t)
    (ht : seen a.live t)
    (hm : ∀ i j, i.val < 4 ∨ j.val < 4 ∨ i = j → (seen (a.G i j) t ↔ E i j)) :
    holds (crop a b.s b.n) E 4 := by
  have h1 := hb.1
  have h2 := hb.2
  have hl : t - b.s < b.n := by omega
  refine ⟨t-b.s,seen_and.mpr ⟨seen_right.mpr (by rwa [Nat.add_sub_of_le h1]),
    seen_mask.mpr hl⟩, fun i j hij => ?_⟩
  simp only [crop, seen_and, seen_mask, seen_right, Nat.add_sub_of_le h1, hl, and_true]
  exact hm i j hij

open SimpleGraph Finset

variable {β : Type} [Fintype β] [DecidableEq β]

def Services (N : Nat) (E : Rel) (H : SimpleGraph β) (D : β → Finset V) : Prop :=
  ∀ y (x : V), x.val < N → (∃ i ∈ D y, E i x) ∨ ∃ z, H.Adj y z ∧ x ∈ D z

def Good (N : Nat) (E : Rel) : Prop :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β) (D : β → Finset V),
    Services N E H D → 4 * H.dominationNumber ≤ ∑ y, (D y).card

def Complete (b : Batch) : Prop :=
  ∀ E, Legal 10 E → holds (crop start b.s b.n) E 4 → Good 10 E

theorem use_batch {b : Batch} {cs : List Nat} (hl : listed (batch start b) cs)
    (hg : ∀ c ∈ cs, Good 10 (ofCode c)) : Complete b := by
  intro E h he
  obtain ⟨c,hc,e⟩ := listed_ok (batch_ok h b he) hl
  rw [e]
  exact hg _ hc

/-
The columns of the small table here range over all subsets of the
ten rows. Each entry in an account is a mask of the columns charged
one unit. Two adjacent entries will pay for two dominating sets.
-/

def tokens : Nat → V → Nat
  | 0, _ => 0
  | n+1, i =>
    let d := 2^n
    let q := tokens n i &&& mask d
    if i.val = n then mask d <<< d else q ||| (q <<< d)

def marks := tokens 10
def univMask := mask 1024
def touch (A : Nat) := someV fun i => if A.testBit i.val then marks i else 0
def served (c : Nat) (x : V) := someV fun i =>
  if link c i x then marks i else 0
def bill (c A : Nat) := every fun x =>
  if A.testBit x.val then served c x else univMask
def linked (c : Nat) (A B : Nat) : Bool :=
  minus (bill c A) (bill c B) == 0 &&
  minus (touch A) (bill c B) == 0 &&
  minus (touch B) (bill c A) == 0

abbrev Pairs := List (Nat × Nat)
def charges (c : Nat) : Pairs → List Nat
  | [] => []
  | (A,B)::ps => bill c A :: bill c B :: charges c ps

def thresh : List Nat → Nat → Nat
  | _, 0 => univMask
  | [], _ + 1 => 0
  | m::l, k+1 => thresh l (k+1) ||| (m &&& thresh l k)

def vertices : List V := [0,1,2,3,4,5,6,7,8,9]
def enough (b : List Nat) (m : Nat) (k : Nat) :=
  minus (thresh b (2*m*k+1)) (thresh (vertices.map marks) (k+1)) == 0

def certified (c : Nat) (ps : Pairs) : Bool :=
  let m := ps.length / 4
  let b := charges c ps
  (m == 1 || m == 2) && ps.length == 4*m &&
  ps.all (fun p => linked c p.1 p.2) &&
  enough b m 0 && enough b m 1 && enough b m 2 && enough b m 3

def wt (t : Nat) (m : Nat) := if m.testBit t then 1 else 0
def cost (l : List Nat) (t : Nat) := (l.map (wt t)).sum
def records (D : Finset V) (t : Nat) :=
  t < 1024 ∧ ∀ i, seen (marks i) t ↔ i ∈ D

theorem token_exists (D : Finset V) (n : Nat) :
    ∃ t < 2^n, ∀ i : V, i.val < n → (seen (tokens n i) t ↔ i ∈ D) := by
  induction n with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨t,ht,hm⟩ := ih
    rw [pow_succ]
    by_cases hn : ∃ i : V, i.val = n ∧ i ∈ D
    · refine ⟨2^n+t, by omega, fun i hi => ?_⟩
      rw [tokens]
      split
      · obtain ⟨j,hj,hjD⟩ := hn
        have hij : i = j := Fin.ext (Eq.trans (by assumption : i.val = n) hj.symm)
        exact iff_of_true (seen_left.mpr ⟨by omega, seen_mask.mpr (by omega)⟩) (hij ▸ hjD)
      · simp only [seen_or, seen_and, seen_mask, seen_left, Nat.add_sub_cancel_left,
          Nat.le_add_right, ht, and_true, true_and, hm i (by omega)]
        grind
    · refine ⟨t, by omega, fun i hi => ?_⟩
      rw [tokens]
      split
      · exact iff_of_false (fun h => ht.not_ge (seen_left.mp h).1)
          (fun h => hn ⟨i,by assumption,h⟩)
      · simp only [seen_or, seen_and, seen_mask, seen_left, ht.not_ge, ht,
          and_true, false_and, or_false, hm i (by omega)]

theorem records_exists (D : Finset V) : ∃ t, records D t := by
  obtain ⟨t,ht,hm⟩ := token_exists D 10
  exact ⟨t,ht, fun i => hm i i.isLt⟩

theorem thresh_spec {t : Nat} (ht : t < 1024) (l : List Nat) (k : Nat) :
    seen (thresh l k) t ↔ k ≤ cost l t := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact iff_of_true (seen_mask.mpr ht) (Nat.zero_le _)
    | succ k => simp [thresh, cost, seen_zero]
  | cons m l ih =>
    cases k with
    | zero => exact iff_of_true (seen_mask.mpr ht) (Nat.zero_le _)
    | succ k =>
      rw [thresh, seen_or, seen_and, ih, ih]
      have hdef : cost (m::l) t = wt t m + cost l t := by simp [cost]
      rw [hdef]
      unfold seen wt
      cases m.testBit t <;> simp
      omega

theorem cost_le (l : List Nat) (t : Nat) : cost l t ≤ l.length := by
  induction l with
  | nil => simp [cost]
  | cons m l ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons, wt] at *
    split <;> omega

theorem count_tokens {D : Finset V} {t : Nat} (h : records D t) :
    cost (vertices.map marks) t = D.card := by
  have hv : vertices.toFinset = univ := by decide
  have hn : vertices.Nodup := by decide
  unfold cost
  rw [List.map_map, ← List.sum_toFinset _ hn, hv]
  calc
    _ = ∑ i : V, if i ∈ D then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, wt, ← h.2 i, seen]
    _ = D.card := by simp

theorem contained {u v t : Nat} (h : minus u v = 0) (hu : seen u t) : seen v t := by
  by_contra hv
  have := seen_minus.mpr ⟨hu,hv⟩
  rw [h] at this
  exact seen_zero this

theorem budget {c : Nat} {ps : Pairs} (hc : certified c ps = true)
    {D : Finset V} {t : Nat} (h : records D t) :
    cost (charges c ps) t ≤ 2 * (ps.length / 4) * D.card := by
  simp only [certified, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hm,hlen⟩,-⟩,h0⟩,h1⟩,h2⟩,h3⟩ := hc
  have pay (k : Nat) (hk : enough (charges c ps) (ps.length / 4) k = true) :
      2 * (ps.length / 4) * k < cost (charges c ps) t → k < D.card := by
    simp only [enough, beq_iff_eq] at hk
    intro hx
    have ht := contained hk ((thresh_spec h.1 _ _).mpr hx)
    rwa [thresh_spec h.1, count_tokens h] at ht
  have e : (charges c ps).length = 2 * ps.length := by
    clear hlen hm h0 h1 h2 h3 pay
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [charges, ih]; omega
  have := cost_le (charges c ps) t
  have := pay 0 h0
  have := pay 1 h1
  have := pay 2 h2
  have := pay 3 h3
  rcases hm with hm | hm <;> rw [hm] <;> omega

omit [Fintype β] [DecidableEq β] in
theorem misses {c : Nat} {H : SimpleGraph β} {D : β → Finset V}
    (hd : Services N (ofCode c) H D)
    {p : β → Nat} (hp : ∀ y, records (D y) (p y))
    (A : Nat) (hA : A < 2^N) (y : β) (hy : ¬ seen (bill c A) (p y)) :
    ∃ z, H.Adj y z ∧ seen (touch A) (p z) := by
  unfold bill at hy
  rw [seen_every] at hy
  push Not at hy
  obtain ⟨x,hx⟩ := hy
  split at hx
  · rename_i ha
    have hxN : x.val < N := by
      by_contra! h
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (hA.trans_le
        (Nat.pow_le_pow_right (by decide) h))).symm.trans ha)
    rcases hd y x hxN with ⟨i,hi,hix⟩ | ⟨z,hz,hxz⟩
    · apply False.elim
      apply hx
      refine seen_some.mpr ⟨i,?_⟩
      rw [if_pos (show link c i x = true from hix)]
      exact ((hp y).2 i).mpr hi
    · refine ⟨z,hz,seen_some.mpr ⟨x,?_⟩⟩
      rw [if_pos ha]
      exact ((hp z).2 x).mpr hxz
  · exact (hx (seen_mask.mpr (hp y).1)).elim

theorem pair_pay {c : Nat} {H : SimpleGraph β} {D : β → Finset V}
    (hd : Services N (ofCode c) H D)
    {p : β → Nat} (hp : ∀ y, records (D y) (p y))
    (A B : Nat) (hA : A < 2^N) (hB : B < 2^N) (hl : linked c A B = true) :
    2 * H.dominationNumber ≤ ∑ y, (wt (p y) (bill c A) + wt (p y) (bill c B)) := by
  classical
  simp only [linked, Bool.and_eq_true, beq_iff_eq] at hl
  let R (a : Nat) := univ.filter (fun y => (bill c a).testBit (p y) = true)
  have hr (a y) : y ∈ R a ↔ seen (bill c a) (p y) := by simp [R, seen]
  have pay : 2 * H.dominationNumber ≤ (R A).card + (R B).card := by
    apply PairedDomination.two
    · exact fun y hy => (hr _ _).mpr (contained hl.1.1 ((hr _ _).mp hy))
    · intro y hy
      obtain ⟨z,hz,hb⟩ := misses hd hp B hB y (fun he => hy ((hr _ _).mpr he))
      exact ⟨z, (hr _ _).mpr (contained hl.2 hb),hz⟩
    · intro y hy
      obtain ⟨z,hz,ha⟩ := misses hd hp A hA y (fun he => hy ((hr _ _).mpr he))
      exact ⟨z, (hr _ _).mpr (contained hl.1.2 ha),hz⟩
  rw [sum_add_distrib]
  simpa only [wt, R, sum_boole, Nat.cast_id] using pay

def fits (N : Nat) (ps : Pairs) :=
  ps.all fun p => decide (p.1 < 2^N) && decide (p.2 < 2^N)

theorem accept {c : Nat} {ps : Pairs} (hc : certified c ps = true) (hf : fits N ps = true) :
    Good N (ofCode c) := by
  intro β _ _ H D hd
  choose p hp using (fun y => records_exists (D y))
  have pay (l : Pairs) (hfit : fits N l = true) (hl : l.all (fun pair => linked c pair.1 pair.2) = true) :
      l.length * (2 * H.dominationNumber) ≤ ∑ y, cost (charges c l) (p y) := by
    induction l with
    | nil => simp
    | cons head l ih =>
      obtain ⟨A,B⟩ := head
      simp only [List.all_cons, Bool.and_eq_true] at hl
      simp only [fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hfit
      specialize ih hfit.2 hl.2
      have hh := pair_pay hd hp A B hfit.1.1 hfit.1.2 hl.1
      simp only [List.length_cons, Nat.add_mul, one_mul, charges]
      have he (y : β) : cost (bill c A :: bill c B :: charges c l) (p y) =
          cost (charges c l) (p y) + (wt (p y) (bill c A) + wt (p y) (bill c B)) := by
        simp only [cost, List.map_cons, List.sum_cons]
        omega
      simp_rw [he]
      rw [sum_add_distrib]
      exact Nat.add_le_add ih hh
  have hsum := sum_le_sum (s := (univ : Finset β)) fun y _ => budget hc (hp y)
  rw [← mul_sum] at hsum
  simp only [certified, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hm,he⟩,hl⟩,-⟩,-⟩,-⟩,-⟩ := hc
  have hh := (pay ps hf hl).trans hsum
  rcases hm with hm | hm <;> rw [hm] at he hh <;> rw [he] at hh <;> omega
def exceptions : List Nat := [
    792640270094120197863871900679, 792635429668475256064539905039, 1030938359033729306755152862223,
    713430820535642332750595476495, 832210804074280734752737803327]

def paid (n : Nat) : List Nat → List Pairs → Bool
  | [], _ => true
  | _::_, [] => false
  | c::cs, p::ps =>
    ((n == 10 && exceptions.contains c) || (certified c p && fits n p)) && paid n cs ps

def Exceptional : Prop := ∀ c ∈ exceptions, Good 10 (ofCode c)
theorem paid_ok (h : Exceptional) {cs : List Nat} {ps : List Pairs} (hp : paid N cs ps = true) :
    ∀ c ∈ cs, Good N (ofCode c) := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases ps with
    | nil => simp [paid] at hp
    | cons p ps =>
      simp only [paid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hp
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases hp.1 with ⟨e,hx⟩ | ⟨hc,hf⟩
        · subst N
          exact h _ hx
        · exact accept hc hf
      · exact ih hp.2 _ hx

/- The five exceptional labelings have a leaf. Its closed neighborhood
pays for one projection. Relabel both deleted positions as extra copies
of an auxiliary row. Only the six specified target rows need service. -/

def leafTest (g f U : Nat) (l p a b c : V) : Bool := decide (
  (∀ i, link g i l → i = l ∨ i = p) ∧
  (∀ i, link f i i) ∧ (∀ x y, link f x y → link f y x) ∧
  (∀ x, (link f x a ∨ link f x b) ↔ x ≠ c) ) && decide (
  (∀ x : V, U.testBit x.val → x ≠ l ∧ x ≠ p ∧
    ∀ y, link g y x → (y ≠ l ∧ y ≠ p) ∧ link f x y) ) && decide (
  (∀ i j, ∃ x : V, U.testBit x.val ∧ ¬ link f x i ∧ ¬ link f x j) ) && decide (
  (∀ x : V, ¬ U.testBit x.val → x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
    ((link f x a ∧ link f x b) ∨ (link f x a ∧ link f x c) ∨ (link f x b ∧ link f x c))))

open PairedDomination.RelativeThree in
theorem useLeaf (g f U : Nat) (l p a b c : V) (h : leafTest g f U l p a b c = true) :
    Good 10 (ofCode g) := by
  classical
  simp only [leafTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc,hr,hs,hN⟩,hU⟩,hp⟩,ho⟩ := h
  let F : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ link f x y
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1,hs _ _ h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have linkF (x y : V) : (x = y ∨ F.Adj x y) ↔ link f x y := by
    change (x = y ∨ (x ≠ y ∧ link f x y)) ↔ _
    by_cases e : x = y
    · subst y
      simp [hr]
    · simp [e]
  have normal (x : V) : (x = a ∨ F.Adj x a ∨ x = b ∨ F.Adj x b) ↔ x ≠ c := by
    rw [← or_assoc (a := x = a) (b := F.Adj x a), linkF, linkF]
    exact hN x
  have hF : F.dominationNumber = 3 := by
    apply le_antisymm
    · have hn : F.IsDominating (↑({a,b,c} : Finset V) : Set V) := by
        intro x
        by_cases hx : x = c
        · exact .inl (by simp [hx])
        rcases (normal x).mpr hx with e|ha|e|hb
        · exact .inl (by simp [e])
        · exact .inr ⟨a, by simp, ha⟩
        · exact .inl (by simp [e])
        · exact .inr ⟨b, by simp, hb⟩
      exact (dominationNumber_le_of_isDominating F _ hn).trans
        ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))
    · by_contra! hlt
      obtain ⟨R,hR,hr'⟩ := exists_isNDominatingSet_dominationNumber F
      obtain ⟨i,j,hij⟩ := vz_two_cover R a (by omega)
      obtain ⟨x,-,hxi,hxj⟩ := hp i j
      have hx (u) (hu : u ∈ R) (he : x = u ∨ F.Adj x u) : False := by
        have he' := (linkF x u).mp he
        rcases hij u hu with rfl|rfl
        · exact hxi he'
        · exact hxj he'
      rcases hR x with he|⟨u,hu,he⟩
      · exact hx x he (.inl rfl)
      · exact hx u hu (.inr he)
  intro β _ _ H D hd
  let W (y : β) := (D y).filter fun i => i ≠ l ∧ i ≠ p
  let C (y : β) := (D y).filter fun i => ¬ (i ≠ l ∧ i ≠ p)
  have serves (x : V) (hu : U.testBit x.val = true) : Serves F H W x := by
    intro y
    obtain ⟨hl,hp',hx⟩ := hU x hu
    rcases hd y x x.isLt with ⟨i,hi,e⟩ | ⟨z,hz,hx'⟩
    · obtain ⟨hkeep,hfx⟩ := hx i e
      have hiw : i ∈ W y := mem_filter.mpr ⟨hi,hkeep⟩
      rcases (linkF x i).mpr hfx with rfl|he
      · exact .inl hiw
      · exact .inr (.inl ⟨i,hiw,he⟩)
    · exact .inr (.inr ⟨z,hz,mem_filter.mpr ⟨hx',hl,hp'⟩⟩)
  have relax : Relax F H W a b c := by
    constructor
    · intro x i hi
      apply serves
      by_contra ht
      obtain ⟨hxa,hxb,hxc,htwo⟩ := ho x ht
      have h0 : link f x a → (0 : Fin 3) ∈ vzτ F a b c x := fun hh => by
        rw [vz_tau_out hxa hxb hxc]
        exact ((linkF x a).mpr hh).resolve_left hxa
      have h1 : link f x b → (1 : Fin 3) ∈ vzτ F a b c x := fun hh => by
        rw [vz_tau_out hxa hxb hxc]
        exact ((linkF x b).mpr hh).resolve_left hxb
      have h2 : link f x c → (2 : Fin 3) ∈ vzτ F a b c x := fun hh => by
        rw [vz_tau_out hxa hxb hxc]
        exact ((linkF x c).mpr hh).resolve_left hxc
      simp only [hi, mem_singleton] at h0 h1 h2
      rcases htwo with ⟨e,e'⟩|⟨e,e'⟩|⟨e,e'⟩ <;> grind
    · intro i j
      obtain ⟨x,hux,hxi,hxj⟩ := hp i j
      have h1 := not_or.mp ((linkF x i).not.mpr hxi)
      have h2 := not_or.mp ((linkF x j).not.mpr hxj)
      exact ⟨x, serves x hux,h1.1,h1.2,h2.1,h2.2⟩
  have hW := partialThree F H W a b c hF normal relax
  let Y := univ.filter fun y => (C y).Nonempty
  have hY : H.dominationNumber ≤ Y.card := by
    apply dominationNumber_le_of_isDominating
    intro y
    rcases hd y l l.isLt with ⟨i,hi,h⟩|⟨z,hz,he⟩
    · have := hc _ h
      exact .inl (mem_filter.mpr ⟨mem_univ _, i, mem_filter.mpr ⟨hi, by tauto⟩⟩)
    · exact .inr ⟨z,mem_filter.mpr ⟨mem_univ _, l, mem_filter.mpr ⟨he,by simp⟩⟩,hz⟩
  have hC : Y.card ≤ ∑ y, (C y).card := by
    rw [card_eq_sum_ones (s := Y)]
    simp only [Y,sum_filter]
    refine sum_le_sum fun y _ => ?_
    split
    · exact card_pos.mpr ‹(C y).Nonempty›
    · exact Nat.zero_le _
  have he : ∑ y, (D y).card = ∑ y, (W y).card + ∑ y, (C y).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => (card_filter_add_card_filter_not (s := D y) (fun i => i ≠ l ∧ i ≠ p)).symm
  omega

set_option maxHeartbeats 6000000 in
theorem allExceptional : Exceptional := by
  intro c hc
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact useLeaf 792640270094120197863871900679 1241548657728929315306048482311 343 9 7 1 2 8 (by decide +kernel)
  · exact useLeaf 792635429668475256064539905039 1235354115926265850865589964431 347 9 7 0 4 8 (by decide +kernel)
  · exact useLeaf 1030938359033729306755152862223 1030938359044115743418090650751 1008 3 0 6 8 4 (by decide +kernel)
  · exact useLeaf 713430820535642332750595476495 935022767774768378724447145551 429 9 6 0 8 7 (by decide +kernel)
  · exact useLeaf 832210804074280734752737803327 832282130697931018002079628607 760 8 2 5 7 3 (by decide +kernel)

/- Encode a closed adjacency matrix in row-major order. Among all
admissible completions and labelings choose the greatest matrix. -/
variable {α : Type} [Fintype α] [DecidableEq α]

structure Embed (G : SimpleGraph α) (N : Nat) (e : α → V) (R : Rel) : Prop where
  inj : Function.Injective e
  active : ∀ x, (e x).val < N
  fill : ∀ i : V, i.val < N → ∃ x, e x = i
  edges : ∀ x y, G.Adj x y → R (e x) (e y)

structure Candidate (G : SimpleGraph α) (N : Nat) (R : Rel) : Prop where
  refl : ∀ i, R i i
  sym : ∀ {i j}, R i j → R j i
  pad : ∀ i j, N ≤ j.val → R i j → i = j
  miss : ∀ i j k, ∃ x : V, x.val < N ∧ ¬ R i x ∧ ¬ R j x ∧ ¬ R k x
  sub : ∃ e : α → V, Embed G N e R

open Classical in
noncomputable def value (R : Rel) (p : V ×ₗ V) : Nat :=
  if R (ofLex p).1 (ofLex p).2 then 1 else 0

noncomputable def key (R : Rel) : Lex ((V ×ₗ V) → Nat) := toLex (value R)

theorem first_difference {F : Rel} (h : key F ≤ key E)
    (i j : V) (hF : F i j) (hE : ¬ E i j) :
    ∃ x y, E x y ∧ ¬ F x y ∧
      ∀ a b, a < x ∨ a = x ∧ b < y → (F a b ↔ E a b) := by
  classical
  have hne : key F ≠ key E := by
    intro he
    have := congrFun (congrArg ofLex he) (toLex (i,j))
    simp [key, value, hE, hF] at this
  have hlt : Pi.Lex (· < ·) (· < ·) (value F) (value E) := lt_of_le_of_ne h hne
  obtain ⟨p, hprev, hdrop⟩ := hlt
  generalize ep : ofLex p = xy
  obtain ⟨x,y⟩ := xy
  have ep' : p = toLex (x,y) := congrArg toLex ep
  subst p
  change (if F x y then 1 else 0 : Nat) < (if E x y then 1 else 0) at hdrop
  have hr : E x y ∧ ¬ F x y := by split_ifs at hdrop <;> first | omega | tauto
  refine ⟨x,y,hr.1,hr.2,fun a b hab => ?_⟩
  have he := hprev (toLex (a,b)) (by
    change Prod.Lex (· < ·) (· < ·) (a,b) (x,y)
    rcases hab with ha|⟨rfl,hb⟩
    · exact Prod.Lex.left _ _ ha
    · exact Prod.Lex.right _ hb)
  change (if F a b then 1 else 0 : Nat) = (if E a b then 1 else 0) at he
  split_ifs at he <;> first | omega | tauto

variable {G : SimpleGraph α}

omit [Fintype α] [DecidableEq α] in
theorem swap_candidate (hc : Candidate G N E) (i j : V) (hi : i.val < N) (hj : j.val < N) :
    Candidate G N (fun x y => E (Equiv.swap i j x) (Equiv.swap i j y)) := by
  let s := Equiv.swap i j
  have ss (x : V) : s (s x) = x := Equiv.swap_apply_self i j x
  have act (x : V) (hx : x.val < N) : (s x).val < N := by
    simp only [s, Equiv.swap_apply_def]
    split_ifs <;> grind
  refine ⟨fun x => hc.refl _, fun h => hc.sym h, ?_, ?_, ?_⟩
  · intro x y hy he
    have sy : s y = y := Equiv.swap_apply_of_ne_of_ne (by grind : y ≠ i) (by grind : y ≠ j)
    apply s.injective
    exact hc.pad _ _ (by rwa [sy]) he
  · intro u v w
    obtain ⟨x,hx,h1,h2,h3⟩ := hc.miss (s u) (s v) (s w)
    exact ⟨s x,act _ hx,by change ¬ E (s u) (s (s x)); rwa [ss],
      by change ¬ E (s v) (s (s x)); rwa [ss],
      by change ¬ E (s w) (s (s x)); rwa [ss]⟩
  · obtain ⟨e,he⟩ := hc.sub
    refine ⟨s ∘ e,s.injective.comp he.inj,fun x => act _ (he.active x),?_,?_⟩
    · intro x hx
      obtain ⟨u,hu⟩ := he.fill _ (act x hx)
      exact ⟨u,by simp [Function.comp_apply, hu, ss]⟩
    · intro x y hxy
      change E (s (s (e x))) (s (s (e y)))
      rw [ss,ss]
      exact he.edges x y hxy

def Best (G : SimpleGraph α) (N : Nat) (E : Rel) :=
  ∀ F, Candidate G N F → key F ≤ key E

omit [Fintype α] [DecidableEq α] in
theorem swap_order (hc : Candidate G N E) (hb : Best G N E)
    (i j k : V) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (hi : ¬ E i k) (hj : E j k) :
    ∃ l, l < k ∧ l ≠ i ∧ l ≠ j ∧ E i l ∧ ¬ E j l := by
  have hn : j.val < N := by
    by_contra! h
    exact hkj (hc.pad _ _ h (hc.sym hj))
  let s := Equiv.swap i j
  have si : s i = j := Equiv.swap_apply_left i j
  have sj : s j = i := Equiv.swap_apply_right i j
  have sk : s k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
  have same (x : V) (hxi : x ≠ i) (hxj : x ≠ j) : s x = x :=
    Equiv.swap_apply_of_ne_of_ne hxi hxj
  have hfst : E (s i) (s k) := by rwa [si,sk]
  have hnew := hb _ (swap_candidate hc i j (lt_trans hij hn) hn)
  obtain ⟨x,y,hxy,he,hp⟩ := first_difference hnew i k hfst hi
  change ¬ E (s x) (s y) at he
  change ∀ a b, a < x ∨ a = x ∧ b < y → (E (s a) (s b) ↔ E a b) at hp
  have hne : x ≠ y := by
    rintro rfl
    exact he (hc.refl _)
  have nx : x ≠ j := by
    rintro rfl
    by_cases hy : y = i
    · rw [sj,hy,si] at he
      exact he (hc.sym (hy ▸ hxy))
    have hy' := same y hy hne.symm
    rw [sj,hy'] at he
    apply he
    exact (hp i y (.inl hij)).mp (by rwa [si,hy'])
  have ny : y ≠ j := by
    rintro rfl
    by_cases hx : x = i
    · rw [sj,hx,si] at he
      exact he (hc.sym (hx ▸ hxy))
    have hx' := same x hx hne
    rw [sj,hx'] at he
    apply he
    exact (hp x i (.inr ⟨rfl,hij⟩)).mp (by rwa [hx',si])
  by_cases hx : x = i
  · subst x
    rw [si,same y hne.symm ny] at he
    refine ⟨y,?_,hne.symm,ny,hxy,he⟩
    by_contra! h
    rcases eq_or_lt_of_le h with e|e
    · exact hi (e.symm ▸ hxy)
    · exact hi ((hp i k (.inr ⟨rfl,e⟩)).mp hfst)
  rw [same x hx nx] at he
  by_cases hy : y = i
  · subst y
    rw [si] at he
    refine ⟨x,?_,hx,nx,hc.sym hxy,fun h => he (hc.sym h)⟩
    by_contra! h
    rcases eq_or_lt_of_le h with e|e
    · exact hi (hc.sym (e.symm ▸ hxy))
    · exact hi (hc.sym ((hp k i (.inl e)).mp (hc.sym hfst)))
  rw [same y hy ny] at he
  exact (he hxy).elim

omit [Fintype α] [DecidableEq α] in
theorem legal_best (hc : Candidate G N E) (hb : Best G N E) : Legal N E := by
  refine ⟨hc.refl,@hc.sym, swap_order hc hb,hc.pad,hc.miss,?_⟩
  intro i j hi hj hij
  let F : Rel := fun u v => E u v ∨ (u = i ∧ v = j) ∨ (u = j ∧ v = i)
  have hm : ¬ (∀ u v w, ∃ x : V, x.val < N ∧ ¬ F u x ∧ ¬ F v x ∧ ¬ F w x) := by
    intro hx
    have hh : Candidate G N F := by
      refine ⟨fun u => .inl (hc.refl u),?_,?_,hx,?_⟩
      · intro u v he
        rcases he with he|he|he
        · exact .inl (hc.sym he)
        · exact .inr (.inr he.symm)
        · exact .inr (.inl he.symm)
      · intro x y hy hxy
        rcases hxy with he|he|he
        · exact hc.pad x y hy he
        · grind
        · grind
      · obtain ⟨e,he⟩ := hc.sub
        exact ⟨e,he.inj,he.active,he.fill,fun x y hxy => .inl (he.edges x y hxy)⟩
    obtain ⟨x,y,e,ne,_⟩ := first_difference (hb F hh) i j (.inr (.inl ⟨rfl,rfl⟩)) hij
    exact ne (.inl e)
  push Not at hm
  obtain ⟨u,v,w,hall⟩ := hm
  have all (z : V) (hz : z.val < N) : F u z ∨ F v z ∨ F w z := by
    specialize hall z hz
    tauto
  obtain ⟨x,hx,h1,h2,h3⟩ := hc.miss u v w
  have he : ((u = i ∨ v = i ∨ w = i) ∧ x = j) ∨
      ((u = j ∨ v = j ∨ w = j) ∧ x = i) := by
    have := all x hx
    unfold F at this
    tauto
  have harr (p q : V) (h1 : p = i ∧ q = j ∨ p = j ∧ q = i)
      (h2 : u = p ∨ v = p ∨ w = p) :
      ∃ a b, ∀ z : V, z.val < N → z ≠ q → E p z ∨ E a z ∨ E b z := by
    have sub (z : V) (hz : z.val < N) (hne : z ≠ q) : E p z ∨ E u z ∨ E v z ∨ E w z := by
      have ha := all z hz
      have hr := hc.refl p
      unfold F at ha
      grind
    rcases h2 with rfl|rfl|rfl
    · exact ⟨v,w,fun z hz hn => by have := sub z hz hn; tauto⟩
    · exact ⟨u,w,fun z hz hn => by have := sub z hz hn; tauto⟩
    · exact ⟨u,v,fun z hz hn => by have := sub z hz hn; tauto⟩
  exact he.elim (fun h => .inl (harr i j (.inl ⟨rfl,rfl⟩) h.1))
    (fun h => .inr (harr j i (.inr ⟨rfl,rfl⟩) h.1))

theorem starting (G : SimpleGraph α) (hG : G.dominationNumber = 4)
    (hsize : Fintype.card α ≤ 10) : ∃ E, Candidate G (Fintype.card α) E := by
  classical
  have size4 : 4 ≤ Fintype.card α := by
    rw [← hG]
    exact (dominationNumber_le_of_isDominating G univ fun v => .inl (mem_univ _)).trans
      (card_univ.le)
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let e : α → V := fun x => Fin.castLE hsize (Fintype.equivFin α x)
  have inj : Function.Injective e := by
    intro x y h
    exact (Fintype.equivFin α).injective (Fin.ext (congrArg (fun z : V => z.val) h))
  have act (x : α) : (e x).val < Fintype.card α := (Fintype.equivFin α x).isLt
  let E : Rel := fun i j => i = j ∨ ∃ x y, e x = i ∧ e y = j ∧ G.Adj x y
  refine ⟨E,fun i => .inl rfl,?_,?_,?_,e,inj,act,?_,
    fun x y h => .inr ⟨x,y,rfl,rfl,h⟩⟩
  · intro i j h
    rcases h with h|⟨x,y,hx,hy,hxy⟩
    · exact .inl h.symm
    · exact .inr ⟨y,x,hy,hx,hxy.symm⟩
  · intro i j hj h
    rcases h with h|⟨x,y,hx,hy,hxy⟩
    · exact h
    · exact (hj.not_gt (hy ▸ act y)).elim
  · intro i j k
    let f := Function.invFun e
    have he (x) : f (e x) = x := Function.leftInverse_invFun inj x
    by_contra! hd
    let S : Finset α := {f i, f j, f k}
    have contains (x : α) (l : V) (hl : f l ∈ S) (hx : E l (e x)) :
        x ∈ (S : Set α) ∨ ∃ w ∈ (S : Set α), G.Adj x w := by
      rcases hx with h|⟨u,v,hu,hv,h⟩
      · rw [h,he] at hl
        exact .inl hl
      · rw [← hu,he] at hl
        obtain rfl := inj hv
        exact .inr ⟨u,hl,h.symm⟩
    have hs : G.IsDominating (S : Set α) := by
      intro x
      have hm : E i (e x) ∨ E j (e x) ∨ E k (e x) := by
        by_cases h1 : E i (e x)
        · exact .inl h1
        by_cases h2 : E j (e x)
        · exact .inr (.inl h2)
        exact .inr (.inr (hd (e x) (act x) h1 h2))
      rcases hm with h|h|h
      · exact contains x i (by simp [S]) h
      · exact contains x j (by simp [S]) h
      · exact contains x k (by simp [S]) h
    have h1 := dominationNumber_le_of_isDominating G _ hs
    have h2 : S.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    omega
  · intro i hi
    refine ⟨(Fintype.equivFin α).symm ⟨i.val,hi⟩,?_⟩
    apply Fin.ext
    simp [e]

theorem pick_max {X Y : Type} [Finite X] [LinearOrder Y]
    (p : X → Prop) (f : X → Y) (hp : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨x,hx⟩ := hp
  obtain ⟨z,hz,hm⟩ := exists_max_image (univ.filter p) f
    ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨z,(mem_filter.mp hz).2,fun y hy => hm _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

theorem normal_form (G : SimpleGraph α) (hG : G.dominationNumber = 4)
    (hsize : Fintype.card α ≤ 10) :
    ∃ E e, Legal (Fintype.card α) E ∧ Embed G (Fintype.card α) e E := by
  classical
  obtain ⟨E,hc,hmax⟩ := pick_max (Candidate G (Fintype.card α)) key (starting G hG hsize)
  obtain ⟨e,he⟩ := hc.sub
  exact ⟨E,e,legal_best hc hmax,he⟩

omit [DecidableEq α] in
theorem transfer (G : SimpleGraph α) (H : SimpleGraph β)
    (e : α → V) (he : Embed G N e E) (hlegal : Legal N E) (hg : Good N E) :
    4 * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨D,hD,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let W (y : β) := (D.filter (fun z => z.2 = y)).image (fun z => e z.1)
  have mem (x : α) (y : β) (hxy : (x,y) ∈ D) : e x ∈ W y :=
    mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨hxy,rfl⟩,rfl⟩
  have hs : Services N E H W := by
    intro y i hi
    obtain ⟨x,rfl⟩ := he.fill i hi
    rcases hD (x,y) with h|⟨⟨u,v⟩,huv,ha⟩
    · have hr : E (e x) (e x) := by exact hlegal.refl _
      exact .inl ⟨_,mem x y h,hr⟩
    · rcases boxProd_adj.mp ha with ⟨h,heq⟩|⟨h,heq⟩
      · change y = v at heq
        subst v
        exact .inl ⟨e u,mem u y huv,he.edges u x h.symm⟩
      · change x = u at heq
        subst u
        exact .inr ⟨v,h,mem x v huv⟩
  refine (hg H W hs).trans ?_
  rw [← hc, card_eq_sum_card_fiberwise (f := Prod.snd) fun z _ => mem_univ z.2]
  exact sum_le_sum fun y _ => card_image_le

/- For smaller orders only the first N vertices are active. There are no
edges to the remaining labels, apart from the formal diagonal. Witnesses
of non-domination must themselves lie among the active vertices. -/

def invalid (N r : Nat) (g : Map) :=
  (someV fun i => someV fun j =>
     if i.val < r ∧ N ≤ j.val ∧ i ≠ j then g i j else 0) |||
  (someV fun i => someV fun j => someV fun k =>
     if i < j ∧ j < k ∧ k.val < r then
       every fun x => if x.val < N then g i x ||| g j x ||| g k x else g x x
     else 0)

def reduceSize (N r k : Nat) (a : Tab) :=
  pack k ⟨minus a.live (invalid N r a.G), a.G⟩

def smallTable (N w4 w5 w6 w7 w8 k : Nat) :=
  let a := reduceSize N 4 14 start
  let b := reduceSize N 5 k (check 5 (extend 4 10 w4 a))
  let c := reduceSize N 6 k (check 6 (extend 5 10 w5 b))
  let d := reduceSize N 7 k (check 7 (extend 6 10 w6 c))
  let e := reduceSize N 8 k (check 8 (extend 7 10 w7 d))
  let f := reduceSize N 10 k (check 10 (extend 8 10 w8 e))
  saturated N (critical N f k)

theorem reduce_ok {r : Nat} (h : Legal N E) (k : Nat) (ha : holds a E r) :
    holds (reduceSize N r k a) E r := by
  apply pack_ok
  obtain ⟨t,ht,hm⟩ := ha
  refine ⟨t,seen_minus.mpr ⟨ht,?_⟩,hm⟩
  simp only [invalid,seen_or, seen_some]
  rintro (⟨i,j,he⟩ | ⟨i,j,l,he⟩)
  · split at he
    · rename_i hc
      exact hc.2.2 (h.pad i j hc.2.1 ((hm i j (.inl hc.1)).mp he))
    · exact seen_zero he
  · split at he
    · obtain ⟨x,hx,hi,hj,hl⟩ := h.triple i j l
      have hw := seen_every.mp he x
      rw [if_pos hx, seen_or, seen_or, hm i x (by grind),
        hm j x (by grind), hm l x (by grind)] at hw
      tauto
    · exact seen_zero he

theorem smallTable_ok (h : Legal N E) (w4 w5 w6 w7 w8 k : Nat) :
    holds (smallTable N w4 w5 w6 w7 w8 k) E 10 := by
  have row (i : V) (w : Nat) (b : Tab) (hb : holds b E i.val) :
      holds (reduceSize N (if i = 8 then 10 else i.val+1) k
        (check (if i = 8 then 10 else i.val+1) (extend i 10 w b))) E
        (if i = 8 then 10 else i.val+1) := by
    apply reduce_ok h
    apply check_ok h
    apply extend_ok h i 10 w le_rfl
    obtain ⟨t,ht,hm⟩ := hb
    exact ⟨t,ht,fun x y hxy => hm x y (by unfold exposed at hxy; grind)⟩
  have h4 := reduce_ok h 14 (start_ok h)
  have h5 := row 4 w4 _ h4
  have h6 := row 5 w5 _ h5
  have h7 := row 6 w6 _ h6
  have h8 := row 7 w7 _ h7
  have h9 := row 8 w8 _ h8
  exact sat_ok h k h9
def b0 : Batch := ⟨0, 580, 3394, 17619, 59880, 116438⟩
def l0 : List Nat := [
    832210804074280734752737803327, 1030938359033729306755152862223, 891709319292684060526334041103,
    1011169928031094100133109947407, 634333542545271148007654636607, 634425513466495490666615811079,
    1110259018298268437488260361223, 1189409809855225343993975942151, 1228985205486418075033309031431,
    1229217546064949214167499287559]

def b1 : Batch := ⟨580, 537, 3361, 17642, 59992, 112994⟩
def l1 : List Nat := [
    644159389666180165594923613247, 762885576854329803139972283455, 644217720041540717372075359295,
    822307302612066155488661945407, 644043408196366086224062119039, 644043351417341976094706957439,
    644120706419366242022467927103, 644237043951497465991221427263, 644275748799165890098206325791,
    644159465357788345178835368991, 663889096653907794309634260095, 664005380101047694952292908095,
    634149578215069324737774763135, 752991709055858899848405335167, 634149578216222246242381675583,
    871834576198871437433690635295, 634149578216223372142288550943, 654184107173295005299253546015,
    891636783485324818114988313631, 1050750121918026296489443167263, 1130017649896769949747484068895,
    654145459180875205730504838175, 852022739567140843079857114143]

def b2 : Batch := ⟨1117, 268, 2857, 17157, 59954, 113611⟩
def l2 : List Nat := [
    634246216857648751117910359103, 792659568070020140825408949263, 713430820535642332750595476495,
    634202719005231771195637120127, 634260799636249837831024000031, 752991690166392827636639480959,
    871834576198853387855112420383, 634149559288639960783388867711, 634149502509615850654033706111,
    752986859185480851989451652223, 752986856826605707562679663743, 871829745222557601826080013343,
    871829742859066267781253069855]

def b3 : Batch := ⟨1385, 392, 2948, 17381, 59884, 113266⟩
def l3 : List Nat := [
    634164068780465388366549089407, 634164071145105142515445759039, 634164071143954472810652564607,
    723314981527041527683996548159, 802582509503484965233301240863, 713421142081360589362675334271,
    752996537712553320402008423551, 991299994685846134465991097407, 1030933419346100561737042476063,
    673773285980878635650994224191, 713406653806732691774542822431, 1130027326025693630987930471455,
    1050759798049255820739170307103, 1129988602178244587692376493087, 772919630740902105481699433503,
    634294906683410691575709285407, 634372240304652232663481039903, 634294868757043366115442506815,
    634333535493949358696016460863, 951821724060430753566959913999, 951821724078859518426532072463,
    951686003249879733596782185487, 634270407143284438972299820095, 634270463959257171160137317407,
    634251028924973335228926016639, 634251026566098190802154028159]

def b4 : Batch := ⟨1777, 357, 2743, 17375, 59931, 115688⟩
def l4 : List Nat := [
    634193052270256458317192952959, 673768447901449189356526042239, 634251026586906967327403703423,
    713401818143863873833119284351, 713401813419189300552275197055, 1001208350647977225969418189887,
    1040841775308231653240469568543, 961574945503586101035120294975, 713416325213289610180180429839,
    634226885864305143493870865423, 634265533711745063858375609359, 634226885864304016496601939007,
    634343206900506271606228728895, 634188237869578373918572493887, 634265533711743936861106682943,
    634381911711204646372095671327, 634226885864305142396508814367, 634265533711745062761013558303,
    1050866561421020432950130412575, 654184111897967331315484232735, 1011252441647807214188193942559,
    654067828456589786396115377183, 673855507382720080799224355855, 634304518880453271938567191615,
    634226845691690937193445145663, 634319047241082076327496989759, 634241388237925642142206762015,
    713430865382124807706691787791, 634280149530625879990307175455, 634241388237924518443470650431,
    634241390562142214136836357183, 634381909299225234371383639071, 634377075975576831731826801695,
    634222050128677327756239944735, 634338427994753735232708525087, 634280149530621380788709538847,
    634188235494541958874838285375, 634226845710209672890511735871]

def b5 : Batch := ⟨2134, 369, 3127, 17340, 59927, 119016⟩
def l5 : List Nat := [
    634338371197214271504104111167, 634183402166286373816447876159, 634284989953964983863198469135,
    634284989972393748722770627599, 634207618461756053017693637647, 634280151894114969929769012239,
    634323864068639626816249756735, 634246228658953270216365276223, 634168911570750079641299680319,
    634168911552231348342296378431, 634168892681140173712131324991, 634241392960286497717892512831,
    634202744960953672721029495871, 634222047767474913041821432895, 634164075848957393424990043199,
    634241371691122956367524232255, 634222050147176885775781428287, 634183402152451243197751983167,
    634260697994616806140286172223, 634241388237920019246176369727, 634241388235616428036776328255,
    634323861712068075797850848319, 1149853718917582189683641740295, 1070683282906064406911367834631,
    1110278530631845980152817302559, 1110181571003652468373982329887, 674000800293947950278300986375,
    1110205773574166265298441780255, 634255890614094827094644145183, 634236547819211775425677147167,
    634275309114199806697962257439]

def b6 : Batch := ⟨2503, 205, 2740, 16726, 59669, 119803⟩
def l6 : List Nat := [
    634270435631849873635418356767, 634193064121212177930341366815, 634333542536047705670775159871,
    634270454521455280362989075487, 634193082992298853358908783647, 951748806211760398534458788879,
    951671453553623229303993977871, 792616143707837487194578144271, 634348089986558500746445241375,
    634328685637406505162849205311, 634270468688536815732637350943, 634328685635102916152472435775,
    634270468683929633313803779103, 634270468683927383713013333023]

def b7 : Batch := ⟨2708, 268, 2681, 16349, 59917, 117435⟩
def l7 : List Nat := [
    673991128887390752044804533255, 634164085316820917146109574207, 634149578205832338616697912447,
    634338418577695455105604762655, 634202718977489595360714325119, 634304528371519134236100738111,
    634323871184615200194991176767, 634319037842538032695862180927, 634319040203703224547803348031,
    634183390369594664510242929695, 634265521876919092823773559935, 634343195108407072840033188927,
    634338364127495097192845360191, 634299657248044345604715904063, 634338361764008266747645852735,
    634168902129480381946704067711, 634168864350422453384348073087, 634168826442489517885157964927,
    634183376164393529406127242367, 634164033369510477737160244351, 634202718959060830505445522559,
    634202735525444078949874367551, 634299659611535681848599608383]

def b8 : Batch := ⟨2976, 282, 2700, 15868, 59920, 114450⟩
def l8 : List Nat := [
    1149834366659447300376331611143, 951705293995180062400790449167, 951685951181778279432820149263,
    673923419320057289936538188863, 1110200947315620772658203900959, 951666608368664162793686088735,
    634348099431286958625450408991, 634193092437031814837574876191, 634231721558345770092054281279,
    634193073563620127514024836159, 634270369405785690456559025215, 634236538372177329676717505567,
    634309375878413863356606757919, 634294868729301192479559728191, 951763299154352632637045132303,
    634333533146583125802246945855, 951666627295077736663756098575, 951685932329115874060290542607,
    634328699802201241193811065887, 634410907016117396513219468303, 951821724083475708113272753167,
    951744050894713373368150707215, 951743956338937177685653310479, 951666622570409914384356854799,
    634372256842158441045593148431, 634391599655254507004483587087, 634275240545404829322569829391,
    634328699799880726301402807359, 634270402430141328208094641215, 634193092437017147352510643263,
    634193054694907840848636984351]

def b9 : Batch := ⟨3258, 302, 2664, 16547, 59958, 114022⟩
def l9 : List Nat := [
    634217193178207196199798340735, 634236535991303262158688779391, 634159164480665566453611789439,
    634251026592671574919090371647, 634309356968032126696242117695, 634178564072927328853172616319,
    634154333485916214980680809599, 931531604991766919806189571075, 634173657386582178301645880447,
    634173655027704779876036902015, 1120109303333164224345541753887, 881960815391952229473822227487,
    634381949593683201661802167327, 951676275048245164110899076111, 634343185659067909977463307295,
    634202744988624982963490233375, 634202782730735415367270767647, 634202726099158910749568515103,
    634280149539831202512999857183, 634280149539826703311402220575, 634207618473280764532887702543,
    951676350753667049229892242447, 634415832587451724866199276559, 634415813697841818937030921231,
    634396435358532965795791883279, 634202780406517725171343936527, 634280076248683288113878125583]

def b10 : Batch := ⟨3560, 309, 2846, 16246, 59966, 114879⟩
def l10 : List Nat := [
    634202782767700966606300630031, 1110215454425438098904868502559, 1110210613995185975099288239135,
    1110210613995183725498497793055, 911714911846109146440422919171, 1130056378047789065040574811139]

def b11 : Batch := ⟨3869, 257, 2734, 15567, 59998, 115388⟩
def l11 : List Nat := [
    713561667884690546908940454927, 792712761064287815414240758799, 713406642056237857375807327247,
    634367435393394087529630907423, 792669320148466993839650094111, 1110200933134699776625205099551,
    1110200933134697527024414653471, 634367409321441312243987807263, 792669320148466989445890161695,
    1110200933134693027822817016863]

def b12 : Batch := ⟨4126, 224, 2491, 15420, 59696, 113056⟩
def l12 : List Nat := [
    723426502540108329533723360287, 634343270800019826347034778655, 792683746844315282731980528671,
    634226874020264805388269026431, 634381918799361658543219645471, 634226911933963472111444147231,
    792698256317637773501792283655, 792659570396550430565000571911, 634377087818449682896031816735,
    634377085454960598454142811167, 634377085454958348853352365087, 634222040719746820066209987711,
    792698253972683222536582056975, 713547160756048491433275149327, 713392153835724439128313678863,
    634188207174187056439613406271, 634168864360785273471643106367, 634164071139367589605513772159,
    634319037828711981805407910975, 634304509454248048992518880319, 634168883236416217263753083967,
    634377106799951000444146531359, 634222043025535750904306891903, 634207549930756193878889659519]

def b13 : Batch := ⟨4350, 171, 2315, 15032, 59774, 117916⟩
def l13 : List Nat := [
    634270482862562871033908534303, 951685927597537273720335256591, 951685965339647706124115790863,
    634391618632153140195109346335, 634352932766460107859346824223, 634333589953345992319722306591,
    634193054686845269382337166463, 634178564063728759560954068095, 653985588146701760604723600399,
    634255862268230485443051863103, 951724613205622159968721488911]

def b14 : Batch := ⟨4521, 212, 2533, 15737, 59939, 118086⟩
def l14 : List Nat := [
    634154371403063550467483303039, 961575002282624845698634464287, 634280149546753305472404659231,
    634260811456005672800412081183, 634241468642603889832441781279, 634202782721516546895650069535,
    634246228677410215586866240543, 634226885864300603646902647839, 634280149532922680648106351647,
    634280149530616837641040083999, 634260809080991806543304571935, 634280149530614588040249637919,
    634241374066235798494561516607, 634299742368246843956580695071, 634284989953969487497152023567,
    634381949582167497384525937695, 634381909336181737767876934687, 634343261341456095189847489567,
    634265625894804192848505977887, 634381947225595941968063740959]

def b15 : Batch := ⟨4733, 287, 3116, 18329, 59398, 119190⟩
def l15 : List Nat := [
    634386754488818815887595510815, 634391590192079224821681200159, 634391552413021296259325205535,
    634386756852307900331832941599, 634348108876011022613375654943, 634391592555568309265918630943,
    792688582538388629694511815711, 951685955899526426334468267023, 634391628081497932621528931359,
    951666655719019822871181630495, 951671491422280231805267319839, 634391630442681174056485624863,
    634391590159729868698379590687, 634275306755317869520465665055, 634270475774405893873277836319,
    634270473410914559830598384671, 951671510332658594068747537423, 792635429668475256064539905039,
    634314275441946913444531002383, 951666674627072045140715621391, 951685941734748482178487798799,
    634333523701859167159132044351, 634367390445810298151987346463, 634367390441194112931895213087]

def b16 : Batch := ⟨5020, 236, 2817, 17909, 59888, 118704⟩
def l16 : List Nat := [
    634294819185895248219528723519, 634154399709664389100108708991, 634377083082261617654099057695,
    634381918748574530429609286687, 634377085443444859089055751199, 634377085445750702098336488479,
    634319056711261576193574476831, 634241383522499241448452430879, 634381918785526530187845671967,
    634381956674940734388032478239, 634381918753172670464883137567, 634265635348760671289116703775,
    634246197934702954559353011327, 634188244925520860948968193087, 634304528329950909709763689535,
    634319035481345748911638395967, 634338416216503175719444266015, 634381899900672143996721806367,
    634265616459294599077350849567, 634377068919760168349533977631, 634260785478382623430163020831,
    634377066556268834304707034143, 634260783114891289385336077343, 634299657250361447647391349823,
    634391583090028678201176333343, 634275280777559958651640323103]

def b17 : Batch := ⟨5256, 272, 3047, 17992, 59975, 113527⟩
def l17 : List Nat := [
    634275223982466793945661742111, 634391618636764826282189102111, 634275299667156318597588032543,
    634391620997948067717145795615, 951705308162290910781615664135, 634270480496772376880227785759,
    634391580714996762359039761439, 951705293995191321434252135439, 634348099431282419875844242463,
    634348023725843617670960806975, 634231704996583214899734412415, 634270369373440837967210970175,
    634309340462816803605254995007, 634410904689602865044051446799, 634367404573636108542647843871,
    634255975761968641195132439567, 634367404594462932456042429471, 634212362183469099362265758847,
    634289997649702688067786341439, 634367399867480264366170864671, 634173714202558288223530056831,
    634212359819977767516378365055, 634173728355822749145860603007, 634289997649698188866188704831,
    634212378711731633158846741631, 634135085286179721417927621759]

def b18 : Batch := ⟨5528, 502, 3239, 18625, 59958, 113593⟩
def l18 : List Nat := [
    951676350758303535868079533063, 792640270094120197863871900679, 792708038864014696842293140495,
    871858830420971603348008721423, 634410989812220249049241213967, 871863590418812383360976149519,
    1030933523367416402792915524623, 634410992173403490484197907471, 1110278530659570118514518842383,
    1110239656581837338928376503311, 634333542526824342378473798719, 1110200975677687923288413625359,
    1110205773601890403660143320079, 634410992175709333493478644751, 634251019503357253893506612351,
    713401811060314160399222193279]

def b19 : Batch := ⟨6030, 752, 2492, 17866, 59893, 115932⟩
def l19 : List Nat := [
    634367390413496878380644072479, 663850411027391904613164842111, 664005380064082158024108768319,
    634415827876681949275504102415, 634188263810366248657616059455, 634265559652531811600150248511,
    634415827878987792284784839695, 634377085454947100832203586591, 634188226044048897887941311615,
    634338418568472096211366689823, 634260723949257856682843913279, 634207549930729145875666500735,
    653956562119665779172491590783, 634164033327912957737230859391, 634163957659440824974688058495,
    634163995401551257378468592767, 653951731143365489543798258815, 653951655474893356781255457919,
    653951693217003789185035992191, 634202718949821673828139596927, 653951731138758307124964686975,
    634202716590944275402530618495, 653951728779880908699355708543, 951821724097378258538808265743,
    951744050908615923793686219791, 951705364987528580856894508047, 634333533137359762509945584703,
    634270459236890697103630777375, 981381986095187215853338852415, 981401310018835259179041651775,
    664024734678500794859072355391, 822326619433573701169091542079, 634415832601354275291734789135,
    634260733393986318959912369215, 634280149530603340019100859423, 971488137187461090412665601087,
    971483296766427835044413406271, 971483296764124243835013364799, 634323861675102538869666708543,
    634168892644174641182010473535, 634246188486340204124544662591, 654111540601088998460164897855,
    653956571570161100772508662847, 654033867412326663715042851903, 1050750258979715069544423754755,
    911705230976370203625195105287]

def b20 : Batch := ⟨6782, 414, 2170, 15990, 59898, 117323⟩
def l20 : List Nat := [
    951705298731437942181100280847, 634328692720942696691263552575, 634173723628840085299735493759,
    634173721269962686874126515327, 634343232832070699608182037567, 634338456359054732988217613327,
    634338437469462876641930828815, 634338399506135630541711531023, 634188263801142806320736582719,
    634265559643308369263270771775, 634323871166168394565810338879, 634338359400521445111265180735,
    634323833405539233066353130559, 634323852239592945098511580223, 634168883208665047410855345215,
    634246179050830610353389534271, 654111531165579404689009769535, 634319002424627257419165301823,
    634319021258680969451323751487, 634164052227753071763667516479, 634241348069918634706201705535,
    654106700184667429041821940799, 634319000061140424774942522431, 634319018895194136807100972095,
    634164049864266239119444737087, 634241345706431802061978926143, 654106697821180596397599161407,
    634352894807729919926297893951, 634275205109059651985967488063, 634352894793894791502338661439,
    634410925905709257274715855887, 634352897171220131369953844239, 634270407152503316291486039103,
    634348099431268922253905017887, 634309340462803305987619126335, 634309338099316473343396346943,
    634212378711722634738505153663, 634135085286152673414704462975, 634154371375312378411258936447,
    634154295706840245648716135551, 634154333448950678052496669823, 634309333372342808054783343679,
    634212373987054812459105909887, 634135085281545490995870891135, 634154371370705195992425364607,
    634154295702233063229882563711, 634154333444343495633663097983, 634135082922668092570261912703,
    634154369011827797566816386175, 634154293343355664804273585279, 634154331085466097208054119551]

def b21 : Batch := ⟨7196, 557, 3402, 16180, 59912, 114254⟩
def l21 : List Nat := [
    1030952880310673564776143121415, 634367428302926843010593373215, 1110200933134699789832237923359,
    703464416579694416074397383807, 971483348855453952019426024479, 634207474225323027787823643775,
    673782869856515758827156733055, 693570567671968290633724132479, 634202643244411052140635815039,
    673778038875603783179968904319, 693565736691056314986536303743, 634202640885533653715026836607,
    673778036516726384754359925887, 693565734332178916560927325311, 733383298375096663319935839239,
    634255862305177986014689434687, 634391583117752811067450432543, 634352935123027168489420987423,
    634275299676375266148079475743, 634255862305179113014107954191, 634236614049859368737848810511]

def b22 : Batch := ⟨7753, 535, 4045, 17416, 59920, 118411⟩
def l22 : List Nat := [
    634391545320234522079420062751, 634275299657932955305286671391, 634391620988724704424844434463,
    634270463954654501188530191391, 634135085216936815522881928319, 634173657358939057383386840191,
    634135085272331126123911117951, 634193056988006729630207900799, 634192981282587100709089639551,
    673768376913779831748422728831, 634135082858059417097272949887, 634173655000061658957777861759,
    634135082913453727698302139519, 634193054629129331204598922367, 634192978923709702283480661119,
    673768374554902433322813750399, 852148472833229389683637619715, 634135078140304620245988015231,
    634173650282306862106492927103, 634135078195698930847017204863, 634193049911374534353313987711,
    634192974205954905432195726463, 673768369837147636471528815743, 991300112844239472541486291975,
    634352885363005961283182992447, 634294819185895250429264206911, 634352904238636905075292970047,
    634197935207709007387636735039, 634275231049874570330170924095, 693715941016740117559886683199,
    634270400068962594682983095359, 634372247378969621692843007007, 634333599347278433373356530719,
    634372285268383825893029813279, 634367451926288608811019246623, 634372228494115235495268293663,
    634134936386227657793437039743, 634135049833775768701217406079, 634135068704795026474832886911,
    634173640846797268335337798783, 634425503994029226731831827463, 753151577697665207627643100167,
    634348059104460468642945113151, 634270385915698133897823067199, 634386742701349291369159564319,
    634386747405268959796485266463, 634348099373577771476998790175, 634193057002987947255871511615,
    634348099431277925087308717087, 634270388279188344241967373343, 634406090202439805991363075087,
    634386747389038023023392775183, 634348061467950680086601063439, 634270388279188345341479017487]

def b23 : Batch := ⟨8288, 225, 1384, 5645, 17046, 31538⟩
def l23 : List Nat := [
    634348056740992812581055912975, 634193087710064914893399677967, 634270383552230477835933867023,
    634386785294669618013451426847]

def sm4 : List Nat := [
    634134936313486520338360567809]

def sm5 : List Nat := [
    634134936313486520338360568835]

def sm6 : List Nat := [
    634134936313486520338363718663, 634134936313486520344812465159]

def sm7 : List Nat := [
    634134936313513581557223263235, 634134936313504569927694035975, 634134936313486520345888308239,
    634134936313486533552921132047, 634134936313486535749796912143, 634134936313491026138121657359]

def sm8 : List Nat := [
    634134936368907896569161849863, 634134936368916930111604796423, 634135049816465041019385162759,
    634134936355066019309562158095, 634134936313486536855759387679, 634134936313513584858982546463,
    634134936313518084060580183071, 634134936322714399349658385439, 634134936313520333661370629151,
    634134936322716648950448831519, 634134936313520346868403452959, 634134936327341880947860618271,
    634134936327323831369282403359, 634134945762833425140437531679]

def sm9 : List Nat := [
    634309333372339427053303499779, 634135078192236785331716754435, 634193049907912388838013537283,
    634135068742896658976911404039, 634367409321427798111101660167, 634406057168867718475606404103,
    634135049816465041020461005839, 634367390413496875077805816847, 634135049816478565060769233935,
    634135049821081243845649251343, 634367390413496877274681596943, 634135002491401774665642826767,
    634367395140479536551280270351, 634135059270410091409991322639, 634135059284312641835526835215,
    634134988291964123379422776335, 634135007218377696152130735119, 634289981091431595501218225167,
    634135054561946158828578987023, 634135002493709873872731491343, 634135054550372004629090257935,
    634212345679439395892053007375, 634250998230745104198879271951, 634135054559640315819298249743,
    634135054541144128889564552207, 634134997762120018760209390607, 634135021468300414459803892767,
    634135030917647465293835967519, 634135012018958025372403285023, 634289981063707457139516685343,
    634135026199879008198369262623, 634134988291964122282060725279, 634299657192612807738993458207,
    634135016743630346851185695775, 634135035642319782359556267039, 634135021470608507069808098335,
    634135012025875545586838649887, 634134950538324474763425201183, 634135026188363303921093032991,
    634135026197559619210171235359, 634134950529087486447628434463, 634134988271197918851408968735,
    634144688150160198536143158303, 634173640843322725773765262399, 634134974124850003855751019583,
    634134936313521474971636923455, 634134936368915785572666113087, 634134936378130150444625886271,
    634134955212183862476784335935, 634134936382737332863459458111, 634134955216791044895617907775,
    634134936382764380866682616895, 634134964689266175594957175871, 634134964652300638666773036095,
    634154288575948681992475835455, 634134992998179614880332586047, 634192969477799003316250811455,
    634134974117932485767400078399, 634134950538323348863518325823, 634134955251452986216305228863,
    634134936385040924072859499583, 634134955219094636105017949247, 634134936385067972076082658367,
    634134964691569766804357217343, 634134964654604229876173077567, 634154288578252273201875876927,
    634134955219108133722653817919, 634134936385072471277680294975, 634134945802108193789885643839,
    634134945765160697631310183487, 634134945783589462490882341951, 634134969409324559257578863679,
    634144612481682438473055829055, 634134969372359026727458012223, 634154293296007070053160811583,
    634163955257831021484706987071]

def accountsl0 : List Pairs := [
    [],
    [],
    [⟨9, 9⟩, ⟨160, 160⟩, ⟨320, 320⟩, ⟨528, 528⟩],
    [⟨9, 9⟩, ⟨160, 160⟩, ⟨320, 320⟩, ⟨528, 528⟩],
    [⟨11, 11⟩, ⟨84, 84⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨496, 496⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨368, 368⟩, ⟨640, 640⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨304, 304⟩, ⟨704, 704⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨272, 272⟩, ⟨736, 736⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨400, 400⟩, ⟨608, 608⟩]]

def accountsl1 : List Pairs := [
    [⟨80, 80⟩, ⟨160, 160⟩, ⟨260, 260⟩, ⟨520, 520⟩],
    [⟨80, 80⟩, ⟨160, 160⟩, ⟨260, 260⟩, ⟨520, 520⟩],
    [⟨80, 80⟩, ⟨160, 160⟩, ⟨260, 260⟩, ⟨520, 520⟩],
    [⟨80, 80⟩, ⟨160, 160⟩, ⟨260, 260⟩, ⟨520, 520⟩],
    [⟨81, 81⟩, ⟨162, 162⟩, ⟨260, 260⟩, ⟨520, 520⟩],
    [⟨81, 81⟩, ⟨162, 162⟩, ⟨260, 260⟩, ⟨520, 520⟩],
    [⟨19, 19⟩, ⟨160, 160⟩, ⟨320, 320⟩, ⟨520, 520⟩],
    [⟨70, 70⟩, ⟨144, 144⟩, ⟨288, 288⟩, ⟨520, 520⟩],
    [⟨17, 17⟩, ⟨162, 162⟩, ⟨324, 324⟩, ⟨520, 520⟩],
    [⟨17, 17⟩, ⟨162, 162⟩, ⟨324, 324⟩, ⟨520, 520⟩],
    [⟨23, 23⟩, ⟨192, 192⟩, ⟨288, 288⟩, ⟨520, 520⟩],
    [⟨23, 23⟩, ⟨96, 96⟩, ⟨384, 384⟩, ⟨520, 520⟩],
    [⟨11, 11⟩, ⟨240, 240⟩, ⟨260, 260⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨146, 128⟩, ⟨268, 256⟩, ⟨608, 512⟩],
    [⟨11, 11⟩, ⟨240, 240⟩, ⟨260, 260⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨242, 32⟩, ⟨268, 256⟩, ⟨704, 512⟩],
    [⟨11, 11⟩, ⟨240, 240⟩, ⟨260, 260⟩, ⟨512, 512⟩],
    [⟨98, 98⟩, ⟨132, 132⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨98, 98⟩, ⟨132, 132⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨98, 98⟩, ⟨132, 132⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨34, 34⟩, ⟨196, 196⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨34, 34⟩, ⟨196, 196⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨34, 34⟩, ⟨196, 196⟩, ⟨264, 264⟩, ⟨528, 528⟩]]

def accountsl2 : List Pairs := [
    [⟨63, 1⟩, ⟨178, 128⟩, ⟨207, 2⟩, ⟨225, 32⟩, ⟨348, 256⟩, ⟨348, 256⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨342, 16⟩, ⟨358, 32⟩, ⟨640, 640⟩],
    [],
    [⟨127, 1⟩, ⟨198, 128⟩, ⟨312, 256⟩, ⟨512, 512⟩],
    [⟨119, 4⟩, ⟨242, 128⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨81, 81⟩, ⟨130, 130⟩, ⟨268, 268⟩, ⟨544, 544⟩],
    [⟨17, 17⟩, ⟨162, 162⟩, ⟨268, 268⟩, ⟨576, 576⟩],
    [⟨81, 81⟩, ⟨162, 162⟩, ⟨268, 268⟩, ⟨512, 512⟩],
    [⟨81, 81⟩, ⟨162, 162⟩, ⟨268, 268⟩, ⟨512, 512⟩],
    [⟨81, 81⟩, ⟨134, 134⟩, ⟨264, 264⟩, ⟨544, 544⟩],
    [⟨83, 83⟩, ⟨132, 132⟩, ⟨264, 264⟩, ⟨544, 544⟩],
    [⟨17, 17⟩, ⟨166, 166⟩, ⟨264, 264⟩, ⟨576, 576⟩],
    [⟨19, 19⟩, ⟨164, 164⟩, ⟨264, 264⟩, ⟨576, 576⟩]]

def accountsl3 : List Pairs := [
    [⟨23, 23⟩, ⟨224, 224⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨224, 224⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨224, 224⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨132, 132⟩, ⟨288, 288⟩, ⟨576, 576⟩],
    [⟨17, 17⟩, ⟨38, 38⟩, ⟨320, 320⟩, ⟨640, 640⟩],
    [⟨11, 11⟩, ⟨132, 132⟩, ⟨304, 304⟩, ⟨576, 576⟩],
    [⟨11, 11⟩, ⟨132, 132⟩, ⟨272, 272⟩, ⟨608, 608⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨132, 132⟩, ⟨768, 768⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨132, 132⟩, ⟨768, 768⟩],
    [⟨79, 2⟩, ⟨204, 128⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨31, 1⟩, ⟨156, 128⟩, ⟨288, 288⟩, ⟨576, 576⟩],
    [⟨34, 34⟩, ⟨68, 68⟩, ⟨136, 136⟩, ⟨784, 784⟩],
    [⟨34, 34⟩, ⟨68, 68⟩, ⟨136, 136⟩, ⟨784, 784⟩],
    [⟨34, 34⟩, ⟨68, 68⟩, ⟨136, 136⟩, ⟨784, 784⟩],
    [⟨7, 7⟩, ⟨136, 136⟩, ⟨368, 256⟩, ⟨624, 512⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨50, 50⟩, ⟨68, 68⟩, ⟨768, 768⟩],
    [⟨9, 9⟩, ⟨34, 34⟩, ⟨84, 84⟩, ⟨768, 768⟩],
    [⟨115, 2⟩, ⟨117, 4⟩, ⟨136, 136⟩, ⟨768, 768⟩],
    [⟨63, 1⟩, ⟨188, 128⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨111, 2⟩, ⟨236, 128⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨81, 81⟩, ⟨142, 142⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨83, 83⟩, ⟨140, 140⟩, ⟨288, 288⟩, ⟨512, 512⟩]]

def accountsl4 : List Pairs := [
    [⟨15, 15⟩, ⟨192, 192⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨15, 15⟩, ⟨192, 192⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨19, 19⟩, ⟨140, 140⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨140, 140⟩, ⟨288, 288⟩, ⟨576, 576⟩],
    [⟨23, 23⟩, ⟨136, 136⟩, ⟨288, 288⟩, ⟨576, 576⟩],
    [⟨66, 66⟩, ⟨140, 140⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨17, 17⟩, ⟨140, 140⟩, ⟨288, 288⟩, ⟨576, 576⟩],
    [⟨19, 19⟩, ⟨96, 96⟩, ⟨140, 140⟩, ⟨768, 768⟩],
    [⟨50, 50⟩, ⟨389, 4⟩, ⟨393, 8⟩, ⟨576, 576⟩],
    [⟨3, 3⟩, ⟨188, 128⟩, ⟨332, 256⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨156, 128⟩, ⟨364, 256⟩, ⟨512, 512⟩],
    [⟨112, 112⟩, ⟨391, 4⟩, ⟨395, 8⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨112, 112⟩, ⟨391, 4⟩, ⟨395, 8⟩, ⟨512, 512⟩],
    [⟨112, 112⟩, ⟨391, 4⟩, ⟨395, 8⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨112, 112⟩, ⟨391, 4⟩, ⟨395, 8⟩, ⟨512, 512⟩],
    [⟨112, 112⟩, ⟨391, 4⟩, ⟨395, 8⟩, ⟨512, 512⟩],
    [⟨34, 34⟩, ⟨68, 68⟩, ⟨392, 392⟩, ⟨528, 528⟩],
    [⟨34, 34⟩, ⟨68, 68⟩, ⟨392, 392⟩, ⟨528, 528⟩],
    [⟨34, 34⟩, ⟨68, 68⟩, ⟨392, 392⟩, ⟨528, 528⟩],
    [⟨7, 7⟩, ⟨232, 128⟩, ⟨360, 256⟩, ⟨528, 528⟩],
    [⟨7, 7⟩, ⟨216, 128⟩, ⟨344, 256⟩, ⟨544, 544⟩],
    [⟨49, 49⟩, ⟨70, 70⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨49, 49⟩, ⟨138, 138⟩, ⟨324, 324⟩, ⟨512, 512⟩],
    [⟨49, 49⟩, ⟨70, 70⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨184, 128⟩, ⟨344, 256⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨184, 128⟩, ⟨312, 256⟩, ⟨576, 576⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨100, 100⟩, ⟨395, 8⟩, ⟨403, 16⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨186, 128⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨49, 16⟩, ⟨239, 2⟩, ⟨460, 256⟩, ⟨512, 512⟩],
    [⟨103, 6⟩, ⟨113, 16⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨231, 4⟩, ⟨241, 16⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨21, 21⟩, ⟨98, 98⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨218, 128⟩, ⟨218, 128⟩, ⟨300, 256⟩, ⟨343, 4⟩, ⟨353, 32⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨49, 49⟩, ⟨138, 138⟩, ⟨324, 324⟩, ⟨512, 512⟩]]

def accountsl5 : List Pairs := [
    [⟨55, 5⟩, ⟨114, 64⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨183, 4⟩, ⟨242, 64⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨252, 128⟩, ⟨380, 256⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨252, 128⟩, ⟨380, 256⟩, ⟨512, 512⟩],
    [⟨114, 66⟩, ⟨393, 8⟩, ⟨437, 4⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨438, 48⟩, ⟨454, 64⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨96, 96⟩, ⟨396, 396⟩, ⟨512, 512⟩],
    [⟨96, 96⟩, ⟨399, 12⟩, ⟨403, 16⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨224, 224⟩, ⟨268, 268⟩, ⟨512, 512⟩],
    [⟨160, 160⟩, ⟨335, 4⟩, ⟨339, 16⟩, ⟨512, 512⟩],
    [⟨96, 96⟩, ⟨399, 8⟩, ⟨403, 16⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨188, 128⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨95, 2⟩, ⟨220, 128⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨186, 128⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨111, 4⟩, ⟨234, 128⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨15, 15⟩, ⟨160, 160⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨188, 128⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨95, 2⟩, ⟨220, 128⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨140, 140⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨96, 96⟩, ⟨399, 8⟩, ⟨407, 16⟩, ⟨512, 512⟩],
    [⟨96, 96⟩, ⟨399, 8⟩, ⟨407, 16⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨96, 96⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨72, 72⟩, ⟨144, 144⟩, ⟨800, 800⟩],
    [⟨5, 5⟩, ⟨72, 72⟩, ⟨400, 400⟩, ⟨544, 544⟩],
    [⟨11, 11⟩, ⟨48, 48⟩, ⟨68, 68⟩, ⟨896, 896⟩],
    [⟨11, 11⟩, ⟨68, 68⟩, ⟨304, 304⟩, ⟨640, 640⟩],
    [⟨5, 5⟩, ⟨72, 72⟩, ⟨400, 400⟩, ⟨544, 544⟩],
    [⟨11, 11⟩, ⟨48, 48⟩, ⟨324, 324⟩, ⟨640, 640⟩],
    [⟨11, 11⟩, ⟨176, 176⟩, ⟨324, 324⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨176, 176⟩, ⟨324, 324⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩]]

def accountsl6 : List Pairs := [
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨21, 21⟩, ⟨74, 74⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨18, 18⟩, ⟨160, 160⟩, ⟨768, 768⟩],
    [⟨9, 9⟩, ⟨214, 16⟩, ⟨226, 32⟩, ⟨768, 768⟩],
    [⟨9, 9⟩, ⟨34, 34⟩, ⟨276, 276⟩, ⟨640, 640⟩],
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨49, 49⟩, ⟨78, 78⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨15, 15⟩, ⟨240, 128⟩, ⟨368, 256⟩, ⟨512, 512⟩],
    [⟨51, 51⟩, ⟨76, 76⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨15, 15⟩, ⟨240, 128⟩, ⟨368, 256⟩, ⟨512, 512⟩],
    [⟨15, 15⟩, ⟨240, 128⟩, ⟨368, 256⟩, ⟨512, 512⟩]]

def accountsl7 : List Pairs := [
    [⟨5, 5⟩, ⟨144, 144⟩, ⟨328, 328⟩, ⟨544, 544⟩],
    [⟨223, 2⟩, ⟨229, 32⟩, ⟨280, 256⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨242, 128⟩, ⟨268, 256⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨31, 1⟩, ⟨250, 64⟩, ⟨374, 32⟩, ⟨424, 256⟩, ⟨452, 128⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨198, 128⟩, ⟨312, 256⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨213, 16⟩, ⟨239, 2⟩, ⟨296, 256⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨146, 128⟩, ⟨364, 256⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨51, 51⟩, ⟨76, 76⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨63, 3⟩, ⟨124, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨224, 224⟩, ⟨268, 268⟩, ⟨512, 512⟩],
    [⟨192, 192⟩, ⟨303, 4⟩, ⟨307, 16⟩, ⟨512, 512⟩],
    [⟨160, 160⟩, ⟨335, 8⟩, ⟨339, 16⟩, ⟨512, 512⟩],
    [⟨159, 2⟩, ⟨217, 64⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨175, 4⟩, ⟨233, 64⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨15, 15⟩, ⟨192, 192⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨175, 4⟩, ⟨234, 64⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨49, 49⟩, ⟨78, 78⟩, ⟨384, 384⟩, ⟨512, 512⟩]]

def accountsl8 : List Pairs := [
    [⟨5, 5⟩, ⟨200, 200⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨50, 50⟩, ⟨197, 4⟩, ⟨201, 8⟩, ⟨768, 768⟩],
    [⟨50, 50⟩, ⟨197, 4⟩, ⟨201, 8⟩, ⟨768, 768⟩],
    [⟨199, 4⟩, ⟨203, 8⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨11, 11⟩, ⟨48, 48⟩, ⟨196, 196⟩, ⟨768, 768⟩],
    [⟨48, 48⟩, ⟨199, 4⟩, ⟨203, 8⟩, ⟨768, 768⟩],
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨196, 196⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨188, 128⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨95, 2⟩, ⟨220, 128⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨31, 3⟩, ⟨156, 128⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨203, 8⟩, ⟨203, 8⟩, ⟨246, 32⟩, ⟨305, 16⟩, ⟨340, 256⟩, ⟨423, 4⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨203, 8⟩, ⟨231, 4⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨49, 49⟩, ⟨74, 74⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨34, 34⟩, ⟨136, 136⟩, ⟨768, 768⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨124, 64⟩, ⟨188, 128⟩, ⟨768, 768⟩],
    [⟨34, 34⟩, ⟨201, 8⟩, ⟨213, 4⟩, ⟨768, 768⟩],
    [⟨203, 8⟩, ⟨215, 4⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨246, 16⟩, ⟨484, 256⟩, ⟨512, 512⟩],
    [⟨51, 2⟩, ⟨53, 4⟩, ⟨200, 200⟩, ⟨768, 768⟩],
    [⟨51, 2⟩, ⟨53, 4⟩, ⟨200, 200⟩, ⟨768, 768⟩],
    [⟨53, 4⟩, ⟨115, 2⟩, ⟨136, 136⟩, ⟨768, 768⟩],
    [⟨9, 9⟩, ⟨214, 16⟩, ⟨230, 32⟩, ⟨768, 768⟩],
    [⟨5, 5⟩, ⟨378, 64⟩, ⟨442, 128⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨378, 64⟩, ⟨442, 128⟩, ⟨512, 512⟩],
    [⟨201, 8⟩, ⟨243, 2⟩, ⟨308, 260⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨122, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨74, 74⟩, ⟨405, 16⟩, ⟨421, 32⟩, ⟨512, 512⟩],
    [⟨203, 8⟩, ⟨247, 4⟩, ⟨304, 256⟩, ⟨512, 512⟩],
    [⟨203, 8⟩, ⟨247, 4⟩, ⟨304, 256⟩, ⟨512, 512⟩]]

def accountsl9 : List Pairs := [
    [⟨159, 2⟩, ⟨181, 32⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨15, 15⟩, ⟨160, 160⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨207, 8⟩, ⟨229, 32⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨140, 140⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨37, 37⟩, ⟨74, 74⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨200, 200⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨77, 77⟩, ⟨162, 162⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨12, 12⟩, ⟨496, 256⟩, ⟨752, 512⟩],
    [⟨73, 73⟩, ⟨150, 150⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨75, 75⟩, ⟨148, 148⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨34, 34⟩, ⟨324, 324⟩, ⟨648, 648⟩],
    [⟨17, 17⟩, ⟨34, 34⟩, ⟨324, 324⟩, ⟨648, 648⟩],
    [⟨11, 11⟩, ⟨48, 48⟩, ⟨452, 452⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨80, 80⟩, ⟨160, 160⟩, ⟨768, 768⟩],
    [⟨81, 16⟩, ⟨239, 2⟩, ⟨428, 256⟩, ⟨512, 512⟩],
    [⟨38, 38⟩, ⟨457, 8⟩, ⟨465, 16⟩, ⟨512, 512⟩],
    [⟨38, 38⟩, ⟨457, 8⟩, ⟨465, 16⟩, ⟨512, 512⟩],
    [⟨167, 4⟩, ⟨167, 4⟩, ⟨250, 64⟩, ⟨312, 256⟩, ⟨337, 16⟩, ⟨459, 8⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨252, 192⟩, ⟨316, 256⟩, ⟨512, 512⟩],
    [⟨51, 2⟩, ⟨53, 4⟩, ⟨200, 200⟩, ⟨768, 768⟩],
    [⟨9, 9⟩, ⟨86, 16⟩, ⟨422, 32⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨214, 16⟩, ⟨294, 32⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨378, 64⟩, ⟨442, 128⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨470, 16⟩, ⟨486, 32⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨470, 16⟩, ⟨486, 32⟩, ⟨512, 512⟩]]

def accountsl10 : List Pairs := [
    [⟨115, 2⟩, ⟨181, 4⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨34, 34⟩, ⟨332, 332⟩, ⟨640, 640⟩],
    [⟨17, 17⟩, ⟨38, 38⟩, ⟨328, 328⟩, ⟨640, 640⟩],
    [⟨19, 19⟩, ⟨36, 36⟩, ⟨328, 328⟩, ⟨640, 640⟩],
    [⟨3, 3⟩, ⟨36, 36⟩, ⟨856, 64⟩, ⟨920, 128⟩],
    [⟨3, 3⟩, ⟨20, 20⟩, ⟨744, 128⟩, ⟨872, 256⟩]]

def accountsl11 : List Pairs := [
    [⟨9, 9⟩, ⟨20, 20⟩, ⟨384, 384⟩, ⟨576, 576⟩],
    [⟨9, 9⟩, ⟨118, 16⟩, ⟨356, 256⟩, ⟨640, 640⟩],
    [⟨9, 9⟩, ⟨146, 146⟩, ⟨260, 260⟩, ⟨576, 576⟩],
    [⟨21, 21⟩, ⟨42, 42⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨21, 21⟩, ⟨42, 42⟩, ⟨320, 320⟩, ⟨640, 640⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨320, 320⟩, ⟨640, 640⟩],
    [⟨19, 19⟩, ⟨44, 44⟩, ⟨320, 320⟩, ⟨640, 640⟩],
    [⟨15, 15⟩, ⟨176, 176⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨320, 320⟩, ⟨640, 640⟩],
    [⟨23, 23⟩, ⟨40, 40⟩, ⟨320, 320⟩, ⟨640, 640⟩]]

def accountsl12 : List Pairs := [
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨384, 384⟩, ⟨576, 576⟩],
    [⟨7, 7⟩, ⟨208, 208⟩, ⟨296, 296⟩, ⟨512, 512⟩],
    [⟨80, 80⟩, ⟨295, 4⟩, ⟨297, 8⟩, ⟨640, 640⟩],
    [⟨127, 1⟩, ⟨178, 128⟩, ⟨332, 256⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨238, 32⟩, ⟨460, 256⟩, ⟨512, 512⟩],
    [⟨177, 16⟩, ⟨239, 2⟩, ⟨332, 256⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨40, 40⟩, ⟨336, 336⟩, ⟨640, 640⟩],
    [⟨3, 3⟩, ⟨80, 80⟩, ⟨296, 296⟩, ⟨640, 640⟩],
    [⟨9, 9⟩, ⟨374, 64⟩, ⟨438, 128⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨372, 64⟩, ⟨436, 128⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨372, 64⟩, ⟨436, 128⟩, ⟨512, 512⟩],
    [⟨211, 16⟩, ⟨231, 4⟩, ⟨264, 264⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨122, 32⟩, ⟨344, 256⟩, ⟨640, 640⟩],
    [⟨5, 5⟩, ⟨40, 40⟩, ⟨384, 384⟩, ⟨576, 576⟩],
    [⟨5, 5⟩, ⟨162, 162⟩, ⟨264, 264⟩, ⟨576, 576⟩],
    [⟨21, 21⟩, ⟨194, 194⟩, ⟨296, 296⟩, ⟨512, 512⟩],
    [⟨41, 41⟩, ⟨194, 194⟩, ⟨276, 276⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨230, 128⟩, ⟨280, 256⟩, ⟨512, 512⟩],
    [⟨79, 2⟩, ⟨79, 2⟩, ⟨249, 32⟩, ⟨373, 16⟩, ⟨408, 256⟩, ⟨420, 128⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨121, 32⟩, ⟨121, 32⟩, ⟨207, 2⟩, ⟨343, 4⟩, ⟨396, 256⟩, ⟨402, 128⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨41, 41⟩, ⟨194, 194⟩, ⟨276, 276⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨45, 45⟩, ⟨146, 146⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨43, 43⟩, ⟨192, 192⟩, ⟨276, 276⟩, ⟨512, 512⟩]]

def accountsl13 : List Pairs := [
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨100, 100⟩, ⟨136, 136⟩, ⟨768, 768⟩],
    [⟨3, 3⟩, ⟨68, 68⟩, ⟨168, 168⟩, ⟨768, 768⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨246, 64⟩, ⟨436, 256⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨366, 32⟩, ⟨458, 128⟩, ⟨512, 512⟩],
    [⟨171, 8⟩, ⟨231, 4⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨218, 128⟩, ⟨292, 256⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨192, 192⟩, ⟨288, 288⟩, ⟨528, 528⟩],
    [⟨171, 8⟩, ⟨171, 8⟩, ⟨245, 16⟩, ⟨338, 64⟩, ⟨356, 256⟩, ⟨407, 4⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨68, 68⟩, ⟨136, 136⟩, ⟨768, 768⟩]]

def accountsl14 : List Pairs := [
    [⟨43, 43⟩, ⟨196, 196⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨192, 192⟩, ⟨768, 768⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨208, 208⟩, ⟨296, 296⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨208, 208⟩, ⟨296, 296⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨188, 128⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨430, 32⟩, ⟨454, 64⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨151, 4⟩, ⟨151, 4⟩, ⟨249, 32⟩, ⟨344, 256⟩, ⟨354, 64⟩, ⟨427, 8⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨21, 21⟩, ⟨98, 98⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨252, 128⟩, ⟨380, 256⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨170, 170⟩, ⟨324, 324⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨102, 102⟩, ⟨392, 392⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨170, 170⟩, ⟨324, 324⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨448, 448⟩, ⟨512, 512⟩]]

def accountsl15 : List Pairs := [
    [⟨7, 7⟩, ⟨104, 104⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨104, 104⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨104, 104⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨104, 104⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨104, 104⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨104, 104⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨320, 320⟩, ⟨640, 640⟩],
    [⟨7, 7⟩, ⟨72, 72⟩, ⟨160, 160⟩, ⟨768, 768⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨192, 192⟩, ⟨768, 768⟩],
    [⟨103, 2⟩, ⟨105, 8⟩, ⟨144, 144⟩, ⟨768, 768⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨103, 6⟩, ⟨105, 8⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨242, 128⟩, ⟨372, 256⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨430, 32⟩, ⟨462, 64⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨428, 32⟩, ⟨460, 64⟩, ⟨512, 512⟩],
    [⟨3, 3⟩, ⟨188, 32⟩, ⟨220, 64⟩, ⟨768, 768⟩],
    [],
    [⟨9, 9⟩, ⟨374, 16⟩, ⟨482, 128⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨186, 32⟩, ⟨218, 64⟩, ⟨768, 768⟩],
    [⟨105, 8⟩, ⟨115, 2⟩, ⟨132, 132⟩, ⟨768, 768⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨108, 108⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨104, 104⟩, ⟨384, 384⟩, ⟨512, 512⟩]]

def accountsl16 : List Pairs := [
    [⟨41, 41⟩, ⟨86, 86⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨77, 77⟩, ⟨162, 162⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨176, 176⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨176, 176⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨176, 176⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨176, 176⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨104, 104⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨176, 176⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨238, 32⟩, ⟨460, 256⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨144, 144⟩, ⟨359, 4⟩, ⟨361, 8⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨242, 128⟩, ⟨364, 256⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨162, 128⟩, ⟨348, 256⟩, ⟨512, 512⟩],
    [⟨21, 21⟩, ⟨194, 194⟩, ⟨296, 296⟩, ⟨512, 512⟩],
    [⟨117, 16⟩, ⟨117, 16⟩, ⟨207, 2⟩, ⟨363, 8⟩, ⟨396, 256⟩, ⟨418, 128⟩, ⟨512, 512⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨21, 21⟩, ⟨194, 194⟩, ⟨296, 296⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨162, 162⟩, ⟨332, 332⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨162, 162⟩, ⟨332, 332⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨166, 166⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨166, 166⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨164, 164⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨164, 164⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨45, 45⟩, ⟨82, 82⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨200, 200⟩, ⟨304, 304⟩, ⟨512, 512⟩]]

def accountsl17 : List Pairs := [
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨17, 17⟩, ⟨430, 32⟩, ⟨458, 64⟩, ⟨512, 512⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨234, 8⟩, ⟨242, 16⟩, ⟨768, 768⟩],
    [⟨17, 17⟩, ⟨430, 32⟩, ⟨462, 64⟩, ⟨512, 512⟩],
    [⟨231, 2⟩, ⟨233, 8⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨18, 18⟩, ⟨229, 4⟩, ⟨233, 8⟩, ⟨768, 768⟩],
    [⟨15, 3⟩, ⟨252, 64⟩, ⟨432, 256⟩, ⟨512, 512⟩],
    [⟨231, 4⟩, ⟨235, 8⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨174, 128⟩, ⟨336, 256⟩, ⟨512, 512⟩],
    [⟨231, 4⟩, ⟨235, 8⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨5, 5⟩, ⟨378, 96⟩, ⟨410, 128⟩, ⟨512, 512⟩],
    [⟨111, 2⟩, ⟨117, 16⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨115, 2⟩, ⟨233, 8⟩, ⟨260, 260⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨172, 172⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨19, 19⟩, ⟨172, 172⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨45, 45⟩, ⟨82, 82⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨168, 168⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨200, 200⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨168, 168⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨23, 23⟩, ⟨200, 200⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨41, 41⟩, ⟨86, 86⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨43, 43⟩, ⟨148, 148⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨85, 85⟩, ⟨170, 170⟩, ⟨256, 256⟩, ⟨512, 512⟩]]

def accountsl18 : List Pairs := [
    [⟨3, 3⟩, ⟨188, 32⟩, ⟨220, 64⟩, ⟨768, 768⟩],
    [],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨352, 352⟩, ⟨640, 640⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨288, 288⟩, ⟨704, 704⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨480, 480⟩, ⟨512, 512⟩],
    [⟨25, 8⟩, ⟨247, 2⟩, ⟨292, 256⟩, ⟨704, 512⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨224, 224⟩, ⟨768, 768⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨480, 480⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨96, 96⟩, ⟨896, 896⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨352, 352⟩, ⟨640, 640⟩],
    [⟨25, 25⟩, ⟨70, 70⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨224, 224⟩, ⟨768, 768⟩],
    [⟨25, 8⟩, ⟨55, 2⟩, ⟨484, 64⟩, ⟨896, 512⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨480, 480⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨148, 148⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨148, 148⟩, ⟨288, 288⟩, ⟨576, 576⟩]]

def accountsl19 : List Pairs := [
    [⟨31, 31⟩, ⟨160, 160⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨192, 192⟩, ⟨260, 260⟩, ⟨536, 536⟩],
    [⟨33, 33⟩, ⟨70, 70⟩, ⟨384, 384⟩, ⟨536, 536⟩],
    [⟨15, 1⟩, ⟨30, 16⟩, ⟨480, 480⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨210, 192⟩, ⟨300, 256⟩, ⟨512, 512⟩],
    [⟨207, 2⟩, ⟨221, 16⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨15, 1⟩, ⟨30, 16⟩, ⟨480, 480⟩, ⟨512, 512⟩],
    [⟨11, 11⟩, ⟨372, 64⟩, ⟨436, 128⟩, ⟨512, 512⟩],
    [⟨127, 1⟩, ⟨210, 128⟩, ⟨300, 256⟩, ⟨512, 512⟩],
    [⟨27, 9⟩, ⟨374, 32⟩, ⟨452, 128⟩, ⟨512, 512⟩],
    [⟨207, 2⟩, ⟨221, 16⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨192, 192⟩, ⟨284, 284⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨192, 192⟩, ⟨268, 268⟩, ⟨528, 528⟩],
    [⟨35, 35⟩, ⟨196, 196⟩, ⟨280, 280⟩, ⟨512, 512⟩],
    [⟨97, 97⟩, ⟨134, 134⟩, ⟨280, 280⟩, ⟨512, 512⟩],
    [⟨69, 69⟩, ⟨162, 162⟩, ⟨280, 280⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨196, 196⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨97, 97⟩, ⟨134, 134⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨69, 69⟩, ⟨162, 162⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨39, 39⟩, ⟨192, 192⟩, ⟨280, 280⟩, ⟨512, 512⟩],
    [⟨39, 39⟩, ⟨192, 192⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨39, 39⟩, ⟨192, 192⟩, ⟨280, 280⟩, ⟨512, 512⟩],
    [⟨39, 39⟩, ⟨192, 192⟩, ⟨264, 264⟩, ⟨528, 528⟩],
    [⟨15, 1⟩, ⟨30, 16⟩, ⟨224, 224⟩, ⟨768, 768⟩],
    [⟨15, 1⟩, ⟨30, 16⟩, ⟨224, 224⟩, ⟨768, 768⟩],
    [⟨15, 1⟩, ⟨30, 16⟩, ⟨224, 224⟩, ⟨768, 768⟩],
    [⟨207, 2⟩, ⟨221, 16⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨422, 32⟩, ⟨454, 64⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨156, 156⟩, ⟨768, 768⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨140, 140⟩, ⟨784, 784⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨388, 388⟩, ⟨536, 536⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨276, 276⟩, ⟨648, 648⟩],
    [⟨15, 1⟩, ⟨30, 16⟩, ⟨480, 480⟩, ⟨512, 512⟩],
    [⟨207, 2⟩, ⟨221, 16⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 128⟩, ⟨376, 256⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨156, 156⟩, ⟨768, 768⟩],
    [⟨33, 33⟩, ⟨70, 70⟩, ⟨152, 152⟩, ⟨768, 768⟩],
    [⟨35, 35⟩, ⟨68, 68⟩, ⟨152, 152⟩, ⟨768, 768⟩],
    [⟨33, 33⟩, ⟨70, 70⟩, ⟨408, 408⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨194, 194⟩, ⟨284, 284⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨154, 154⟩, ⟨324, 324⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨70, 70⟩, ⟨392, 392⟩, ⟨528, 528⟩],
    [⟨33, 33⟩, ⟨194, 194⟩, ⟨268, 268⟩, ⟨528, 528⟩],
    [⟨33, 33⟩, ⟨138, 138⟩, ⟨324, 324⟩, ⟨528, 528⟩],
    [⟨3, 3⟩, ⟨124, 4⟩, ⟨248, 128⟩, ⟨768, 768⟩],
    [⟨5, 5⟩, ⟨26, 26⟩, ⟨480, 256⟩, ⟨736, 512⟩]]

def accountsl20 : List Pairs := [
    [⟨7, 7⟩, ⟨72, 72⟩, ⟨144, 144⟩, ⟨768, 768⟩],
    [⟨63, 1⟩, ⟨126, 64⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨31, 31⟩, ⟨192, 192⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨31, 31⟩, ⟨192, 192⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨70, 70⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 80⟩, ⟨424, 256⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨160, 160⟩, ⟨343, 4⟩, ⟨347, 8⟩, ⟨512, 512⟩],
    [⟨63, 1⟩, ⟨178, 128⟩, ⟨332, 320⟩, ⟨512, 512⟩],
    [⟨207, 2⟩, ⟨225, 32⟩, ⟨284, 272⟩, ⟨512, 512⟩],
    [⟨207, 2⟩, ⟨221, 16⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨94, 94⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨78, 78⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨194, 194⟩, ⟨284, 284⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨146, 146⟩, ⟨332, 332⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨78, 78⟩, ⟨384, 384⟩, ⟨528, 528⟩],
    [⟨33, 33⟩, ⟨94, 94⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨78, 78⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨198, 198⟩, ⟨280, 280⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨150, 150⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨78, 78⟩, ⟨384, 384⟩, ⟨528, 528⟩],
    [⟨35, 35⟩, ⟨92, 92⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨76, 76⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨196, 196⟩, ⟨280, 280⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨148, 148⟩, ⟨328, 328⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨76, 76⟩, ⟨384, 384⟩, ⟨528, 528⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨152, 152⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨70, 70⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨215, 4⟩, ⟨219, 8⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨15, 3⟩, ⟨252, 64⟩, ⟨432, 256⟩, ⟨512, 512⟩],
    [⟨33, 33⟩, ⟨94, 94⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨92, 92⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨156, 156⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨93, 93⟩, ⟨162, 162⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨35, 35⟩, ⟨204, 204⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨97, 97⟩, ⟨142, 142⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨77, 77⟩, ⟨162, 162⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨39, 39⟩, ⟨88, 88⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨39, 39⟩, ⟨152, 152⟩, ⟨320, 320⟩, ⟨512, 512⟩],
    [⟨89, 89⟩, ⟨166, 166⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨39, 39⟩, ⟨200, 200⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨97, 97⟩, ⟨142, 142⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨73, 73⟩, ⟨166, 166⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨91, 91⟩, ⟨164, 164⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨39, 39⟩, ⟨200, 200⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨99, 99⟩, ⟨140, 140⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨75, 75⟩, ⟨164, 164⟩, ⟨272, 272⟩, ⟨512, 512⟩]]

def accountsl21 : List Pairs := [
    [⟨5, 5⟩, ⟨410, 16⟩, ⟨426, 32⟩, ⟨576, 576⟩],
    [⟨21, 21⟩, ⟨42, 42⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨21, 21⟩, ⟨42, 42⟩, ⟨320, 320⟩, ⟨640, 640⟩],
    [⟨65, 65⟩, ⟨130, 130⟩, ⟨260, 260⟩, ⟨568, 568⟩],
    [⟨25, 25⟩, ⟨38, 38⟩, ⟨192, 192⟩, ⟨768, 768⟩],
    [⟨65, 65⟩, ⟨130, 130⟩, ⟨316, 316⟩, ⟨512, 512⟩],
    [⟨65, 65⟩, ⟨130, 130⟩, ⟨284, 284⟩, ⟨544, 544⟩],
    [⟨65, 65⟩, ⟨130, 130⟩, ⟨268, 268⟩, ⟨560, 560⟩],
    [⟨65, 65⟩, ⟨134, 134⟩, ⟨312, 312⟩, ⟨512, 512⟩],
    [⟨65, 65⟩, ⟨134, 134⟩, ⟨280, 280⟩, ⟨544, 544⟩],
    [⟨65, 65⟩, ⟨134, 134⟩, ⟨264, 264⟩, ⟨560, 560⟩],
    [⟨67, 67⟩, ⟨132, 132⟩, ⟨312, 312⟩, ⟨512, 512⟩],
    [⟨67, 67⟩, ⟨132, 132⟩, ⟨280, 280⟩, ⟨544, 544⟩],
    [⟨67, 67⟩, ⟨132, 132⟩, ⟨264, 264⟩, ⟨560, 560⟩],
    [⟨5, 5⟩, ⟨186, 8⟩, ⟨432, 256⟩, ⟨576, 576⟩],
    [⟨7, 7⟩, ⟨152, 152⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨98, 98⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨152, 152⟩, ⟨352, 352⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩]]

def accountsl22 : List Pairs := [
    [⟨25, 25⟩, ⟨98, 98⟩, ⟨388, 388⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨422, 36⟩, ⟨450, 64⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨38, 38⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨29, 17⟩, ⟨430, 32⟩, ⟨450, 64⟩, ⟨512, 512⟩],
    [⟨65, 65⟩, ⟨190, 190⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨65, 65⟩, ⟨158, 158⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨81, 81⟩, ⟨174, 174⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨47, 47⟩, ⟨192, 192⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨65, 65⟩, ⟨142, 142⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨65, 65⟩, ⟨142, 142⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨67, 67⟩, ⟨188, 188⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨67, 67⟩, ⟨156, 156⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨83, 83⟩, ⟨172, 172⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨47, 47⟩, ⟨192, 192⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨67, 67⟩, ⟨140, 140⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨67, 67⟩, ⟨140, 140⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨3, 3⟩, ⟨192, 192⟩, ⟨796, 16⟩, ⟨812, 32⟩],
    [⟨71, 71⟩, ⟨184, 184⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨71, 71⟩, ⟨152, 152⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨87, 87⟩, ⟨168, 168⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨47, 47⟩, ⟨192, 192⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨71, 71⟩, ⟨136, 136⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨71, 71⟩, ⟨136, 136⟩, ⟨272, 272⟩, ⟨544, 544⟩],
    [⟨7, 7⟩, ⟨72, 72⟩, ⟨176, 176⟩, ⟨768, 768⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨57, 57⟩, ⟨70, 70⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨41, 41⟩, ⟨70, 70⟩, ⟨400, 400⟩, ⟨512, 512⟩],
    [⟨70, 70⟩, ⟨409, 16⟩, ⟨425, 32⟩, ⟨512, 512⟩],
    [⟨70, 70⟩, ⟨409, 16⟩, ⟨425, 32⟩, ⟨512, 512⟩],
    [⟨41, 41⟩, ⟨70, 70⟩, ⟨384, 384⟩, ⟨528, 528⟩],
    [⟨70, 70⟩, ⟨409, 16⟩, ⟨425, 32⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨230, 34⟩, ⟨452, 256⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨194, 194⟩, ⟨292, 292⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨38, 38⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨38, 38⟩, ⟨448, 448⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨102, 102⟩, ⟨384, 384⟩, ⟨512, 512⟩],
    [⟨127, 127⟩, ⟨128, 128⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨95, 95⟩, ⟨160, 160⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨79, 79⟩, ⟨176, 176⟩, ⟨256, 256⟩, ⟨512, 512⟩],
    [⟨79, 79⟩, ⟨144, 144⟩, ⟨288, 288⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨384, 384⟩, ⟨544, 544⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 40⟩, ⟨464, 256⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨200, 200⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨41, 41⟩, ⟨198, 198⟩, ⟨272, 272⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨248, 72⟩, ⟨432, 256⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩]]

def accountsl23 : List Pairs := [
    [⟨7, 7⟩, ⟨88, 88⟩, ⟨416, 416⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨200, 200⟩, ⟨304, 304⟩, ⟨512, 512⟩],
    [⟨7, 7⟩, ⟨168, 168⟩, ⟨336, 336⟩, ⟨512, 512⟩],
    [⟨25, 25⟩, ⟨38, 38⟩, ⟨448, 448⟩, ⟨512, 512⟩]]

def accountssm4 : List Pairs := [
    [⟨1, 1⟩, ⟨2, 2⟩, ⟨4, 4⟩, ⟨8, 8⟩]]

def accountssm5 : List Pairs := [
    [⟨3, 3⟩, ⟨4, 4⟩, ⟨8, 8⟩, ⟨16, 16⟩]]

def accountssm6 : List Pairs := [
    [⟨7, 7⟩, ⟨8, 8⟩, ⟨16, 16⟩, ⟨32, 32⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨16, 16⟩, ⟨32, 32⟩]]

def accountssm7 : List Pairs := [
    [⟨3, 3⟩, ⟨20, 20⟩, ⟨40, 40⟩, ⟨64, 64⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨48, 48⟩, ⟨64, 64⟩],
    [⟨15, 15⟩, ⟨16, 16⟩, ⟨32, 32⟩, ⟨64, 64⟩],
    [⟨11, 11⟩, ⟨20, 20⟩, ⟨32, 32⟩, ⟨64, 64⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨32, 32⟩, ⟨64, 64⟩],
    [⟨9, 9⟩, ⟨18, 18⟩, ⟨36, 36⟩, ⟨64, 64⟩]]

def accountssm8 : List Pairs := [
    [⟨7, 7⟩, ⟨40, 40⟩, ⟨80, 80⟩, ⟨128, 128⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨112, 112⟩, ⟨128, 128⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨80, 80⟩, ⟨160, 160⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨96, 96⟩, ⟨128, 128⟩],
    [⟨31, 31⟩, ⟨32, 32⟩, ⟨64, 64⟩, ⟨128, 128⟩],
    [⟨23, 23⟩, ⟨40, 40⟩, ⟨64, 64⟩, ⟨128, 128⟩],
    [⟨19, 19⟩, ⟨44, 44⟩, ⟨64, 64⟩, ⟨128, 128⟩],
    [⟨19, 19⟩, ⟨36, 36⟩, ⟨72, 72⟩, ⟨128, 128⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨64, 64⟩, ⟨128, 128⟩],
    [⟨17, 17⟩, ⟨38, 38⟩, ⟨72, 72⟩, ⟨128, 128⟩],
    [⟨21, 21⟩, ⟨42, 42⟩, ⟨64, 64⟩, ⟨128, 128⟩],
    [⟨11, 11⟩, ⟨48, 48⟩, ⟨68, 68⟩, ⟨128, 128⟩],
    [⟨17, 17⟩, ⟨34, 34⟩, ⟨76, 76⟩, ⟨128, 128⟩],
    [⟨17, 17⟩, ⟨34, 34⟩, ⟨68, 68⟩, ⟨136, 136⟩]]

def accountssm9 : List Pairs := [
    [⟨3, 3⟩, ⟨36, 36⟩, ⟨88, 88⟩, ⟨384, 384⟩],
    [⟨3, 3⟩, ⟨84, 84⟩, ⟨168, 168⟩, ⟨256, 256⟩],
    [⟨3, 3⟩, ⟨44, 44⟩, ⟨192, 192⟩, ⟨272, 272⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨240, 240⟩, ⟨256, 256⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨176, 176⟩, ⟨320, 320⟩],
    [⟨5, 5⟩, ⟨10, 10⟩, ⟨144, 144⟩, ⟨352, 352⟩],
    [⟨15, 15⟩, ⟨80, 80⟩, ⟨160, 160⟩, ⟨256, 256⟩],
    [⟨11, 11⟩, ⟨20, 20⟩, ⟨160, 160⟩, ⟨320, 320⟩],
    [⟨11, 11⟩, ⟨52, 52⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨11, 11⟩, ⟨84, 84⟩, ⟨160, 160⟩, ⟨256, 256⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨160, 160⟩, ⟨320, 320⟩],
    [⟨7, 7⟩, ⟨120, 64⟩, ⟨184, 128⟩, ⟨256, 256⟩],
    [⟨9, 9⟩, ⟨18, 18⟩, ⟨164, 164⟩, ⟨320, 320⟩],
    [⟨9, 9⟩, ⟨86, 16⟩, ⟨166, 32⟩, ⟨256, 256⟩],
    [⟨15, 1⟩, ⟨30, 16⟩, ⟨224, 224⟩, ⟨256, 256⟩],
    [⟨3, 3⟩, ⟨92, 64⟩, ⟨172, 128⟩, ⟨256, 256⟩],
    [⟨3, 3⟩, ⟨124, 64⟩, ⟨188, 128⟩, ⟨256, 256⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨96, 96⟩, ⟨384, 384⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨224, 224⟩, ⟨256, 256⟩],
    [⟨9, 9⟩, ⟨214, 16⟩, ⟨230, 32⟩, ⟨256, 256⟩],
    [⟨5, 5⟩, ⟨186, 32⟩, ⟨218, 64⟩, ⟨256, 256⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨160, 160⟩, ⟨320, 320⟩],
    [⟨9, 9⟩, ⟨82, 82⟩, ⟨132, 132⟩, ⟨288, 288⟩],
    [⟨9, 9⟩, ⟨22, 22⟩, ⟨224, 224⟩, ⟨256, 256⟩],
    [⟨9, 9⟩, ⟨82, 82⟩, ⟨164, 164⟩, ⟨256, 256⟩],
    [⟨9, 9⟩, ⟨82, 82⟩, ⟨164, 164⟩, ⟨256, 256⟩],
    [⟨19, 19⟩, ⟨44, 44⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨25, 25⟩, ⟨38, 38⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨21, 21⟩, ⟨42, 42⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨11, 11⟩, ⟨48, 48⟩, ⟨68, 68⟩, ⟨384, 384⟩],
    [⟨11, 11⟩, ⟨48, 48⟩, ⟨196, 196⟩, ⟨256, 256⟩],
    [⟨48, 48⟩, ⟨199, 4⟩, ⟨203, 8⟩, ⟨256, 256⟩],
    [⟨17, 17⟩, ⟨34, 34⟩, ⟨76, 76⟩, ⟨384, 384⟩],
    [⟨25, 25⟩, ⟨38, 38⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨31, 1⟩, ⟨62, 32⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨21, 21⟩, ⟨42, 42⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨132, 132⟩, ⟨256, 256⟩],
    [⟨17, 17⟩, ⟨46, 46⟩, ⟨192, 192⟩, ⟨256, 256⟩],
    [⟨17, 17⟩, ⟨38, 38⟩, ⟨200, 200⟩, ⟨256, 256⟩],
    [⟨17, 17⟩, ⟨98, 98⟩, ⟨140, 140⟩, ⟨256, 256⟩],
    [⟨17, 17⟩, ⟨74, 74⟩, ⟨164, 164⟩, ⟨256, 256⟩],
    [⟨17, 17⟩, ⟨38, 38⟩, ⟨192, 192⟩, ⟨264, 264⟩],
    [⟨11, 11⟩, ⟨68, 68⟩, ⟨144, 144⟩, ⟨288, 288⟩],
    [⟨19, 19⟩, ⟨76, 76⟩, ⟨160, 160⟩, ⟨256, 256⟩],
    [⟨63, 63⟩, ⟨64, 64⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨47, 47⟩, ⟨80, 80⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨39, 39⟩, ⟨88, 88⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨39, 39⟩, ⟨72, 72⟩, ⟨144, 144⟩, ⟨256, 256⟩],
    [⟨35, 35⟩, ⟨92, 92⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨35, 35⟩, ⟨76, 76⟩, ⟨144, 144⟩, ⟨256, 256⟩],
    [⟨43, 43⟩, ⟨84, 84⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨23, 23⟩, ⟨96, 96⟩, ⟨136, 136⟩, ⟨256, 256⟩],
    [⟨35, 35⟩, ⟨68, 68⟩, ⟨152, 152⟩, ⟨256, 256⟩],
    [⟨35, 35⟩, ⟨68, 68⟩, ⟨136, 136⟩, ⟨272, 272⟩],
    [⟨41, 41⟩, ⟨70, 70⟩, ⟨144, 144⟩, ⟨256, 256⟩],
    [⟨41, 41⟩, ⟨66, 66⟩, ⟨132, 132⟩, ⟨272, 272⟩],
    [⟨11, 11⟩, ⟨84, 84⟩, ⟨160, 160⟩, ⟨256, 256⟩],
    [⟨11, 11⟩, ⟨112, 112⟩, ⟨132, 132⟩, ⟨256, 256⟩],
    [⟨15, 15⟩, ⟨96, 96⟩, ⟨144, 144⟩, ⟨256, 256⟩],
    [⟨33, 33⟩, ⟨94, 94⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨33, 33⟩, ⟨78, 78⟩, ⟨144, 144⟩, ⟨256, 256⟩],
    [⟨41, 41⟩, ⟨86, 86⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨23, 23⟩, ⟨96, 96⟩, ⟨136, 136⟩, ⟨256, 256⟩],
    [⟨33, 33⟩, ⟨70, 70⟩, ⟨152, 152⟩, ⟨256, 256⟩],
    [⟨33, 33⟩, ⟨70, 70⟩, ⟨136, 136⟩, ⟨272, 272⟩],
    [⟨37, 37⟩, ⟨74, 74⟩, ⟨144, 144⟩, ⟨256, 256⟩],
    [⟨45, 45⟩, ⟨82, 82⟩, ⟨128, 128⟩, ⟨256, 256⟩],
    [⟨19, 19⟩, ⟨100, 100⟩, ⟨136, 136⟩, ⟨256, 256⟩],
    [⟨49, 49⟩, ⟨70, 70⟩, ⟨136, 136⟩, ⟨256, 256⟩],
    [⟨37, 37⟩, ⟨82, 82⟩, ⟨136, 136⟩, ⟨256, 256⟩],
    [⟨19, 19⟩, ⟨96, 96⟩, ⟨140, 140⟩, ⟨256, 256⟩],
    [⟨19, 19⟩, ⟨96, 96⟩, ⟨132, 132⟩, ⟨264, 264⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨156, 156⟩, ⟨256, 256⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨140, 140⟩, ⟨272, 272⟩],
    [⟨33, 33⟩, ⟨66, 66⟩, ⟨132, 132⟩, ⟨280, 280⟩]]


/- Keep the independent kernel checks in one theorem so only one
temporary reduction workspace is live at a time. -/
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 7000 in
theorem covered (n : Nat) (hn : 4 ≤ n) (hu : n ≤ 10) (h : Legal n E)
    (hex : Exceptional) : Good n E := by
  have checked0 : listed (batch start b0) l0 := by unfold listed; decide +kernel
  have checked1 : listed (batch start b1) l1 := by unfold listed; decide +kernel
  have checked2 : listed (batch start b2) l2 := by unfold listed; decide +kernel
  have checked3 : listed (batch start b3) l3 := by unfold listed; decide +kernel
  have checked4 : listed (batch start b4) l4 := by unfold listed; decide +kernel
  have checked5 : listed (batch start b5) l5 := by unfold listed; decide +kernel
  have checked6 : listed (batch start b6) l6 := by unfold listed; decide +kernel
  have checked7 : listed (batch start b7) l7 := by unfold listed; decide +kernel
  have checked8 : listed (batch start b8) l8 := by unfold listed; decide +kernel
  have checked9 : listed (batch start b9) l9 := by unfold listed; decide +kernel
  have checked10 : listed (batch start b10) l10 := by unfold listed; decide +kernel
  have checked11 : listed (batch start b11) l11 := by unfold listed; decide +kernel
  have checked12 : listed (batch start b12) l12 := by unfold listed; decide +kernel
  have checked13 : listed (batch start b13) l13 := by unfold listed; decide +kernel
  have checked14 : listed (batch start b14) l14 := by unfold listed; decide +kernel
  have checked15 : listed (batch start b15) l15 := by unfold listed; decide +kernel
  have checked16 : listed (batch start b16) l16 := by unfold listed; decide +kernel
  have checked17 : listed (batch start b17) l17 := by unfold listed; decide +kernel
  have checked18 : listed (batch start b18) l18 := by unfold listed; decide +kernel
  have checked19 : listed (batch start b19) l19 := by unfold listed; decide +kernel
  have checked20 : listed (batch start b20) l20 := by unfold listed; decide +kernel
  have checked21 : listed (batch start b21) l21 := by unfold listed; decide +kernel
  have checked22 : listed (batch start b22) l22 := by unfold listed; decide +kernel
  have checked23 : listed (batch start b23) l23 := by unfold listed; decide +kernel
  have chkSm4 : listed (smallTable 4 1 1 1 1 1 6) sm4 := by unfold listed; decide +kernel
  have chkSm5 : listed (smallTable 5 11 11 11 11 11 9) sm5 := by unfold listed; decide +kernel
  have chkSm6 : listed (smallTable 6 43 43 43 43 43 11) sm6 := by unfold listed; decide +kernel
  have chkSm7 : listed (smallTable 7 168 276 276 276 276 13) sm7 := by unfold listed; decide +kernel
  have chkSm8 : listed (smallTable 8 651 1784 3188 3198 3198 15) sm8 := by unfold listed; decide +kernel
  have chkSm9 : listed (smallTable 9 2426 11305 36240 68251 68595 19) sm9 := by unfold listed; decide +kernel
  have paidl0 : paid 10 l0 accountsl0 = true := by decide +kernel
  have paidl1 : paid 10 l1 accountsl1 = true := by decide +kernel
  have paidl2 : paid 10 l2 accountsl2 = true := by decide +kernel
  have paidl3 : paid 10 l3 accountsl3 = true := by decide +kernel
  have paidl4 : paid 10 l4 accountsl4 = true := by decide +kernel
  have paidl5 : paid 10 l5 accountsl5 = true := by decide +kernel
  have paidl6 : paid 10 l6 accountsl6 = true := by decide +kernel
  have paidl7 : paid 10 l7 accountsl7 = true := by decide +kernel
  have paidl8 : paid 10 l8 accountsl8 = true := by decide +kernel
  have paidl9 : paid 10 l9 accountsl9 = true := by decide +kernel
  have paidl10 : paid 10 l10 accountsl10 = true := by decide +kernel
  have paidl11 : paid 10 l11 accountsl11 = true := by decide +kernel
  have paidl12 : paid 10 l12 accountsl12 = true := by decide +kernel
  have paidl13 : paid 10 l13 accountsl13 = true := by decide +kernel
  have paidl14 : paid 10 l14 accountsl14 = true := by decide +kernel
  have paidl15 : paid 10 l15 accountsl15 = true := by decide +kernel
  have paidl16 : paid 10 l16 accountsl16 = true := by decide +kernel
  have paidl17 : paid 10 l17 accountsl17 = true := by decide +kernel
  have paidl18 : paid 10 l18 accountsl18 = true := by decide +kernel
  have paidl19 : paid 10 l19 accountsl19 = true := by decide +kernel
  have paidl20 : paid 10 l20 accountsl20 = true := by decide +kernel
  have paidl21 : paid 10 l21 accountsl21 = true := by decide +kernel
  have paidl22 : paid 10 l22 accountsl22 = true := by decide +kernel
  have paidl23 : paid 10 l23 accountsl23 = true := by decide +kernel
  have paidsm4 : paid 4 sm4 accountssm4 = true := by decide +kernel
  have paidsm5 : paid 5 sm5 accountssm5 = true := by decide +kernel
  have paidsm6 : paid 6 sm6 accountssm6 = true := by decide +kernel
  have paidsm7 : paid 7 sm7 accountssm7 = true := by decide +kernel
  have paidsm8 : paid 8 sm8 accountssm8 = true := by decide +kernel
  have paidsm9 : paid 9 sm9 accountssm9 = true := by decide +kernel
  interval_cases n
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 1 1 1 1 1 6) chkSm4
    rw [e]
    intro β _ _ H D hd
    exact paid_ok hex paidsm4 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 11 11 11 11 11 9) chkSm5
    rw [e]
    intro β _ _ H D hd
    exact paid_ok hex paidsm5 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 43 43 43 43 43 11) chkSm6
    rw [e]
    intro β _ _ H D hd
    exact paid_ok hex paidsm6 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 168 276 276 276 276 13) chkSm7
    rw [e]
    intro β _ _ H D hd
    exact paid_ok hex paidsm7 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 651 1784 3188 3198 3198 15) chkSm8
    rw [e]
    intro β _ _ H D hd
    exact paid_ok hex paidsm8 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 2426 11305 36240 68251 68595 19) chkSm9
    rw [e]
    intro β _ _ H D hd
    exact paid_ok hex paidsm9 c hc H D hd
  · intro β _ _ H D hd
    obtain ⟨t,ht,hm⟩ := start_ok h
    have hs : start.live = mask 8513 := by decide +kernel
    rw [hs,seen_mask] at ht
    by_cases ht0 : t < 580
    · exact use_batch checked0 (paid_ok hex paidl0) E h
        (crop_ok (a := start) (t := t) b0 (by change 0 ≤ t ∧ t < 580; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht1 : t < 1117
    · exact use_batch checked1 (paid_ok hex paidl1) E h
        (crop_ok (a := start) (t := t) b1 (by change 580 ≤ t ∧ t < 1117; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht2 : t < 1385
    · exact use_batch checked2 (paid_ok hex paidl2) E h
        (crop_ok (a := start) (t := t) b2 (by change 1117 ≤ t ∧ t < 1385; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht3 : t < 1777
    · exact use_batch checked3 (paid_ok hex paidl3) E h
        (crop_ok (a := start) (t := t) b3 (by change 1385 ≤ t ∧ t < 1777; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht4 : t < 2134
    · exact use_batch checked4 (paid_ok hex paidl4) E h
        (crop_ok (a := start) (t := t) b4 (by change 1777 ≤ t ∧ t < 2134; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht5 : t < 2503
    · exact use_batch checked5 (paid_ok hex paidl5) E h
        (crop_ok (a := start) (t := t) b5 (by change 2134 ≤ t ∧ t < 2503; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht6 : t < 2708
    · exact use_batch checked6 (paid_ok hex paidl6) E h
        (crop_ok (a := start) (t := t) b6 (by change 2503 ≤ t ∧ t < 2708; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht7 : t < 2976
    · exact use_batch checked7 (paid_ok hex paidl7) E h
        (crop_ok (a := start) (t := t) b7 (by change 2708 ≤ t ∧ t < 2976; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht8 : t < 3258
    · exact use_batch checked8 (paid_ok hex paidl8) E h
        (crop_ok (a := start) (t := t) b8 (by change 2976 ≤ t ∧ t < 3258; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht9 : t < 3560
    · exact use_batch checked9 (paid_ok hex paidl9) E h
        (crop_ok (a := start) (t := t) b9 (by change 3258 ≤ t ∧ t < 3560; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht10 : t < 3869
    · exact use_batch checked10 (paid_ok hex paidl10) E h
        (crop_ok (a := start) (t := t) b10 (by change 3560 ≤ t ∧ t < 3869; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht11 : t < 4126
    · exact use_batch checked11 (paid_ok hex paidl11) E h
        (crop_ok (a := start) (t := t) b11 (by change 3869 ≤ t ∧ t < 4126; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht12 : t < 4350
    · exact use_batch checked12 (paid_ok hex paidl12) E h
        (crop_ok (a := start) (t := t) b12 (by change 4126 ≤ t ∧ t < 4350; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht13 : t < 4521
    · exact use_batch checked13 (paid_ok hex paidl13) E h
        (crop_ok (a := start) (t := t) b13 (by change 4350 ≤ t ∧ t < 4521; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht14 : t < 4733
    · exact use_batch checked14 (paid_ok hex paidl14) E h
        (crop_ok (a := start) (t := t) b14 (by change 4521 ≤ t ∧ t < 4733; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht15 : t < 5020
    · exact use_batch checked15 (paid_ok hex paidl15) E h
        (crop_ok (a := start) (t := t) b15 (by change 4733 ≤ t ∧ t < 5020; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht16 : t < 5256
    · exact use_batch checked16 (paid_ok hex paidl16) E h
        (crop_ok (a := start) (t := t) b16 (by change 5020 ≤ t ∧ t < 5256; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht17 : t < 5528
    · exact use_batch checked17 (paid_ok hex paidl17) E h
        (crop_ok (a := start) (t := t) b17 (by change 5256 ≤ t ∧ t < 5528; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht18 : t < 6030
    · exact use_batch checked18 (paid_ok hex paidl18) E h
        (crop_ok (a := start) (t := t) b18 (by change 5528 ≤ t ∧ t < 6030; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht19 : t < 6782
    · exact use_batch checked19 (paid_ok hex paidl19) E h
        (crop_ok (a := start) (t := t) b19 (by change 6030 ≤ t ∧ t < 6782; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht20 : t < 7196
    · exact use_batch checked20 (paid_ok hex paidl20) E h
        (crop_ok (a := start) (t := t) b20 (by change 6782 ≤ t ∧ t < 7196; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht21 : t < 7753
    · exact use_batch checked21 (paid_ok hex paidl21) E h
        (crop_ok (a := start) (t := t) b21 (by change 7196 ≤ t ∧ t < 7753; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht22 : t < 8288
    · exact use_batch checked22 (paid_ok hex paidl22) E h
        (crop_ok (a := start) (t := t) b22 (by change 7753 ≤ t ∧ t < 8288; omega) (by rwa [hs, seen_mask]) hm) H D hd
    exact use_batch checked23 (paid_ok hex paidl23) E h
        (crop_ok (a := start) (t := t) b23 (by change 8288 ≤ t ∧ t < 8513; omega) (by rwa [hs, seen_mask]) hm) H D hd


/-- Vizing's inequality for every finite partner whenever the first
graph has domination number four and at most ten vertices. -/
theorem orderTen (G : SimpleGraph α) (H : SimpleGraph β)
    (hs : Fintype.card α ≤ 10) (hG : G.dominationNumber = 4) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  have hl : 4 ≤ Fintype.card α := by
    rw [← hG]
    exact (dominationNumber_le_of_isDominating G univ (fun v => .inl (mem_univ v))).trans
      card_univ.le
  obtain ⟨E,e,h,hsub⟩ := normal_form G hG hs
  rw [hG]
  exact transfer G H e hsub h (covered _ hl hs h allExceptional)

end GraphBits

theorem OMA.solution :
    OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro α β _ _ _ _ G H hsize _ _ _ _ _ _ hG
  exact GraphBits.orderTen G H hsize hG
