import OMAStatements.S_mo_289075
import Mathlib

namespace OMA.Aux289075

open Classical

theorem comb {P J : Type} (f : P → J → Bool) : ∀ (k : ℕ) (S : Set P), ¬ S.Countable →
    ∀ F : P → Finset J, (∀ p ∈ S, (F p).card ≤ k) →
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ i ∈ F p, i ∈ F q → f p i = f q i := by
  intro k
  induction k with
  | zero =>
    intro S hS F hF
    have hn : S.Nontrivial := by
      by_contra h
      rw [Set.not_nontrivial_iff] at h
      exact hS h.finite.countable
    obtain ⟨p, hp, q, hq, hpq⟩ := hn
    refine ⟨p, hp, q, hq, hpq, ?_⟩
    intro i hi
    have h0 := hF p hp
    rw [Nat.le_zero, Finset.card_eq_zero] at h0
    rw [h0] at hi
    simp at hi
  | succ k ih =>
    intro S hS F hF
    by_cases h : ∃ i, ¬ {p | p ∈ S ∧ i ∈ F p}.Countable
    · obtain ⟨i, hi⟩ := h
      have hb : ∃ b : Bool, ¬ {p | (p ∈ S ∧ i ∈ F p) ∧ f p i = b}.Countable := by
        by_contra hc
        push Not at hc
        apply hi
        refine (Set.countable_iUnion hc).mono ?_
        intro p hp
        exact Set.mem_iUnion.mpr ⟨f p i, hp, rfl⟩
      obtain ⟨b, hb⟩ := hb
      obtain ⟨p, hp, q, hq, hpq, h⟩ := ih _ hb (fun p => (F p).erase i) (by
        intro p hp
        have := hF p hp.1.1
        rw [Finset.card_erase_of_mem hp.1.2]
        omega)
      refine ⟨p, hp.1.1, q, hq.1.1, hpq, ?_⟩
      intro j hj hj'
      by_cases hji : j = i
      · subst hji
        rw [hp.2, hq.2]
      · exact h j (Finset.mem_erase.2 ⟨hji, hj⟩) (Finset.mem_erase.2 ⟨hji, hj'⟩)
    · push Not at h
      obtain ⟨p0, hp0⟩ : S.Nonempty := by
        by_contra h'
        rw [Set.not_nonempty_iff_eq_empty] at h'
        exact hS (h' ▸ Set.countable_empty)
      have hT : ({p0} ∪ ⋃ i ∈ (F p0 : Set J), {p | p ∈ S ∧ i ∈ F p}).Countable :=
        (Set.countable_singleton _).union ((F p0).countable_toSet.biUnion fun i _ => h i)
      obtain ⟨q, hqS, hqT⟩ := Set.not_subset.mp (fun h => hS (hT.mono h))
      refine ⟨p0, hp0, q, hqS, ?_, ?_⟩
      · rintro rfl
        exact hqT (Or.inl rfl)
      · intro i hi hi'
        exfalso
        apply hqT
        right
        simp only [Set.mem_iUnion]
        exact ⟨i, hi, hqS, hi'⟩

abbrev Idx (P : Type) : Type := Set P ⊕ (P × ℕ)


noncomputable def fv {P : Type} (p : P) : Idx P → Bool := fun i =>
  Sum.elim (fun A => decide (p ∈ A)) (fun rn => decide (rn.1 = p)) i

def EE (P : Type) : Set (Idx P → Bool) :=
  {x | (∀ r, ∃ n, x (.inr (r, n)) = false) ∧ {r | x (.inr (r, 0)) = true}.Finite}

def XX (P : Type) : Type := P ⊕ EE P

noncomputable def val {P : Type} (y : XX P) : Idx P → Bool :=
  Sum.elim (fun p => fv p) (fun e => e.1) y

def il {P : Type} (p : P) : XX P := Sum.inl p
def ir {P : Type} (e : EE P) : XX P := Sum.inr e

theorem XX.cases {P : Type} (y : XX P) : (∃ p, y = il p) ∨ ∃ e, y = ir e := by
  change P ⊕ EE P at y
  rcases y with p | e
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨e, rfl⟩

theorem il_ne_ir {P : Type} (p : P) (e : EE P) : il p ≠ ir e := by
  intro h
  exact Sum.inl_ne_inr h

theorem il_inj {P : Type} (p q : P) (h : il p = il q) : p = q := Sum.inl_injective h

theorem val_il {P : Type} (p : P) : val (il p) = fv p := rfl
theorem val_ir {P : Type} (e : EE P) : val (ir e) = e.1 := rfl

theorem fv_inr {P : Type} (p r : P) (n : ℕ) : fv p (.inr (r, n)) = true ↔ r = p := by
  simp [fv]

theorem fv_inl {P : Type} (p : P) (A : Set P) : fv p (.inl A) = true ↔ p ∈ A := by
  simp [fv]

instance topo (P : Type) : TopologicalSpace (XX P) where
  IsOpen U := ∀ p, il p ∈ U → ∃ F : Finset (Idx P), ∀ y, (∀ i ∈ F, val y i = fv p i) → y ∈ U
  isOpen_univ := fun _ _ => ⟨∅, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV p hp => by
    obtain ⟨F1, h1⟩ := hU p hp.1
    obtain ⟨F2, h2⟩ := hV p hp.2
    exact ⟨F1 ∪ F2, fun y hy => ⟨h1 y fun i hi => hy i (Finset.mem_union_left _ hi),
      h2 y fun i hi => hy i (Finset.mem_union_right _ hi)⟩⟩
  isOpen_sUnion := fun S hS p hp => by
    obtain ⟨U, hU, hpU⟩ := hp
    obtain ⟨F, hF⟩ := hS U hU p hpU
    exact ⟨F, fun y hy => ⟨U, hU, hF y hy⟩⟩

theorem isOpen_iff {P : Type} (U : Set (XX P)) : IsOpen U ↔
    ∀ p, il p ∈ U → ∃ F : Finset (Idx P), ∀ y, (∀ i ∈ F, val y i = fv p i) → y ∈ U := Iff.rfl

theorem isOpen_noil {P : Type} (U : Set (XX P)) (h : ∀ p, il p ∉ U) : IsOpen U := by
  rw [isOpen_iff]
  intro p hp
  exact absurd hp (h p)

theorem normal (P : Type) : NormalSpace (XX P) := by
  refine ⟨fun H K hH hK hHK => ?_⟩
  let A : Set P := {p | il p ∈ H}
  let C : Set (XX P) := {y | val y (.inl A) = true}
  have hC : IsOpen C := by
    rw [isOpen_iff]
    intro p hp
    refine ⟨{.inl A}, fun y hy => ?_⟩
    have := hy _ (Finset.mem_singleton_self _)
    show val y (.inl A) = true
    rw [this]
    exact hp
  have hC' : IsOpen Cᶜ := by
    rw [isOpen_iff]
    intro p hp
    refine ⟨{.inl A}, fun y hy => ?_⟩
    have := hy _ (Finset.mem_singleton_self _)
    show ¬ val y (.inl A) = true
    rw [this]
    exact hp
  let R : Set (XX P) := {y | ∀ p, y ≠ il p}
  have hHR : IsOpen (H ∩ R) := isOpen_noil _ (fun p hp => hp.2 p rfl)
  have hKR : IsOpen (K ∩ R) := isOpen_noil _ (fun p hp => hp.2 p rfl)
  refine ⟨(H ∩ R) ∪ (C ∩ Kᶜ), (K ∩ R) ∪ (Cᶜ ∩ Hᶜ), hHR.union (hC.inter hK.isOpen_compl),
    hKR.union (hC'.inter hH.isOpen_compl), ?_, ?_, ?_⟩
  · intro y hy
    rcases XX.cases y with ⟨p, rfl⟩ | ⟨e, rfl⟩
    · right
      refine ⟨?_, fun hk => Set.disjoint_left.1 hHK hy hk⟩
      show fv p (.inl A) = true
      rw [fv_inl]
      exact hy
    · left
      exact ⟨hy, fun p h => il_ne_ir p e h.symm⟩
  · intro y hy
    rcases XX.cases y with ⟨p, rfl⟩ | ⟨e, rfl⟩
    · right
      refine ⟨?_, fun hk => Set.disjoint_left.1 hHK hk hy⟩
      show ¬ fv p (.inl A) = true
      rw [fv_inl]
      exact fun hk => Set.disjoint_left.1 hHK hk hy
    · left
      exact ⟨hy, fun p h => il_ne_ir p e h.symm⟩
  · rw [Set.disjoint_left]
    rintro y (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact Set.disjoint_left.1 hHK h1 h3
    · exact h4 h1
    · exact h2 h3
    · exact h3 h1

def W {P : Type} (n : ℕ) (p : P) : Set (XX P) := {y | ∀ k ≤ n, val y (.inr (p, k)) = true}

theorem W_open {P : Type} (n : ℕ) (p : P) : IsOpen (W n p) := by
  rw [isOpen_iff]
  intro q hq
  have hpq : p = q := (fv_inr q p 0).1 (hq 0 (Nat.zero_le _))
  subst hpq
  refine ⟨(Finset.range (n + 1)).image (fun k => (.inr (p, k) : Idx P)), fun y hy => ?_⟩
  intro k hk
  rw [hy _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)]
  exact (fv_inr p p k).2 rfl

theorem il_mem_W {P : Type} (n : ℕ) (p : P) : il p ∈ W n p := fun k _ => (fv_inr p p k).2 rfl

theorem W_r {P : Type} (n : ℕ) (r q : P) (h : il q ∈ W n r) : r = q :=
  (fv_inr q r 0).1 (h 0 (Nat.zero_le _))

theorem noW {P : Type} (e : EE P) : ∃ N, ∀ r, ir e ∉ W N r := by
  obtain ⟨h1, h2⟩ := e.2
  choose k hk using h1
  refine ⟨h2.toFinset.sup k, fun r hr => ?_⟩
  have hr0 : e.1 (.inr (r, 0)) = true := hr 0 (Nat.zero_le _)
  have hmem : r ∈ h2.toFinset := by simpa using hr0
  have := hr (k r) (Finset.le_sup hmem)
  rw [val_ir, hk r] at this
  exact Bool.false_ne_true this

def Gs {P : Type} (n : ℕ) : Set (XX P × XX P) :=
  (⋃ p, W n p ×ˢ W n p) ∪ ⋃ e : EE P, ({ir e} : Set (XX P)) ×ˢ ({ir e} : Set (XX P))

theorem gdelta (P : Type) : IsGδ (Set.diagonal (XX P)) := by
  have hG : Set.diagonal (XX P) = ⋂ n, Gs n := by
    ext ⟨x, y⟩
    simp only [Set.mem_diagonal_iff, Set.mem_iInter]
    constructor
    · rintro rfl n
      rcases XX.cases x with ⟨p, rfl⟩ | ⟨e, rfl⟩
      · left
        exact Set.mem_iUnion.2 ⟨p, il_mem_W n p, il_mem_W n p⟩
      · right
        exact Set.mem_iUnion.2 ⟨e, rfl, rfl⟩
    · intro h
      by_contra hne
      have both (n : ℕ) : ∃ p, x ∈ W n p ∧ y ∈ W n p := by
        rcases h n with hw | he
        · exact Set.mem_iUnion.mp hw
        obtain ⟨e, hx, hy⟩ := Set.mem_iUnion.mp he
        exact (hne (hx.trans hy.symm)).elim
      rcases XX.cases x with ⟨p,rfl⟩ | ⟨e,rfl⟩
      · rcases XX.cases y with ⟨q,rfl⟩ | ⟨e,rfl⟩
        · obtain ⟨r,hp,hq⟩ := both 0
          exact hne (congrArg il ((W_r 0 r p hp).symm.trans (W_r 0 r q hq)))
        · obtain ⟨n,hn⟩ := noW e
          obtain ⟨r,_,hr⟩ := both n
          exact hn r hr
      · obtain ⟨n,hn⟩ := noW e
        obtain ⟨r,hr,_⟩ := both n
        exact hn r hr
  rw [hG]
  refine IsGδ.iInter_of_isOpen fun n => ?_
  refine (isOpen_iUnion fun p => (W_open n p).prod (W_open n p)).union
    (isOpen_iUnion fun e => ?_)
  have : IsOpen ({ir e} : Set (XX P)) := isOpen_noil _ (fun p h => il_ne_ir p e h)
  exact this.prod this

def snd0 {P : Type} : Idx P → ℕ := Sum.elim (fun _ => 0) (fun rn => rn.2)

theorem merge {P : Type} (p q : P) (F G : Finset (Idx P)) (h : ∀ i ∈ F, i ∈ G → fv p i = fv q i) :
    ∃ e : EE P, (∀ i ∈ F, e.1 i = fv p i) ∧ (∀ i ∈ G, e.1 i = fv q i) := by
  let x : Idx P → Bool := fun i => if i ∈ F then fv p i else if i ∈ G then fv q i else false
  have hx : x ∈ EE P := by
    constructor
    · intro r
      refine ⟨(F ∪ G).sup snd0 + 1, ?_⟩
      have hn : (.inr (r, (F ∪ G).sup snd0 + 1) : Idx P)
          ∉ F ∪ G := by
        intro hm
        have : (F ∪ G).sup snd0 + 1 ≤ (F ∪ G).sup snd0 := Finset.le_sup (f := snd0) hm
        omega
      rw [Finset.mem_union, not_or] at hn
      simp only [x, if_neg hn.1, if_neg hn.2]
    · refine (Set.toFinite ({p, q} : Set P)).subset ?_
      intro r hr
      simp only [Set.mem_ofPred_eq, x] at hr
      split_ifs at hr with h1 h2
      · exact Or.inl ((fv_inr p r 0).1 hr)
      · exact Or.inr ((fv_inr q r 0).1 hr)
  refine ⟨⟨x, hx⟩, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [x, if_pos hi]
  · simp only [x]
    split_ifs with h1
    · exact h i h1 hi
    · rfl

theorem sep {P : Type} (d : XX P → XX P → ℝ) (h0 : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hball : ∀ x (ε : ℝ), IsOpen {y | d x y < ε}) (ε : ℝ) (hε : 0 < ε) (S : Set P)
    (hS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε ≤ d (il p) (il q)) : S.Countable := by
  by_contra hSc
  have hF : ∀ p : P, ∃ F : Finset (Idx P), ∀ y, (∀ i ∈ F, val y i = fv p i) → d (il p) y < ε / 2 := by
    intro p
    exact (isOpen_iff _).1 (hball (il p) (ε / 2)) p
      (by show d (il p) (il p) < ε / 2; rw [h0]; linarith)
  choose F hF using hF
  have hk : ∃ k : ℕ, ¬ {p | p ∈ S ∧ (F p).card ≤ k}.Countable := by
    by_contra hc
    push Not at hc
    apply hSc
    refine (Set.countable_iUnion hc).mono ?_
    intro p hp
    exact Set.mem_iUnion.2 ⟨(F p).card, hp, le_rfl⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨p, hp, q, hq, hpq, hagree⟩ := comb fv k _ hk F (fun p hp => hp.2)
  obtain ⟨e, he1, he2⟩ := merge p q (F p) (F q) hagree
  have h1 := hF p (ir e) (fun i hi => he1 i hi)
  have h2 := hF q (ir e) (fun i hi => he2 i hi)
  have h3 := hS p hp.1 q hq.1 hpq
  have h4 := htri (il p) (ir e) (il q)
  rw [hsymm (ir e) (il q)] at h4
  linarith

abbrev Q0 : Type := Set (ℕ → ℕ)

def sepF (d : XX Q0 → XX Q0 → ℝ) (k : ℕ) : Set (Set Q0) :=
  {S | ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 / ((k : ℝ) + 1) ≤ d (il p) (il q)}

theorem notsub (d : XX Q0 → XX Q0 → ℝ) (h0 : ∀ x, d x x = 0) (hpos : ∀ x y, d x y = 0 → x = y)
    (hnn : ∀ x y, 0 ≤ d x y) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hball : ∀ x (ε : ℝ), IsOpen {y | d x y < ε}) : False := by
  have net : ∀ k : ℕ, ∃ M : Set Q0, M.Countable ∧
      ∀ p, ∃ c ∈ M, d (il p) (il c) < 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨M, hM⟩ := zorn_subset (sepF d k) (by
      intro c hc hch
      refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      rintro p ⟨s1, hs1, hp⟩ q ⟨s2, hs2, hq⟩ hpq
      rcases hch.total hs1 hs2 with h | h
      · exact hc hs2 p (h hp) q hq hpq
      · exact hc hs1 p hp q (h hq) hpq)
    have hM1 : M ∈ sepF d k := hM.1
    refine ⟨M, sep d h0 hsymm htri hball _ hε M hM1, fun p => ?_⟩
    by_contra hne
    push Not at hne
    have hins : insert p M ∈ sepF d k := by
      rintro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hne b hb
      · rw [hsymm]; exact hne a ha
      · exact hM1 a ha b hb hab
    have hpM : p ∈ M := hM.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _)
    have := hne p hpM
    rw [h0] at this
    linarith
  choose M hMc hMn using net
  -- Code each point by one center in each of the countable nets.
  choose enc hinj using fun k => Set.countable_iff_exists_injective.mp (hMc k)
  choose c hc hdist using hMn
  apply Function.cantor_injective (fun p k => enc k ⟨c k p, hc k p⟩)
  intro p q hpq
  apply il_inj
  apply hpos
  by_contra hne
  have hd := lt_of_le_of_ne (hnn _ _) (Ne.symm hne)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hd)
  have he : c k p = c k q := congrArg Subtype.val (hinj k (congrFun hpq k))
  have h := hdist k p
  rw [he] at h
  linarith [hdist k q, htri (il p) (il (c k q)) (il q), hsymm (il q) (il (c k q))]

theorem hball_aux {Y : Type} (t : TopologicalSpace Y) [m : MetricSpace Y]
    (hle : t ≤ m.toUniformSpace.toTopologicalSpace) (x : Y) (ε : ℝ) :
    @IsOpen Y t {y | dist x y < ε} := by
  apply TopologicalSpace.le_def.1 hle
  simpa only [Metric.ball, dist_comm x] using (Metric.isOpen_ball (x := x) (ε := ε))

end OMA.Aux289075

open OMA.Aux289075 in
theorem OMA.solution : type_of% @OMA.S_mo_289075.main := by
  refine ⟨XX Q0, topo Q0, normal Q0, gdelta Q0, ?_⟩
  rintro ⟨t', hle, hm⟩
  let m : MetricSpace (XX Q0) := @TopologicalSpace.metrizableSpaceMetric _ t' hm
  have hle' : topo Q0 ≤ m.toUniformSpace.toTopologicalSpace := hle
  exact notsub (fun x y => @dist _ m.toDist x y) (fun x => @dist_self _ m.toPseudoMetricSpace x)
    (fun x y h => (@dist_eq_zero _ m x y).1 h) (fun x y => @dist_nonneg _ m.toPseudoMetricSpace x y)
    (fun x y => @dist_comm _ m.toPseudoMetricSpace x y)
    (fun x y z => @dist_triangle _ m.toPseudoMetricSpace x y z)
    (fun x ε => @hball_aux _ (topo Q0) m hle' x ε)

