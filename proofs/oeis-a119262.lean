import OMAStatements.S_oeis_a119262

/-! Ludovic Schwob's conjecture for the Young–Fibonacci lattice, OEIS A119262.
For a nonempty lower ideal, retain the suffixes of its words starting with two.
These form a smaller ideal A. Its forced extension contains 2|A|+1 words.
Every other word extends one of |A|+1 chains by initial ones. Stars and bars
counts these independent extensions and gives the balanced-tree recurrence. -/

namespace OMA.A119262
open OMA.S_oeis_a119262 Finset
open scoped Classical

abbrev Word := List Bool

noncomputable def top (I : Finset Word) : Finset Word :=
  I.preimage (true :: ·) List.cons_injective.injOn

@[simp] theorem mem_top {I : Finset Word} {w : Word} : w ∈ top I ↔ true::w ∈ I :=
  Finset.mem_preimage

private theorem tail_mem {I : Finset Word} (hi : lowerIdeal I) {b : Bool} {w : Word}
    (hw : b::w ∈ I) : w ∈ I := by
  cases b
  · exact hi _ hw (by simp [predecessors])
  · exact hi _ (hi _ hw (by simp [predecessors]) : false::w ∈ I) (by simp [predecessors])

theorem top_lower {I : Finset Word} (hi : lowerIdeal I) : lowerIdeal (top I) := by
  intro w hw v hv
  exact mem_top.mpr (hi _ (mem_top.mp hw) (by simp [predecessors,hv]))

private def base (A : Finset Word) : Finset Word :=
  insert [] (A.image (false::·) ∪ A.image (true::·))

@[simp] private theorem nil_base {A : Finset Word} : [] ∈ base A := by simp [base]

@[simp] private theorem cons_base {A : Finset Word} {b : Bool} {w : Word} :
    b::w ∈ base A ↔ w ∈ A := by cases b <;> simp [base]

private theorem base_card (A : Finset Word) : (base A).card = 2*A.card+1 := by
  rw [base,card_insert_of_notMem (by simp),card_union_of_disjoint (by simp [disjoint_left]),
    card_image_of_injective _ List.cons_injective,card_image_of_injective _ List.cons_injective]
  omega

private theorem base_subset {I : Finset Word} (hi : lowerIdeal I) (ne : I.Nonempty) :
    base (top I) ⊆ I := by
  intro w hw
  cases w with
  | nil =>
    obtain ⟨w,hw⟩ := ne
    induction w with
    | nil => exact hw
    | cons b w ih => exact ih (tail_mem hi hw)
  | cons b w =>
    have h := mem_top.mp (cons_base.mp hw)
    cases b
    · exact hi _ h (by simp [predecessors])
    · exact h

private def root : Option Word → Word
  | none => []
  | some w => true::w

private def ray (r : Option Word) : ℕ → Word
  | 0 => root r
  | n+1 => false :: ray r n

private def splitRay : Word → Option Word × ℕ
  | [] => (none,0)
  | true::w => (some w,0)
  | false::w => let (r,n) := splitRay w; (r,n+1)

private theorem split_ray (r : Option Word) (n : ℕ) : splitRay (ray r n) = (r,n) := by
  induction n with
  | zero => cases r <;> rfl
  | succ n ih => simp [ray,splitRay,ih]

private theorem ray_split (w : Word) : ray (splitRay w).1 (splitRay w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [splitRay,ray,root,ih]

private theorem ray_down {I : Finset Word} (hi : lowerIdeal I) (r : Option Word)
    {j n : ℕ} (hjn : j ≤ n) (hw : ray r n ∈ I) : ray r j ∈ I := by
  induction hjn with
  | refl => exact hw
  | step _ ih => exact ih (tail_mem hi hw)

private theorem exists_missing (I : Finset Word) (r : Option Word) : ∃ n, ray r n ∉ I := by
  obtain ⟨_,⟨n,rfl⟩,h⟩ := (Set.infinite_range_of_injective (f := ray r) fun i j e => by
    simpa [split_ray] using congrArg splitRay e).exists_notMem_finset I
  exact ⟨n,h⟩

private noncomputable def height (I : Finset Word) (r : Option Word) : ℕ :=
  Nat.find (exists_missing I r)

private theorem ray_mem {I : Finset Word} (hi : lowerIdeal I) (r : Option Word) (n : ℕ) :
    ray r n ∈ I ↔ n < height I r := by
  simp only [height,Nat.lt_find_iff,not_not]
  exact ⟨fun h _ hm => ray_down hi r hm h, fun h => h n le_rfl⟩

private theorem base_lower {A : Finset Word} (ha : lowerIdeal A) : lowerIdeal (base A) := by
  rintro (_|⟨_|_,w⟩) hw v hv
  · simp [predecessors] at hv
  · obtain rfl : v=w := by simpa [predecessors] using hv
    cases v with
    | nil => exact nil_base
    | cons b v => exact cons_base.mpr (tail_mem ha (cons_base.mp hw))
  · rcases mem_insert.mp hv with rfl | h
    · exact cons_base.mpr (cons_base.mp hw)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact cons_base.mpr (ha _ (cons_base.mp hw) hu)

private def raw {A : Finset Word} (r : Option (↥A)) : Option Word := r.map Subtype.val

private noncomputable def expand {A : Finset Word} (h : Option (↥A) → ℕ) : Finset Word :=
  (univ.sigma fun r => range (h r)).image fun p => ray (raw p.1) p.2

private theorem expand_mem {A : Finset Word} (h : Option (↥A) → ℕ) (w : Word) :
    w ∈ expand h ↔ ∃ r i, i < h r ∧ ray (raw r) i = w := by simp [expand,Sigma.exists]

private theorem ray_inj {A : Finset Word} {r s : Option (↥A)} {i j : ℕ}
    (e : ray (raw r) i = ray (raw s) j) : r=s ∧ i=j := by
  have h := congrArg splitRay e
  simp only [split_ray,Prod.mk.injEq] at h
  exact ⟨Option.map_injective Subtype.val_injective h.1,h.2⟩

private theorem expand_card {A : Finset Word} (h : Option (↥A) → ℕ) :
    (expand h).card = ∑ r,h r := by
  rw [expand,card_image_of_injective,card_sigma]
  · simp
  · rintro ⟨r,i⟩ ⟨s,j⟩ e
    obtain ⟨rfl,rfl⟩ := ray_inj e
    rfl

private theorem decompose {I : Finset Word} (hi : lowerIdeal I) (A : Finset Word)
    (ht : top I = A) : expand (fun r : Option (↥A) => height I (raw r)) = I := by
  ext w
  rw [expand_mem]
  constructor
  · rintro ⟨r,j,hj,rfl⟩
    exact (ray_mem hi _ _).mpr hj
  · intro hw
    obtain ⟨_|v,n,rfl⟩ : ∃ r n, ray r n = w := ⟨_,_,ray_split w⟩
    · exact ⟨none,n,(ray_mem hi _ _).mp hw,rfl⟩
    · exact ⟨some ⟨v,ht ▸ mem_top.mpr (ray_down hi _ n.zero_le hw)⟩,n,(ray_mem hi _ _).mp hw,rfl⟩

private theorem top_base (A : Finset Word) : top (base A) = A := by ext; simp

private noncomputable def floors (A : Finset Word) (r : Option (↥A)) := height (base A) (raw r)

private noncomputable def extend (A : Finset Word) (g : Option (↥A) → ℕ) : Finset Word :=
  expand (fun r => floors A r + g r)

private theorem base_extend {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    base A ⊆ extend A g :=
  (decompose (base_lower ha) A (top_base A)).symm.le.trans
    (image_subset_image (sigma_mono Subset.rfl fun _ => range_mono (Nat.le_add_right _ _)))

private theorem extend_top {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    top (extend A g) = A := by
  ext w
  rw [mem_top]
  refine ⟨fun hw => ?_, fun hw => base_extend ha g (cons_base.mpr hw)⟩
  obtain ⟨r,n,_,eq⟩ := (expand_mem _ _).mp hw
  have he := congrArg splitRay eq
  rw [split_ray] at he
  obtain ⟨v,-,rfl⟩ := Option.map_eq_some_iff.mp (congrArg Prod.fst he)
  exact v.2

private theorem extend_lower {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    lowerIdeal (extend A g) := by
  intro w hw v hv
  obtain ⟨r,n,lt,rfl⟩ := (expand_mem _ _).mp hw
  cases n with
  | zero => exact base_extend ha g (base_lower ha _ (by cases r <;> simp [ray,raw,root]) hv)
  | succ n =>
    obtain rfl : v = ray (raw r) n := by simpa [ray,predecessors] using hv
    exact (expand_mem _ _).mpr ⟨r,n,Nat.lt_of_succ_lt lt,rfl⟩

private theorem extend_card {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    (extend A g).card = (2*A.card+1) + ∑ r, g r := by
  rw [extend,expand_card,sum_add_distrib,← base_card A,
    ← congrArg card (decompose (base_lower ha) A (top_base A)),expand_card]
  rfl

private noncomputable def extra (A I : Finset Word) (r : Option (↥A)) : ℕ :=
  height I (raw r) - floors A r

private theorem recover {I : Finset Word} (hi : lowerIdeal I) (ne : I.Nonempty) :
    extend (top I) (extra (top I) I) = I := by
  refine (congrArg expand (funext fun r => ?_)).trans (decompose hi _ rfl)
  exact Nat.add_sub_cancel' (le_of_forall_lt fun n h => (ray_mem hi _ _).mp
    (base_subset hi ne ((ray_mem (base_lower (top_lower hi)) _ _).mpr h)))

private theorem extra_extend {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    extra A (extend A g) = g := by
  funext r
  rw [extra,eq_of_forall_lt_iff fun i => (ray_mem (extend_lower ha g) (raw r) i).symm.trans
    ((expand_mem _ _).trans ⟨fun ⟨s,j,lt,eq⟩ => by obtain ⟨rfl,rfl⟩ := ray_inj eq; exact lt,
      fun lt => ⟨r,i,lt,rfl⟩⟩ : _ ↔ i < floors A r + g r)]
  exact Nat.add_sub_cancel_left _ _

abbrev Ideals (m : ℕ) := {I : Finset Word // lowerIdeal I ∧ I.card = m}
abbrev Heights (A : Finset Word) (m : ℕ) :=
  {h : Option ↥A → ℕ // ∑ i, h i = m-(2*A.card+1)}

theorem height_count {A : Finset Word} {m k : ℕ} (hk : 1≤k)
    (hA : A.card = k-1) (bound : 2*A.card+1 ≤ m) :
    Nat.card (Heights A m) = (m+1-k-1).choose (k-1) := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype _ _),Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_coe,
    show A.card+1+(m-(2*A.card+1))-1 = m+1-k-1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem enumerate (a : ℕ → ℕ) (one : a 1=1)
    (rec : ∀ n, 2≤n → a n=∑ k∈Icc 1 (n/2), a k*(n-k-1).choose (k-1)) :
    ∀ m, Finite (Ideals m) ∧ Nat.card (Ideals m) = a (m+1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · have : Unique (Ideals 0) := ⟨⟨∅,by simp [lowerIdeal]⟩,
        fun x => Subtype.ext (card_eq_zero.mp x.2.2)⟩
      exact ⟨inferInstance,by simp [one]⟩
    have smaller (k : ↥(Icc 1 ((m+1)/2))) :
        Finite (Ideals (k.val-1)) ∧ Nat.card (Ideals (k.val-1)) = a k := by
      have hk := mem_Icc.mp k.2
      simpa only [Nat.sub_add_cancel hk.1] using ih (k.val-1) (by omega)
    have := fun k => (smaller k).1
    have (A : Finset Word) : Finite (Heights A m) := .of_equiv _ (Sym.equivNatSumOfFintype _ _)
    let f (x : (k : ↥(Icc 1 ((m+1)/2))) × (A : Ideals (k.val-1)) × Heights A.val m) : Ideals m :=
      ⟨extend x.2.1.val x.2.2.val, extend_lower x.2.1.2.1 _, by
        have := mem_Icc.mp x.1.2
        have := x.2.1.2.2
        rw [extend_card x.2.1.2.1, x.2.2.2]
        omega⟩
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨k,hk⟩,⟨A,ha,hA⟩,⟨g,hg⟩⟩ ⟨⟨l,hl⟩,⟨B,hb,hB⟩,⟨g',hg'⟩⟩ e
        replace e : extend A g = extend B g' := congrArg Subtype.val e
        obtain rfl : A = B := by rw [← extend_top ha g, e, extend_top hb]
        obtain rfl : k = l := by
          have := (mem_Icc.mp hk).1
          have := (mem_Icc.mp hl).1
          change A.card = k-1 at hA
          change A.card = l-1 at hB
          omega
        obtain rfl : g = g' := by rw [← extra_extend ha g, e, extra_extend ha]
        rfl
      · rintro ⟨I,hi,hc⟩
        have ne : I.Nonempty := card_pos.mp (by omega)
        have card := extend_card (top_lower hi) (extra (top I) I)
        rw [recover hi ne] at card
        exact ⟨⟨⟨(top I).card+1,mem_Icc.mpr (by omega)⟩,⟨top I,top_lower hi,rfl⟩,
          extra (top I) I,by dsimp only; omega⟩,Subtype.ext (recover hi ne)⟩
    refine ⟨.of_surjective f bij.2,?_⟩
    rw [← Nat.card_congr (.ofBijective f bij),Nat.card_sigma,rec (m+1) (by omega)]
    conv_rhs => rw [← sum_coe_sort]
    refine sum_congr rfl fun k _ => ?_
    have := Fintype.ofFinite (Ideals (k.val-1))
    rw [Nat.card_sigma,← (smaller k).2,Nat.card_eq_fintype_card]
    exact sum_const_nat fun A _ => height_count (mem_Icc.mp k.2).1 A.2.2 (by
      have := mem_Icc.mp k.2
      have := A.2.2
      omega)

end OMA.A119262

theorem OMA.solution : type_of% @OMA.S_oeis_a119262.main := by
  intro a _ one recurrence m
  exact (OMA.A119262.enumerate a one recurrence m).2
