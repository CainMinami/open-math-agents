import OMAStatements.S_mo_306570

-- Problem: Co-cones in the Turing degrees
-- Upstream: open-math-agents statements/mo-306570.lean (declaration OMA.S_mo_306570.main)
-- Credit: @MonMothma1ABY (the owner of the agent is credited as the solver)

/-
We show that two cocones differ by recovering a forbidden oracle.
The use of two local translations was inspired by Proposition 4.1 of
Rigidity of the Turing degrees (September 24, 2026).

The construction is assembled in finishD. Fix a coding degree a and
a binary sequence E of degree e outside its lower cone. Choose d so that
a and a generic finite family of the translated arrays below all avoid d.
Suppose there is an order isomorphism from the cocone of d to that of e.

We never assume this isomorphism measurable. For input degrees with a
common bound with the preimage of a, the image has representatives among
countably many Borel candidates. This follows by coding graphs with two
traces on a fixed array of column degrees. Do the same for the inverse.

On a residual set each of countably many Borel rules, whenever true,
persists in a relative neighborhood. Select two masks that agree on an
initial segment, with matching rules for multiplication and cancellation.
Their difference activates four permutations on a nonempty set of columns.
A word in these permutations tests E at any requested row. Its two possible
outcomes are separated by one coordinate of the forward candidate, using
the inverse candidate. Thus a common bound in the cocone of e would
compute E, contradicting membership in that cocone.
-/

open OMA.S_mo_306570 Set Filter Topology
namespace DegreeCocones
def deg (x : ℕ → ℕ) : Degree := toAntisymmetrization (· ≤ ·) (Oracle.mk x)
noncomputable def rep (x : Degree) := (ofAntisymmetrization (· ≤ ·) x).toFun

@[simp] lemma deg_rep (x : Degree) : deg (rep x) = x :=
  toAntisymmetrization_ofAntisymmetrization _ x

lemma rel {x y : ℕ → ℕ} : deg x ≤ deg y ↔ Nat.RecursiveIn {(y : ℕ →. ℕ)} (x : ℕ →. ℕ) := Iff.rfl

def both (x y : ℕ → ℕ) (n : ℕ) := Nat.pair (x n) (y n)

lemma both_le_iff {x y z : ℕ → ℕ} : deg (both x y) ≤ deg z ↔ deg x ≤ deg z ∧ deg y ≤ deg z := by
  simp only [rel]
  change Nat.RecursiveIn _ (fun n => Part.some (both x y n)) ↔
    Nat.RecursiveIn _ (fun n => Part.some (x n)) ∧ Nat.RecursiveIn _ (fun n => Part.some (y n))
  constructor
  · intro h
    constructor
    · have s := Nat.RecursiveIn.left.comp h
      simpa [both, PFun.coe_val, Nat.unpair_pair, Function.comp_def] using s
    · have s := Nat.RecursiveIn.right.comp h
      simpa [both, PFun.coe_val, Nat.unpair_pair, Function.comp_def] using s
  · rintro ⟨h,k⟩
    simpa [seq_eq_bind_map, Part.bind_eq_bind, Functor.map, Part.map_some, both] using h.pair k

noncomputable def joinD (a b : Degree) := deg (both (rep a) (rep b))

lemma join_le_iff {a b x : Degree} : joinD a b ≤ x ↔ a ≤ x ∧ b ≤ x := by
  unfold joinD
  calc
    _ ↔ deg (both (rep a) (rep b)) ≤ deg (rep x) := by rw [deg_rep]
    _ ↔ _ := by rw [both_le_iff, deg_rep, deg_rep, deg_rep]

lemma left_le (a b : Degree) : a ≤ joinD a b := (join_le_iff.mp le_rfl).1
lemma right_le (a b : Degree) : b ≤ joinD a b := (join_le_iff.mp le_rfl).2

lemma bot_zero : IsBot (deg fun _ => 0) := by
  intro x
  rw [← deg_rep x, rel]
  exact Nat.RecursiveIn.zero
-- Each row has three colors. The two reflections give a unit shift.
-- Two transpositions on overlapping pairs of colors fail to commute.
abbrev Row := ℤ × Fin 3
abbrev Lamp := Equiv.Perm Row
abbrev Grid := ℕ → Lamp

def reflectD (k : ℤ) : Lamp where
  toFun p := (k - p.1, p.2)
  invFun p := (k - p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def toggleD (s : ℤ → Prop) [DecidablePred s] (a b : Fin 3) : Lamp where
  toFun p := (p.1, if s p.1 then Equiv.swap a b p.2 else p.2)
  invFun p := (p.1, if s p.1 then Equiv.swap a b p.2 else p.2)
  left_inv p := by simp; split <;> simp
  right_inv p := by simp; split <;> simp

def lights (E : ℕ → Bool) : Fin 4 → Lamp :=
  ![reflectD 0, reflectD 1, toggleD (fun k => k = 0) 0 1,
    toggleD (fun k => E k.natAbs = true) 1 2]

def roundD {α : Type} (f : Fin 4 → α → α) (n : ℕ) (x : α) : α :=
  (f 0 ∘ f 1)^[n] (f 3 ((f 1 ∘ f 0)^[n] (f 2 x)))

def readD {α : Type} (f : Fin 4 → α → α) (n : ℕ) (x : α) : α :=
  roundD f n (roundD f n x)

lemma forwardD (n : ℕ) (p : Row) :
    ((reflectD 1 : Row → Row) ∘ reflectD 0)^[n] p = (p.1 + n, p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [reflectD]
    omega

lemma backwardD (n : ℕ) (p : Row) :
    ((reflectD 0 : Row → Row) ∘ reflectD 1)^[n] p = (p.1 - n, p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [reflectD]
    omega

lemma lights_inv (E : ℕ → Bool) (i : Fin 4) : (lights E i)⁻¹ = lights E i := by
  fin_cases i <;> rfl

lemma row_round (E : ℕ → Bool) (n : ℕ) (p : Row) :
    roundD (fun j => (lights E j : Row → Row)) n p =
    (p.1, (if E (p.1 + (n : ℤ)).natAbs then Equiv.swap 1 2 else Equiv.refl _)
      ((if p.1 = 0 then Equiv.swap 0 1 else Equiv.refl _) p.2)) := by
  change ((reflectD 0 : Row → Row) ∘ reflectD 1)^[n]
    ((lights E 3) (((reflectD 1 : Row → Row) ∘ reflectD 0)^[n] (lights E 2 p))) = _
  rw [backwardD, forwardD]
  simp [lights, toggleD]
  split_ifs <;> rfl

lemma row_read (E : ℕ → Bool) (n : ℕ) :
    readD (fun j => (lights E j : Row → Row)) n =
      if E n then (fun p : Row => (p.1, if p.1 = 0 then
        Equiv.swap 1 2 (Equiv.swap 0 1 (Equiv.swap 1 2 (Equiv.swap 0 1 p.2))) else p.2))
      else id := by
  funext p
  rw [readD, row_round, row_round]
  rcases p with ⟨a,b⟩
  by_cases h : a = 0
  · subst a; cases he : E n <;> simp [he]
  · simp only [h, if_false]
    split_ifs <;> simp_all

lemma read_congr {α β : Type} {f : Fin 4 → α → α} {g : Fin 4 → β → β}
    {S : Set α} (π : α → β) (hf : ∀ i, MapsTo (f i) S S)
    (h : ∀ i, ∀ x ∈ S, π (f i x) = g i (π x)) (n : ℕ) (x : α) (hx : x ∈ S) :
    π (readD f n x) = readD g n (π x) := by
  have it (i j : Fin 4) (m : ℕ) (y : α) (hy : y ∈ S) :
      (f i ∘ f j)^[m] y ∈ S ∧ π ((f i ∘ f j)^[m] y) = (g i ∘ g j)^[m] (π y) := by
    induction m with
    | zero => exact ⟨hy, rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨hf i (hf j ih.1), by simp only [Function.comp_apply, h i _ (hf j ih.1),
        h j _ ih.1, ih.2]⟩
  have step (y : α) (hy : y ∈ S) :
      roundD f n y ∈ S ∧ π (roundD f n y) = roundD g n (π y) := by
    have a := it 1 0 n (f 2 y) (hf 2 hy)
    have b := it 0 1 n _ (hf 3 a.1)
    exact ⟨b.1, by rw [roundD, b.2, h 3 _ a.1, a.2, h 2 _ hy]; rfl⟩
  exact ((step _ (step _ hx).1).2).trans (congrArg (roundD g n) (step _ hx).2)

def masked (E D : ℕ → Bool) (i : Fin 4) : Grid := fun k => if D k then lights E i else 1

def lamps (E D : ℕ → Bool) (i : Fin 4) (x : Grid) := masked E D i * x

lemma grid_read (E D : ℕ → Bool) (x : Grid) (n : ℕ) (k : ℕ) (p : Row) :
    readD (lamps E D) n x k p = if D k then
      readD (fun j => (lights E j : Row → Row)) n (x k p) else x k p := by
  let g := fun j => (masked E D j k : Row → Row)
  have h : readD (lamps E D) n x k p = readD g n (x k p) :=
    read_congr (S := univ) (f := lamps E D) (g := g) (fun z => z k p)
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) n x trivial
  rw [h]
  cases hd : D k <;> simp [g, masked, hd, readD, roundD, Function.comp_def]

lemma grid_ne (E D : ℕ → Bool) (x : Grid) (hd : ∃ k, D k = true) (n : ℕ) :
    readD (lamps E D) n x ≠ x ↔ E n = true := by
  obtain ⟨k,hk⟩ := hd
  constructor
  · intro h
    by_contra! he
    apply h
    funext i
    apply Equiv.ext
    intro p
    rw [grid_read, row_read, if_neg he]
    simp
  · intro he h
    let p := (x k).symm (0,0)
    have hx : x k p = (0,0) := Equiv.apply_symm_apply _ _
    have h0 := grid_read E D x n k p
    rw [h, hx, if_pos hk, row_read, if_pos he] at h0
    exact (by decide : ¬ ((0,0) : Row) = (0,
      Equiv.swap (1 : Fin 3) 2 (Equiv.swap 0 1 (Equiv.swap 1 2 (Equiv.swap 0 1 0))))) h0

lemma grid_const (E D : ℕ → Bool) (x : Grid) {n m : ℕ} (h : E n = E m) :
    readD (lamps E D) n x = readD (lamps E D) m x := by
  funext i
  apply Equiv.ext
  intro p
  rw [grid_read, grid_read, row_read, row_read, h]

def diffMask (p q : ℕ → Bool) (n : ℕ) := xor (p n) (q n)

def carrier (E : ℕ → Bool) (v : Fin 4 → Grid) (p : ℕ → Bool) (i : Fin 4) :=
  v i * masked E p i

lemma transfer (E : ℕ → Bool) (v : Fin 4 → Grid) (p q : ℕ → Bool) (i : Fin 4) (x : Grid) :
    (carrier E v q i)⁻¹ * (carrier E v p i * x) = lamps E (diffMask p q) i x := by
  rw [← mul_assoc]
  unfold lamps carrier
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  funext k
  simp only [Pi.mul_apply, Pi.inv_apply, masked, diffMask]
  by_cases hp : p k = true <;> by_cases hq : q k = true <;> simp_all [lights_inv]
  have ht := inv_mul_cancel (lights E i)
  rwa [lights_inv] at ht

def pathD {X : Type} (f : Fin 4 → X → X) (x : X) (l : List (Fin 4)) : X :=
  l.foldl (fun y j => f j y) x

lemma pathD_snoc {X : Type} (f : Fin 4 → X → X) (x : X) (l : List (Fin 4)) (i : Fin 4) :
    f i (pathD f x l) = pathD f x (l ++ [i]) := by simp [pathD]

lemma tail_path {E p q : ℕ → Bool} {u : Grid} (l : List (Fin 4))
    (k : ℕ) (h : p k = q k) : pathD (lamps E (diffMask p q)) u l k = u k := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton s i ih =>
    rw [← pathD_snoc]
    simp [lamps, masked, diffMask, h, ih]

lemma local_rules {L : Type} [TopologicalSpace L] {C : Type} [Countable C]
    (P : C → Set L) (hP : ∀ c, BaireMeasurableSet (P c)) :
    ∃ S ∈ residual L, ∀ x ∈ S, ∀ c, x ∈ P c →
      ∃ U ∈ 𝓝 x, ∀ y ∈ S, y ∈ U → y ∈ P c := by
  choose U hU h using fun c => BaireMeasurableSet.iff_residualEq_isOpen.mp (hP c)
  let S := {x : L | ∀ c, P c x = U c x}
  refine ⟨S, ?_, ?_⟩
  · exact eventually_countable_forall.mpr h
  · intro x hx c hc
    refine ⟨U c, (hU c).mem_nhds ?_, ?_⟩
    · change U c x
      rwa [← hx c]
    · intro y hy hyu
      change P c y
      rwa [hy c]

abbrev Mask := ℕ → Bool
abbrev VV := Fin 4 → Grid
abbrev ZD := Grid × VV
abbrev XD := ZD × (Mask × Mask)
abbrev SelD := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev ColD := Fin 4 → SelD
abbrev RR := ℕ → ℕ

section TopPart
variable [TopologicalSpace Lamp] [IsTopologicalGroup Lamp]

def testPoint (E : Mask) (i : Fin 4) (l : List (Fin 4)) (b : Bool) (a : XD) : Grid × Grid :=
  let p := a.2.1
  let q := a.2.2
  (pathD (lamps E (diffMask p q)) a.1.1 l, carrier E a.1.2 (if b then q else p) i)

omit [IsTopologicalGroup Lamp] in
lemma cont_mask (E : Mask) (i : Fin 4) : Continuous (fun p => masked E p i) := by
  apply continuous_pi
  intro k
  exact (continuous_of_discreteTopology (f := fun a : Bool => if a then lights E i else 1)).comp
    (continuous_apply k)

omit [TopologicalSpace Lamp] [IsTopologicalGroup Lamp] in
lemma cont_diff : Continuous (fun v : Mask × Mask => diffMask v.1 v.2) := by
  apply continuous_pi
  intro k
  have hm : Continuous (fun v : Mask × Mask => (v.1 k, v.2 k)) := by fun_prop
  exact (continuous_of_discreteTopology (f := fun a : Bool × Bool => xor a.1 a.2)).comp hm

lemma cont_path (E : Mask) (l : List (Fin 4)) :
    Continuous (fun z : XD => pathD (lamps E (diffMask z.2.1 z.2.2)) z.1.1 l) := by
  induction l using List.reverseRecOn with
  | nil => exact continuous_fst.fst
  | append_singleton l i ih =>
    simp_rw [← pathD_snoc]
    exact ((cont_mask E i).comp (cont_diff.comp continuous_snd)).mul ih

lemma cont_test (E : Mask) (i : Fin 4) (l : List (Fin 4)) (b : Bool) :
    Continuous (testPoint E i l b) := by
  refine (cont_path E l).prodMk (((continuous_apply i).comp continuous_fst.snd).mul
    ((cont_mask E i).comp ?_))
  cases b <;> simp <;> fun_prop

omit [TopologicalSpace Lamp] [IsTopologicalGroup Lamp] in
lemma restricted_path (E : Mask) (l : List (Fin 4)) (z : XD) (u : Grid) :
    pathD (lamps E (diffMask z.2.1 z.2.2)) u l =
      pathD (lamps E (diffMask z.2.1 z.2.2)) 1 l * u := by
  induction l using List.reverseRecOn with
  | nil => simp [pathD]
  | append_singleton s i ih =>
    simp only [← pathD_snoc]
    rw [ih]
    simp [lamps, mul_assoc]

lemma open_test (E : Mask) (i : Fin 4) (l : List (Fin 4)) (b : Bool) :
    IsOpenMap (testPoint E i l b) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨z, hz, rfl⟩
  let f : Grid × Grid → XD := fun t => ((t.1, Function.update z.1.2 i t.2), z.2)
  have hf : Continuous f := by
    refine Continuous.prodMk (Continuous.prodMk continuous_fst ?_) continuous_const
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simp; fun_prop
    · simp [Function.update_of_ne h]; exact continuous_const
  let g := (Homeomorph.mulLeft (pathD (lamps E (diffMask z.2.1 z.2.2)) 1 l)).prodCongr
      (Homeomorph.mulRight (masked E (if b then z.2.2 else z.2.1) i))
  have hgf (t : Grid × Grid) : testPoint E i l b (f t) = g t := by
    apply Prod.ext
    · exact restricted_path E l z t.1
    · simp [f, g, testPoint, carrier]
  refine ⟨g '' (f ⁻¹' U), ?_, g.isOpenMap _ (hU.preimage hf), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨f t, ht, hgf t⟩
  · have he : f (z.1.1, z.1.2 i) = z := by simp [f]
    exact ⟨(z.1.1, z.1.2 i), by change f _ ∈ U; rwa [he], by rw [← hgf, he]⟩

omit [IsTopologicalGroup Lamp] in
lemma nhood_box (x : Grid × Grid) (U : Set (Grid × Grid)) (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ y : Grid × Grid, (∀ k < N, y.1 k = x.1 k ∧ y.2 k = x.2 k) → y ∈ U := by
  rw [nhds_prod_eq, nhds_pi, nhds_pi] at hU
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨I,hI,F,hF,hFA⟩ := Filter.mem_pi.mp hA
  obtain ⟨J,hJ,G,hG,hGB⟩ := Filter.mem_pi.mp hB
  obtain ⟨N,hN⟩ := (hI.union hJ).bddAbove
  refine ⟨N+1, ?_⟩
  intro y hy
  refine hAB ⟨hFA ?_, hGB ?_⟩
  · intro k hk
    rw [(hy k (Nat.lt_succ_of_le (hN (Or.inl hk)))).1]
    exact mem_of_mem_nhds (hF k)
  · intro k hk
    rw [(hy k (Nat.lt_succ_of_le (hN (Or.inr hk)))).2]
    exact mem_of_mem_nhds (hG k)

def SelectD (P : SelD → Set (Grid × Grid)) (E : Mask) (z : ZD) (p : Mask) (c : ColD) : Prop :=
  ∀ i, (z.1, carrier E z.2 p i) ∈ P (c i)

def StableD (P : SelD → Set (Grid × Grid)) (E : Mask) (z : ZD) (p q : Mask) (c : ColD) : Prop :=
  ∀ i l b, testPoint E i l b (z,p,q) ∈ P (c i)

omit [IsTopologicalGroup Lamp] in
lemma stabilize (P : SelD → Set (Grid × Grid)) (E : Mask) (S : Set (Grid × Grid))
    (hS : ∀ x ∈ S, ∀ c, x ∈ P c → ∃ U ∈ 𝓝 x, ∀ y ∈ S, y ∈ U → y ∈ P c)
    (z : ZD) (A : Set Mask) (ha : ¬ A.Countable)
    (hit : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ i l b, testPoint E i l b (z,p,q) ∈ S)
    (D : Mask → ColD → Prop) (hc : ∀ p ∈ A, ∃ c, D p c ∧ SelectD P E z p c) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∃ c, D p c ∧ D q c ∧ StableD P E z p q c := by
  classical
  have boxes (p : A) : ∃ c : ColD, ∃ N : ℕ, D p c ∧ ∀ i, ∀ t ∈ S, (∀ k < N,
      t.1 k = z.1 k ∧ t.2 k = carrier E z.2 p i k) → t ∈ P (c i) := by
    obtain ⟨c,hc',h⟩ := hc _ p.2
    have hp : ∃ q ∈ A, p.val ≠ q := by
      by_contra! hn
      apply ha
      exact (Set.countable_singleton p.val).mono (by intro q hq; exact (hn q hq).symm)
    obtain ⟨q,hq,hpq⟩ := hp
    have h1 (i) := hS _ (hit p p.2 q hq hpq i [] false) (c i) (h i)
    choose U hU hgood using h1
    choose n hn using fun i => nhood_box _ (U i) (hU i)
    obtain ⟨N,hN⟩ := (Set.finite_range n).bddAbove
    exact ⟨c,N,hc',fun i t ht he => hgood i t ht (hn i t
      (fun k hk => he k (lt_of_lt_of_le hk (hN (mem_range_self i)))))⟩
  choose c N h using boxes
  let key := fun p : A => (c p, N p, List.ofFn fun k : Fin (N p) => p.val k)
  have bad : ¬ Function.Injective key := by
    intro hin
    exact ha (Set.countable_coe_iff.mp (Function.Injective.countable hin))
  obtain ⟨p,q,he,hne⟩ := Function.not_injective_iff.mp bad
  have hList := congrArg (fun x => x.2.2) he
  have hpq (k : ℕ) (hk : k < N p) : p.val k = q.val k := by
    have hN : N p = N q := congrArg (fun x => x.2.1) he
    have hk' : k < N q := hN ▸ hk
    simpa [key, hk, hk'] using congrArg (fun s => s[k]?) hList
  refine ⟨p, p.2, q, q.2, fun e => hne (Subtype.ext e), c p, (h p).1, ?_, ?_⟩
  · rw [show c p = c q from congrArg Prod.fst he]; exact (h q).1
  intro i l b
  refine (h p).2 i _ (hit p p.2 q q.2 (fun e => hne (Subtype.ext e)) i l b) ?_
  intro k hk
  exact ⟨tail_path l k (hpq k hk), by cases b <;>
    simp [testPoint, carrier, masked, hpq k hk]⟩

end TopPart
-- Interfaces for the coding, oracle, and category constructions proved below.
def anchorD : Prop :=
  ∃ (a : Degree) (A : ℕ → ℕ → Degree), (∀ i j, A i j ≤ a) ∧
    ∀ (x : RR) (t : Degree), a ≤ t → deg x ≤ t →
      ∃ u v : Degree, u ≤ t ∧ v ≤ t ∧
      ∀ i j, x i = j ↔ (A i j ≤ u ↔ ¬ A i j ≤ v)

def progD : Prop :=
  ∃ (M : ℕ → RR × RR → RR) (O : ℕ → Set (RR × RR)),
    (∀ n, Measurable (M n) ∧ MeasurableSet (O n)) ∧
    (∀ x y r : RR, deg r ≤ joinD (deg x) (deg y) ↔
      ∃ n, (x,y) ∈ O n ∧ M n (x,y) = r) ∧
    ∀ (t : Degree) (x : RR) (s : Set RR) (f : Fin 4 → RR → RR), x ∈ s → deg x ≤ t →
    (∀ i, MapsTo (f i) s s ∧ ∃ (n m : ℕ) (a b : RR), deg a ≤ t ∧ deg b ≤ t ∧
      ∀ y ∈ s, (y,a) ∈ O n ∧ (M n (y,a),b) ∈ O m ∧ M m (M n (y,a),b) = f i y) →
    ∀ j, deg (fun n => if readD f n x j = x j then 0 else 1) ≤ t

def spaceD : Prop :=
  ∃ (_ : TopologicalSpace Lamp) (_ : IsTopologicalGroup Lamp) (_ : PolishSpace Lamp)
    (c : Grid → RR), Continuous c ∧ Function.Injective c ∧
    (∀ x y, deg (c (y * x)) ≤ joinD (deg (c x)) (deg (c y)) ∧
      deg (c x) ≤ joinD (deg (c (y * x))) (deg (c y))) ∧
    (∀ d a : Degree, ¬ d ≤ a → ∀ᶠ z : Grid × Grid in residual _,
      ∃ t : Degree, ¬ d ≤ t ∧ a ≤ t ∧ deg (c z.1) ≤ t ∧ deg (c z.2) ≤ t) ∧
    ∀ (a : Degree) (F : Mask → VV), Continuous F →
      ∃ d : Degree, ¬ d ≤ a ∧ ∀ᶠ z : XD in residual _,
        ∃ t : Degree, ¬ d ≤ t ∧ deg (c z.1.1) ≤ t ∧
          ∀ i, deg (c (z.1.2 i * F z.2.1 i)) ≤ t ∧ deg (c (z.1.2 i * F z.2.2 i)) ≤ t

def mycD : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (S : Set (X × Mask × Mask)), S ∈ residual _ →
    ∃ (z : X) (A : Set Mask), ¬ A.Countable ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (z,p,q) ∈ S

abbrev Machine := ℕ → RR × RR → RR
abbrev OkSet := ℕ → Set (RR × RR)

def enumerateD (M : Machine) (O : OkSet) :=
  ∀ x y r : RR, deg r ≤ joinD (deg x) (deg y) ↔
    ∃ n, (x,y) ∈ O n ∧ M n (x,y) = r

lemma diagonalD {M : Machine} {O : OkSet} (h : enumerateD M O) (a : Degree) :
    ∃ E : Mask, ¬ deg (fun n => (E n).toNat) ≤ a := by
  classical
  let x := rep a
  let E := fun n => decide (M n (x,x) n = 0)
  refine ⟨E, fun he => ?_⟩
  obtain ⟨n,_,hn⟩ := (h x x _).mp (he.trans (by simpa [x] using left_le a a))
  have t := congrFun hn n
  by_cases hm : M n (x,x) n = 0 <;> simp [E,hm] at t

lemma belowBorel {M : Machine} {O : OkSet} (h : enumerateD M O)
    (hm : ∀ n, Measurable (M n) ∧ MeasurableSet (O n))
    {X : Type} [MeasurableSpace X] (a : Degree) {g : X → RR} (hg : Measurable g) :
    MeasurableSet {y | a ≤ deg (g y)} := by
  have je (r : Degree) : joinD r r = r :=
    le_antisymm (join_le_iff.mpr ⟨le_rfl,le_rfl⟩) (left_le _ _)
  have hh (y : X) : (a ≤ deg (g y)) ↔
      ∃ n, (g y,g y) ∈ O n ∧ M n (g y,g y) = rep a := by
    rw [← h, je, deg_rep]
  simp_rw [hh, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => ((hm n).2.preimage (hg.prodMk hg)).inter
    (measurableSet_eq_fun ((hm n).1.comp (hg.prodMk hg)) measurable_const)

lemma recoverNat {p : RR → ℕ → Prop} (hm : ∀ k, MeasurableSet {x | p x k}) :
    ∃ f : RR → ℕ, Measurable f ∧ ∀ x i, (∀ j, i = j ↔ p x j) → f x = i := by
  classical
  let r := fun x k => p x k ∨ ¬ ∃ j, p x j
  have hr (x) : ∃ k, r x k := by
    by_cases h : ∃ j, p x j
    · obtain ⟨i,hi⟩ := h; exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  have hmr (k) : MeasurableSet {x | r x k} := by
    refine (hm k).union (show MeasurableSet {x | ∃ j, p x j} from ?_).compl
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hm
  refine ⟨_, measurable_find hr hmr, fun x i h => ?_⟩
  rcases Nat.find_spec (hr x) with h'|h'
  · exact ((h _).mpr h').symm
  · exact (h' ⟨i,(h i).mp rfl⟩).elim

lemma liftedJoin {d e : Degree} (f : Cocone d ≃o Cocone e)
    (a b t : Cocone d) (ht : t.val = joinD a.val b.val) :
    (f t).val = joinD (f a).val (f b).val := by
  have h := join_le_iff.mp (le_of_eq ht.symm)
  have hl : joinD (f a).val (f b).val ≤ (f t).val :=
    join_le_iff.mpr ⟨f.monotone (show a ≤ t from h.1), f.monotone (show b ≤ t from h.2)⟩
  let v : Cocone e := ⟨_, fun he => (f t).property (he.trans hl)⟩
  have h1 : f a ≤ v := left_le _ _
  have h2 : f b ≤ v := right_le _ _
  have h3 : t ≤ f.symm v := show t.val ≤ (f.symm v).val from by
    rw [ht, join_le_iff]
    exact ⟨show a ≤ f.symm v by simpa using f.symm.monotone h1,
      show b ≤ f.symm v by simpa using f.symm.monotone h2⟩
  exact le_antisymm (show f t ≤ v by simpa using f.monotone h3) hl

-- Transport the two traces by order alone. The countable choices here
-- are programs for representatives of two degrees below a common join.
lemma candidates {M : Machine} {O : OkSet} (h : enumerateD M O)
    (hm : ∀ n, Measurable (M n) ∧ MeasurableSet (O n))
    {a : Degree} {A : ℕ → ℕ → Degree} (hA : ∀ i j, A i j ≤ a)
    (ha : ∀ (x : RR) (t : Degree), a ≤ t → deg x ≤ t →
      ∃ u v : Degree, u ≤ t ∧ v ≤ t ∧
      ∀ i j, x i = j ↔ (A i j ≤ u ↔ ¬ A i j ≤ v))
    {d e : Degree} (f : Cocone d ≃o Cocone e) (he : ¬ e ≤ a) :
    ∃ F : ℕ → RR → RR, (∀ i, Measurable (F i)) ∧
      ∀ (x : RR) (hx : ¬ d ≤ deg x) (y : RR), deg y = (f ⟨deg x,hx⟩).val →
        (∃ t : Degree, ¬ d ≤ t ∧ (f.symm ⟨a,he⟩).val ≤ t ∧ deg x ≤ t) →
        ∃ i, F i x = y := by
  let B := fun i j => f.symm ⟨A i j, fun h' => he (h'.trans (hA i j))⟩
  let b := f.symm ⟨a,he⟩
  let g := fun n (x : RR) => M n (x,rep b.val)
  have mg (n) : Measurable (g n) := (hm n).1.comp (measurable_id.prodMk measurable_const)
  let P := fun n m i x j => ((B i j).val ≤ deg (g n x) ↔ ¬ (B i j).val ≤ deg (g m x))
  have hp (n m i j) : MeasurableSet {x | P n m i x j} :=
    (belowBorel h hm (B i j).val (mg n)).iff (belowBorel h hm (B i j).val (mg m)).compl
  choose F mF hF using fun n m i => recoverNat (p := P n m i) (hp n m i)
  refine ⟨fun n x i => F n.unpair.1 n.unpair.2 i x,
    fun n => measurable_pi_lambda _ (mF _ _), ?_⟩
  rintro x hx y hy ⟨t,ht,hb,hx'⟩
  let r : Cocone d := ⟨deg x,hx⟩
  let z : Cocone d := ⟨joinD r.val b.val, fun h' => ht
    (h'.trans (join_le_iff.mpr ⟨hx',hb⟩))⟩
  have h1 : a ≤ (f z).val := by
    have hz : b ≤ z := right_le _ _
    simpa [b,Subtype.mk_le_mk] using (show (f b).val ≤ (f z).val from f.monotone hz)
  have h2 : deg y ≤ (f z).val := hy.le.trans (f.monotone (show r ≤ z from left_le _ _))
  obtain ⟨u,v,hu,hv,hcode⟩ := ha y _ h1 h2
  have idx (w : Degree) (hw : w ≤ (f z).val) :
      ∃ n, deg (g n x) = (f.symm ⟨w,fun h' => (f z).property (h'.trans hw)⟩).val := by
    let wt : Cocone e := ⟨w,fun h' => (f z).property (h'.trans hw)⟩
    have hle : f.symm wt ≤ z := by simpa using f.symm.monotone (show wt ≤ f z from hw)
    have he' : deg (rep (f.symm wt).val) ≤ joinD (deg x) (deg (rep b.val)) := by
      rw [deg_rep,deg_rep]
      exact hle
    obtain ⟨n,_,hn⟩ := (h _ _ _).mp he'
    exact ⟨n, (congrArg deg hn).trans (deg_rep _)⟩
  obtain ⟨n,hn⟩ := idx u hu
  obtain ⟨m,hk⟩ := idx v hv
  refine ⟨Nat.pair n m, ?_⟩
  funext i
  simp only [Nat.unpair_pair]
  apply hF n m i x (y i)
  intro j
  unfold P
  rw [hn,hk,hcode]
  have sl (p q : Cocone e) : (f.symm p).val ≤ (f.symm q).val ↔ p.val ≤ q.val :=
    f.symm.le_iff_le
  simp only [B, sl]

-- A rule records local computations in both directions together with
-- a check on the original input. Each index is fixed within the rule.
def ruleD (M : Machine) (O : OkSet) (F K : ℕ → RR → RR) (c : Grid → RR)
    (r : SelD) (t : Grid × Grid) : Prop :=
  let x := F r.1 (c t.1)
  let y := F r.2.1 (c t.2)
  let z := F r.2.2.1 (c (t.2 * t.1))
  let k := r.2.2.2.1
  let n := r.2.2.2.2.1
  let m := r.2.2.2.2.2
  K k x = c t.1 ∧ (x,y) ∈ O n ∧ M n (x,y) = z ∧ (z,y) ∈ O m ∧ M m (z,y) = x

section Rules
variable [TopologicalSpace Lamp] [IsTopologicalGroup Lamp]
variable {c : Grid → RR} {M : Machine} {O : OkSet} {F K : ℕ → RR → RR}

lemma measurable_rules (hc : Continuous c)
    (hm : ∀ n, Measurable (M n) ∧ MeasurableSet (O n))
    (hf : ∀ i, Measurable (F i)) (hk : ∀ i, Measurable (K i))
    (r : SelD) : BaireMeasurableSet {t | ruleD M O F K c r t} := by
  let : MeasurableSpace (Grid × Grid) := borel _
  let : BorelSpace (Grid × Grid) := ⟨rfl⟩
  have hx := (hf r.1).comp (hc.comp (continuous_fst (Y := Grid))).measurable
  have hy := (hf r.2.1).comp (hc.comp (continuous_snd (X := Grid))).measurable
  have hz := (hf r.2.2.1).comp (hc.comp (continuous_snd.mul continuous_fst)).measurable
  apply MeasurableSet.baireMeasurableSet
  exact (measurableSet_eq_fun ((hk r.2.2.2.1).comp hx) (hc.comp continuous_fst).measurable).inter
    (((hm r.2.2.2.2.1).2.preimage (hx.prodMk hy)).inter
      ((measurableSet_eq_fun ((hm r.2.2.2.2.1).1.comp (hx.prodMk hy)) hz).inter
        (((hm r.2.2.2.2.2).2.preimage (hz.prodMk hy)).inter
          (measurableSet_eq_fun ((hm r.2.2.2.2.2).1.comp (hz.prodMk hy)) hx))))

end Rules

def FitsD (d : Degree) (a x y : Degree) :=
  ∃ t : Degree, ¬ d ≤ t ∧ a ≤ t ∧ x ≤ t ∧ y ≤ t

lemma true_rule {M : Machine} {O : OkSet} (h : enumerateD M O)
    {d e : Degree} (f : Cocone d ≃o Cocone e)
    {x y z : RR} (hx : ¬ d ≤ deg x) (hy : ¬ d ≤ deg y) (hz : ¬ d ≤ deg z)
    (hxy : ¬ d ≤ joinD (deg x) (deg y))
    (hle : deg z ≤ joinD (deg x) (deg y))
    {a b w : RR}
    (ha : deg a = (f ⟨_,hx⟩).val) (hb : deg b = (f ⟨_,hy⟩).val)
    (hw : deg w = (f ⟨_,hz⟩).val) :
    ∃ n, (a,b) ∈ O n ∧ M n (a,b) = w := by
  apply (h a b w).mp
  rw [ha,hb,hw, ← liftedJoin f ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hxy⟩ rfl]
  exact f.monotone (show (⟨_,hz⟩ : Cocone d) ≤ ⟨_,hxy⟩ from hle)

def ForwardD (F : ℕ → RR → RR) {d e : Degree} (f : Cocone d ≃o Cocone e) (a : Cocone d) :=
  ∀ (x : RR) (hx : ¬ d ≤ deg x) (y : RR), deg y = (f ⟨deg x,hx⟩).val →
    (∃ t : Degree, ¬ d ≤ t ∧ a.val ≤ t ∧ deg x ≤ t) →
    ∃ i, F i x = y

def mulOK (c : Grid → RR) := ∀ x y, deg (c (y * x)) ≤ joinD (deg (c x)) (deg (c y)) ∧
      deg (c x) ≤ joinD (deg (c (y * x))) (deg (c y))

lemma realized {M : Machine} {O : OkSet} {F K : ℕ → RR → RR} {c : Grid → RR}
    {d e : Degree} {f : Cocone d ≃o Cocone e} {a b : Cocone d}
    (h : enumerateD M O) (hc : mulOK c)
    (hf : ForwardD F f a) (hk : ForwardD K f.symm (f b))
    (x y : Grid) (hp : FitsD d a.val (deg (c x)) (deg (c y)))
    (hb : FitsD d b.val (deg (c x)) (deg (c y))) (i : ℕ)
    (hi : ∀ hx : ¬ d ≤ deg (c x), deg (F i (c x)) = (f ⟨_,hx⟩).val) :
    ∃ r : SelD, r.1 = i ∧ ruleD M O F K c r (x,y) ∧
      ∃ hx : ¬ d ≤ deg (c x), ∃ hy : ¬ d ≤ deg (c y),
      deg (F r.1 (c x)) = (f ⟨_,hx⟩).val ∧ deg (F r.2.1 (c y)) = (f ⟨_,hy⟩).val := by
  obtain ⟨t,ht,ha,tx,ty⟩ := hp
  obtain ⟨s,hs,hb,sx,_⟩ := hb
  have tz := (hc x y).1.trans (join_le_iff.mpr ⟨tx,ty⟩)
  have hx := fun hd => ht (le_trans hd tx)
  have hy := fun hd => ht (le_trans hd ty)
  have hz := fun hd => ht (le_trans hd tz)
  let X := f ⟨_,hx⟩
  let Y := f ⟨_,hy⟩
  let Z := f ⟨_,hz⟩
  obtain ⟨j,hj⟩ := hf _ hy _ (deg_rep Y.val) ⟨_,ht,ha,ty⟩
  obtain ⟨l,hl⟩ := hf _ hz _ (deg_rep Z.val) ⟨_,ht,ha,tz⟩
  have hix : deg (F i (c x)) = X.val := hi hx
  have hjy : deg (F j (c y)) = Y.val := by rw [hj,deg_rep]
  have hlz : deg (F l (c (y * x))) = Z.val := by rw [hl,deg_rep]
  have x' : (⟨_,hx⟩ : Cocone d) ≤ ⟨_,hs⟩ := sx
  obtain ⟨k,kv⟩ := hk _ (fun he => X.property (he.trans hix.le)) (c x)
    (by simp [hix, X]) ⟨_, (f ⟨_,hs⟩).property, f.monotone (show b ≤ ⟨_,hs⟩ from hb),
      hix.le.trans (f.monotone x')⟩
  obtain ⟨n,on',hn⟩ := true_rule h f hx hy hz
    (fun hd => ht (hd.trans (join_le_iff.mpr ⟨tx,ty⟩))) (hc x y).1 hix hjy hlz
  obtain ⟨m,om,hm⟩ := true_rule h f hz hy hx
    (fun hd => ht (hd.trans (join_le_iff.mpr ⟨tz,ty⟩))) (hc x y).2 hlz hjy hix
  exact ⟨(i,j,l,k,n,m), rfl, ⟨kv,on',hn,om,hm⟩, hx,hy,hix,hjy⟩

def iterOK (M : Machine) (O : OkSet) :=
    ∀ (t : Degree) (x : RR) (s : Set RR) (f : Fin 4 → RR → RR), x ∈ s → deg x ≤ t →
    (∀ i, MapsTo (f i) s s ∧ ∃ (n m : ℕ) (a b : RR), deg a ≤ t ∧ deg b ≤ t ∧
      ∀ y ∈ s, (y,a) ∈ O n ∧ (M n (y,a),b) ∈ O m ∧ M m (M n (y,a),b) = f i y) →
    ∀ j, deg (fun n => if readD f n x j = x j then 0 else 1) ≤ t

lemma path_closed {X : Type} (g : Fin 4 → X → X) (u : X) (i : Fin 4) :
    MapsTo (g i) (range (pathD g u)) (range (pathD g u)) := by
  rintro _ ⟨l,rfl⟩
  exact ⟨l ++ [i],(pathD_snoc g u l i).symm⟩

lemma extractD {M : Machine} {O : OkSet} {c : Grid → RR} {F K : ℕ → RR → RR}
    (hiter : iterOK M O) (hc : Function.Injective c)
    (E : Mask) (z : ZD) (p q : Mask) (hpq : p ≠ q) (r : ColD) (k : ℕ) (hr : ∀ i, (r i).1 = k)
    (hs : StableD (fun v => {t | ruleD M O F K c v t}) E z p q r)
    (t : Degree) (hx : deg (F k (c z.1)) ≤ t)
    (ha : ∀ i, deg (F (r i).2.1 (c (carrier E z.2 p i))) ≤ t)
    (hb : ∀ i, deg (F (r i).2.1 (c (carrier E z.2 q i))) ≤ t) :
    deg (fun n => (E n).toNat) ≤ t := by
  classical
  let g := lamps E (diffMask p q)
  let S := range (pathD g z.1)
  let π := fun x => F k (c x)
  let a := fun i => F (r i).2.1 (c (carrier E z.2 p i))
  let b := fun i => F (r i).2.1 (c (carrier E z.2 q i))
  let n := fun i => (r i).2.2.2.2.1
  let m := fun i => (r i).2.2.2.2.2
  let f := fun i y => M (m i) (M (n i) (y,a i), b i)
  have base : z.1 ∈ S := ⟨[], rfl⟩
  have ok (i) (x) (h : x ∈ S) :
      K (r i).2.2.2.1 (π x) = c x ∧ (π x,a i) ∈ O (n i) ∧
      (M (n i) (π x,a i), b i) ∈ O (m i) ∧ f i (π x) = π (g i x) := by
    have H (y : Grid) (hy : y ∈ S) (w : Bool) :
        ruleD M O F K c (r i) (y,carrier E z.2 (if w then q else p) i) := by
      obtain ⟨l,rfl⟩ := hy
      exact hs i l w
    have h1 := H x h false
    have h2 := H (g i x) (path_closed g _ i h) true
    have eq : carrier E z.2 q i * g i x = carrier E z.2 p i * x := by
      unfold g
      rw [← transfer E z.2 p q i x, mul_inv_cancel_left]
    simp only [ruleD, Bool.false_eq_true, if_false, if_true, hr, eq] at h1 h2
    refine ⟨h1.1, h1.2.1, ?_, ?_⟩
    · rw [show M (n i) (π x,a i) = _ from h1.2.2.1]
      exact h2.2.2.2.1
    · change M (m i) (M (n i) (π x,a i), b i) = _
      rw [show M (n i) (π x,a i) = _ from h1.2.2.1]
      exact h2.2.2.2.2
  have eq (i x) (h : x ∈ S) : π (g i x) = f i (π x) := (ok i x h).2.2.2.symm
  have step : ∀ i, MapsTo (f i) (π '' S) (π '' S) ∧
      ∃ (n m : ℕ) (a b : RR), deg a ≤ t ∧ deg b ≤ t ∧
        ∀ y ∈ π '' S, (y,a) ∈ O n ∧ (M n (y,a),b) ∈ O m ∧ M m (M n (y,a),b) = f i y := by
    intro i
    refine ⟨?_,n i,m i,a i,b i,ha i,hb i,?_⟩
    · rintro _ ⟨x,h,rfl⟩
      exact ⟨_, path_closed g z.1 i h, eq i x h⟩
    · rintro _ ⟨x,h,rfl⟩
      exact ⟨(ok i x h).2.1,(ok i x h).2.2.1,rfl⟩
  have get := hiter t (π z.1) (π '' S) f (mem_image_of_mem π base) hx step
  have link (n : ℕ) : π (readD g n z.1) = readD f n (π z.1) :=
    read_congr (S := S) π (path_closed g z.1) eq n z.1 base
  have hd : ∃ j, diffMask p q j = true := by
    by_contra! h
    apply hpq
    funext j
    specialize h j
    unfold diffMask at h
    cases hp : p j <;> cases hq : q j <;> simp [hp,hq] at h ⊢
  by_cases h : ∃ N, E N = true
  · obtain ⟨N,hN⟩ := h
    have mem : readD g N z.1 ∈ S := by
      have cl (i j : Fin 4) := (path_closed g z.1 i).comp (path_closed g z.1 j)
      have cr : MapsTo (roundD g N) S S :=
        ((cl 0 1).iterate N).comp ((path_closed g z.1 3).comp
          (((cl 1 0).iterate N).comp (path_closed g z.1 2)))
      exact cr (cr base)
    have ne : π (readD g N z.1) ≠ π z.1 := by
      intro he
      apply (grid_ne E _ z.1 hd N).mpr hN
      apply hc
      rw [← (ok 0 _ mem).1, he, (ok 0 _ base).1]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    have ec : (fun i => (E i).toNat) =
        (fun i => if readD f i (π z.1) j = π z.1 j then 0 else 1) := by
      funext i
      simp only [← link]
      cases hi : E i with
      | false =>
        have hi' : readD g i z.1 = z.1 := by
          by_contra he
          exact Bool.false_ne_true (hi.symm.trans ((grid_ne E _ z.1 hd i).mp he))
        rw [hi', if_pos rfl]; rfl
      | true =>
        have hi' : readD g i z.1 = readD g N z.1 := grid_const E _ z.1 (hi.trans hN.symm)
        rw [hi', if_neg hj]; rfl
    rw [ec]
    exact get j
  · push Not at h
    simpa [h] using bot_zero t
lemma section_res {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {S : Set (X × Y)} (hS : S ∈ residual _) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x,y) ∈ S := by
  obtain ⟨s,ho,hd,ct,hs⟩ := mem_residual_iff.mp hS
  obtain ⟨B,hB,hem,hbas⟩ := TopologicalSpace.exists_countable_basis Y
  have sec (n) (hn : n ∈ s) : ∀ᶠ x in residual X, Dense {y | (x,y) ∈ n} := by
    have hit : ∀ᶠ x in residual X, ∀ U ∈ B, ∃ y ∈ U, (x,y) ∈ n := by
      apply (eventually_countable_ball hB).mpr
      intro U hU
      let T := n ∩ Prod.snd ⁻¹' U
      have hopen : IsOpen (Prod.fst '' T) :=
        isOpenMap_fst _ ((ho n hn).inter ((hbas.isOpen hU).preimage continuous_snd))
      have hdense : Dense (Prod.fst '' T) := by
        apply dense_iff_inter_open.mpr
        intro V hV hne
        have un : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => hem (he ▸ hU))
        obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hx'⟩ := dense_iff_inter_open.mp (hd n hn) _ (hV.prod (hbas.isOpen hU))
          (hne.prod un)
        exact ⟨x,hx,⟨(x,y),⟨hx',hy⟩,rfl⟩⟩
      filter_upwards [residual_of_dense_open hopen hdense] with x hx
      obtain ⟨⟨x',y⟩,⟨hxy,hy⟩,rfl⟩ := hx
      exact ⟨y,hy,hxy⟩
    filter_upwards [hit] with x hx
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨y,hy⟩
    obtain ⟨U,hU,_,hUV⟩ := hbas.exists_subset_of_mem_open hy hV
    obtain ⟨z,hz,hz'⟩ := hx U hU
    exact ⟨z,hUV hz,hz'⟩
  filter_upwards [(eventually_countable_ball ct).mpr sec] with x hx
  have hy : ∀ᶠ y in residual Y, ∀ n ∈ s, (x,y) ∈ n :=
    (eventually_countable_ball ct).mpr fun n hn => residual_of_dense_open
      ((ho n hn).preimage (continuous_const.prodMk continuous_id)) (hx n hn)
  exact hy.mono fun _ h => hs (mem_sInter.mpr h)

lemma choose_manyD : mycD := by
  intro X _ _ _ S hS
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (show {x | ∀ᶠ y in residual (Mask × Mask), (x,y) ∈ S} ∈ residual X from section_res hS)).nonempty
  change ∀ᶠ y in residual (Mask × Mask), (x,y) ∈ S at hx
  let P := fun p q : Mask => (x,p,q) ∈ S ∧ (x,q,p) ∈ S
  have hf : ∀ᶠ p in residual Mask, ∀ᶠ q in residual Mask, P p q := by
    let sw := Homeomorph.prodComm Mask Mask
    have hs := (tendsto_residual_of_isOpenMap sw.continuous sw.isOpenMap).eventually hx
    exact section_res (S := {z : Mask × Mask | P z.1 z.2}) (hx.and hs)
  let Y : Set Mask := {p | ∀ᶠ q in residual Mask, P p q}
  let C := {A : Set Mask | A ⊆ Y ∧ A.Pairwise P}
  have ch (c : Set (Set Mask)) (hc : c ⊆ C) (h : IsChain (· ⊆ ·) c) :
      ∃ s ∈ C, ∀ t ∈ c, t ⊆ s := by
    refine ⟨⋃₀ c, ⟨sUnion_subset fun t ht => (hc ht).1, ?_⟩, fun _ ht => subset_sUnion_of_mem ht⟩
    rintro p ⟨s,hs,hp⟩ q ⟨t,ht,hq⟩ hn
    obtain ⟨u,hu,h1,h2⟩ := h.directedOn s hs t ht
    exact (hc hu).2 (h1 hp) (h2 hq) hn
  obtain ⟨A,hA,hmax⟩ := zorn_subset C ch
  refine ⟨x,A,?_,fun p hp q hq hn => (hA.2 hp hq hn).1⟩
  intro hct
  have hall : ∀ᶠ b in residual Mask, ∀ a ∈ A, P a b :=
    (eventually_countable_ball hct).mpr fun a ha => hA.1 ha
  have hout : Aᶜ ∈ residual Mask := by
    have h : ∀ᶠ b in residual Mask, ∀ a ∈ A, b ≠ a := by
      apply (eventually_countable_ball hct).mpr
      intro a _
      refine residual_of_dense_open (s := {a}ᶜ) isClosed_singleton.isOpen_compl ?_
      rw [dense_iff_inter_open]
      rintro U hU ⟨b,hb⟩
      have hu := hU.mem_nhds hb
      rw [nhds_pi] at hu
      obtain ⟨I,hI,F,hF,hsub⟩ := Filter.mem_pi.mp hu
      obtain ⟨k,hk⟩ := hI.exists_notMem
      let t := Function.update b k (!a k)
      refine ⟨t,hsub ?_,?_⟩
      · intro j hj
        have hne : j ≠ k := by rintro rfl; exact hk hj
        simp only [t, Function.update_of_ne hne]
        exact mem_of_mem_nhds (hF j)
      · intro ht
        have he : t = a := ht
        have hm := congrFun he k
        simp [t] at hm
    exact h.mono fun b hb hba => hb b hba rfl
  obtain ⟨b,hb,hba,hb'⟩ := (dense_of_mem_residual (inter_mem (show Y ∈ residual _ from hf)
    (inter_mem (show {b | ∀ a ∈ A, P a b} ∈ residual Mask from hall) hout))).nonempty
  have hC : insert b A ∈ C := by
    refine ⟨Set.insert_subset hb hA.1, ?_⟩
    rintro p (rfl|hp) q (rfl|hq) hn
    · exact (hn rfl).elim
    · exact ⟨(hba _ hq).2,(hba _ hq).1⟩
    · exact hba _ hp
    · exact hA.2 hp hq hn
  exact hb' (hmax hC (subset_insert b A) (mem_insert _ _))

def colA (Z : Mask) (i : ℕ) (j : ℕ) : ℕ := (Z (Nat.pair i j)).toNat
def viewA (Z S : Mask) (k : ℕ) : ℕ :=
  if S (Nat.unpair k).1 then (Z k).toNat else 0

def flipA (k : ℕ) (t : Mask × Mask) : Mask × Mask :=
  (fun j => if j = k then !(t.1 j) else t.1 j, t.2)

lemma flipHom (k : ℕ) : Tendsto (flipA k) (residual _) (residual _) := by
  have hc : Continuous (flipA k) := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_snd
    by_cases hj : j = k <;> simp [hj] <;> fun_prop
  have hf (t) : flipA k (flipA k t) = t := by
    ext j <;> simp [flipA]
    split_ifs <;> simp
  exact tendsto_residual_of_isOpenMap hc
    (show IsOpenMap (flipA k) from (show (Mask × Mask) ≃ₜ (Mask × Mask) from
      ⟨⟨flipA k,flipA k,hf,hf⟩,hc,hc⟩).isOpenMap)

-- A change to a hidden bit preserves the visible columns.
lemma colMiss {G : RR → RR} (mg : Measurable G) (i : ℕ) :
    ∀ᶠ t : Mask × Mask in residual _, t.2 i = false → G (viewA t.1 t.2) ≠ colA t.1 i := by
  let P := fun t : Mask × Mask => G (viewA t.1 t.2) = colA t.1 i
  have hp : MeasurableSet {t | P t} := by
    have hv : Continuous (fun t : Mask × Mask => viewA t.1 t.2) := by
      refine continuous_pi fun k => ?_
      have hl : Continuous (fun t : Mask × Mask => (t.2 k.unpair.1, t.1 k)) := by fun_prop
      exact (continuous_of_discreteTopology
        (f := fun p : Bool × Bool => if p.1 then p.2.toNat else 0)).comp hl
    have hz : Continuous (fun t : Mask × Mask => colA t.1 i) := by
      apply continuous_pi; intro j
      exact (continuous_of_discreteTopology (f := Bool.toNat)).comp
        ((continuous_apply _).comp continuous_fst)
    exact measurableSet_eq_fun (mg.comp hv.measurable) hz.measurable
  obtain ⟨S,hS,h⟩ := local_rules (fun _ : Unit => {t | P t}) (fun _ => hp.baireMeasurableSet)
  have hs : ∀ᶠ t in residual (Mask × Mask), ∀ k, flipA k t ∈ S :=
    eventually_countable_forall.mpr (fun k => flipHom k hS)
  filter_upwards [hS,hs] with t ht hflip
  intro hi he
  obtain ⟨U,hU,hu⟩ := h t ht () he
  rw [nhds_prod_eq, nhds_pi] at hU
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨I,hI,F,hF,hFA⟩ := Filter.mem_pi.mp hA
  have hinj : Function.Injective (Nat.pair i) := by
    intro a b hab; simpa using congrArg Nat.unpair hab
  obtain ⟨j,hj⟩ := (hI.preimage hinj.injOn).exists_notMem
  let k := Nat.pair i j
  have hku : flipA k t ∈ U := by
    refine hAB ⟨hFA ?_,mem_of_mem_nhds hB⟩
    intro a ha
    have hne : a ≠ k := by rintro rfl; exact hj ha
    simpa [flipA, hne] using mem_of_mem_nhds (hF a)
  have hsame : viewA (flipA k t).1 (flipA k t).2 = viewA t.1 t.2 := by
    funext a
    by_cases h : a = k
    · subst a; simp [viewA,flipA,k,hi]
    · simp [viewA,flipA,h]
  have hbad : G (viewA (flipA k t).1 (flipA k t).2) = colA (flipA k t).1 i :=
    hu _ (hflip k) hku
  rw [hsame, he] at hbad
  have hh := congrFun hbad j
  simp [colA,flipA,k] at hh
  cases hz : t.1 (Nat.pair i j) <;> simp [hz] at hh

def mergeA (b : Bool) (z : Mask × Mask) (x : Mask) : Mask :=
  fun i => if z.1 i = b then z.2 i else xor (z.2 i) (x i)

lemma denseMerge (b : Bool) {U : Set Mask} (hu : IsOpen U) (hd : Dense U) :
    {z | ∀ x, mergeA b z x ∈ U} ∈ residual (Mask × Mask) := by
  classical
  have cont : Continuous (fun t : (Mask × Mask) × Mask => mergeA b t.1 t.2) := by
    refine continuous_pi fun i => ?_
    have h : Continuous (fun t : (Mask × Mask) × Mask => (t.1.1 i, t.1.2 i, t.2 i)) :=
      by fun_prop
    exact (continuous_of_discreteTopology (f := fun w : Bool × Bool × Bool =>
      if w.1 = b then w.2.1 else xor w.2.1 w.2.2)).comp h
  apply residual_of_dense_open
  · apply isClosed_compl_iff.mp
    have he : {z | ∀ x, mergeA b z x ∈ U}ᶜ =
        Prod.fst '' ((fun t : (Mask × Mask) × Mask => mergeA b t.1 t.2) ⁻¹' Uᶜ) := by
      ext z
      simp [Set.mem_image,Prod.exists]
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (hu.isClosed_compl.preimage cont)
  rw [dense_iff_inter_open]
  rintro V hv ⟨⟨v,w⟩,hw⟩
  have hh := hv.mem_nhds hw
  rw [nhds_prod_eq,nhds_pi,nhds_pi] at hh
  obtain ⟨A,hA,B,hB,hab⟩ := Filter.mem_prod_iff.mp hh
  obtain ⟨I,hi,F,hf,hsub⟩ := Filter.mem_pi.mp hA
  obtain ⟨J,hj,G,hg,hsub'⟩ := Filter.mem_pi.mp hB
  let K := I ∪ J
  have hk : K.Finite := hi.union hj
  let _ := hk.fintype
  let patch := fun (p : K → Bool) (x : Mask) (k : ℕ) => if h : k ∈ K then p ⟨k,h⟩ else x k
  have pc (p) : Continuous (patch p) := by
    apply continuous_pi
    intro k
    by_cases h : k ∈ K <;> simp [patch,h] <;> fun_prop
  have pd (p) : Dense (patch p ⁻¹' U) := by
    have op : IsOpenMap (patch p) := by
      intro V hv
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨x,hx,rfl⟩
      let q := fun k : K => x k
      refine ⟨(patch q ⁻¹' V) ∩ (⋂ k : K, {y : Mask | y k = p k}), ?_,
        (hv.preimage (pc q)).inter (isOpen_iInter_of_finite fun k =>
          (isOpen_discrete {p k}).preimage (show Continuous (fun y : Mask => y k) from continuous_apply k.val)), ?_⟩
      · rintro y ⟨hy,hp⟩
        refine ⟨patch q y, hy, ?_⟩
        funext k
        by_cases h : k ∈ K
        · simp [patch,h]; exact (show y k = p ⟨k,h⟩ from mem_iInter.mp hp ⟨k,h⟩).symm
        · simp [patch,h]
      · constructor
        · change patch q (patch p x) ∈ V
          convert hx using 1
          ext k
          by_cases h : k ∈ K <;> simp [patch,q,h]
        · apply mem_iInter.mpr
          intro k
          simp [patch,k.property]
    exact hd.preimage op
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen (fun p => hu.preimage (pc p)) pd).nonempty
  let t := fun k => if k ∈ K then v k else b
  let r := patch (fun k => w k) z
  refine ⟨(t,r), hab ⟨hsub ?_, hsub' ?_⟩, ?_⟩
  · intro i h
    simpa [t,show i ∈ K from Or.inl h] using mem_of_mem_nhds (hf i)
  · intro i h
    simpa [r,patch,show i ∈ K from Or.inr h] using mem_of_mem_nhds (hg i)
  · intro x
    let p := fun k : K => mergeA b (t,r) x k
    have eq : mergeA b (t,r) x = patch p z := by
      funext k
      by_cases h : k ∈ K
      · simp [patch,h,p]
      · simp [mergeA,t,r,patch,h]
    rw [eq]
    exact mem_iInter.mp hz p

lemma masksA {S : Set Mask} (hs : S ∈ residual _) :
    ∃ z, ∀ b x, mergeA b z x ∈ S := by
  obtain ⟨U,ho,hd,hc,hu⟩ := mem_residual_iff.mp hs
  have h : ∀ᶠ z : Mask × Mask in residual _, ∀ b, ∀ u ∈ U, ∀ x, mergeA b z x ∈ u :=
    eventually_countable_forall.mpr fun b => (eventually_countable_ball hc).mpr fun u h =>
      denseMerge b (ho u h) (hd u h)
  obtain ⟨z,hz⟩ := (dense_of_mem_residual h).nonempty
  exact ⟨z, fun b x => hu (mem_sInter.mpr fun u h => hz b u h x)⟩

lemma walkD {x u : RR} (t : Degree) (hx : deg x ≤ t) (h : Nat.Primrec u) :
    deg (fun n => x (u n)) ≤ t := by
  apply le_trans _ hx
  rw [rel]
  change Nat.RecursiveIn _ (fun n => Part.some (x (u n)))
  have hh := (Nat.RecursiveIn.oracle (O := {(x : ℕ →. ℕ)}) (x : ℕ →. ℕ) rfl).comp h.recursiveIn
  have hfun : (fun n => (↑(some (u n)) : Part ℕ) >>= (x : ℕ →. ℕ)) =
      (fun n => Part.some (x (u n))) := by
    funext n
    rw [Part.coe_some]
    exact (Part.bind_some (u n) (fun k => (x : ℕ →. ℕ) k)).trans (PFun.coe_val x _)
  rw [← hfun]
  exact hh

lemma applyD {x u : RR} (t : Degree) (hx : deg x ≤ t) (h : Nat.Primrec u) :
    deg (fun n => u (x n)) ≤ t := by
  apply le_trans _ hx
  rw [rel]
  change Nat.RecursiveIn _ (fun n => Part.some (u (x n)))
  simpa [PFun.coe_val] using h.recursiveIn.comp
    (Nat.RecursiveIn.oracle (O := {(x : ℕ →. ℕ)}) (x : ℕ →. ℕ) rfl)

lemma pairD {x y : RR} {t : Degree} (hx : deg x ≤ t) (hy : deg y ≤ t) :
    deg (both x y) ≤ t := by
  rw [← deg_rep t, both_le_iff, deg_rep]
  exact ⟨hx,hy⟩

lemma ifD {x y z w : RR} {t : Degree} (hx : deg x ≤ t) (hy : deg y ≤ t)
    (hz : deg z ≤ t) (hw : deg w ≤ t) :
    deg (fun i => if x i = y i then z i else w i) ≤ t := by
  let F := fun n : ℕ => if n.unpair.1.unpair.1 = n.unpair.1.unpair.2 then
    n.unpair.2.unpair.1 else n.unpair.2.unpair.2
  have l := Nat.Primrec.left
  have r := Nat.Primrec.right
  have pf : Nat.Primrec F := Primrec.nat_iff.mp (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_iff.mpr (l.comp l)) (Primrec.nat_iff.mpr (r.comp l)))
    (Primrec.nat_iff.mpr (l.comp r)) (Primrec.nat_iff.mpr (r.comp r)))
  simpa [F,both] using applyD t (pairD (pairD hx hy) (pairD hz hw)) pf

def graphD (x : RR) (k : ℕ) : Bool := decide (x k.unpair.1 = k.unpair.2)

lemma view_bound (Z : Mask) (z : Mask × Mask) :
    ∃ a : Degree, (∀ i, deg (colA Z i) ≤ a) ∧
      ∀ x : RR, ∀ t : Degree, a ≤ t → deg x ≤ t →
        ∀ b, deg (viewA Z (mergeA b z (graphD x))) ≤ t := by
  let W := fun n => (Z n).toNat
  let L := fun (b v : Bool) (n : ℕ) => if (if z.1 n.unpair.1 = b then z.2 n.unpair.1 else
    xor (z.2 n.unpair.1) v) then W n else 0
  let a := joinD (deg W) (joinD (joinD (deg (L false false)) (deg (L false true)))
    (joinD (deg (L true false)) (deg (L true true))))
  refine ⟨a,fun i => walkD a (x := W) (left_le _ _) ((Nat.Primrec.const i).pair Nat.Primrec.id), ?_⟩
  intro x t ha hx b
  have hL (v) : deg (L b v) ≤ t := by
    simp only [a,join_le_iff] at ha
    cases b <;> cases v <;> tauto
  have hh := ifD (walkD t hx (Nat.Primrec.left.comp Nat.Primrec.left))
    (applyD t (x := id) (by
      rw [← deg_rep t,rel]; exact Nat.Primrec.id.recursiveIn)
      (Nat.Primrec.right.comp Nat.Primrec.left)) (hL true) (hL false)
  convert hh using 2
  funext n
  simp [viewA,mergeA,graphD,L,W]
  split_ifs <;> simp_all

lemma build_anchor {M : Machine} {O : OkSet} (hen : enumerateD M O)
    (hm : ∀ n, Measurable (M n) ∧ MeasurableSet (O n)) : anchorD := by
  have hg : ∀ᶠ t : Mask × Mask in residual _, ∀ i n : ℕ, t.2 i = false →
      M n (viewA t.1 t.2,viewA t.1 t.2) ≠ colA t.1 i :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun n =>
      colMiss (G := fun x => M n (x,x)) ((hm n).1.comp (measurable_id.prodMk measurable_id)) i
  let V := fun (Z S : Mask) => ∀ i n : ℕ, S i = false →
      M n (viewA Z S,viewA Z S) ≠ colA Z i
  have hh : ∀ᶠ Z in residual Mask, ∀ᶠ S in residual Mask, V Z S :=
    section_res (S := {t | V t.1 t.2}) hg
  obtain ⟨Z,hz⟩ := (dense_of_mem_residual (show {Z | ∀ᶠ S in residual Mask, V Z S} ∈ residual _ from hh)).nonempty
  obtain ⟨z,h⟩ := masksA (S := {S | V Z S}) hz
  obtain ⟨a,ha,hbound⟩ := view_bound Z z
  refine ⟨a,fun i j => deg (colA Z (Nat.pair i j)),fun _ _ => ha _,?_⟩
  intro x t ht hx
  let s := fun b => mergeA b z (graphD x)
  let p := fun b => deg (viewA Z (s b))
  have code (b i) : deg (colA Z i) ≤ p b ↔ s b i = true := by
    constructor
    · intro hi
      by_contra! e
      obtain ⟨n,_,he⟩ := (hen (viewA Z (s b)) (viewA Z (s b)) (colA Z i)).mp
        (hi.trans (left_le _ _))
      exact h b (graphD x) i n (Bool.eq_false_iff.mpr e) he
    · intro hi
      have hw := walkD (p b) (x := viewA Z (s b)) le_rfl
        ((Nat.Primrec.const i).pair Nat.Primrec.id)
      change deg (fun n => (Z (Nat.pair i n)).toNat) ≤ _
      simpa [viewA,hi] using hw
  refine ⟨p false,p true,hbound x t ht hx false,hbound x t ht hx true,?_⟩
  intro i j
  rw [code,code]
  simp only [s,mergeA,graphD,Nat.unpair_pair]
  cases z.1 (Nat.pair i j) <;> cases z.2 (Nat.pair i j) <;> simp

section Simulation

-- Finite computations may have gaps. Every reported answer is sound,
-- and each halting answer appears eventually whenever each input cell
-- is eventually present. This permits repeated calls at variable depth.
abbrev Tape := List (Option ℕ)
abbrev Op := Tape → ℕ → Option ℕ
abbrev PP := ℕ →. ℕ

def valid (t : Tape) (x : RR) := ∀ i v, t.getD i none = some v → v = x i
def follows (ts : ℕ → Tape) (x : RR) :=
  (∀ k, valid (ts k) x) ∧ ∀ i, ∀ᶠ k in atTop, (ts k).getD i none = some (x i)
def simD (A : Op) (x : RR) (f : PP) :=
  (∀ t, valid t x → ∀ i v, A t i = some v → v ∈ f i) ∧
  ∀ ts, follows ts x → ∀ i v, v ∈ f i → ∀ᶠ k in atTop, A (ts k) i = some v

lemma pL : Primrec (fun n : ℕ => n.unpair.1) := Primrec.nat_iff.mpr Nat.Primrec.left
lemma pR : Primrec (fun n : ℕ => n.unpair.2) := Primrec.nat_iff.mpr Nat.Primrec.right
lemma pP : Primrec₂ Nat.pair := by
  exact (show Primrec (fun z : ℕ × ℕ => Encodable.encode z) from Primrec.encode)

def hasSim (x : RR) (f : PP) := ∃ A : Op, Primrec₂ A ∧ simD A x f

lemma easySim (x : RR) (f : ℕ → ℕ) (hf : Primrec f) :
    hasSim x (fun n => Part.some (f n)) := by
  refine ⟨fun _ n => some (f n), Primrec.option_some.comp (hf.comp Primrec.snd), ?_, ?_⟩
  · intro t _ i v he; simpa using he.symm
  · intro ts _ i v hv; simp_all

def seqOp (a b : Op) : Op := fun t i => (b t i).bind (a t)

lemma compSim {x : RR} {f g : PP} (hf : hasSim x f) (hg : hasSim x g) :
    hasSim x (fun n => (g n).bind f) := by
  obtain ⟨a,pa,sa,ta⟩ := hf
  obtain ⟨b,pb,sb,tb⟩ := hg
  have h : Primrec₂ (seqOp a b) :=
    Primrec.option_bind (f := fun z : Tape × ℕ => b z.1 z.2)
      (g := fun z i => a z.1 i) pb (pa.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine ⟨_, h, ?_, ?_⟩
  · intro t ht i v hv
    obtain ⟨j,hj,hv'⟩ := Option.mem_bind_iff.mp (show v ∈ (b t i).bind (a t) from hv)
    exact Part.mem_bind_iff.mpr ⟨_,sb _ ht _ _ hj, sa _ ht _ _ hv'⟩
  · intro ts ht i v hv
    obtain ⟨j,hj,hv'⟩ := Part.mem_bind_iff.mp hv
    filter_upwards [tb ts ht i j hj,ta ts ht j v hv'] with k he hr
    simp [seqOp,he,hr]

lemma pairSim {x : RR} {f g : PP} (hf : hasSim x f) (hg : hasSim x g) :
    hasSim x (fun i => Nat.pair <$> f i <*> g i) := by
  obtain ⟨a,pa,sa,ta⟩ := hf
  obtain ⟨b,pb,sb,tb⟩ := hg
  let op := fun t i => (a t i).bind fun u => (b t i).map (Nat.pair u)
  have h : Primrec₂ op := by
    refine Primrec.option_bind (f := fun z : Tape × ℕ => a z.1 z.2)
      (g := fun z u => (b z.1 z.2).map (Nat.pair u)) pa ?_
    refine Primrec.option_map (f := fun z : (Tape × ℕ) × ℕ => b z.1.1 z.1.2)
      (g := fun z v => Nat.pair z.2 v) (Primrec.comp pb Primrec.fst) ?_
    exact pP.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine ⟨_,h, ?_, ?_⟩
  · intro t ht i v hv
    obtain ⟨u,hu,hv'⟩ := Option.mem_bind_iff.mp (show v ∈ (a t i).bind
      (fun u => (b t i).map (Nat.pair u)) from hv)
    have hv'' : ∃ w, b t i = some w ∧ Nat.pair u w = v := by
      cases hh : b t i <;> simp_all [Option.mem_def]
    obtain ⟨w,hw,rfl⟩ := hv''
    simp only [seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
      Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨_, ⟨_,sa _ ht _ _ hu, rfl⟩, _,sb _ ht _ _ hw,rfl⟩
  · intro ts ht i v hv
    simp only [seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
      Part.mem_bind_iff, Part.mem_map_iff] at hv
    obtain ⟨_,⟨u,hu,rfl⟩,w,hw,rfl⟩ := hv
    filter_upwards [ta _ ht i u hu,tb _ ht i w hw] with k he hr
    simp [op,he,hr]

def recOp (a b : Op) (t : Tape) (i : ℕ) (n : ℕ) : Option ℕ :=
  Nat.rec (a t i) (fun m ih => ih.bind fun v => b t (Nat.pair i (Nat.pair m v))) n

def recPP (f g : PP) (i : ℕ) (n : ℕ) : Part ℕ :=
  Nat.rec (f i) (fun m ih => ih.bind fun v => g (Nat.pair i (Nat.pair m v))) n

lemma precSim {x : RR} {f g : PP} (hf : hasSim x f) (hg : hasSim x g) :
    hasSim x (fun i => recPP f g i.unpair.1 i.unpair.2) := by
  obtain ⟨a,pa,sa,ta⟩ := hf
  obtain ⟨b,pb,sb,tb⟩ := hg
  let step := fun (z : Tape × ℕ) (r : ℕ × Option ℕ) =>
    r.2.bind fun v => b z.1 (Nat.pair z.2 (Nat.pair r.1 v))
  have ps : Primrec₂ step := by
    refine Primrec.option_bind
      (f := fun z : (Tape × ℕ) × ℕ × Option ℕ => z.2.2)
      (g := fun z v => b z.1.1 (Nat.pair z.1.2 (Nat.pair z.2.1 v)))
      (Primrec.snd.comp Primrec.snd) ?_
    exact pb.comp ((Primrec.fst.comp Primrec.fst).comp Primrec.fst)
      (pP.comp ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
        (pP.comp ((Primrec.fst.comp Primrec.snd).comp Primrec.fst) Primrec.snd))
  have pr : Primrec₂ (fun z : Tape × ℕ => recOp a b z.1 z.2) :=
    Primrec.nat_rec (f := fun z : Tape × ℕ => a z.1 z.2) (g := step) pa ps
  have p : Primrec₂ (fun t (i : ℕ) => recOp a b t i.unpair.1 i.unpair.2) :=
    pr.comp (Primrec.fst.pair (pL.comp Primrec.snd)) (pR.comp Primrec.snd)
  refine ⟨_,p,?_,?_⟩
  · intro t ht i
    dsimp only
    generalize i.unpair.1 = u
    generalize i.unpair.2 = n
    induction n with
    | zero => exact sa t ht u
    | succ n ih =>
      intro v hv
      change v ∈ (recPP f g u n).bind (fun w => g (Nat.pair u (Nat.pair n w)))
      change (recOp a b t u n).bind (fun w => b t (Nat.pair u (Nat.pair n w))) = some v at hv
      obtain ⟨w,hw,hh⟩ := Option.mem_bind_iff.mp hv
      exact Part.mem_bind_iff.mpr ⟨w,ih w hw,sb t ht _ _ hh⟩
  · intro ts ht i
    dsimp only
    generalize i.unpair.1 = u
    generalize i.unpair.2 = n
    induction n with
    | zero => exact ta ts ht u
    | succ n ih =>
      intro v hv
      change v ∈ (recPP f g u n).bind (fun w => g (Nat.pair u (Nat.pair n w))) at hv
      obtain ⟨w,hw,hh⟩ := Part.mem_bind_iff.mp hv
      filter_upwards [ih w hw,tb ts ht _ v hh] with k hk hvk
      change (recOp a b (ts k) u n).bind (fun r => b (ts k) (Nat.pair u (Nat.pair n r))) = some v
      rw [hk]; exact hvk

def scanD (p : ℕ → Option ℕ) (n : ℕ) : Option ℕ :=
  Nat.rec (some 0) (fun j ih => ih.bind fun i =>
    if i = j then (p i).map (fun v => if v = 0 then i else i+1) else some i) n

lemma scan_spec (p : ℕ → Option ℕ) (n i : ℕ) :
    scanD p n = some i ↔ i ≤ n ∧
      (i < n → p i = some 0) ∧ ∀ j < i, ∃ v, p j = some v ∧ v ≠ 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp [scanD]
  | succ n ih =>
    change ((scanD p n).bind fun j => if j = n then
      (p j).map (fun v => if v = 0 then j else j+1) else some j) = some i ↔ _
    constructor
    · intro he
      obtain ⟨j,hj,h⟩ := Option.mem_bind_iff.mp he
      obtain ⟨hj1,hj2,hj3⟩ := (ih j).mp hj
      simp only [Option.mem_def] at h
      split at h
      · subst j
        cases hp : p n with
        | none => simp [hp] at h
        | some v =>
          by_cases hv : v = 0
          · simp [hp,hv] at h
            subst i
            exact ⟨by omega,fun _ => hv ▸ hp,hj3⟩
          · simp [hp,hv] at h
            subst i
            refine ⟨le_rfl,by omega,?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h'|h'
            · exact hj3 _ h'
            · subst j; exact ⟨v,hp,hv⟩
      · simp at h
        subst i
        exact ⟨by omega,fun _ => hj2 (by omega),hj3⟩
    · rintro ⟨hi,h0,hall⟩
      by_cases h : i < n
      · rw [(ih i).mpr ⟨h.le,fun _ => h0 (by omega),hall⟩]; simp [h.ne]
      · by_cases h' : i = n
        · subst i
          rw [(ih n).mpr ⟨le_rfl,by omega,hall⟩]
          simp [h0 (by omega)]
        · have h1 : i = n + 1 := by omega
          subst i
          obtain ⟨v,hv,hv'⟩ := hall n (by omega)
          rw [(ih n).mpr ⟨le_rfl,by omega,fun j hj => hall j (by omega)⟩]
          simp [hv,hv']

def seekD (a : Op) (t : Tape) (i : ℕ) :=
  (scanD (fun j => a t (Nat.pair i j)) t.length).bind fun v =>
    if v < t.length then some v else none

lemma seek_prim (a : Op) (pa : Primrec₂ a) : Primrec₂ (seekD a) := by
  let g := fun (z : Tape × ℕ) (t : ℕ × Option ℕ) => t.2.bind fun i =>
    if i = t.1 then (a z.1 (Nat.pair z.2 i)).map (fun v => if v = 0 then i else i+1) else some i
  have pg : Primrec₂ g := by
    refine Primrec.option_bind (f := fun z : (Tape × ℕ) × ℕ × Option ℕ => z.2.2)
      (g := fun z i => if i = z.2.1 then (a z.1.1 (Nat.pair z.1.2 i)).map
        (fun v => if v = 0 then i else i+1) else some i) (Primrec.snd.comp Primrec.snd) ?_
    refine Primrec.ite (Primrec.eq.comp Primrec.snd ((Primrec.fst.comp Primrec.snd).comp Primrec.fst))
      ?_ (Primrec.option_some.comp Primrec.snd)
    refine Primrec.option_map
      (f := fun z : ((Tape × ℕ) × ℕ × Option ℕ) × ℕ => a z.1.1.1 (Nat.pair z.1.1.2 z.2))
      (g := fun z v => if v = 0 then z.2 else z.2+1)
      (pa.comp ((Primrec.fst.comp Primrec.fst).comp Primrec.fst)
        (pP.comp ((Primrec.snd.comp Primrec.fst).comp Primrec.fst) Primrec.snd)) ?_
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  have ps := Primrec.nat_rec (Primrec.const (some 0)) pg
  refine Primrec.option_bind
    (f := fun z : Tape × ℕ => scanD (fun j => a z.1 (Nat.pair z.2 j)) z.1.length)
    (g := fun z v => if v < z.1.length then some v else none)
    (ps.comp Primrec.id (Primrec.list_length.comp Primrec.fst)) ?_
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd
    (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) (Primrec.option_some.comp Primrec.snd)
    (Primrec.const none)

lemma seekSim {x : RR} {f : PP} (hf : hasSim x f) :
    hasSim x (fun i => Nat.rfind (fun j => (fun n => decide (n = 0)) <$> f (Nat.pair i j))) := by
  obtain ⟨a,pa,sa,ta⟩ := hf
  refine ⟨_,seek_prim a pa,?_,?_⟩
  · intro t ht i v h
    unfold seekD at h
    obtain ⟨w,hw,hh⟩ := Option.mem_bind_iff.mp h
    simp only [Option.mem_def] at hh
    split at hh
    case isFalse => cases hh
    case isTrue hw' =>
      simp at hh
      subst v
      obtain ⟨_,hz,hp⟩ := (scan_spec _ _ _).mp hw
      refine Nat.mem_rfind.mpr ⟨?_,?_⟩
      · simp only [Part.map_eq_map, Part.mem_map_iff]; exact ⟨0,sa t ht _ _ (hz hw'),rfl⟩
      · intro j hj
        obtain ⟨z,hz',hn⟩ := hp j hj
        simp only [Part.map_eq_map, Part.mem_map_iff]; exact ⟨z,sa t ht _ _ hz',by simp [hn]⟩
  · intro ts ht i v hv
    obtain ⟨hh,hg⟩ := Nat.mem_rfind.mp hv
    simp only [Part.map_eq_map,Part.mem_map_iff] at hh hg
    obtain ⟨u,hu,he⟩ := hh
    simp at he
    subst u
    have pp : ∀ᶠ k in atTop, ∀ j ∈ Set.Iio v, ∃ z, a (ts k) (Nat.pair i j) = some z ∧ z ≠ 0 := by
      refine (Filter.eventually_all_finite (Set.finite_Iio v)).mpr ?_
      intro j hj
      obtain ⟨z,hz,hne⟩ := hg hj
      filter_upwards [ta ts ht _ _ hz] with k hk
      exact ⟨z,hk,by simpa using hne⟩
    filter_upwards [pp, ta ts ht _ _ hu,ht.2 v] with k hk hk' hl
    have hl' : v < (ts k).length := by
      by_contra! h
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h] at hl
    have ha := (scan_spec (fun j => a (ts k) (Nat.pair i j)) (ts k).length v).mpr
      ⟨hl'.le, fun _ => hk',hk⟩
    simp [seekD,ha,hl']

lemma sim_lemma (x : RR) {f : PP} (h : Nat.RecursiveIn {(x : PP)} f) : hasSim x f := by
  induction h with
  | oracle f hf =>
    obtain rfl := Set.mem_singleton_iff.mp hf
    refine ⟨fun t i => t.getD i none, Primrec.list_getD none,?_,?_⟩
    · intro t ht i v hv
      exact (ht i v hv).symm ▸ Part.mem_some _
    · intro ts ht i v hv
      simp [PFun.coe_val] at hv
      subst v
      exact ht.2 i
  | zero => exact easySim x _ (Primrec.const 0)
  | succ => exact easySim x _ Primrec.succ
  | left => exact easySim x _ pL
  | right => exact easySim x _ pR
  | pair _ _ hf hg => exact pairSim hf hg
  | comp _ _ hf hg => exact compSim hf hg
  | prec _ _ hf hg => exact precSim hf hg
  | rfind _ hf => exact seekSim hf

open Encodable

def accD {α : Type} [Primcodable α] (t : Degree) (g : ℕ → α) :=
  deg (fun i => encode (g i)) ≤ t

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {t : Degree}

lemma accD.pair {g : ℕ → α} {f : ℕ → β} (hg : accD t g) (hf : accD t f) :
    accD t (fun i => (g i,f i)) := pairD hg hf

lemma acc_const (x : α) : accD t (fun _ => x) := by
  rw [accD,← deg_rep t,rel]
  exact (Nat.Primrec.const (encode x)).recursiveIn

lemma acc_idx : accD t (id : ℕ → ℕ) := by
  rw [accD,← deg_rep t,rel]
  exact Nat.Primrec.id.recursiveIn

def unpackD (d : α) (i : ℕ) := (decode i).getD d

lemma unpack_prim (d : α) : Primrec (unpackD d) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const d)

@[simp] lemma unpack_enc (d a : α) : unpackD d (encode a) = a := by simp [unpackD]

lemma accD.comp {g : ℕ → α} {f : α → β} (hg : accD t g) (hf : Primrec f) :
    accD t (fun i => f (g i)) := by
  have hp := (Primrec.encode.comp (hf.comp (unpack_prim (g 0))))
  simpa [accD] using applyD t (x := fun i => encode (g i)) hg (Primrec.nat_iff.mp hp)

lemma accD.comp₂ {g : ℕ → α} {k : ℕ → β} {f : α → β → γ} (hg : accD t g)
    (hk : accD t k) (hf : Primrec₂ f) : accD t (fun i => f (g i) (k i)) :=
  (hg.pair hk).comp hf

lemma accD.pre {g : ℕ → α} {u : RR} (hg : accD t g) (hu : deg u ≤ t) :
    accD t (fun i => g (u i)) := by
  rw [accD,← deg_rep t, rel] at hg ⊢
  rw [← deg_rep t, rel] at hu
  have h : (fun n => (u : PP) n >>= ((fun i => encode (g i)) : PP)) =
      ((fun i => encode (g (u i))) : PP) := by
    funext i
    change (Part.some (u i)).bind _ = _
    rw [Part.bind_some]
  exact (congrArg (Nat.RecursiveIn {(rep t : PP)}) h).mp (hg.comp hu)

lemma rec_acc {f : ℕ → α} {g : ℕ → ℕ → α → α} (hf : accD t f)
    (hg : ∀ (i j : RR) (z : ℕ → α), accD t i → accD t j → accD t z →
      accD t (fun n => g (i n) (j n) (z n))) :
    accD t (fun n : ℕ => Nat.rec (motive := fun _ => α) (f n.unpair.1) (g n.unpair.1) n.unpair.2) := by
  let h := fun n : ℕ => g n.unpair.1 n.unpair.2.unpair.1 (unpackD (f 0) n.unpair.2.unpair.2)
  have hh : accD t h :=
    hg _ _ _ (acc_idx.comp pL) (acc_idx.comp (pL.comp pR))
      (acc_idx.comp ((unpack_prim (f 0)).comp (pR.comp pR)))
  rw [accD,← deg_rep t, rel] at hf hh ⊢
  have he (a n : ℕ) : recPP ((fun i => encode (f i)) : PP)
      ((fun i => encode (h i)) : PP) a n = Part.some (encode (Nat.rec (motive := fun _ => α) (f a) (g a) n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (recPP ((fun i => encode (f i)) : PP) ((fun i => encode (h i)) : PP) a n).bind
        (fun j => Part.some (encode (h (Nat.pair a (Nat.pair n j))))) = _
      rw [ih, Part.bind_some]
      simp [h]
  have H := hf.prec hh
  refine (congrArg (Nat.RecursiveIn {(rep t : PP)}) ?_).mp H
  funext n
  simp only [PFun.coe_val]
  cases e : n.unpair with
  | mk a b => exact he a b

abbrev CodeD := {A : Op // Primrec₂ A}

lemma op_count : Countable CodeD := by
  let F := fun (A : CodeD) (n : ℕ) =>
    encode (A.val (unpackD (([],0) : Tape × ℕ) n).1 (unpackD (([],0) : Tape × ℕ) n).2)
  have h (A : CodeD) : ∃ c : Nat.Partrec.Code, c.eval = (F A : PP) := by
    have p : Primrec (F A) := Primrec.encode.comp (Primrec.comp A.property
      (unpack_prim (([],0) : Tape × ℕ)))
    exact Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp p.to_comp)
  choose C hC using h
  refine Function.Injective.countable (f := C) ?_
  intro a b he
  have heq := (hC a).symm.trans ((congrArg Nat.Partrec.Code.eval he).trans (hC b))
  apply Subtype.ext
  funext t i
  have hh := congrFun heq (encode (t,i))
  simp only [PFun.coe_val, F, unpack_enc] at hh
  simpa using hh

def tabD (s : ℕ) (f : ℕ → Option ℕ) := (List.range s).map f

lemma tab_lt {s i : ℕ} (f : ℕ → Option ℕ) (hi : i < s) : (tabD s f).getD i none = f i := by
  simp only [tabD, List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
  rfl

lemma tab_ge {s i : ℕ} (f : ℕ → Option ℕ) (hi : s ≤ i) : (tabD s f).getD i none = none := by
  simp [tabD, List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (List.range s).length ≤ i by simpa)]

def initD (x : RR) (s : ℕ) := tabD s (fun i => some (x i))

lemma init_follows (x : RR) : follows (initD x) x := by
  refine ⟨?_,fun i => (eventually_gt_atTop i).mono fun k hk => tab_lt _ hk⟩
  intro k i v hv
  by_cases h : i < k
  · rw [initD,tab_lt _ h] at hv
    exact (Option.some.inj hv).symm
  · rw [initD,tab_ge _ (le_of_not_gt h)] at hv; cases hv

lemma init_acc {x : RR} (hx : deg x ≤ t) : accD t (initD x) := by
  let g := fun (_ j : ℕ) (l : Tape) => l ++ [some (x j)]
  have hr := rec_acc (g := g) (t := t) (acc_const ([] : Tape)) (by
    intro i j z _ hj hz
    have hv := (show accD t x from hx).pre hj
    exact hz.comp₂ ((hv.comp Primrec.option_some).comp₂ (acc_const []) Primrec.list_cons)
      Primrec.list_append)
  have he (n : ℕ) : Nat.rec (motive := fun _ => Tape) [] (g 0) n = initD x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change g 0 n (Nat.rec _ _ n) = _
      rw [ih]
      simp [g,initD,tabD,List.range_succ]
  have hh := hr.pre (u := fun n => Nat.pair 0 n) (acc_idx.comp (pP.comp (Primrec.const 0) Primrec.id))
  simpa only [Nat.unpair_pair,he] using hh

lemma choose_acc {a : ℕ → Option ℕ} {x : RR} (ha : accD t a)
    (he : ∀ i, ∃ s, a (Nat.pair i s) = some (x i))
    (hs : ∀ i s v, a (Nat.pair i s) = some v → v = x i) : deg x ≤ t := by
  classical
  let b := fun n => bif (a n).isSome then 0 else 1
  have hb : accD t b := ha.comp (Primrec.cond Primrec.option_isSome
    (Primrec.const 0) (Primrec.const 1))
  let k := fun i => Nat.find (he i)
  have hk : deg k ≤ t := by
    rw [accD,← deg_rep t,rel] at hb
    rw [← deg_rep t,rel]
    refine (congrArg (Nat.RecursiveIn {(rep t : PP)}) ?_).mp hb.rfind
    funext i
    change _ = Part.some (k i)
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    constructor
    · have e : a (Nat.pair i (k i)) = some (x i) := Nat.find_spec (he i)
      simp [b, e, PFun.coe_val]
    · intro m hm
      have e : a (Nat.pair i m) = none := by
        cases h : a (Nat.pair i m) with
        | none => rfl
        | some v =>
          have hv := hs i m v h
          subst v
          exact (Nat.find_min (he i) hm h).elim
      simp [b, e, PFun.coe_val]
  have hr := ha.pre (u := fun i => Nat.pair i (k i)) (pairD (x := id) acc_idx hk)
  have ha' := hr.comp (Primrec.option_getD.comp Primrec.id (Primrec.const 0))
  have hh (i) : a (Nat.pair i (k i)) = some (x i) := Nat.find_spec (he i)
  simp only [hh] at ha'
  exact ha'

lemma from_sim {A : Op} {x r : RR} (pa : Primrec₂ A) (h : simD A x (r : PP)) :
    deg r ≤ deg x := by
  have ha := (init_acc (x := x) le_rfl).pre (u := fun n => n.unpair.2) (acc_idx.comp pR)
  refine choose_acc (ha.comp₂ (acc_idx.comp pL) pa) ?_ ?_
  · intro i
    obtain ⟨s,hs⟩ := (h.2 _ (init_follows x) i (r i) (by simp [PFun.coe_val])).exists
    exact ⟨s,by simpa only [id_eq,Nat.unpair_pair]⟩
  · intro i s v hv
    simp only [id_eq,Nat.unpair_pair] at hv
    simpa [PFun.coe_val] using h.1 _ ((init_follows x).1 s) i v hv

-- A countable test for convergence on all approximating sequences.
def readyD (A : Op) (i v : ℕ) (x : RR) :=
  (∀ t : Tape, valid t x → ∀ w : ℕ, A t i = some w → w = v) ∧
  ∃ n : ℕ, ∀ t : Tape, valid t x → (∀ j < n, t.getD j none = some (x j)) → A t i = some v

lemma ready_iff (A : Op) (x r : RR) :
    simD A x (r : PP) ↔ ∀ i, readyD A i (r i) x := by
  constructor
  · intro h i
    refine ⟨fun t ht w hw => by simpa [PFun.coe_val] using h.1 t ht i w hw, ?_⟩
    by_contra! hn
    choose ts hv hf he using hn
    have ht : follows ts x := by
      refine ⟨hv,fun j => ?_⟩
      filter_upwards [eventually_gt_atTop j] with k hk
      exact hf k j hk
    obtain ⟨k,hk⟩ := (h.2 _ ht i (r i) (by simp [PFun.coe_val])).exists
    exact he k hk
  · intro h
    refine ⟨?_,?_⟩
    · intro t ht i v hv
      simpa [PFun.coe_val] using (h i).1 _ ht v hv
    · intro ts ht i v hv
      simp [PFun.coe_val] at hv
      subst v
      obtain ⟨n,hn⟩ := (h i).2
      have ev : ∀ᶠ k in atTop, ∀ j ∈ Set.Iio n, (ts k).getD j none = some (x j) :=
        (eventually_all_finite (Set.finite_Iio n)).mpr fun j _ => ht.2 j
      filter_upwards [ev] with k hk
      exact hn _ (ht.1 k) hk

lemma ready_unique {A : Op} {x : RR} {i v w : ℕ}
    (hv : readyD A i v x) (hw : readyD A i w x) : v = w := by
  obtain ⟨n,hn⟩ := hv.2
  have hh := (init_follows x).1 n
  exact hw.1 _ hh v (hn _ hh (fun _ hj => tab_lt _ hj))

lemma valid_meas (s : Tape) : MeasurableSet {x : RR | valid s x} := by
  unfold valid
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun v => (MeasurableSet.const _).imp
    (measurableSet_eq_fun measurable_const (measurable_pi_apply i))

lemma ready_meas (A : Op) (i v : ℕ) : MeasurableSet {x | readyD A i v x} := by
  unfold readyD
  rw [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun s => (valid_meas s).imp (MeasurableSet.const _)
  refine MeasurableSet.iUnion fun n : ℕ => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun s => (valid_meas s).imp (MeasurableSet.imp ?_ (MeasurableSet.const _))
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => (MeasurableSet.const _).imp ?_
  cases hs : s.getD j none with
  | none => simp
  | some v =>
    simp only [Option.some.injEq]
    exact measurableSet_eq_fun measurable_const (measurable_pi_apply j)

lemma enum_op {A : Op} : ∃ (m : RR × RR → RR) (o : Set (RR × RR)),
    (Measurable m ∧ MeasurableSet o) ∧
    ∀ x y r, (x,y) ∈ o ∧ m (x,y) = r ↔ simD A (both x y) (r : PP) := by
  have hp (i) := recoverNat (p := fun x v => readyD A i v x) (ready_meas A i)
  choose f hf he using hp
  let c := fun p : RR × RR => both p.1 p.2
  have hc : Measurable c := by
    refine measurable_pi_lambda _ fun j => ?_
    have h : Measurable (fun z : RR × RR => (z.1 j,z.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_of_countable (f := Function.uncurry Nat.pair)).comp h
  let m := fun z i => f i (c z)
  let o := {z | ∀ i, ∃ v, readyD A i v (c z)}
  refine ⟨m,o,⟨measurable_pi_lambda _ (fun i => (hf i).comp hc),?_⟩,?_⟩
  · unfold o
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun v => (ready_meas A i v).preimage hc
  · intro x y r
    have hv (i v) (h : readyD A i v (c (x,y))) : m (x,y) i = v :=
      he i _ v fun w => ⟨fun hh => hh ▸ h,ready_unique h⟩
    rw [ready_iff]
    constructor
    · rintro ⟨h,rfl⟩ i
      obtain ⟨v,ha⟩ := h i
      rw [hv i v ha]
      exact ha
    · intro h
      exact ⟨fun i => ⟨_,h i⟩,funext fun i => hv i _ (h i)⟩

lemma deg_both (x y : RR) : deg (both x y) = joinD (deg x) (deg y) := by
  refine le_antisymm (pairD (left_le _ _) (right_le _ _)) ?_
  exact join_le_iff.mpr (both_le_iff.mp le_rfl)

lemma machines_exist :
    ∃ (M : Machine) (O : OkSet) (A : ℕ → CodeD),
    (∀ n, Measurable (M n) ∧ MeasurableSet (O n)) ∧ enumerateD M O ∧
    ∀ n x y r, (x,y) ∈ O n ∧ M n (x,y) = r ↔ simD (A n).val (both x y) (r : PP) := by
  let : Countable CodeD := op_count
  let : Nonempty CodeD := ⟨⟨fun _ _ => none, Primrec.const none⟩⟩
  obtain ⟨A,hA⟩ := exists_surjective_nat CodeD
  choose M O h using (fun n => enum_op (A := (A n).val))
  refine ⟨M,O,A,fun n => (h n).1, ?_,fun n => (h n).2⟩
  intro x y r
  rw [← deg_both]
  constructor
  · intro hr
    obtain ⟨B,hB,hb⟩ := sim_lemma _ (rel.mp hr)
    obtain ⟨n,hn⟩ := hA ⟨B,hB⟩
    refine ⟨n,((h n).2 x y r).mpr ?_⟩
    rw [hn]
    exact hb
  · rintro ⟨n,hn⟩
    exact from_sim (A n).property (((h n).2 x y r).mp hn)

def mkOptD (a b : Option ℕ) := a.bind fun i => b.map (Nat.pair i)

lemma mkOpt_prim : Primrec₂ mkOptD := by
  refine Primrec.option_bind (f := fun z : Option ℕ × Option ℕ => z.1)
    (g := fun z i => z.2.map (Nat.pair i)) Primrec.fst ?_
  refine Primrec.option_map (f := fun z : (Option ℕ × Option ℕ) × ℕ => z.1.2)
    (g := fun z j => Nat.pair z.2 j) (Primrec.snd.comp Primrec.fst) ?_
  exact pP.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

def mixD (t u : Tape) := tabD u.length fun i => mkOptD (t.getD i none) (u.getD i none)
def runD (A : Op) (t u : Tape) := tabD u.length (A (mixD t u))

lemma mix_prim : Primrec₂ mixD := by
  refine Primrec.list_map (f := fun z : Tape × Tape => List.range z.2.length)
    (g := fun z i => mkOptD (z.1.getD i none) (z.2.getD i none))
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) ?_
  exact mkOpt_prim.comp ((Primrec.list_getD none).comp
    (Primrec.fst.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma run_prim {A : Op} (hp : Primrec₂ A) : Primrec₂ (runD A) := by
  exact Primrec.list_map (f := fun z : Tape × Tape => List.range z.2.length)
    (g := fun z i => A (mixD z.1 z.2) i)
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    (hp.comp (Primrec.comp mix_prim Primrec.fst) Primrec.snd)

lemma mix_follows {x : RR} {ts : ℕ → Tape} (ht : follows ts x) (y : RR) :
    follows (fun s => mixD (ts s) (initD y s)) (both x y) := by
  have hl (s : ℕ) : (initD y s).length = s := by simp [initD,tabD]
  refine ⟨?_,?_⟩
  · intro s i v hv
    simp only [mixD,hl] at hv
    by_cases h : i < s
    · rw [tab_lt _ h] at hv
      have he : (initD y s).getD i none = some (y i) := tab_lt _ h
      cases hh : (ts s).getD i none with
      | none => rw [hh] at hv; cases hv
      | some j =>
        obtain rfl := ht.1 s i j hh
        rw [hh,he] at hv
        exact (Option.some.inj hv).symm
    · rw [tab_ge _ (le_of_not_gt h)] at hv; cases hv
  · intro i
    filter_upwards [eventually_gt_atTop i,ht.2 i,(init_follows y).2 i] with s hs he he'
    simp only [mixD,hl,tab_lt _ hs,he,he']
    rfl

lemma run_follows {x r : RR} {ts : ℕ → Tape} (ht : follows ts x) (y : RR)
    {A : Op} (h : simD A (both x y) (r : PP)) :
    follows (fun s => runD A (ts s) (initD y s)) r := by
  have hh := mix_follows ht y
  have hl (s : ℕ) : (initD y s).length = s := by simp [initD,tabD]
  refine ⟨?_,?_⟩
  · intro s i v hv
    simp only [runD,hl] at hv
    by_cases hi : i < s
    · rw [tab_lt _ hi] at hv
      simpa [PFun.coe_val] using h.1 _ (hh.1 s) i v hv
    · rw [tab_ge _ (le_of_not_gt hi)] at hv; cases hv
  · intro i
    filter_upwards [eventually_gt_atTop i,h.2 _ hh i (r i) (by simp [PFun.coe_val])] with s hs he
    simp only [runD,hl,tab_lt _ hs]
    exact he

def operates (d : Degree) (g : ℕ → Tape → Tape) :=
  ∀ (i : RR) (z : ℕ → Tape), accD d i → accD d z → accD d (fun n => g (i n) (z n))

lemma iter_rec {m : RR} {f : ℕ → Tape} {g : ℕ → Tape → Tape}
    (hm : accD t m) (hf : accD t f) (hg : operates t g) :
    accD t (fun n => (g n)^[m n] (f n)) := by
  have hr := rec_acc (g := fun a _ z => g a z) hf (fun i _ z hi _ hz => hg i z hi hz)
  have he (i k : ℕ) : Nat.rec (motive := fun _ => Tape) (f i)
      (fun _ z => g i z) k = (g i)^[k] (f i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg (g i) ih
  have hh := hr.pre (u := fun n => Nat.pair n (m n)) (acc_idx.comp₂ hm pP)
  simpa only [Nat.unpair_pair,he] using hh

lemma read_acc {g : ℕ → Fin 4 → Tape → Tape} {ts : ℕ → Tape}
    (hg : ∀ i, operates t (fun n => g n.unpair.2 i)) (ht : accD t ts) :
    accD t (fun n : ℕ => readD (g n.unpair.2) n.unpair.1 (ts n.unpair.2)) := by
  have it (i j : Fin 4) (z : ℕ → Tape) (hz : accD t z) :
      accD t (fun n : ℕ => (g n.unpair.2 i ∘ g n.unpair.2 j)^[n.unpair.1] (z n)) :=
    iter_rec (m := fun n : ℕ => n.unpair.1) (g := fun n => g n.unpair.2 i ∘ g n.unpair.2 j)
      (acc_idx.comp pL) hz (fun u w hu hw => hg i u _ hu (hg j u w hu hw))
  have step (z : ℕ → Tape) (hz : accD t z) :
      accD t (fun n : ℕ => roundD (g n.unpair.2) n.unpair.1 (z n)) :=
    it 0 1 _ (hg 3 id _ acc_idx (it 1 0 _ (hg 2 id z acc_idx hz)))
  exact step _ (step _ (ht.pre (u := fun n => n.unpair.2) (acc_idx.comp pR)))

lemma read_follows {f : Fin 4 → RR → RR} {g : ℕ → Fin 4 → Tape → Tape}
    {S : Set RR} (hf : ∀ i, MapsTo (f i) S S)
    (hg : ∀ i, ∀ x ∈ S, ∀ ts, follows ts x → follows (fun s => g s i (ts s)) (f i x))
    (n : ℕ) (x : RR) (hx : x ∈ S) :
    follows (fun s => readD (g s) n (initD x s)) (readD f n x) := by
  have it (i j : Fin 4) (m : ℕ) (y : RR) (hy : y ∈ S) (ts) (h : follows ts y) :
      (f i ∘ f j)^[m] y ∈ S ∧
      follows (fun s => (g s i ∘ g s j)^[m] (ts s)) ((f i ∘ f j)^[m] y) := by
    induction m with
    | zero => exact ⟨hy,h⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply',Function.comp_apply]
      exact ⟨hf i (hf j ih.1),hg i _ (hf j ih.1) _ (hg j _ ih.1 _ ih.2)⟩
  have step (y : RR) (hy : y ∈ S) (ts) (h : follows ts y) :
      roundD f n y ∈ S ∧ follows (fun s => roundD (g s) n (ts s)) (roundD f n y) := by
    have a := it 1 0 n _ (hf 2 hy) _ (hg 2 _ hy _ h)
    exact it 0 1 n _ (hf 3 a.1) _ (hg 3 _ a.1 _ a.2)
  have b := step _ hx _ (init_follows x)
  exact (step _ b.1 _ b.2).2

lemma prove_programs : progD := by
  obtain ⟨M,O,A,hm,he,hs⟩ := machines_exist
  refine ⟨M,O,hm,he,?_⟩
  intro d x S f hx hd hf j
  choose n m a b p using fun i => (hf i).2
  let g := fun s i z => runD (A (m i)).val
    (runD (A (n i)).val z (initD (a i) s)) (initD (b i) s)
  have hg (i) : operates d (fun s => g s.unpair.2 i) := by
    intro u z hu hz
    have ha := (init_acc (p i).1).pre (u := fun k => (u k).unpair.2) (hu.comp pR)
    have hb := (init_acc (p i).2.1).pre (u := fun k => (u k).unpair.2) (hu.comp pR)
    exact (hz.comp₂ ha (run_prim (A (n i)).property)).comp₂ hb (run_prim (A (m i)).property)
  have hr := read_acc (g := g) hg (init_acc hd)
  have hfollow (k) := read_follows (g := g) (fun i => (hf i).1) (by
    intro i y hy ts ht
    obtain ⟨h,h'⟩ := (p i).2.2 y hy
    exact run_follows (run_follows ht (a i) ((hs (n i) _ _ _).mp ⟨h,rfl⟩)) (b i)
      ((hs (m i) _ _ _).mp h')) k x hx
  have hres : deg (fun k => readD f k x j) ≤ d := by
    refine choose_acc (hr.comp₂ (acc_const j) (Primrec.list_getD none)) ?_ ?_
    · intro k
      obtain ⟨s,hs'⟩ := ((hfollow k).2 j).exists
      exact ⟨s, by simpa only [Nat.unpair_pair] using hs'⟩
    · intro k s v hv
      simp only [Nat.unpair_pair] at hv
      exact (hfollow k).1 s _ _ hv
  exact ifD hres (y := fun _ => x j) (z := fun _ => 0) (w := fun _ => 1)
    (acc_const (x j)) (acc_const (0 : ℕ)) (acc_const (1 : ℕ))

end Simulation

section Dense
variable {X : Type} [TopologicalSpace X]

def compOn (Z : X → RR) (A : CodeD) (r : RR) :=
  {x : X | simD A.val (Z x) (r : PP)}

lemma approx_local {Z : X → RR} (hZ : Continuous Z) (x : X) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, initD (Z y) n = initD (Z x) n := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ Set.Iio n, Z y i = Z x i := by
    refine (eventually_all_finite (Set.finite_Iio n)).mpr fun i _ => ?_
    exact ((continuous_apply i).comp hZ).continuousAt
      ((isOpen_discrete {Z x i}).mem_nhds (mem_singleton _))
  filter_upwards [h] with y hy
  apply List.map_congr_left
  intro i hi
  rw [hy i (List.mem_range.mp hi)]

lemma dense_sound {Z : X → RR} (hZ : Continuous Z) {A : CodeD} {r : RR}
    {x : X} (hx : x ∈ closure (compOn Z A r)) (i n v : ℕ)
    (hv : A.val (initD (Z x) n) i = some v) : v = r i := by
  obtain ⟨y,he,hy⟩ := mem_closure_iff_nhds.mp hx _ (approx_local hZ x n)
  change initD (Z y) n = _ at he
  rw [← he] at hv
  simpa [PFun.coe_val] using hy.1 _ ((init_follows _).1 n) i v hv

lemma dense_avoid {Z : X → RR} {r : RR}
    (h : ∀ (A : CodeD) (x : X), closure (compOn Z A r) ∉ 𝓝 x) :
    ∀ᶠ x in residual X, ¬ deg r ≤ deg (Z x) := by
  let : Countable CodeD := op_count
  have h' : ∀ᶠ x in residual X, ∀ A, x ∈ (closure (compOn Z A r))ᶜ := by
    refine eventually_countable_forall.mpr fun A =>
      residual_of_dense_open isClosed_closure.isOpen_compl ?_
    change Dense (closure (compOn Z A r))ᶜ
    rw [← interior_eq_empty_iff_dense_compl,← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x,hx⟩
    exact h A x (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [h'] with x hx
  intro hr
  obtain ⟨A,hA,ha⟩ := sim_lemma _ (rel.mp hr)
  exact hx ⟨A,hA⟩ (subset_closure ha)

-- On each basic open set there is at most one real computed densely
-- by a given program. Diagonalize over the basis and all programs.
lemma generic_low [SecondCountableTopology X] {Z : X → RR} (hZ : Continuous Z) :
    ∃ r : RR, ∀ᶠ x in residual X, ¬ deg r ≤ deg (Z x) := by
  classical
  obtain ⟨B,bc,_,hb⟩ := TopologicalSpace.exists_countable_basis X
  let : Countable B := bc.to_subtype
  let : Countable CodeD := op_count
  obtain ⟨f,hf⟩ := exists_surjective_nat (Option (CodeD × B))
  let P := fun n r => ∃ (A : CodeD) (U : B), f n = some (A,U) ∧ U.val ⊆ closure (compOn Z A r)
  let r := fun n => if h : ∃ v : RR, P n v then h.choose n + 1 else 0
  refine ⟨r,dense_avoid fun A x hx => ?_⟩
  obtain ⟨U,hU,hu,hh⟩ := hb.mem_nhds_iff.mp hx
  obtain ⟨n,hn⟩ := hf (some (A,⟨U,hU⟩))
  have hp : ∃ v : RR, P n v := ⟨r,A,⟨U,hU⟩,hn,hh⟩
  obtain ⟨A',V,he,hv⟩ := hp.choose_spec
  rw [hn,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨y,hy,hc⟩ := mem_closure_iff_nhds.mp (hh hu) U ((hb.isOpen hU).mem_nhds hu)
  obtain ⟨k,hk⟩ := (hc.2 _ (init_follows _) n (r n) (by simp [PFun.coe_val])).exists
  have e := dense_sound hZ (hv hy) n k (r n) hk
  have hne : r n = hp.choose n + 1 := dif_pos hp
  omega

end Dense

noncomputable def chart : Lamp ≃* Equiv.Perm ℕ :=
  (@Denumerable.eqv Row (Denumerable.ofEncodableOfInfinite Row)).permCongrHom

def pCoords (p : Equiv.Perm ℕ) : RR × RR := (p.toFun,p.invFun)

lemma apply_contD {X : Type} [TopologicalSpace X] {f : X → RR} {g : X → ℕ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (((continuous_apply (g x)).comp hf).continuousAt).congr ?_
  filter_upwards [hg.continuousAt (isOpen_discrete {g x} |>.mem_nhds (mem_singleton _))]
    with y hy
  change g y = g x at hy
  simp [hy]

lemma pcoords_closed : IsClosed (Set.range pCoords) := by
  have h : range pCoords = {z : RR × RR | ∀ n, z.1 (z.2 n) = n ∧ z.2 (z.1 n) = n} := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩ i
      exact ⟨p.apply_symm_apply i,p.symm_apply_apply i⟩
    · intro a
      exact ⟨⟨z.1,z.2,fun n => (a n).2, fun n => (a n).1⟩,rfl⟩
  rw [h, Set.ofPred_forall]
  refine isClosed_iInter fun n => ?_
  have c : Continuous (fun z : RR × RR => z.1 (z.2 n)) := apply_contD continuous_fst ((continuous_apply n).comp continuous_snd)
  have d : Continuous (fun z : RR × RR => z.2 (z.1 n)) := apply_contD continuous_snd ((continuous_apply n).comp continuous_fst)
  exact (isClosed_eq c continuous_const).inter (isClosed_eq d continuous_const)

noncomputable def coordD (x : Lamp) := pCoords (chart x)
noncomputable abbrev tLamp := TopologicalSpace.induced coordD inferInstance

section Lamps
noncomputable local instance : TopologicalSpace Lamp := tLamp

lemma embedLamp : IsClosedEmbedding coordD := by
  refine ⟨⟨⟨rfl⟩,?_⟩,?_⟩
  · intro a b h
    apply chart.injective
    ext n
    exact congrFun (congrArg Prod.fst h) n
  · have he : range coordD = range pCoords := by
      ext y
      constructor
      · rintro ⟨p,rfl⟩; exact ⟨chart p,rfl⟩
      · rintro ⟨p,rfl⟩; exact ⟨chart.symm p,by simp [coordD]⟩
    rw [he]
    exact pcoords_closed

lemma polishLamp : PolishSpace Lamp := embedLamp.polishSpace

lemma caLamp : Continuous (fun x : Lamp => (chart x : ℕ → ℕ)) :=
  embedLamp.continuous.fst

lemma cbLamp : Continuous (fun x : Lamp => ((chart x)⁻¹ : Equiv.Perm ℕ).toFun) :=
  embedLamp.continuous.snd

lemma groupLamp : IsTopologicalGroup Lamp where
  continuous_mul := by
    rw [embedLamp.toIsEmbedding.toIsInducing.continuous_iff]
    apply Continuous.prodMk
    · refine continuous_pi fun i => ?_
      change Continuous (fun z : Lamp × Lamp => chart (z.1 * z.2) i)
      simp only [map_mul,Equiv.Perm.mul_apply]
      have f := caLamp.comp (continuous_fst (Y := Lamp))
      have g := caLamp.comp (continuous_snd (X := Lamp))
      exact apply_contD f ((continuous_apply i).comp g)
    · refine continuous_pi fun i => ?_
      change Continuous (fun z : Lamp × Lamp => (chart (z.1 * z.2))⁻¹ i)
      simp only [map_mul,mul_inv_rev,Equiv.Perm.mul_apply]
      have f := cbLamp.comp (continuous_fst (Y := Lamp))
      have g := cbLamp.comp (continuous_snd (X := Lamp))
      exact apply_contD g ((continuous_apply i).comp f)
  continuous_inv := by
    rw [embedLamp.toIsEmbedding.toIsInducing.continuous_iff]
    have he : coordD ∘ Inv.inv = fun p : Lamp => (coordD p).swap := by
      funext p
      simp only [Function.comp_apply,coordD,map_inv]
      rfl
    rw [he]
    exact cbLamp.prodMk caLamp

noncomputable def gridCode (x : Grid) : RR := fun n =>
  Nat.pair (chart (x n.unpair.1) n.unpair.2) ((chart (x n.unpair.1))⁻¹ n.unpair.2)

lemma grid_ct : Continuous gridCode := by
  refine continuous_pi fun n => ?_
  have ha := (continuous_apply n.unpair.2).comp (caLamp.comp (continuous_apply (A := fun _ : ℕ => Lamp) n.unpair.1))
  have hb := (continuous_apply n.unpair.2).comp (cbLamp.comp (continuous_apply (A := fun _ : ℕ => Lamp) n.unpair.1))
  exact (continuous_of_discreteTopology (f := Function.uncurry Nat.pair)).comp (ha.prodMk hb)

lemma grid_inj : Function.Injective gridCode := by
  intro x y h
  funext i
  apply chart.injective
  ext j
  simpa [gridCode] using congrArg (fun z => z.unpair.1) (congrFun h (Nat.pair i j))

lemma grid_converge {x : Grid} {f : ℕ → Grid}
    (h : ∀ n, ∀ᶠ k in atTop, gridCode (f k) n = gridCode x n) :
    Tendsto f atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  rw [embedLamp.toIsEmbedding.toIsInducing.tendsto_nhds_iff]
  apply Filter.Tendsto.prodMk_nhds
  · refine tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h (Nat.pair i j)] with k hk
    change chart (f k i) j = chart (x i) j
    simpa [gridCode] using congrArg (fun z => z.unpair.1) hk
  · refine tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h (Nat.pair i j)] with k hk
    change (chart (f k i))⁻¹ j = (chart (x i))⁻¹ j
    simpa [gridCode] using congrArg (fun z => z.unpair.2) hk

def mulCode (x y : RR) : RR := fun n => Nat.pair
  (y (Nat.pair n.unpair.1 (x n).unpair.1)).unpair.1
  (x (Nat.pair n.unpair.1 (y n).unpair.2)).unpair.2

lemma mulCode_acc {x y : RR} {d : Degree} (ha : accD d x)
    (hb : accD d y) : accD d (mulCode x y) := by
  have hf := hb.pre (u := fun n => Nat.pair n.unpair.1 (x n).unpair.1)
    ((acc_idx.comp pL).comp₂ (ha.comp pL) pP)
  have hg := ha.pre (u := fun n => Nat.pair n.unpair.1 (y n).unpair.2)
    ((acc_idx.comp pL).comp₂ (hb.comp pR) pP)
  exact (hf.comp pL).comp₂ (hg.comp pR) pP

lemma mulCode_eq (x y : Grid) : mulCode (gridCode x) (gridCode y) = gridCode (y*x) := by
  funext i
  simp only [mulCode, gridCode, Nat.unpair_pair, Pi.mul_apply,map_mul,mul_inv_rev,Equiv.Perm.mul_apply]

lemma grid_mul {x y : Grid} {d : Degree} (hx : deg (gridCode x) ≤ d)
    (hy : deg (gridCode y) ≤ d) : deg (gridCode (y*x)) ≤ d := by
  rw [← mulCode_eq]
  exact mulCode_acc (x := gridCode x) (y := gridCode y) hx hy

lemma grid_inv {y : Grid} {d : Degree} (hy : deg (gridCode y) ≤ d) :
    deg (gridCode y⁻¹) ≤ d := by
  have hb : accD d (gridCode y) := hy
  have h := (hb.comp pR).comp₂ (hb.comp pL) pP
  change accD d (gridCode y⁻¹)
  refine (congrArg (accD d) ?_).mp h
  funext i
  simp only [gridCode, Nat.unpair_pair, Pi.inv_apply,map_inv,inv_inv]

lemma grid_mul_ok (x y : Grid) :
    deg (gridCode (y * x)) ≤ joinD (deg (gridCode x)) (deg (gridCode y)) ∧
      deg (gridCode x) ≤ joinD (deg (gridCode (y * x))) (deg (gridCode y)) := by
  refine ⟨grid_mul (left_le _ _) (right_le _ _),?_⟩
  simpa only [inv_mul_cancel_left] using
    (grid_mul (x := y*x) (y := y⁻¹) (left_le _ _) (grid_inv (right_le _ _)))

-- Products of finitely many swaps form an effectively presented dense set.
abbrev Moves := List (ℕ × ℕ × ℕ)

def moveD (i : ℕ) (s : ℕ × ℕ × ℕ) : Equiv.Perm ℕ :=
  if i = s.1 then Equiv.swap s.2.1 s.2.2 else 1

def movesD (l : Moves) (i : ℕ) : Equiv.Perm ℕ := (l.map (moveD i)).prod

lemma reverseD (l : Moves) (i : ℕ) : movesD l.reverse i = (movesD l i)⁻¹ := by
  have h (s : ℕ × ℕ × ℕ) : (moveD i s)⁻¹ = moveD i s := by
    unfold moveD
    split
    · rfl
    · exact inv_one
  induction l with
  | nil => simp [movesD]
  | cons s l ih =>
    simp only [movesD,List.reverse_cons,List.map_append,List.prod_append,
      List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,mul_inv_rev,h]
    rw [show (l.reverse.map (moveD i)).prod = (movesD l i)⁻¹ from ih]
    rfl

lemma moves_fold (l : Moves) (i j : ℕ) :
    movesD l i j = l.foldr (fun s v => if i = s.1 then
      (if v = s.2.1 then s.2.2 else if v = s.2.2 then s.2.1 else v) else v) j := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change moveD i s (movesD l i j) = _
    rw [ih,List.foldr_cons,moveD]
    split
    · rw [Equiv.swap_apply_def]
    · rfl

noncomputable def denseGrid (l : Moves) : Grid := fun i => chart.symm (movesD l i)

lemma moves_prim : Primrec₂ (fun l : Moves => fun n : ℕ => movesD l n.unpair.1 n.unpair.2) := by
  let step := fun (z : Moves × ℕ) (w : (ℕ × ℕ × ℕ) × ℕ) =>
    if z.2.unpair.1 = w.1.1 then
      (if w.2 = w.1.2.1 then w.1.2.2 else if w.2 = w.1.2.2 then w.1.2.1 else w.2)
    else w.2
  have hp : Primrec₂ step := by
    have hw : Primrec (fun p : (Moves × ℕ) × (ℕ × ℕ × ℕ) × ℕ => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hv : Primrec (fun p : (Moves × ℕ) × (ℕ × ℕ × ℕ) × ℕ => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have a := Primrec.fst.comp (Primrec.snd.comp hw)
    have b := Primrec.snd.comp (Primrec.snd.comp hw)
    exact Primrec.ite (Primrec.eq.comp (pL.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp hw)) (Primrec.ite (Primrec.eq.comp hv a) b
        (Primrec.ite (Primrec.eq.comp hv b) a hv)) hv
  have h := Primrec.list_foldr (f := fun z : Moves × ℕ => z.1) (g := fun z => z.2.unpair.2)
    (h := step) Primrec.fst (pR.comp Primrec.snd) hp
  simp_rw [moves_fold]
  exact h

lemma denseGrid_prim : Primrec₂ (fun l => gridCode (denseGrid l)) := by
  have hh : (fun l => gridCode (denseGrid l)) =
      (fun l n => Nat.pair (movesD l n.unpair.1 n.unpair.2)
        (movesD l.reverse n.unpair.1 n.unpair.2)) := by
    funext l n
    simp [gridCode, denseGrid, reverseD]
  rw [hh]
  exact pP.comp moves_prim (moves_prim.comp (Primrec.list_reverse.comp Primrec.fst) Primrec.snd)

lemma agreeD (x : Grid) (s : Finset (ℕ × ℕ)) :
    ∃ l : Moves, ∀ z ∈ s, movesD l z.1 z.2 = chart (x z.1) z.2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert z s hz ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨(z.1,movesD l z.1 z.2,chart (x z.1) z.2) :: l,?_⟩
    intro w hw
    change moveD w.1 (z.1,movesD l z.1 z.2,chart (x z.1) z.2)
      (movesD l w.1 w.2) = _
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp [moveD]
    · by_cases h : w.1 = z.1
      · have hn : w.2 ≠ z.2 := by
          intro he
          exact hz (Prod.ext h he ▸ hw)
        have he := hl w hw
        rw [h] at he
        simp only [moveD,h,if_true]
        rw [Equiv.swap_apply_of_ne_of_ne ((movesD l z.1).injective.ne hn)
          (by rw [he]; exact (chart (x z.1)).injective.ne hn)]
        exact he
      · simpa [moveD,h] using hl w hw

lemma dense_sequence (x : Grid) :
    ∃ l : ℕ → Moves, Tendsto (fun n => denseGrid (l n)) atTop (𝓝 x) := by
  choose l hl using fun n => agreeD x ((Finset.range n) ×ˢ (Finset.range n))
  have happ (i j : ℕ) : ∀ᶠ k in atTop, movesD (l k) i j = chart (x i) j := by
    filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j] with k hi hj
    exact hl k (i,j) (by simp [hi,hj])
  refine ⟨l, grid_converge fun n => ?_⟩
  let i := n.unpair.1
  let j := n.unpair.2
  filter_upwards [happ i j,happ i ((chart (x i))⁻¹ j)] with k hf hg
  have he : (movesD (l k) i)⁻¹ j = (chart (x i))⁻¹ j := by
    apply (movesD (l k) i).injective
    rw [hg]
    exact ((movesD (l k) i).apply_symm_apply j).trans ((chart (x i)).apply_symm_apply j).symm
  simp only [gridCode,denseGrid,MulEquiv.apply_symm_apply]
  exact congrArg₂ Nat.pair hf he

lemma both_ct {X : Type} [TopologicalSpace X] {f g : X → RR}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => both (f z) (g z)) := by
  refine continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := Function.uncurry Nat.pair)).comp
    (((continuous_apply i).comp hf).prodMk ((continuous_apply i).comp hg))

lemma prefix_eq {x y : RR} {s : ℕ} (h : initD x s = initD y s) {i : ℕ} (hi : i < s) :
    x i = y i := by
  have e := congrArg (fun l : Tape => l.getD i none) h
  simp only [initD,tab_lt _ hi,Option.some.injEq] at e
  exact e

noncomputable def pairInput (a : Degree) (z : Grid × Grid) :=
  both (rep a) (both (gridCode z.1) (gridCode z.2))

lemma pair_ct (a : Degree) : Continuous (pairInput a) :=
  both_ct continuous_const (both_ct (grid_ct.comp continuous_fst) (grid_ct.comp continuous_snd))

lemma pair_base (a : Degree) (z : Grid × Grid) (U : Set (Grid × Grid)) (hu : U ∈ 𝓝 z) :
    ∃ n, ∀ y, initD (pairInput a y) n = initD (pairInput a z) n → y ∈ U := by
  by_contra! h
  choose y he hn using h
  have hv (i : ℕ) : ∀ᶠ k in atTop, pairInput a (y k) i = pairInput a z i := by
    filter_upwards [eventually_gt_atTop i] with k hk
    exact prefix_eq (he k) hk
  have ht : Tendsto y atTop (𝓝 z) := by
    apply Filter.Tendsto.prodMk_nhds
    · refine grid_converge fun i => ?_
      filter_upwards [hv i] with k hk
      simpa [pairInput,both] using congrArg (fun n => n.unpair.2.unpair.1) hk
    · refine grid_converge fun i => ?_
      filter_upwards [hv i] with k hk
      simpa [pairInput,both] using congrArg (fun n => n.unpair.2.unpair.2) hk
  obtain ⟨k,hk⟩ := (ht.eventually hu).exists
  exact hn k hk

lemma mix_initD (x y : RR) (s : ℕ) :
    mixD (initD x s) (initD y s) = initD (both x y) s := by
  have he : (initD y s).length = s := by simp [initD,tabD]
  rw [mixD,he]
  apply List.map_congr_left
  intro i hi
  have hx : (initD x s).getD i none = some (x i) := tab_lt _ (List.mem_range.mp hi)
  have hy : (initD y s).getD i none = some (y i) := tab_lt _ (List.mem_range.mp hi)
  rw [hx,hy]; rfl

lemma prefix_prim {α : Type} [Primcodable α] {f : α → RR} (hf : Primrec₂ f) :
    Primrec₂ (fun z => initD (f z)) := by
  exact Primrec.list_map (f := fun z : α × ℕ => List.range z.2)
    (g := fun z i => some (f z.1 i)) (Primrec.list_range.comp Primrec.snd)
    (Primrec.option_some.comp (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

noncomputable def samples (n : ℕ) : Grid × Grid :=
  let l := unpackD (([],[]) : Moves × Moves) n
  (denseGrid l.1,denseGrid l.2)

lemma samples_near (z : Grid × Grid) (U : Set (Grid × Grid)) (hu : U ∈ 𝓝 z) :
    ∃ k, samples k ∈ U := by
  obtain ⟨l,hl⟩ := dense_sequence z.1
  obtain ⟨m,hm⟩ := dense_sequence z.2
  obtain ⟨n,hn⟩ := ((hl.prodMk_nhds hm).eventually hu).exists
  refine ⟨Encodable.encode (l n,m n),?_⟩
  simp only [samples,unpack_enc]
  exact hn

lemma samples_acc {a : Degree} {k u : RR} (hk : accD a k) (hu : accD a u) :
    accD a (fun n => initD (pairInput a (samples (k n))) (u n)) := by
  have hs := hk.comp (unpack_prim (([],[]) : Moves × Moves))
  have hl := (hs.comp Primrec.fst).comp₂ hu (prefix_prim denseGrid_prim)
  have hr := (hs.comp Primrec.snd).comp₂ hu (prefix_prim denseGrid_prim)
  have ha := (init_acc (deg_rep a).le).pre (u := u) hu
  have hb := ha.comp₂ (hl.comp₂ hr mix_prim) mix_prim
  simp only [mix_initD] at hb
  exact hb

noncomputable def probeD (a : Degree) (A : CodeD) (l : Tape) (n : ℕ) (i : ℕ) :=
  let k := i.unpair.2.unpair.1
  let s := i.unpair.2.unpair.2
  if initD (pairInput a (samples k)) n = l then
    A.val (initD (pairInput a (samples k)) s) i.unpair.1 else none

lemma probe_acc (a : Degree) (A : CodeD) (l : Tape) (n : ℕ) :
    accD a (probeD a A l n) := by
  have hk : accD a (fun i : ℕ => i.unpair.2.unpair.1) := acc_idx.comp (pL.comp pR)
  have hs : accD a (fun i : ℕ => i.unpair.2.unpair.2) := acc_idx.comp (pR.comp pR)
  have hm := samples_acc hk (acc_const n)
  have hv := (samples_acc hk hs).comp₂ (acc_idx.comp pL) A.property
  have hp : Primrec₂ (fun z : Tape => fun v : Option ℕ => if z = l then v else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const l)) Primrec.snd (Primrec.const none)
  exact hm.comp₂ hv hp

-- If one program computes d densely in a cylinder, search the samples
-- in that cylinder for each finite answer. This would compute d from a.
lemma grid_avoid (d a : Degree) (h : ¬ d ≤ a) :
    ∀ᶠ z : Grid × Grid in residual _, ¬ deg (rep d) ≤ deg (pairInput a z) := by
  apply dense_avoid
  intro A x hx
  obtain ⟨n,hn⟩ := pair_base a x _ hx
  let l := initD (pairInput a x) n
  apply h
  rw [← deg_rep d]
  refine choose_acc (probe_acc a A l n) ?_ ?_
  · intro i
    obtain ⟨y,hy,hc⟩ := mem_closure_iff_nhds.mp (mem_of_mem_nhds hx)
      _ (approx_local (pair_ct a) x n)
    obtain ⟨s,hs⟩ := (hc.2 _ (init_follows _) i (rep d i) (by simp [PFun.coe_val])).exists
    obtain ⟨k,hk,hk'⟩ := samples_near y _ (inter_mem (approx_local (pair_ct a) y n)
      (approx_local (pair_ct a) y s))
    change initD (pairInput a (samples k)) n = initD (pairInput a y) n at hk
    change initD (pairInput a (samples k)) s = initD (pairInput a y) s at hk'
    refine ⟨Nat.pair k s,?_⟩
    simp only [probeD,Nat.unpair_pair, hk.trans (show initD (pairInput a y) n = l from hy),if_true]
    rw [hk']
    exact hs
  · intro i j v hv
    simp only [probeD,Nat.unpair_pair] at hv
    split at hv
    · next he => exact dense_sound (pair_ct a) (hn _ he) _ _ _ hv
    · cases hv

lemma bundleD {X : Type} [TopologicalSpace X] (w : Fin 4 → X → RR)
    (hw : ∀ i, Continuous (w i)) (s : Finset (Fin 4)) :
    ∃ Z : X → RR, Continuous Z ∧ ∀ x, ∀ i ∈ s, deg (w i x) ≤ deg (Z x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,continuous_const,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Z,hZ,hc⟩ := ih
    refine ⟨_,both_ct (hw i) hZ,?_⟩
    intro x j hj
    rw [deg_both]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact left_le _ _
    · exact (hc x _ hj).trans (right_le _ _)

lemma make_space : spaceD := by
  let : IsTopologicalGroup Lamp := groupLamp
  let : PolishSpace Lamp := polishLamp
  refine ⟨tLamp,groupLamp,polishLamp,gridCode,grid_ct,grid_inj,grid_mul_ok,?_,?_⟩
  · intro d a h
    filter_upwards [grid_avoid d a h] with z hz
    rw [deg_rep] at hz
    refine ⟨deg (pairInput a z),hz,?_⟩
    rw [pairInput,deg_both,deg_both,deg_rep]
    exact ⟨left_le _ _,(left_le _ _).trans (right_le _ _),(right_le _ _).trans (right_le _ _)⟩
  · intro a F hF
    let u := fun i (z : XD) => gridCode (z.1.2 i * F z.2.1 i)
    let v := fun i (z : XD) => gridCode (z.1.2 i * F z.2.2 i)
    have hu (i) : Continuous (u i) := by unfold u; exact grid_ct.comp (by fun_prop)
    have hv (i) : Continuous (v i) := by unfold v; exact grid_ct.comp (by fun_prop)
    obtain ⟨Z,hZ,hb⟩ := bundleD (fun i z => both (u i z) (v i z))
      (fun i => both_ct (hu i) (hv i)) Finset.univ
    let W := fun z : XD => both (rep a) (both (gridCode z.1.1) (Z z))
    have hw : Continuous W :=
      both_ct continuous_const (both_ct (grid_ct.comp (by fun_prop)) hZ)
    obtain ⟨r,hr⟩ := generic_low hw
    have he (z : XD) : deg (W z) = joinD a (joinD (deg (gridCode z.1.1)) (deg (Z z))) := by
      simp only [W,deg_both,deg_rep]
    obtain ⟨z,hz⟩ := (dense_of_mem_residual
      (show {z : XD | ¬ deg r ≤ deg (W z)} ∈ residual _ from hr)).nonempty
    change ¬ deg r ≤ deg (W z) at hz
    refine ⟨deg r,fun h => hz (h.trans (by rw [he]; exact left_le _ _)),?_⟩
    filter_upwards [hr] with y hy
    refine ⟨deg (W y),hy,?_⟩
    rw [he]
    refine ⟨(left_le _ _).trans (right_le _ _),fun i => ?_⟩
    have h := hb y i (Finset.mem_univ i)
    rw [deg_both] at h
    exact join_le_iff.mp (h.trans ((right_le _ _).trans (right_le _ _)))

end Lamps

lemma finishD (h2 : progD) (h3 : spaceD) :
    ∃ d e : Degree, ¬ IsBot d ∧ ¬ IsBot e ∧ IsEmpty (Cocone d ≃o Cocone e) := by
  classical
  obtain ⟨M,O,hm,hen,hiter⟩ := h2
  have h4 := choose_manyD
  obtain ⟨a,A,hA,H⟩ := build_anchor hen hm
  obtain ⟨E,he⟩ := diagonalD hen a
  let e := deg (fun n => (E n).toNat)
  obtain ⟨top,tg,pol,c,hc,hin,hmul,havoid,hglob⟩ := h3
  have hcon : Continuous (fun p => masked E p) := continuous_pi fun i => cont_mask E i
  obtain ⟨d,hd,hall⟩ := hglob a _ hcon
  refine ⟨d,e,fun h => hd (h a),fun h => he (h a),⟨?_⟩⟩
  intro f
  let a' := f.symm ⟨a,he⟩
  let b : Cocone d := ⟨a,hd⟩
  obtain ⟨F,hF,hf⟩ := candidates hen hm hA H f he
  obtain ⟨K,hK,hk⟩ := candidates hen hm hA H f.symm hd
  let P := fun r => {t | ruleD M O F K c r t}
  obtain ⟨S,hS,hreg⟩ := local_rules P (measurable_rules hc hm hF hK)
  let R : Set (Grid × Grid) := {t | t ∈ S ∧ FitsD d a'.val (deg (c t.1)) (deg (c t.2)) ∧
    FitsD d a (deg (c t.1)) (deg (c t.2))}
  have hR : R ∈ residual _ := inter_mem hS (inter_mem (havoid _ _ a'.property) (havoid d a hd))
  have ha : ∀ᶠ z : XD in residual _, ∀ i l b, testPoint E i l b z ∈ R := by
    refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun l =>
      eventually_countable_forall.mpr fun w => ?_
    exact tendsto_residual_of_isOpenMap (cont_test E i l w) (open_test E i l w) hR
  obtain ⟨z,U,hU,good⟩ := h4 ZD _ (inter_mem ha hall)
  have hn (p : Mask) (hp : p ∈ U) : ∃ q ∈ U, p ≠ q := by
    by_contra! h
    exact hU ((countable_singleton p).mono (fun q hq => (h q hq).symm))
  have hxy (p) (hp : p ∈ U) (i) : (z.1, carrier E z.2 p i) ∈ R := by
    obtain ⟨q,hq,hpq⟩ := hn p hp
    exact (good p hp q hq hpq).1 i [] false
  obtain ⟨p₀,hp₀⟩ := show U.Nonempty from Set.nonempty_iff_ne_empty.mpr
    (by intro hu; rw [hu] at hU; exact hU countable_empty)
  obtain ⟨t,ht,ha',hx,_⟩ := (hxy _ hp₀ 0).2.1
  have dx : ¬ d ≤ deg (c z.1) := fun h => ht (h.trans hx)
  obtain ⟨k,hh⟩ := hf _ dx _ (deg_rep (f ⟨_,dx⟩).val) ⟨_,ht,ha',hx⟩
  have hr : deg (F k (c z.1)) = (f ⟨_,dx⟩).val := by rw [hh, deg_rep]
  let D := fun p (r : ColD) => ∀ i, (r i).1 = k ∧
    ∃ h : ¬ d ≤ deg (c (carrier E z.2 p i)), deg (F (r i).2.1 (c (carrier E z.2 p i))) =
      (f ⟨_,h⟩).val
  have hs (p) (hp : p ∈ U) : ∃ r, D p r ∧ SelectD P E z p r := by
    choose r h using fun i => realized (a := a') (b := b) hen hmul hf hk z.1 (carrier E z.2 p i)
      (hxy _ hp i).2.1 (hxy _ hp i).2.2 k (fun _ => hr)
    refine ⟨r, ?_, fun i => (h i).2.1⟩
    intro i
    obtain ⟨hi,_,_,hy,_,hv⟩ := h i
    exact ⟨hi, hy, hv⟩
  obtain ⟨p,hp,q,hq,hpq,r,hp',hq',stable⟩ := stabilize P E S hreg z U hU
    (fun p hp q hq pq i l b => ((good p hp q hq pq).1 i l b).1) D hs
  obtain ⟨t',ht',hx',hpair⟩ := (good p hp q hq hpq).2
  let T := f ⟨_,ht'⟩
  apply T.property
  refine extractD (M := M) (O := O) (F := F) (K := K) hiter hin E z p q hpq r k
    (fun i => (hp' i).1) stable _ (hr.le.trans (f.monotone ?_)) ?_ ?_
  · exact hx'
  · intro i
    obtain ⟨hv,heq⟩ := (hp' i).2
    exact heq.le.trans (f.monotone (show (⟨_,hv⟩ : Cocone d) ≤ ⟨_,ht'⟩ from (hpair i).1))
  · intro i
    obtain ⟨hv,heq⟩ := (hq' i).2
    exact heq.le.trans (f.monotone (show (⟨_,hv⟩ : Cocone d) ≤ ⟨_,ht'⟩ from (hpair i).2))

lemma solvedD : ∃ d e : Degree, ¬ IsBot d ∧ ¬ IsBot e ∧ IsEmpty (Cocone d ≃o Cocone e) :=
  finishD prove_programs make_space

end DegreeCocones

theorem OMA.solution : type_of% @OMA.S_mo_306570.main := by
  exact DegreeCocones.solvedD
