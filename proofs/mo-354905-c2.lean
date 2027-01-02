import OMAStatements.S_mo_354905_c2

/-!
Proof of the corrected edition mo-354905-c2. The mathematics is due to Dan Turetsky and Alexander
Shen; the batch argument for question 1 follows the idea of sobrien032's proof of the parent
edition. See the statement file for the details.
-/

namespace OMA.P354905

open OMA.S_mo_354905_c2 Nat.Partrec Primrec

/-! ### Binary strings -/

/-- The binary strings of length at most `n`. -/
def strs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: (strs n).flatMap fun s => [false :: s, true :: s]

theorem mem_strs (n : ℕ) : ∀ p : List Bool, p ∈ strs n ↔ p.length ≤ n := by
  induction n with
  | zero => intro p; simp [strs]
  | succ n ih =>
    intro p
    cases p with
    | nil => simp [strs]
    | cons b p => cases b <;> simp [strs, ih]

theorem length_strs (n : ℕ) : (strs n).length + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [strs]
  | succ n ih =>
    have h : ∀ l : List (List Bool),
        (l.flatMap fun s => [false :: s, true :: s]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [strs, List.length_cons, h, pow_succ]
    omega

theorem nodup_strs (n : ℕ) : (strs n).Nodup := by
  induction n with
  | zero => simp [strs]
  | succ n ih =>
    rw [strs, List.nodup_cons]
    refine ⟨by simp, List.nodup_flatMap.mpr ⟨fun s _ => by simp, ?_⟩⟩
    refine List.Pairwise.imp ?_ ih
    intro a b hab
    simp [List.disjoint_left, Function.onFun, hab]

theorem primrec_strs : Primrec strs := by
  have hg : Primrec₂ fun (_ : Unit) (q : ℕ × List (List Bool)) =>
      ([] : List Bool) :: q.2.flatMap fun s => [false :: s, true :: s] := by
    refine list_cons.comp (const []) (list_flatMap (snd.comp snd) ?_)
    exact list_cons.comp (list_cons.comp (const false) snd)
      (list_cons.comp (list_cons.comp (const true) snd) (const []))
  refine ((nat_rec (const [[]]) hg).comp (const ()) Primrec.id).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [strs, ← ih, id]

/-- The value of a binary string, least significant digit first. -/
def val (p : List Bool) : ℕ := p.foldr (fun b s => 2 * s + b.toNat) 0

theorem primrec_val : Primrec val := by
  refine list_foldr (h := fun (_ : List Bool) (q : Bool × ℕ) => 2 * q.2 + q.1.toNat)
    Primrec.id (const 0) ?_
  exact nat_add.comp (nat_mul.comp (const 2) (snd.comp snd))
    ((dom_bool Bool.toNat).comp (fst.comp snd))

theorem exists_val (n : ℕ) : ∀ t < 2 ^ n, ∃ y : List Bool, y.length = n ∧ val y = t := by
  induction n with
  | zero => intro t ht; exact ⟨[], rfl, by simp at ht; simp [val, ht]⟩
  | succ n ih =>
    intro t ht
    obtain ⟨y, hy, hv⟩ := ih (t / 2) (by rw [pow_succ] at ht; omega)
    refine ⟨decide (t % 2 = 1) :: y, by simp [hy], ?_⟩
    change 2 * val y + _ = t
    rw [hv]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega

/-- The string `0 ^ r 1 y`. -/
def pack (r : ℕ) (y : List Bool) : List Bool := List.replicate r false ++ true :: y

/-- The number of leading zeros. -/
def hdr (p : List Bool) : ℕ := p.foldr (fun b s => bif b then 0 else s + 1) 0

/-- What follows the first one. -/
def rest (p : List Bool) : List Bool := p.drop (hdr p + 1)

theorem hdr_pack (r : ℕ) (y : List Bool) : hdr (pack r y) = r := by
  induction r with
  | zero => simp [pack, hdr]
  | succ r ih =>
    change hdr (pack r y) + 1 = r + 1
    rw [ih]

theorem rest_pack (r : ℕ) (y : List Bool) : rest (pack r y) = y := by
  rw [rest, hdr_pack, pack, List.drop_append]
  simp

theorem length_pack (r : ℕ) (y : List Bool) : (pack r y).length = r + 1 + y.length := by
  simp [pack]; omega

theorem primrec_hdr : Primrec hdr := by
  refine list_foldr (h := fun (_ : List Bool) (q : Bool × ℕ) => bif q.1 then 0 else q.2 + 1)
    Primrec.id (const 0) ?_
  exact Primrec.cond (fst.comp snd) (const 0) (succ.comp (snd.comp snd))

theorem primrec_rest : Primrec rest :=
  list_drop.comp (succ.comp primrec_hdr) Primrec.id

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

/-! ### Running a decompressor for finitely many steps -/

/-- A primitive recursive approximation `E` of `U`, and a bound `M` for all values found. -/
structure Approx (U : Decompressor) (E : ℕ → List Bool → ℕ → Option ℕ) (M : ℕ → ℕ → ℕ) :
    Prop where
  prim : Primrec fun a : ℕ × List Bool × ℕ => E a.1 a.2.1 a.2.2
  primM : Primrec₂ M
  sound : ∀ {s p x v}, E s p x = some v → U p x = Part.some v
  complete : ∀ {p x v}, U p x = Part.some v → ∃ s, E s p x = some v
  mono : ∀ {s t p x v}, s ≤ t → E s p x = some v → E t p x = some v
  bound : ∀ {s p x v}, E s p x = some v → v ≤ M s x

theorem le_foldr_max (h : ℕ → ℕ) (l : List ℕ) (q : ℕ) (hq : q ∈ l) :
    h q ≤ l.foldr (fun b s => max (h b) s) 0 := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_max_left _ _
    · exact (ih hq).trans (le_max_right _ _)

theorem exists_approx (U : Decompressor) (hU : Partrec₂ U) : ∃ E M, Approx U E M := by
  have hU' : Partrec fun a : ℕ × ℕ => (Part.ofOption (Encodable.decode (α := List Bool) a.1)).bind
      fun p => U p a.2 :=
    Partrec.bind (Computable.ofOption (Computable.decode.comp Computable.fst))
      (hU.comp (Computable.snd) (Computable.snd.comp Computable.fst))
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hU'.to₂)
  have hc' (p : List Bool) (x : ℕ) : c.eval (Nat.pair (Encodable.encode p) x) = U p x := by
    rw [hc]; simp [Nat.unpaired]
  let M : ℕ → ℕ → ℕ := fun s x => (List.range s).foldr
    (fun q m => max ((c.evaln s (Nat.pair q x)).getD 0) m) 0
  have hE : Primrec fun a : ℕ × ℕ × ℕ => c.evaln a.1 (Nat.pair a.2.1 a.2.2) :=
    Code.primrec_evaln.comp ((fst.pair (const c)).pair
      (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd)))
  refine ⟨fun s p x => c.evaln s (Nat.pair (Encodable.encode p) x), M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hE.comp (fst.pair ((Primrec.encode.comp (fst.comp snd)).pair (snd.comp snd)))
  · refine list_foldr (f := fun a : ℕ × ℕ => List.range a.1)
      (h := fun (a : ℕ × ℕ) (q : ℕ × ℕ) => max ((c.evaln a.1 (Nat.pair q.1 a.2)).getD 0) q.2)
      (list_range.comp fst) (const 0) ?_
    exact nat_max.comp (option_getD_default.comp (hE.comp ((fst.comp fst).pair
      ((fst.comp snd).pair (snd.comp fst))))) (snd.comp snd)
  · intro s p x v h
    rw [← hc']
    exact Part.eq_some_iff.mpr (Code.evaln_sound h)
  · intro p x v h
    rw [← hc'] at h
    exact Code.evaln_complete.mp (Part.eq_some_iff.mp h)
  · intro s t p x v hst h
    exact Code.evaln_mono hst h
  · intro s p x v h
    have h1 : Encodable.encode p < s :=
      (Nat.left_le_pair _ _).trans_lt (Code.evaln_bound h)
    have h2 := le_foldr_max (fun q => (c.evaln s (Nat.pair q x)).getD 0) (List.range s) _
      (List.mem_range.mpr h1)
    simpa [h] using h2

/-- The program `p` computes a total function. -/
def Total (U : Decompressor) (p : List Bool) : Prop := ∀ x, ∃ v, U p x = Part.some v

/-- After `s` steps the program `p` has converged on `0, …, x`. -/
def Conv (E : ℕ → List Bool → ℕ → Option ℕ) (p : List Bool) (a : ℕ × ℕ) : Prop :=
  ∀ y < a.2 + 1, (E a.1 p y).isSome = true

instance (E : ℕ → List Bool → ℕ → Option ℕ) : DecidableRel (Conv E) :=
  fun _ _ => Nat.decidableBallLT _ _

/-- The programs of `L` that have converged on `0, …, x` after `s` steps. -/
def convs (E : ℕ → List Bool → ℕ → Option ℕ) (L : List (List Bool)) (s x : ℕ) :
    List (List Bool) := L.filter fun p => decide (Conv E p (s, x))

/-- Wait until `T` programs of `L` have converged on `0, …, x`; answer with a large number. -/
def wait (E : ℕ → List Bool → ℕ → Option ℕ) (M : ℕ → ℕ → ℕ) (L : List (List Bool)) (T x : ℕ) :
    Part ℕ :=
  Nat.rfindOpt fun s => if T ≤ (convs E L s x).length then some (M s x + 1) else none

section
variable {U : Decompressor} {E : ℕ → List Bool → ℕ → Option ℕ} {M : ℕ → ℕ → ℕ}

theorem primrec_convs (h : Approx U E M) :
    Primrec fun a : List (List Bool) × ℕ × ℕ => convs E a.1 a.2.1 a.2.2 := by
  have h1 : PrimrecRel fun (y : ℕ) (b : List Bool × ℕ × ℕ) => (E b.2.1 b.1 y).isSome = true :=
    Primrec.eq.comp (option_isSome.comp (h.prim.comp
      ((fst.comp (snd.comp snd)).pair ((fst.comp snd).pair fst)))) (const true)
  have h2 : PrimrecRel fun (L : List ℕ) (b : List Bool × ℕ × ℕ) =>
      ∀ y ∈ L, (E b.2.1 b.1 y).isSome = true := h1.forall_mem_list
  have h3 : PrimrecRel (Conv E) := by
    refine PrimrecPred.of_eq (h2.comp (f := fun a : List Bool × ℕ × ℕ => List.range (a.2.2 + 1))
      (g := fun a => a) (list_range.comp (succ.comp (snd.comp snd))) Primrec.id) fun a => ?_
    simp [Conv]
  exact (PrimrecRel.listFilter h3).comp fst snd

theorem partrec_wait (h : Approx U E M) :
    Partrec fun a : List (List Bool) × ℕ × ℕ => wait E M a.1 a.2.1 a.2.2 := by
  refine Partrec.rfindOpt (Primrec.to_comp ?_)
  have hx : Primrec fun a : (List (List Bool) × ℕ × ℕ) × ℕ => a.1.2.2 :=
    snd.comp (snd.comp fst)
  exact Primrec.ite (nat_le.comp (fst.comp (snd.comp fst))
    (list_length.comp ((primrec_convs h).comp ((fst.comp fst).pair (snd.pair hx)))))
    (option_some.comp (succ.comp (h.primM.comp snd hx))) (const none)

theorem mem_convs {L : List (List Bool)} {s x : ℕ} {p : List Bool} :
    p ∈ convs E L s x ↔ p ∈ L ∧ ∀ y ≤ x, (E s p y).isSome = true := by
  simp [convs, Conv]

/-- A property that holds eventually for each of finitely many objects holds eventually for all. -/
theorem uniform {α : Type*} (L : List α) (P : α → ℕ → Prop)
    (h : ∀ a ∈ L, ∃ n, ∀ m ≥ n, P a m) : ∃ n, ∀ a ∈ L, ∀ m ≥ n, P a m := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨k, hk⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    refine ⟨max n k, fun b hb m hm => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hn m ((le_max_left _ _).trans hm)
    · exact hk b hb m ((le_max_right _ _).trans hm)

theorem eventually_conv (h : Approx U E M) (T : List (List Bool)) (hT : ∀ p ∈ T, Total U p)
    (x : ℕ) : ∃ n, ∀ p ∈ T, ∀ s ≥ n, ∀ y ≤ x, (E s p y).isSome = true := by
  refine uniform T (fun p s => ∀ y ≤ x, (E s p y).isSome = true) fun p hp => ?_
  obtain ⟨n, hn⟩ := uniform (List.range (x + 1)) (fun y s => (E s p y).isSome = true)
    fun y _ => by
      obtain ⟨v, hv⟩ := hT p hp y
      obtain ⟨s, hs⟩ := h.complete hv
      exact ⟨s, fun t ht => by simp [h.mono ht hs]⟩
  exact ⟨n, fun s hs y hy => hn y (List.mem_range.mpr (by omega)) s hs⟩

/-- The total programs of a list. -/
theorem exists_totals (U : Decompressor) (L : List (List Bool)) :
    ∃ T : List (List Bool), T.Sublist L ∧ ∀ p, p ∈ T ↔ p ∈ L ∧ Total U p := by
  classical
  exact ⟨L.filter fun p => decide (Total U p), List.filter_sublist, fun p => by simp⟩

theorem wait_dom (h : Approx U E M) {L T : List (List Bool)} (hT : ∀ p ∈ T, Total U p)
    (hn : T.Nodup) (hs : T ⊆ L) (x : ℕ) : (wait E M L T.length x).Dom := by
  obtain ⟨s, hs'⟩ := eventually_conv h T hT x
  have hle : T.length ≤ (convs E L s x).length :=
    hn.length_le_of_subset fun p hp => mem_convs.mpr ⟨hs hp, hs' p hp s le_rfl⟩
  exact Nat.rfindOpt_dom.mpr ⟨s, M s x + 1, by simp [hle]⟩

theorem wait_beats (h : Approx U E M) {L T : List (List Bool)} (hL : L.Nodup)
    (hT : ∀ p, p ∈ T ↔ p ∈ L ∧ Total U p) :
    ∃ b, ∀ x ≥ b, ∀ v ∈ wait E M L T.length x, ∀ p ∈ L, ∀ f : ℕ → ℕ,
      (∀ x, U p x = Part.some (f x)) → f x < v := by
  obtain ⟨b, hb⟩ := uniform L (fun p m => ¬ Total U p → ∃ y ≤ m, ∀ v, U p y ≠ Part.some v)
    fun p _ => by
      by_cases ht : Total U p
      · exact ⟨0, fun _ _ hn => absurd ht hn⟩
      · obtain ⟨y, hy⟩ := not_forall.mp ht
        exact ⟨y, fun m hm _ => ⟨y, hm, fun v hv => hy ⟨v, hv⟩⟩⟩
  refine ⟨b, fun x hx v hv p hp f hf => ?_⟩
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hv
  by_cases hle : T.length ≤ (convs E L s x).length
  · have hv' : M s x + 1 = v := by simpa [hle] using hs
    have hsub : convs E L s x ⊆ T := by
      intro q hq
      obtain ⟨hqL, hq⟩ := mem_convs.mp hq
      refine (hT q).mpr ⟨hqL, ?_⟩
      by_contra hn
      obtain ⟨y, hy, hny⟩ := hb q hqL x hx hn
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hq y hy)
      exact hny w (h.sound hw)
    have hnd : (convs E L s x).Nodup := hL.filter _
    have hperm := (hnd.subperm hsub).perm_of_length_le hle
    have hpT : p ∈ T := (hT p).mpr ⟨hp, fun x => ⟨f x, hf x⟩⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
      ((mem_convs.mp (hperm.mem_iff.mpr hpT)).2 x le_rfl)
    have hfw : f x = w := Part.some_injective ((hf x).symm.trans (h.sound hw))
    have := h.bound hw
    omega
  · simp [hle] at hs

end

/-- A total program of a simulated decompressor gives a function of small complexity. -/
theorem compile {U V : Decompressor} {c : ℕ}
    (hc : ∀ p : List Bool, ∃ q : List Bool, q.length ≤ p.length + c ∧ U q = V p)
    {p : List Bool} {d : ℕ} (hp : p.length + c ≤ d) (hV : ∀ x, (V p x).Dom) :
    ∃ f : ℕ → ℕ, U.ComplexityLE d f ∧ ∀ x, V p x = Part.some (f x) := by
  obtain ⟨q, hq, he⟩ := hc p
  have hf : ∀ x, V p x = Part.some ((V p x).get (hV x)) := fun x => (Part.some_get _).symm
  exact ⟨fun x => (V p x).get (hV x), ⟨q, hq.trans hp, fun x => by rw [he]; exact hf x⟩, hf⟩

/-- Substitution into a partial computable function of three variables. -/
theorem comp3 {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    {W : β → γ → δ →. ℕ} (hW : Partrec fun a : β × γ × δ => W a.1 a.2.1 a.2.2)
    {f : α → β} {g : α → γ} {k : α → δ} (hf : Primrec f) (hg : Primrec g) (hk : Primrec k) :
    Partrec fun a => W (f a) (g a) (k a) :=
  hW.comp (hf.pair (hg.pair hk)).to_comp

/-! ### Question 2 -/

/-- The string `p` of length `d + 1` is read as the number of total programs of length at
most `d`. -/
def machine2 (E : ℕ → List Bool → ℕ → Option ℕ) (M : ℕ → ℕ → ℕ) : Decompressor :=
  fun p x => wait E M (strs (p.length - 1)) (val p) x

theorem partrec_machine2 {U E M} (h : Approx U E M) : Partrec₂ (machine2 E M) := by
  change Partrec fun a : List Bool × ℕ => wait E M (strs (a.1.length - 1)) (val a.1) a.2
  exact comp3 (W := wait E M) (partrec_wait h)
    (primrec_strs.comp (nat_sub.comp (list_length.comp fst) (const 1)))
    (primrec_val.comp fst) snd

theorem eventual {U : Decompressor} (hU : U.IsOptimal) :
    ∃ C : ℕ, ∀ d : ℕ, ∃ f : ℕ → ℕ, U.ComplexityLE (d + C) f ∧
      ∃ b : ℕ, ∀ g : ℕ → ℕ, U.ComplexityLE d g → ∀ x > b, f x > g x := by
  obtain ⟨E, M, h⟩ := exists_approx U hU.1
  obtain ⟨c, hc⟩ := hU.2 _ (partrec_machine2 h)
  refine ⟨1 + c, fun d => ?_⟩
  obtain ⟨T, hTs, hT⟩ := exists_totals U (strs d)
  have hlt : T.length < 2 ^ (d + 1) := by
    have h1 := hTs.length_le
    have h2 := length_strs d
    omega
  obtain ⟨p, hp, hv⟩ := exists_val (d + 1) T.length hlt
  have hm : ∀ x, machine2 E M p x = wait E M (strs d) T.length x := by
    intro x; simp only [machine2, hp, hv, Nat.add_sub_cancel]
  obtain ⟨f, hf, hfe⟩ := compile hc (p := p) (d := d + (1 + c)) (by omega) fun x => by
    rw [hm]
    exact wait_dom h (fun q hq => ((hT q).mp hq).2) (hTs.nodup (nodup_strs d)) hTs.subset x
  obtain ⟨b, hb⟩ := wait_beats h (nodup_strs d) hT
  refine ⟨f, hf, b, ?_⟩
  rintro g ⟨q, hq, hg⟩ x hx
  refine hb x hx.le (f x) ?_ q ((mem_strs d q).mpr hq) g hg
  rw [← hm, hfe]
  exact Part.mem_some _

/-! ### Question 1 -/

/-- The programs of `L` that have converged at `j` after `s` steps. -/
def done (E : ℕ → List Bool → ℕ → Option ℕ) (L : List (List Bool)) (a : ℕ × ℕ) :
    List (List Bool) := L.filter fun p => decide ((E a.1 p a.2).isSome = true)

/-- The other programs of `L`. -/
def undone (E : ℕ → List Bool → ℕ → Option ℕ) (L : List (List Bool)) (a : ℕ × ℕ) :
    List (List Bool) := L.filter fun p => decide ((E a.1 p a.2).isSome = false)

/-- The remaining programs and the number of complete rounds after `s` steps, when programs of
length at most `D` are removed in batches of at least `2 ^ n`. -/
def state (E : ℕ → List Bool → ℕ → Option ℕ) (D n : ℕ) : ℕ → List (List Bool) × ℕ
  | 0 => (strs D, 0)
  | s + 1 =>
    if 2 ^ n ≤ (done E (state E D n s).1 (s, (state E D n s).2)).length then
      (undone E (state E D n s).1 (s, (state E D n s).2), (state E D n s).2 + 1)
    else state E D n s

section
variable {U : Decompressor} {E : ℕ → List Bool → ℕ → Option ℕ} {M : ℕ → ℕ → ℕ}

theorem primrec_state (h : Approx U E M) :
    Primrec fun a : (ℕ × ℕ) × ℕ => state E a.1.1 a.1.2 a.2 := by
  have h1 (b : Bool) : PrimrecRel fun (p : List Bool) (a : ℕ × ℕ) =>
      (E a.1 p a.2).isSome = b :=
    Primrec.eq.comp (option_isSome.comp (h.prim.comp
      ((fst.comp snd).pair (fst.pair (snd.comp snd))))) (const b)
  have hd : Primrec₂ (done E) := PrimrecRel.listFilter (h1 true)
  have hu : Primrec₂ (undone E) := PrimrecRel.listFilter (h1 false)
  have hL : Primrec fun a : (ℕ × ℕ) × ℕ × List (List Bool) × ℕ => a.2.2.1 :=
    fst.comp (snd.comp snd)
  have hj : Primrec fun a : (ℕ × ℕ) × ℕ × List (List Bool) × ℕ => a.2.2.2 :=
    snd.comp (snd.comp snd)
  have hi : Primrec fun a : (ℕ × ℕ) × ℕ × List (List Bool) × ℕ => (a.2.1, a.2.2.2) :=
    (fst.comp snd).pair hj
  have hg : Primrec₂ fun (a : ℕ × ℕ) (q : ℕ × List (List Bool) × ℕ) =>
      if 2 ^ a.2 ≤ (done E q.2.1 (q.1, q.2.2)).length then
        (undone E q.2.1 (q.1, q.2.2), q.2.2 + 1) else q.2 :=
    Primrec.ite (nat_le.comp (primrec_pow.comp (const 2) (snd.comp fst))
      (list_length.comp (hd.comp hL hi))) ((hu.comp hL hi).pair (succ.comp hj)) (snd.comp snd)
  refine Primrec.of_eq (nat_rec (f := fun a : ℕ × ℕ => (strs a.1, 0))
    ((primrec_strs.comp fst).pair (const 0)) hg) ?_
  rintro ⟨⟨D, n⟩, s⟩
  induction s with
  | zero => rfl
  | succ s ih => simp only [state] at ih ⊢; rw [ih]

/-- Round `j` complete: the function is large at `j` and zero elsewhere. -/
def spike (E : ℕ → List Bool → ℕ → Option ℕ) (M : ℕ → ℕ → ℕ) (D n j x : ℕ) : Part ℕ :=
  Nat.rfindOpt fun s =>
    if x = j then (if j < (state E D n s).2 then some (M s j + 1) else none) else some 0

/-- The first family of functions: `0 ^ r 1 y` stands for the round with number `val y`. -/
def machineA (E : ℕ → List Bool → ℕ → Option ℕ) (M : ℕ → ℕ → ℕ) : Decompressor :=
  fun p x => spike E M ((rest p).length + 2 * hdr p) (rest p).length (val (rest p)) x

/-- The second family of functions: `0 ^ r 1 y` stands for `val y` programs never removed. -/
def machineB (E : ℕ → List Bool → ℕ → Option ℕ) (M : ℕ → ℕ → ℕ) : Decompressor :=
  fun p x => wait E M (state E ((rest p).length + 2 * hdr p) (rest p).length x).1 (val (rest p)) x

theorem partrec_spike (h : Approx U E M) :
    Partrec fun a : (ℕ × ℕ) × ℕ × ℕ => spike E M a.1.1 a.1.2 a.2.1 a.2.2 := by
  refine Partrec.rfindOpt (Primrec.to_comp ?_)
  have hj : Primrec fun a : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => a.1.2.1 := fst.comp (snd.comp fst)
  exact Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) hj)
    (Primrec.ite (nat_lt.comp hj (snd.comp ((primrec_state h).comp ((fst.comp fst).pair snd))))
      (option_some.comp (succ.comp (h.primM.comp snd hj))) (const none)) (const (some 0))

theorem primrec_params : Primrec fun a : List Bool × ℕ =>
    (((rest a.1).length + 2 * hdr a.1, (rest a.1).length) : ℕ × ℕ) :=
  (nat_add.comp (list_length.comp (primrec_rest.comp fst))
    (nat_mul.comp (const 2) (primrec_hdr.comp fst))).pair
      (list_length.comp (primrec_rest.comp fst))

theorem partrec_machineA (h : Approx U E M) : Partrec₂ (machineA E M) := by
  change Partrec fun a : List Bool × ℕ =>
    spike E M ((rest a.1).length + 2 * hdr a.1) (rest a.1).length (val (rest a.1)) a.2
  exact comp3 (W := fun (q : ℕ × ℕ) j x => spike E M q.1 q.2 j x)
    (f := fun a : List Bool × ℕ => ((rest a.1).length + 2 * hdr a.1, (rest a.1).length))
    (g := fun a => val (rest a.1)) (k := fun a => a.2) (partrec_spike h)
    primrec_params (primrec_val.comp (primrec_rest.comp fst)) snd

theorem primrec_left (h : Approx U E M) {α : Type*} [Primcodable α] {q : α → ℕ × ℕ}
    {x : α → ℕ} (hq : Primrec q) (hx : Primrec x) :
    Primrec fun a => (state E (q a).1 (q a).2 (x a)).1 :=
  fst.comp ((primrec_state h).comp (hq.pair hx))

theorem partrec_machineB (h : Approx U E M) : Partrec₂ (machineB E M) := by
  change Partrec fun a : List Bool × ℕ =>
    wait E M (state E ((rest a.1).length + 2 * hdr a.1) (rest a.1).length a.2).1
      (val (rest a.1)) a.2
  have h1 : Primrec fun a : List Bool × ℕ =>
      (state E ((rest a.1).length + 2 * hdr a.1) (rest a.1).length a.2).1 :=
    primrec_left h (q := fun a : List Bool × ℕ =>
      ((rest a.1).length + 2 * hdr a.1, (rest a.1).length)) primrec_params snd
  exact comp3 (W := wait E M) (partrec_wait h) h1
    (primrec_val.comp (primrec_rest.comp fst)) snd

theorem done_add_undone (L : List (List Bool)) (a : ℕ × ℕ) :
    (done E L a).length + (undone E L a).length = L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold done undone at *
    cases h : (E a.1 p a.2).isSome <;>
      simp only [List.filter_cons, h, List.length_cons, decide_true, decide_false, if_true,
        Bool.false_eq_true, Bool.true_eq_false, if_false] <;> omega

theorem state_step (D n s : ℕ) : (state E D n (s + 1)).1.Sublist (state E D n s).1 ∧
    (state E D n s).2 ≤ (state E D n (s + 1)).2 := by
  rw [state]
  split
  · exact ⟨List.filter_sublist, Nat.le_succ _⟩
  · exact ⟨List.Sublist.refl _, le_rfl⟩

theorem state_mono (D n : ℕ) {s t : ℕ} (hst : s ≤ t) :
    (state E D n t).1.Sublist (state E D n s).1 ∧ (state E D n s).2 ≤ (state E D n t).2 := by
  induction hst with
  | refl => exact ⟨List.Sublist.refl _, le_rfl⟩
  | @step t _ ih => exact ⟨(state_step D n t).1.trans ih.1, ih.2.trans (state_step D n t).2⟩

theorem state_nodup (D n s : ℕ) : (state E D n s).1.Nodup :=
  (state_mono D n (Nat.zero_le s)).1.nodup (nodup_strs D)

theorem state_budget (D n s : ℕ) :
    (state E D n s).1.length + 2 ^ n * (state E D n s).2 < 2 ^ (D + 1) := by
  induction s with
  | zero => have := length_strs D; simp only [state]; omega
  | succ s ih =>
    rw [state]
    split
    · have := done_add_undone (E := E) (state E D n s).1 (s, (state E D n s).2)
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    · exact ih

theorem rounds_lt (D n r s : ℕ) (hD : D = n + 2 * r) (hn : 2 * r + 1 ≤ n) :
    (state E D n s).2 < 2 ^ n := by
  have h1 := state_budget (E := E) D n s
  have h2 : 2 ^ (D + 1) ≤ 2 ^ n * 2 ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ n * (state E D n s).2 < 2 ^ n * 2 ^ n := by omega
  exact Nat.lt_of_mul_lt_mul_left h3

/-- The process is constant from some step on. -/
theorem state_stable (D n : ℕ) : ∃ b, ∀ s ≥ b, state E D n s = state E D n b := by
  have hb : BddAbove (Set.range fun s => (state E D n s).2) := by
    refine ⟨2 ^ (D + 1), ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1 := state_budget (E := E) D n s
    have h2 : (state E D n s).2 ≤ 2 ^ n * (state E D n s).2 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    dsimp only
    omega
  obtain ⟨b, hm⟩ := Nat.sSup_mem (Set.range_nonempty _) hb
  refine ⟨b, fun s hs => ?_⟩
  induction hs with
  | refl => rfl
  | @step t ht ih =>
    have hle : (state E D n (t + 1)).2 ≤ (state E D n b).2 := by
      have := le_csSup hb ⟨t + 1, rfl⟩
      rw [← hm] at this
      exact this
    rw [Nat.succ_eq_add_one, state] at *
    split at hle
    · rw [ih] at hle; simp at hle
    · rw [if_neg (by assumption), ih]

/-- A program removed at some step has converged at the number of a round completed then. -/
theorem removed (D n : ℕ) (p : List Bool) (hp : p ∈ strs D) (s : ℕ)
    (hs : p ∉ (state E D n s).1) : ∃ t j v, E t p j = some v ∧ (state E D n t).2 = j ∧
      (state E D n (t + 1)).2 = j + 1 := by
  induction s with
  | zero => exact absurd hp hs
  | succ s ih =>
    by_cases hm : p ∈ (state E D n s).1
    · rw [state] at hs
      split at hs
      · rename_i hc
        have h1 : (E s p (state E D n s).2).isSome = true := by
          by_contra hne
          exact hs (List.mem_filter.mpr ⟨hm, by simpa using hne⟩)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
        exact ⟨s, _, v, hv, rfl, by rw [state, if_pos hc]⟩
      · exact absurd hm hs
    · exact ih hm

theorem spike_value (h : Approx U E M) {D n j t v : ℕ} {p : List Bool} (hv : E t p j = some v)
    (ht : (state E D n t).2 = j) (ht' : (state E D n (t + 1)).2 = j + 1) :
    (∀ x, (spike E M D n j x).Dom) ∧ (∀ x ≠ j, spike E M D n j x = Part.some 0) ∧
      ∀ w ∈ spike E M D n j j, v < w := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun w hw => ?_⟩
  · refine Nat.rfindOpt_dom.mpr ⟨t + 1, ?_⟩
    by_cases hx : x = j
    · exact ⟨M (t + 1) j + 1, by simp [hx, ht']⟩
    · exact ⟨0, by simp [hx]⟩
  · have hd : (spike E M D n j x).Dom := Nat.rfindOpt_dom.mpr ⟨0, 0, by simp [hx]⟩
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hw
    have : 0 = w := by simpa [hx] using hs
    rw [this]
    exact Part.eq_some_iff.mpr hw
  · obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hw
    by_cases hj : j < (state E D n s).2
    · have hw' : M s j + 1 = w := by simpa [hj] using hs
      have hts : t ≤ s := by
        by_contra hlt
        have := (state_mono (E := E) D n (show s ≤ t by omega)).2
        omega
      have := h.bound (h.mono hts hv)
      omega
    · simp [hj] at hs

theorem nowhere {U : Decompressor} (hU : U.IsOptimal) (C : ℕ) : ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ¬ ∃ f : ℕ → ℕ, U.ComplexityLE (d + C) f ∧
      ∀ g : ℕ → ℕ, U.ComplexityLE d g → ∀ x : ℕ, f x ≥ g x := by
  obtain ⟨E, M, h⟩ := exists_approx U hU.1
  obtain ⟨a, ha⟩ := hU.2 _ (partrec_machineA h)
  obtain ⟨b, hb⟩ := hU.2 _ (partrec_machineB h)
  obtain ⟨r, hr⟩ : ∃ r, r = C + 1 + a + b := ⟨_, rfl⟩
  refine ⟨4 * r + 1, fun d hd => ?_⟩
  rintro ⟨f, ⟨p, hp, hf⟩, hmaj⟩
  obtain ⟨n, hn⟩ : ∃ n, d + C = n + 2 * r := ⟨d + C - 2 * r, by omega⟩
  rw [hn] at hp
  by_cases hrem : ∃ s, p ∉ (state E (n + 2 * r) n s).1
  · obtain ⟨s, hs⟩ := hrem
    obtain ⟨t, j, v, hv, ht, ht'⟩ := removed _ n p ((mem_strs _ p).mpr hp) s hs
    have hj : j < 2 ^ n := ht ▸ rounds_lt _ n r t rfl (by omega)
    obtain ⟨y, hy, hyv⟩ := exists_val n j hj
    have hm : ∀ x, machineA E M (pack r y) x = spike E M (n + 2 * r) n j x := by
      intro x; simp only [machineA, rest_pack, hdr_pack, hy, hyv]
    obtain ⟨h1, -, h3⟩ := spike_value (D := n + 2 * r) (n := n) h hv ht ht'
    obtain ⟨g, hg, hge⟩ := compile ha (p := pack r y) (d := d)
      (by rw [length_pack]; omega) fun x => by rw [hm]; exact h1 x
    have hlt := h3 (g j) (by rw [← hm, hge]; exact Part.mem_some _)
    have hfv : f j = v := Part.some_injective ((hf j).symm.trans (h.sound hv))
    have := hmaj g hg j
    omega
  · have hrem' : ∀ s, p ∈ (state E (n + 2 * r) n s).1 := fun s => by
      by_contra hne; exact hrem ⟨s, hne⟩
    obtain ⟨s₀, hs₀⟩ := state_stable (E := E) (n + 2 * r) n
    obtain ⟨T, hTs, hT⟩ := exists_totals U (state E (n + 2 * r) n s₀).1
    have hTn : T.Nodup := hTs.nodup (state_nodup _ n s₀)
    have hTt : ∀ q ∈ T, Total U q := fun q hq => ((hT q).mp hq).2
    have hlt : T.length < 2 ^ n := by
      by_contra hge
      obtain ⟨k, hk⟩ := eventually_conv h T hTt (state E (n + 2 * r) n s₀).2
      have h1 := hs₀ (max s₀ k + 1) (by omega)
      have h2 := hs₀ (max s₀ k) (by omega)
      have h3 : T.length ≤ (done E (state E (n + 2 * r) n s₀).1
          (max s₀ k, (state E (n + 2 * r) n s₀).2)).length :=
        hTn.length_le_of_subset fun q hq => List.mem_filter.mpr
          ⟨hTs.subset hq, by simpa using hk q hq _ (le_max_right _ _) _ le_rfl⟩
      rw [state, h2, if_pos (by omega)] at h1
      have h4 := congrArg Prod.snd h1
      simp at h4
    obtain ⟨y, hy, hyv⟩ := exists_val n T.length hlt
    have hm : ∀ x, machineB E M (pack r y) x =
        wait E M (state E (n + 2 * r) n x).1 T.length x := by
      intro x; simp only [machineB, rest_pack, hdr_pack, hy, hyv]
    obtain ⟨g, hg, hge⟩ := compile hb (p := pack r y) (d := d)
      (by rw [length_pack]; omega) fun x => by
        rw [hm]
        refine wait_dom h hTt hTn (fun q hq => ?_) x
        rcases le_total s₀ x with hx | hx
        · rw [hs₀ x hx]; exact hTs.subset hq
        · exact (state_mono _ n hx).1.subset (hTs.subset hq)
    obtain ⟨k, hk⟩ := wait_beats h (state_nodup _ n s₀) hT
    have hlt' := hk (max k s₀) (le_max_left _ _) (g (max k s₀)) (by
      rw [← hs₀ _ (le_max_right k s₀), ← hm, hge]; exact Part.mem_some _) p (hrem' s₀) f hf
    have := hmaj g hg (max k s₀)
    omega

end

/-! ### Assembling the answers -/

theorem answers {K : ℕ → (ℕ → ℕ) → Prop} (h : Sharper K) :
    ¬ Question1 K ∧ Question2 K ∧ Question3 K ∧ Sharper K := by
  refine ⟨?_, ?_, ?_, h⟩
  · rintro ⟨C, hC⟩
    obtain ⟨d, hd⟩ := h.1 C
    exact hd d le_rfl (hC d)
  · obtain ⟨C, hC⟩ := h.2
    refine ⟨C, fun d => ?_⟩
    obtain ⟨f, hf, b, hb⟩ := hC d
    exact ⟨f, hf, b, fun g hg x hx => (hb g hg x hx).le⟩
  · obtain ⟨C, hC⟩ := h.2
    refine ⟨C, 1, 0, fun d => ?_⟩
    obtain ⟨f, hf, b, hb⟩ := hC d
    refine ⟨{f}, by simp, by simpa using hf, fun g hg => ⟨f, by simp, b, ?_⟩⟩
    exact fun x hx => (hb g hg x hx).le

theorem sharper {U : Decompressor} (hU : U.IsOptimal) : Sharper U.ComplexityLE :=
  ⟨nowhere hU, eventual hU⟩

/-- Running the described program turns a describer into a decompressor. -/
def run (D : Describer) : Decompressor := fun p x => (D p).bind fun e => e.eval x

theorem run_complexity (D : Describer) : (run D).ComplexityLE = D.ComplexityLE := by
  funext d f
  refine propext ⟨?_, ?_⟩
  · rintro ⟨p, hp, hf⟩
    obtain ⟨e, he, -⟩ := Part.mem_bind_iff.mp (Part.eq_some_iff.mp (hf 0))
    refine ⟨p, e, hp, he, fun x => ?_⟩
    rw [← hf x, run, Part.eq_some_iff.mpr he, Part.bind_some]
  · rintro ⟨p, e, hp, he, hf⟩
    exact ⟨p, hp, fun x => by rw [run, Part.eq_some_iff.mpr he, Part.bind_some, hf]⟩

theorem exists_code_dec (V : Decompressor) (hV : Partrec₂ V) :
    ∃ c : Code, ∀ p x, c.eval (Nat.pair (Encodable.encode p) x) = V p x := by
  have hV' : Partrec fun a : ℕ × ℕ => (Part.ofOption (Encodable.decode (α := List Bool) a.1)).bind
      fun p => V p a.2 :=
    Partrec.bind (Computable.ofOption (Computable.decode.comp Computable.fst))
      (hV.comp (Computable.snd) (Computable.snd.comp Computable.fst))
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hV'.to₂)
  exact ⟨c, fun p x => by rw [hc]; simp [Nat.unpaired]⟩

theorem run_optimal {D : Describer} (hD : D.IsOptimal) : (run D).IsOptimal := by
  refine ⟨?_, fun V hV => ?_⟩
  · exact Partrec.bind (hD.1.comp Computable.fst)
      (Code.eval_part.comp Computable.snd (Computable.snd.comp Computable.fst))
  · obtain ⟨c, hc⟩ := exists_code_dec V hV
    have hcomp : Partrec fun p : List Bool => Part.some (c.curry (Encodable.encode p)) :=
      (Code.primrec₂_curry.comp (const c) Primrec.encode).to_comp
    obtain ⟨k, hk⟩ := hD.2 _ hcomp
    refine ⟨k, fun p => ?_⟩
    obtain ⟨q, hq, he⟩ := hk p _ (Part.mem_some _)
    refine ⟨q, hq, funext fun x => ?_⟩
    rw [run, Part.eq_some_iff.mpr he, Part.bind_some, Code.eval_curry, hc]

/-- The string `0 ^ r 1 y` runs the program with number `r` on the input `y`. -/
def stdU : Decompressor := fun p x =>
  (Denumerable.ofNat Code (hdr p)).eval (Nat.pair (Encodable.encode (rest p)) x)

theorem stdU_optimal : stdU.IsOptimal := by
  refine ⟨?_, fun V hV => ?_⟩
  · exact Code.eval_part.comp ((Primrec.ofNat Code).comp (primrec_hdr.comp fst)).to_comp
      (Primrec₂.natPair.comp (Primrec.encode.comp (primrec_rest.comp fst)) snd).to_comp
  · obtain ⟨c, hc⟩ := exists_code_dec V hV
    refine ⟨Encodable.encode c + 1, fun p => ⟨pack (Encodable.encode c) p, ?_, ?_⟩⟩
    · rw [length_pack]; omega
    · funext x
      rw [stdU, hdr_pack, rest_pack, Denumerable.ofNat_encode, hc]

/-- The same for program descriptions, which are read off from the value at `0`. -/
def stdD : Describer := fun p => (stdU p 0).map (Denumerable.ofNat Code)

theorem stdD_optimal : stdD.IsOptimal := by
  refine ⟨?_, fun V hV => ?_⟩
  · exact (stdU_optimal.1.comp Computable.id (Computable.const 0)).map
      ((Primrec.ofNat Code).comp snd).to_comp
  · have hV' : Partrec₂ fun (p : List Bool) (_ : ℕ) => (V p).map Encodable.encode :=
      (hV.comp Computable.fst).map (Primrec.encode.comp snd).to_comp
    obtain ⟨c, hc⟩ := stdU_optimal.2 _ hV'
    refine ⟨c, fun p e he => ?_⟩
    obtain ⟨q, hq, hu⟩ := hc p
    refine ⟨q, hq, ?_⟩
    rw [stdD, hu, Part.eq_some_iff.mpr he]
    simp

end OMA.P354905

theorem OMA.solution : type_of% @OMA.S_mo_354905_c2.main := by
  refine ⟨⟨_, OMA.P354905.stdU_optimal⟩, ⟨_, OMA.P354905.stdD_optimal⟩, fun U hU => ?_,
    fun D hD => ?_⟩
  · exact OMA.P354905.answers (OMA.P354905.sharper hU)
  · rw [← OMA.P354905.run_complexity]
    exact OMA.P354905.answers (OMA.P354905.sharper (OMA.P354905.run_optimal hD))
