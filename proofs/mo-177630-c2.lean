import OMAStatements.S_mo_177630_c2

open OMA.S_mo_177630_c2 Filter
noncomputable section
namespace AdjProof

theorem characterize (X : Type) (a : X → X → X) :
    Adjunction a ↔ Translations a := by
  constructor
  · rintro ⟨hi, hc, ha⟩
    refine ⟨fun y => funext fun x => hi x y, fun y z x => hc x z y, ?_⟩
    intro x y
    ext z
    change a (a x y) z = a x y ↔ z = y ∨ a x z = x
    constructor
    · exact fun h => (ha x y z h).symm
    · rintro (rfl | h)
      · exact hi _ _
      · rw [hc, h]
  · rintro ⟨hi, hc, ha⟩
    refine ⟨fun x y => congrFun (hi y) x, fun x y z => hc z y x, ?_⟩
    intro x y z h
    have hz : z ∈ {t | a (a x y) t = a x y} := h
    exact Or.symm ((Set.ext_iff.mp (ha x y) z).mp hz)

/- Code each finite set by a number strictly above all its members. -/
def code (x : Finset ℕ) := Nat.pair (x.sup id + 1) (Encodable.encode x)

theorem high (x : Finset ℕ) : x.sup id < code x :=
  Nat.left_le_pair _ _

theorem inj : Function.Injective code := by
  intro x y h
  exact Encodable.encode_injective (Nat.pair_eq_pair.mp h).2

inductive Gen : Finset ℕ → Prop
  | base : Gen ∅
  | step {x y} : Gen x → Gen y → Gen (insert (code y) x)

def H : Alg where
  X := {x // Gen x}
  e := ⟨∅, .base⟩
  a x y := ⟨insert (code y.val) x.val, .step x.property y.property⟩

def val (x : H.X) : Finset ℕ := x.val

theorem mem (x y : H.X) : H.a x y = x ↔ code (val y) ∈ val x := by
  constructor
  · intro h
    exact Finset.insert_eq_self.mp (congrArg val h)
  · intro h
    exact Subtype.ext (Finset.insert_eq_self.mpr h)

theorem normalH : Normal H := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    exact (mem _ _).2 (Finset.mem_insert_self _ _)
  · intro x y z
    apply Subtype.ext
    exact Finset.insert_comm _ _ _
  · intro x y z h
    rcases Finset.mem_insert.mp ((mem _ _).1 h) with he | he
    · exact Or.inr (Subtype.ext (inj he))
    · exact Or.inl ((mem _ _).2 he)
  · intro x h
    have hm : code (val x) ∈ val x := by
      have ht : code (val x) ∈ val (H.a H.e x) := Finset.mem_insert_self _ _
      rwa [h] at ht
    exact (high (val x)).not_ge (Finset.le_sup (f := id) hm)

theorem indH : Induction H := by
  intro P he hs x
  obtain ⟨s, h⟩ := x
  induction h with
  | base => exact he
  | step hx hy ihx ihy => exact hs ⟨_, hx⟩ ⟨_, hy⟩ ihx ihy

def U := Ultrafilter.of (atTop : Filter ℕ)
abbrev L : Filter ℕ := U.toFilter

def B : Alg where
  X := Germ L H.X
  e := Germ.ofFun (fun _ : ℕ => H.e)
  a := Germ.map₂ H.a

def seq (f : ℕ → H.X) : B.X := Germ.ofFun f

theorem eqSeq {f g : ℕ → H.X} : seq f = seq g ↔ ∀ᶠ n in L, f n = g n :=
  Germ.coe_eq

theorem op (f g : ℕ → H.X) :
    B.a (seq f) (seq g) = seq (fun n => H.a (f n) (g n)) := rfl

theorem normalB : Normal B := by
  obtain ⟨⟨hi, hc, ha⟩, hn⟩ := normalH
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    refine Germ.inductionOn₂ x y ?_
    intro f g
    exact (eqSeq (f := fun n => H.a (H.a (f n) (g n)) (g n))
      (g := fun n => H.a (f n) (g n))).2 (.of_forall fun n => hi _ _)
  · intro x y z
    refine Germ.inductionOn₃ x y z ?_
    intro f g k
    change B.a (B.a (seq f) (seq g)) (seq k) = B.a (B.a (seq f) (seq k)) (seq g)
    simp only [op, eqSeq]
    exact .of_forall fun n => hc _ _ _
  · intro x y z
    refine Germ.inductionOn₃ x y z ?_
    intro f g k
    change B.a (B.a (seq f) (seq g)) (seq k) = B.a (seq f) (seq g) →
      B.a (seq f) (seq k) = seq f ∨ seq k = seq g
    simp only [op, eqSeq]
    intro h
    apply (Ultrafilter.eventually_or (f := U)).mp
    exact h.mono fun n hn' => ha _ _ _ hn'
  · intro x
    refine Germ.inductionOn x ?_
    intro f h
    have hh := (eqSeq (f := fun n => H.a H.e (f n)) (g := f)).mp h
    obtain ⟨n, he⟩ := hh.exists
    exact hn _ he

theorem transfer (q : Clause) (h : Holds H q) : Holds B q := by
  intro v
  have rep : ∀ i, ∃ f, v i = seq f := fun i =>
    Germ.inductionOn (v i) (p := fun x => ∃ f, x = seq f) fun f => ⟨f, rfl⟩
  choose f hf using rep
  let w := fun n i => f i n
  have ev (t : Term) : eval B v t = seq (fun n => eval H (w n) t) := by
    induction t with
    | var i => exact hf i
    | zero => rfl
    | adj s t hs ht => simp only [eval, hs, ht, op]
  simp only [ev, eqSeq]
  intro hp
  have hp' : ∀ᶠ n in L, ∀ j, eval H (w n) (q.hyp j).1 = eval H (w n) (q.hyp j).2 :=
    eventually_all.mpr hp
  exact hp'.mono fun n hn => h (w n) hn

def tower : ℕ → H.X
  | 0 => H.e
  | n+1 => H.a (tower n) (tower n)

theorem grows (n : ℕ) : n ≤ (val (tower n)).sup id := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hm : code (val (tower n)) ∈ val (tower (n+1)) := Finset.mem_insert_self _ _
    exact le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt ih (high _)))
      (Finset.le_sup (f := id) hm)

theorem containsTower (n m : ℕ) (h : n < m) :
    H.a (tower m) (tower n) = tower m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [mem]
    apply Finset.mem_insert.mpr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hl | rfl
    · exact Or.inr ((mem _ _).mp (ih hl))
    · exact Or.inl rfl

def diag (x : H.X) := seq (fun _ => x)

theorem absorbs (n : ℕ) : B.a (seq tower) (diag (tower n)) = seq tower := by
  unfold diag
  rw [op, eqSeq]
  exact ((eventually_gt_atTop n).filter_mono (Ultrafilter.of_le atTop)).mono
    fun m hm => containsTower n m hm

theorem impossible (x : H.X) (h : ∀ n, H.a x (tower n) = x) : False := by
  let n := (val x).sup id
  have ht : n < code (val (tower n)) := lt_of_le_of_lt (grows n) (high _)
  exact ht.not_ge (Finset.le_sup (f := id) ((mem _ _).mp (h n)))

theorem notInd : ¬ Induction B := by
  intro hi
  have d := hi (fun x => ∃ y, x = diag y) ⟨H.e, rfl⟩ (by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨H.a x y, rfl⟩) (seq tower)
  obtain ⟨x, hx⟩ := d
  apply impossible x
  intro n
  have he := absorbs n
  rw [hx] at he
  unfold diag at he
  rw [op, eqSeq] at he
  exact he.exists.choose_spec

theorem notFree (S : Type) (i : S → B.X) : ¬ FreeOn B S i := by
  intro hf
  obtain ⟨f, ⟨he, ha, _⟩, _⟩ := hf H normalH (fun _ => H.e)
  have fix (n : ℕ) : f (diag (tower n)) = tower n := by
    induction n with
    | zero => exact he
    | succ n ih =>
      change f (B.a (diag (tower n)) (diag (tower n))) = H.a (tower n) (tower n)
      rw [ha, ih]
  apply impossible (f (seq tower))
  intro n
  have h := congrArg f (absorbs n)
  rwa [ha, fix] at h

end AdjProof
open AdjProof

theorem OMA.solution : type_of% @OMA.S_mo_177630_c2.main := by
  refine ⟨characterize, ⟨B, normalB, notFree⟩, ?_⟩
  rintro ⟨T, h⟩
  exact notInd ((h B normalB).mpr fun q hq =>
    transfer q ((h H normalH).mp indH q hq))

