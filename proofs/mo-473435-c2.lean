import OMAStatements.S_mo_473435_c2
import Mathlib

namespace P473435
open FirstOrder FirstOrder.Language OMA.S_mo_473435_c2

/-- binary relation of a structure -/
def r {M : Type} [Language.graph.Structure M] (x y : M) : Prop := Structure.RelMap adj ![x, y]

theorem hub_iff (M : Type) [Language.graph.Structure M] :
    M ⊨ hub ↔ ∃ x : M, ∀ y, ∃ z, r x z ∧ r z y := by
  simp [hub, R, r, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem los_iff (M : Type) [Language.graph.Structure M] :
    M ⊨ loopOrSink ↔ (∃ x : M, r x x) ∨ ∃ x : M, ∀ y, ¬ r x y := by
  simp [loopOrSink, R, r, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem ll_iff (M : Type) [Language.graph.Structure M] :
    M ⊨ loopless ↔ ∀ x : M, ¬ r x x := by
  simp [loopless, R, r, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem and_iff {L : FirstOrder.Language.{0, 0}} (φ ψ : L.Sentence) (M : Type) [L.Structure M] :
    M ⊨ (φ ⊓ ψ) ↔ M ⊨ φ ∧ M ⊨ ψ := by
  simp [Sentence.Realize, Formula.Realize]

theorem r_emb {M N : Type} [Language.graph.Structure M] [Language.graph.Structure N]
    (f : M ↪[Language.graph] N) (x y : M) : r (f x) (f y) ↔ r x y := by
  unfold r
  rw [← f.map_rel adj (![x, y])]
  have : f ∘ (![x, y]) = ![f x, f y] := by ext i; fin_cases i <;> rfl
  rw [this]

/-- structure given by a relation -/
abbrev mk {M : Type} (S : M → M → Prop) : Language.graph.Structure M where
  funMap := fun f => nomatch f
  RelMap | .adj => fun x => S (x 0) (x 1)

theorem r_mk {M : Type} (S : M → M → Prop) (x y : M) : @r M (mk S) x y ↔ S x y := Iff.rfl

def mkEmb {M N : Type} [Language.graph.Structure M] [Language.graph.Structure N]
    (f : M ↪ N) (h : ∀ x y, r (f x) (f y) ↔ r x y) : M ↪[Language.graph] N where
  toEmbedding := f
  map_fun' := fun f => nomatch f
  map_rel' := by
    rintro n ⟨⟩ x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have hy : f ∘ x = ![f (x 0), f (x 1)] := by ext i; fin_cases i <;> rfl
    have := h (x 0) (x 1)
    unfold r at this
    rw [← hx, ← hy] at this
    exact this

/-- add one point; `a b c` say whether `t R t`, `t R x`, `x R t` -/
def optRel {M : Type} [Language.graph.Structure M] (a b c : Prop) : Option M → Option M → Prop
  | none, none => a
  | none, some _ => b
  | some _, none => c
  | some x, some y => r x y

def addPt (M : Type) [Language.graph.Structure M] (a b c : Prop) : Ext Language.graph M where
  N := Option M
  str := mk (optRel a b c)
  emb := letI := mk (optRel (M := M) a b c); mkEmb Function.Embedding.some (fun _ _ => Iff.rfl)

section union
variable {L : FirstOrder.Language.{0, 0}} (C : Chain L)

noncomputable def toU (n : ℕ) : C.A n ↪[L] C.Union := DirectLimit.of L ℕ C.A C.map n

theorem toU_map (m n : ℕ) (h : m ≤ n) (x : C.A m) : toU C n (C.map m n h x) = toU C m x :=
  DirectLimit.of_f (G := C.A) (f := C.map)

theorem toU_f (n : ℕ) (x : C.A n) : toU C (n + 1) (C.f n x) = toU C n x := by
  rw [← toU_map C n (n + 1) (Nat.le_succ n) x]
  congr 1
  simp [Chain.map, Nat.leRecOn_succ']

theorem map_zero' (n : ℕ) (h : n ≤ n) (x : C.A n) : C.map n n h x = x :=
  DirectedSystem.map_self' (f := C.map) x

theorem map_succ' (m n : ℕ) (h : m ≤ n) (h' : m ≤ n + 1) (x : C.A m) :
    C.map m (n + 1) h' x = C.f n (C.map m n h x) := by
  simp [Chain.map, Nat.leRecOn_succ h]

theorem exists_toU (z : C.Union) : ∃ n x, toU C n x = z := DirectLimit.exists_of z

/-- the chain of structures with odd index -/
def odd : Chain L where
  A n := C.A (2 * n + 1)
  str n := C.str _
  f n := C.map (2 * n + 1) (2 * (n + 1) + 1) (by omega)

theorem odd_realize (φ : L.Sentence) (h : (odd C).Union ⊨ φ) : C.Union ⊨ φ := by
  have hc : ∀ n (x : C.A (2 * n + 1)), toU C (2 * (n + 1) + 1) ((odd C).f n x) = toU C (2 * n + 1) x :=
    fun n x => toU_map C _ _ _ x
  have hg : ∀ i j (hij : i ≤ j) (x : (odd C).A i),
      toU C (2 * j + 1) ((odd C).map i j hij x) = toU C (2 * i + 1) x := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro x; rw [map_zero']
    | succ j hij ih =>
      intro x
      rw [← ih x]
      have : (odd C).map i (j + 1) (by omega) x = (odd C).f j ((odd C).map i j hij x) :=
        map_succ' _ _ _ _ _ _
      rw [this]
      exact hc j _
  let F : (odd C).Union ↪[L] C.Union :=
    FirstOrder.Language.DirectLimit.lift L ℕ (odd C).A (odd C).map (fun i => toU C (2 * i + 1)) hg
  have hF : ∀ i (x : (odd C).A i), F (toU (odd C) i x) = toU C (2 * i + 1) x :=
    fun i x => FirstOrder.Language.DirectLimit.lift_of ..
  have hs : Function.Surjective F := by
    intro z
    obtain ⟨n, x, rfl⟩ := exists_toU C z
    refine ⟨toU (odd C) n (C.map n (2 * n + 1) (by omega) x), ?_⟩
    exact (hF n _).trans (toU_map C _ _ _ x)
  let E : (odd C).Union ≃[L] C.Union :=
    { Equiv.ofBijective F ⟨F.injective, hs⟩ with
      map_fun' := F.map_fun'
      map_rel' := F.map_rel' }
  exact (StrongHomClass.realize_sentence E φ).1 h
end union

/-- the criterion -/
theorem crit (L : FirstOrder.Language.{0, 0}) (φ ψ : L.Sentence) (hψ : ChainPreserved ψ)
    (h1 : ∀ (M : Type) [L.Structure M], M ⊨ ψ → M ⊨ φ)
    (h2 : ∀ (M : Type) [L.Structure M], M ⊨ φ → ∃ E : Ext L M, E.N ⊨ ψ) :
    StrategicallyPreserved φ := by
  classical
  let σ : Strategy L := fun _ M _ _ =>
    if h : M ⊨ φ then (h2 M h).choose else ⟨M, inferInstance, Embedding.refl L M⟩
  have hσ : ∀ (n : ℕ) (M : Type) [L.Structure M] (p : ℕ → Set M), M ⊨ φ → (σ n M p).N ⊨ ψ := by
    intro n M _ p h
    have : σ n M p = (h2 M h).choose := dif_pos h
    rw [this]
    exact (h2 M h).choose_spec
  refine ⟨σ, fun n M _ p h => h1 _ (hσ n M p h), fun C hC hF => h1 _ (odd_realize C ψ (hψ _ ?_))⟩
  intro n
  obtain ⟨e, -⟩ := hF (2 * n) (even_two_mul n)
  exact (StrongHomClass.realize_sentence e ψ).1 (hσ (2 * n) _ (C.past (2 * n)) (hC _))

/-- `(∃x x=x) ∧ ∀y∀y'∃z (yRz ∧ zRy')` -/
def dense : Language.graph.Sentence := (∃' ((&0 : Language.graph.Term (Empty ⊕ Fin 1)) =' &0)) ⊓ ∀' ∀' ∃' (R 0 2 ⊓ R 2 1)

theorem dense_iff (M : Type) [Language.graph.Structure M] :
    M ⊨ dense ↔ Nonempty M ∧ ∀ x y : M, ∃ z, r x z ∧ r z y := by
  simp [dense, R, r, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem hub_sp : StrategicallyPreserved hub := by
  refine crit _ _ dense ?_ ?_ ?_
  · intro C hC
    rw [dense_iff]
    refine ⟨⟨toU C 0 ((dense_iff _).1 (hC 0)).1.some⟩, fun x y => ?_⟩
    obtain ⟨m, x, rfl⟩ := exists_toU C x
    obtain ⟨n, y, rfl⟩ := exists_toU C y
    obtain ⟨z, h1, h2⟩ := ((dense_iff _).1 (hC (max m n))).2
      (C.map m _ (le_max_left m n) x) (C.map n _ (le_max_right m n) y)
    refine ⟨toU C _ z, ?_, ?_⟩
    · rw [← toU_map C m _ (le_max_left m n) x, r_emb]; exact h1
    · rw [← toU_map C n _ (le_max_right m n) y, r_emb]; exact h2
  · intro M _ h
    obtain ⟨⟨x⟩, h⟩ := (dense_iff _).1 h
    exact (hub_iff _).2 ⟨x, h x⟩
  · intro M _ _
    refine ⟨addPt M True True True, (dense_iff _).2 ⟨⟨(none : Option M)⟩, fun x y => ⟨(none : Option M), ?_, ?_⟩⟩⟩
    · rcases x with _ | x <;> trivial
    · rcases y with _ | y <;> trivial

def finChain : Chain Language.graph where
  A n := Fin (n + 1)
  str n := mk (fun x y => y ≤ x)
  f n := by
    letI := fun n : ℕ => mk (fun x y : Fin (n + 1) => y ≤ x)
    exact mkEmb ⟨Fin.castSucc, Fin.castSucc_injective _⟩ (fun _ _ => Iff.rfl)

theorem hub_ncp : ¬ ChainPreserved hub := by
  intro H
  have h := H finChain (fun n => (hub_iff _).2
    ⟨Fin.last n, fun y => ⟨Fin.last n, le_refl (Fin.last n), Fin.le_last y⟩⟩)
  let _ : Language.graph.Structure ℕ := mk (fun x y => y ≤ x)
  let g : ∀ n, finChain.A n ↪[Language.graph] ℕ := fun n => mkEmb Fin.valEmbedding (fun _ _ => Iff.rfl)
  have hg : ∀ i j (hij : i ≤ j) (x : finChain.A i), g j (finChain.map i j hij x) = g i x := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro x; rw [map_zero']
    | succ j hij ih =>
      intro x
      rw [← ih x]
      have : finChain.map i (j + 1) (by omega) x = finChain.f j (finChain.map i j hij x) :=
        map_succ' _ _ _ _ _ _
      rw [this]
      rfl
  let F : finChain.Union ↪[Language.graph] ℕ := FirstOrder.Language.DirectLimit.lift _ ℕ finChain.A finChain.map g hg
  have hF : ∀ i (x : finChain.A i), F (toU finChain i x) = g i x := fun i x => FirstOrder.Language.DirectLimit.lift_of ..
  obtain ⟨x, hx⟩ := (hub_iff _).1 h
  obtain ⟨z, h1, h2⟩ := hx (toU finChain (F x + 1) (Fin.last (F x + 1)))
  have h1' : F z ≤ F x := (r_emb F x z).2 h1
  have h2' : F (toU finChain (F x + 1) (Fin.last (F x + 1))) ≤ F z := (r_emb F _ _).2 h2
  have h3 : F x + 1 ≤ F z := (hF (F x + 1) (Fin.last (F x + 1))).symm.le.trans h2'
  omega

def loop : Language.graph.Sentence := ∃' R 0 0
theorem loop_iff (M : Type) [Language.graph.Structure M] : M ⊨ loop ↔ ∃ x : M, r x x := by
  simp [loop, R, r, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem los_sp : StrategicallyPreserved loopOrSink := by
  refine crit _ _ loop ?_ (fun M _ h => (los_iff _).2 (Or.inl ((loop_iff _).1 h))) ?_
  · intro C hC
    obtain ⟨x, hx⟩ := (loop_iff _).1 (hC 0)
    exact (loop_iff _).2 ⟨toU C 0 x, (r_emb _ _ _).2 hx⟩
  · intro M _ _
    exact ⟨addPt M True True True, (loop_iff _).2 ⟨(none : Option M), trivial⟩⟩

theorem ll_sp : StrategicallyPreserved loopless := by
  refine crit _ _ loopless ?_ (fun M _ h => h) (fun M _ h => ⟨⟨M, inferInstance, Embedding.refl _ M⟩, h⟩)
  intro C hC
  refine (ll_iff _).2 fun x hx => ?_
  obtain ⟨n, x, rfl⟩ := exists_toU C x
  exact (ll_iff _).1 (hC n) x ((r_emb _ _ _).1 hx)

/-- a position: current structure and the earlier ones as subsets -/
structure Pos where
  M : Type
  str : Language.graph.Structure M
  past : ℕ → Set M
instance (p : Pos) : Language.graph.Structure p.M := p.str

/-- the next structure: player 2 plays `σ`, player 1 adds a new sink above everything -/
def nxt (σ : Strategy Language.graph) (n : ℕ) (p : Pos) : Ext Language.graph p.M :=
  if Even n then σ n p.M p.past else addPt p.M False False True

def pos (σ : Strategy Language.graph) : ℕ → Pos
  | 0 => ⟨Unit, mk (fun _ _ => False), fun k => {_x | k = 0}⟩
  | n + 1 => ⟨(nxt σ n (pos σ n)).N, (nxt σ n (pos σ n)).str,
      fun k => {x | k = n + 1 ∨ ∃ y ∈ (pos σ n).past k, (nxt σ n (pos σ n)).emb y = x}⟩

def play (σ : Strategy Language.graph) : Chain Language.graph where
  A n := (pos σ n).M
  str n := (pos σ n).str
  f n := (nxt σ n (pos σ n)).emb

theorem past_eq (σ : Strategy Language.graph) (n : ℕ) : (play σ).past n = (pos σ n).past := by
  induction n with
  | zero =>
    funext k
    ext x
    constructor
    · rintro ⟨h, -⟩
      exact Nat.le_zero.1 h
    · intro h
      obtain rfl : k = 0 := h
      exact ⟨le_rfl, x, map_zero' _ _ _ _⟩
  | succ n ih =>
    funext k
    ext x
    constructor
    · rintro ⟨h, y, hy⟩
      rcases Nat.lt_or_ge n k with h' | h'
      · exact Or.inl (by omega)
      · refine Or.inr ⟨(play σ).map k n h' y, ?_, ?_⟩
        · rw [← ih]; exact ⟨h', y, rfl⟩
        · rw [← hy]
          exact (map_succ' (play σ) k n h' h y).symm
    · rintro (h | ⟨y, hy, hx⟩)
      · subst h
        exact ⟨le_rfl, x, map_zero' _ _ _ _⟩
      · rw [← ih] at hy
        obtain ⟨h', w, hw⟩ := hy
        refine ⟨by omega, w, ?_⟩
        rw [← hx, ← hw]
        exact map_succ' (play σ) k n h' _ w

theorem conj_nsp : ¬ StrategicallyPreserved (loopOrSink ⊓ loopless) := by
  rintro ⟨σ, hleg, hwin⟩
  have hiff : ∀ (M : Type) [Language.graph.Structure M],
      M ⊨ (loopOrSink ⊓ loopless) ↔ (∀ x : M, ¬ r x x) ∧ ∃ x : M, ∀ y, ¬ r x y := by
    intro M _
    rw [and_iff, los_iff, ll_iff]
    constructor
    · rintro ⟨⟨x, hx⟩ | h, h'⟩
      · exact absurd hx (h' x)
      · exact ⟨h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨Or.inr h, h'⟩
  have hnE : ∀ n, Even n → nxt σ n (pos σ n) = σ n (pos σ n).M (pos σ n).past := fun n h => if_pos h
  have hnO : ∀ n, ¬ Even n → nxt σ n (pos σ n) = addPt (pos σ n).M False False True := fun n h => if_neg h
  have hmod : ∀ n, (play σ).A n ⊨ (loopOrSink ⊓ loopless) := by
    intro n
    induction n with
    | zero => exact (hiff _).2 ⟨fun _ h => h, ⟨(), fun _ h => h⟩⟩
    | succ n ih =>
      change (nxt σ n (pos σ n)).N ⊨ (loopOrSink ⊓ loopless)
      by_cases h : Even n
      · rw [hnE n h]; exact hleg n _ _ ih
      · rw [hnO n h]
        refine (hiff _).2 ⟨?_, (none : Option _), ?_⟩
        · rintro (_ | x) hx
          · exact hx
          · exact ((hiff _).1 ih).1 x hx
        · rintro (_ | x) hx <;> exact hx
  have hfol : Follows (play σ) σ := by
    intro n hn
    rw [past_eq]
    have h := hnE n hn
    change ∃ e : (σ n (pos σ n).M (pos σ n).past).N ≃[Language.graph] (nxt σ n (pos σ n)).N,
      ∀ x, e ((σ n (pos σ n).M (pos σ n).past).emb x) = (nxt σ n (pos σ n)).emb x
    rw [h]
    exact ⟨Language.Equiv.refl _ _, fun x => rfl⟩
  have hodd : ∀ n, ¬ Even n → ∀ x : (play σ).A n, ∃ t : (play σ).A (n + 1), r ((play σ).f n x) t := by
    intro n hn
    change ∀ x : (pos σ n).M, ∃ t : (nxt σ n (pos σ n)).N, r ((nxt σ n (pos σ n)).emb x) t
    rw [hnO n hn]
    exact fun x => ⟨(none : Option _), trivial⟩
  obtain ⟨-, x, hx⟩ := (hiff _).1 (hwin _ hmod hfol)
  obtain ⟨n, x, rfl⟩ := exists_toU _ x
  obtain ⟨t, ht⟩ := hodd (2 * n + 1) (by simp) ((play σ).map n (2 * n + 1) (by omega) x)
  apply hx (toU _ _ t)
  rw [← toU_map (play σ) n (2 * n + 1) (by omega) x, ← toU_f, r_emb]
  exact ht

end P473435

theorem OMA.solution : type_of% @OMA.S_mo_473435_c2.main :=
  ⟨⟨P473435.hub_sp, P473435.hub_ncp⟩, ⟨P473435.los_sp, P473435.ll_sp, P473435.conj_nsp⟩, P473435.crit⟩
