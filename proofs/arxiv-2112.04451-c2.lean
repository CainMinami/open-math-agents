import OMAStatements.S_arxiv_2112_04451_c2
import Mathlib

/-!
Proof of arxiv-2112.04451-c2. Source of the argument: L. Bienvenu, V. Delle Rose, W. Merkle, Relativized depth,
https://arxiv.org/abs/2112.04451 (theorem of the section on K-trivial oracles, and the remark on computable oracles).
The universal prefix-free oracle machine is the usual one: a program is `1^e 0 ρ`, and the axioms enumerated by the
partial recursive function with index `e` are accepted one after another as long as the domain stays prefix-free.
-/

namespace C2_2112
open OMA.S_arxiv_2112_04451_c2 Encodable

abbrev Str := List Bool

lemma pre_length (X : ℕ → Bool) (n : ℕ) : (pre X n).length = n := by simp [pre]

lemma pre_add (X : ℕ → Bool) (m n : ℕ) : ∃ β, pre X (m + n) = pre X m ++ β := by
  refine ⟨(List.range n).map (fun i => X (m + i)), ?_⟩
  simp [pre, List.range_add]

lemma pre_le (X : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : ∃ β, pre X n = pre X m ++ β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact pre_add X m k

lemma take_pre (X : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : (pre X n).take m = pre X m := by
  obtain ⟨β, hβ⟩ := pre_le X h
  rw [hβ, List.take_append_of_le_length (by rw [pre_length]), List.take_of_length_le (by rw [pre_length])]

lemma pers {M : Str → Str → Option Str} (hM : IsOracleMachine M) (A : ℕ → Bool) {m n : ℕ} (h : m ≤ n) {ρ x}
    (hx : M (pre A m) ρ = some x) : M (pre A n) ρ = some x := by
  obtain ⟨β, hβ⟩ := pre_le A h
  rw [hβ]; exact hM.persists _ _ _ _ hx

lemma pre_computable {A : ℕ → Bool} (hA : Computable A) : Computable (pre A) := by
  have h : Computable (fun n : ℕ => (Nat.rec [] (fun i l => l ++ [A i]) n : Str)) :=
    Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ => ([] : Str))
      (h := fun _ (p : ℕ × Str) => p.2 ++ [A p.1]) Computable.id (Computable.const _)
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd)))
  refine h.of_eq fun n => ?_
  induction n with
  | zero => simp [pre]
  | succ n ih => simp only [ih]; simp [pre, List.range_succ]

/-! ### Comparing complexities -/

section main
variable {U : Str → Str → Option Str}

lemma red (hU : IsUniversal U) {P : ℕ → Bool} (hP : Computable P) (B : ℕ → Bool) :
    ∃ c : ℕ, (∀ σ, K U B σ ≤ K U P σ + c) ∧
      ∀ t, Computable t → Monotone t → ∃ t', Computable t' ∧ Monotone t' ∧
        ∀ σ, Kt U B t' σ ≤ Kt U P t σ + c := by
  have hM : IsOracleMachine (fun α ρ => U (pre P α.length) ρ) := by
    refine ⟨?_, ?_, ?_⟩
    · exact hU.machine.computable.comp (((pre_computable hP).comp Computable.list_length).comp Computable.fst)
        Computable.snd
    · intro α β ρ x h
      refine pers hU.machine P ?_ h
      simp
    · intro α ρ x h
      have := hU.machine.reads _ _ _ h
      rwa [pre_length] at this
  have hpf : IsPrefixFree (fun α ρ => U (pre P α.length) ρ) := by
    intro α ρ ρ' x x' h h' hp
    exact hU.prefixFree _ _ _ _ _ h h' hp
  obtain ⟨τ, h, hc, hm, hs⟩ := hU.simulates _ hM hpf
  refine ⟨τ.length, ?_, ?_⟩
  · intro σ
    unfold K
    rw [ENat.iInf_add]
    refine le_iInf fun ρ => ?_
    by_cases hρ : Halts U P ρ σ
    · obtain ⟨s, hs'⟩ := hρ
      have h1 : Halts U B (τ ++ ρ) σ := by
        refine ⟨h s, (hs B ρ σ).2 s ?_⟩
        simpa [pre_length] using hs'
      refine (iInf₂_le (τ ++ ρ) h1).trans ?_
      have : (⨅ (_ : ρ ∈ {ρ : List Bool | Halts U P ρ σ}), (ρ.length : ℕ∞)) = ρ.length := by
        rw [iInf_pos]; exact ⟨s, hs'⟩
      rw [this]; push_cast [List.length_append]; rw [add_comm]
    · have : (⨅ (_ : ρ ∈ {ρ : List Bool | Halts U P ρ σ}), (ρ.length : ℕ∞)) = ⊤ := by
        rw [iInf_neg]; exact hρ
      rw [this]; simp
  · intro t ht htm
    refine ⟨fun n => h (t n), hc.comp ht, hm.comp htm, fun σ => ?_⟩
    unfold Kt
    rw [ENat.iInf_add]
    refine le_iInf fun ρ => ?_
    by_cases hρ : U (pre P (t σ.length)) ρ = some σ
    · have h1 : U (pre B (h (t σ.length))) (τ ++ ρ) = some σ := by
        refine (hs B ρ σ).2 _ ?_
        simpa [pre_length] using hρ
      refine (iInf₂_le (τ ++ ρ) h1).trans ?_
      have : (⨅ (_ : ρ ∈ {ρ : List Bool | U (pre P (t σ.length)) ρ = some σ}), (ρ.length : ℕ∞)) = ρ.length := by
        rw [iInf_pos]; exact hρ
      rw [this]; push_cast [List.length_append]; rw [add_comm]
    · have : (⨅ (_ : ρ ∈ {ρ : List Bool | U (pre P (t σ.length)) ρ = some σ}), (ρ.length : ℕ∞)) = ⊤ := by
        rw [iInf_neg]; exact hρ
      rw [this]; simp

lemma transfer {A B X : ℕ → Bool} {c c' : ℕ} (h1 : ∀ σ, K U B σ ≤ K U A σ + c')
    (h2 : ∀ t, Computable t → Monotone t → ∃ t', Computable t' ∧ Monotone t' ∧
        ∀ σ, Kt U A t' σ ≤ Kt U B t σ + c) (hX : DeepRel U A X) : DeepRel U B X := by
  intro t ht htm d
  obtain ⟨t', ht', htm', hle⟩ := h2 t ht htm
  filter_upwards [hX t' ht' htm' (d + c + c')] with n hn
  have h3 := (hn.trans (hle _))
  have h4 : K U B (pre X n) + d + c ≤ Kt U B t (pre X n) + c := by
    calc K U B (pre X n) + d + c ≤ K U A (pre X n) + c' + d + c := by gcongr; exact h1 _
      _ = K U A (pre X n) + ((d + c + c' : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ _ := h3
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top c)).1 h4

lemma emptyC : Computable emptyOracle := Computable.const _

lemma ktrivial_of_low (hU : IsUniversal U) {A : ℕ → Bool} (hA : LowForK U A) : KTrivial U A := by
  have hM : IsOracleMachine (fun α ρ => (U α ρ).bind fun τ =>
      if τ.length ≤ α.length then some (α.take τ.length) else none) := by
    refine ⟨?_, ?_, ?_⟩
    · refine Computable.option_bind hU.machine.computable ?_
      refine Primrec.to_comp (f := fun q : (Str × Str) × Str =>
        if q.2.length ≤ q.1.1.length then some (q.1.1.take q.2.length) else none) ?_
      refine Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) ?_ (Primrec.const _)
      exact Primrec.option_some.comp (Primrec.list_take.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst))
    · intro α β ρ x h
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨τ, h1, h2⟩ := h
      refine ⟨τ, hU.machine.persists _ _ _ _ h1, ?_⟩
      split_ifs at h2 with h3
      rw [if_pos (by simp; omega), List.take_append_of_le_length h3]; exact h2
    · intro α ρ x h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨τ, h1, h2⟩ := h
      exact hU.machine.reads _ _ _ h1
  have hpf : IsPrefixFree (fun α ρ => (U α ρ).bind fun τ =>
      if τ.length ≤ α.length then some (α.take τ.length) else none) := by
    intro α ρ ρ' x x' h h' hp
    simp only [Option.bind_eq_some_iff] at h h'
    obtain ⟨τ, h1, h2⟩ := h
    obtain ⟨τ', h1', h2'⟩ := h'
    exact hU.prefixFree _ _ _ _ _ h1 h1' hp
  obtain ⟨τ, h, hc, hm, hs⟩ := hU.simulates _ hM hpf
  obtain ⟨c1, h1, -⟩ := red hU emptyC A
  obtain ⟨c2, h2⟩ := hA
  refine ⟨c1 + τ.length + c2, fun n => ?_⟩
  have h3 : K U A (pre A n) ≤ K U A (List.replicate n true) + τ.length := by
    unfold K
    rw [ENat.iInf_add]
    refine le_iInf fun ρ => ?_
    by_cases hρ : Halts U A ρ (List.replicate n true)
    · have hh : Halts U A (τ ++ ρ) (pre A n) := by
        obtain ⟨s, hs'⟩ := hρ
        refine (hs A ρ _).1.2 ⟨max s n, ?_⟩
        have h5 := pers hU.machine A (le_max_left s n) hs'
        change ((U (pre A (max s n)) ρ).bind fun τ =>
          if τ.length ≤ (pre A (max s n)).length then some ((pre A (max s n)).take τ.length) else none) = _
        rw [h5]
        simp [pre_length, take_pre]
      refine (iInf₂_le (τ ++ ρ) hh).trans ?_
      have : (⨅ (_ : ρ ∈ {ρ : List Bool | Halts U A ρ (List.replicate n true)}), (ρ.length : ℕ∞))
          = ρ.length := by
        rw [iInf_pos]; exact hρ
      rw [this]; push_cast [List.length_append]; rw [add_comm]
    · have : (⨅ (_ : ρ ∈ {ρ : List Bool | Halts U A ρ (List.replicate n true)}), (ρ.length : ℕ∞)) = ⊤ := by
        rw [iInf_neg]; exact hρ
      rw [this]; simp
  calc K U emptyOracle (pre A n) ≤ K U A (pre A n) + c2 := h2 _
    _ ≤ K U A (List.replicate n true) + τ.length + c2 := by gcongr
    _ ≤ K U emptyOracle (List.replicate n true) + c1 + τ.length + c2 := by gcongr; exact h1 _
    _ = _ := by push_cast; ring

lemma part1 (hU : IsUniversal U) (A : ℕ → Bool) (hA : LowForK U A) :
    KTrivial U A ∧ ∀ X, DeepRel U A X → Deep U X := by
  refine ⟨ktrivial_of_low hU hA, fun X hX => ?_⟩
  obtain ⟨c, -, h2⟩ := red hU emptyC A
  obtain ⟨c', h1⟩ := hA
  exact transfer h1 h2 hX

lemma part2 (hU : IsUniversal U) (A : ℕ → Bool) (hA : Computable A) :
    LowForK U A ∧ KTrivial U A ∧ ∀ X, DeepRel U A X ↔ Deep U X := by
  obtain ⟨c, h1, h2⟩ := red hU hA emptyOracle
  obtain ⟨c', h1', -⟩ := red hU emptyC A
  have hl : LowForK U A := ⟨c, h1⟩
  exact ⟨hl, (part1 hU A hl).1, fun X => ⟨(part1 hU A hl).2 X, fun hX => transfer h1' h2 hX⟩⟩

end main

/-! ### A universal prefix-free oracle machine exists -/

open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)

/-- Decode an optional string. -/
def dec (m : ℕ) : Option Str := (decode m : Option (Option Str)).bind id

/-- The axiom offered at stage `n`. -/
def cand (c : Code) (α : Str) (n : ℕ) : Option (Str × Str) :=
  (decode n : Option (ℕ × ℕ × Str)).bind fun q =>
    ((evaln q.1 c (encode (α.take (min q.2.1 n), q.2.2))).bind dec).map fun x => (q.2.2, x)

/-- Two strings are comparable. -/
def Comp (p q : Str × Str) : Prop := p.1 <+: q.1 ∨ q.1 <+: p.1

instance : DecidableRel Comp := fun p q => by unfold Comp; infer_instance

/-- Accept an axiom unless its program is comparable with an earlier one. -/
def add (L : List (Str × Str)) (o : Option (Str × Str)) : List (Str × Str) :=
  match o with
  | none => L
  | some p => if ∃ q ∈ L, Comp q p then L else p :: L

/-- The axioms accepted before stage `n`. -/
def acc (c : Code) (α : Str) (n : ℕ) : List (Str × Str) :=
  Nat.rec [] (fun i L => add L (cand c α i)) n

/-- The universal machine. -/
def Univ (α π : Str) : Option Str :=
  if π.idxOf false < π.length ∧ π.length ≤ α.length then
    (acc (Denumerable.ofNat Code (π.idxOf false)) α α.length).lookup (π.drop (π.idxOf false + 1))
  else none

lemma prefix_primrec : PrimrecRel (fun a b : Str => a <+: b) := by
  have h : PrimrecRel (fun a b : Str => b.take a.length = a) :=
    Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd) Primrec.fst
  refine h.of_eq fun a b => ?_
  rw [List.prefix_iff_eq_take]; exact eq_comm

lemma comp_primrec : PrimrecRel Comp := by
  have h1 : PrimrecPred (fun p : (Str × Str) × (Str × Str) => p.1.1 <+: p.2.1) :=
    prefix_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h2 : PrimrecPred (fun p : (Str × Str) × (Str × Str) => p.2.1 <+: p.1.1) :=
    prefix_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  exact h1.or h2

lemma add_primrec : Primrec₂ add := by
  have h : Primrec (fun p : List (Str × Str) × Option (Str × Str) =>
      (Option.casesOn p.2 p.1 (fun a => if ∃ q ∈ p.1, Comp q a then p.1 else a :: p.1) : List (Str × Str))) := by
    refine Primrec.option_casesOn Primrec.snd Primrec.fst ?_
    refine Primrec.ite ?_ (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    exact (comp_primrec.exists_mem_list).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  refine h.of_eq fun p => ?_
  rcases p with ⟨L, _ | a⟩ <;> rfl

lemma dec_primrec : Primrec dec := Primrec.option_bind Primrec.decode Primrec.snd

lemma run_primrec : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) =>
    evaln p.2.1 p.1.1.1 (encode (p.1.1.2.take (min p.2.2.1 p.1.2), p.2.2.2))) := by
  have h1 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h2 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) => p.1.2) := Primrec.snd.comp Primrec.fst
  have h3 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have h4 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h5 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have h6 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) => p.2.1) := Primrec.fst.comp Primrec.snd
  have h7 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) => p.1.1.2.take (min p.2.2.1 p.1.2)) :=
    Primrec.list_take.comp (Primrec.nat_min.comp h1 h2) h3
  have h8 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) =>
      encode (p.1.1.2.take (min p.2.2.1 p.1.2), p.2.2.2)) := Primrec.encode.comp (Primrec.pair h7 h4)
  exact Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair h6 h5) h8)

lemma cand_primrec : Primrec (fun p : (Code × Str) × ℕ => cand p.1.1 p.1.2 p.2) := by
  have h1 : Primrec (fun p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str) =>
      (evaln p.2.1 p.1.1.1 (encode (p.1.1.2.take (min p.2.2.1 p.1.2), p.2.2.2))).bind dec) :=
    Primrec.option_bind run_primrec (dec_primrec.comp Primrec.snd)
  have h2 : Primrec₂ (fun (p : ((Code × Str) × ℕ) × (ℕ × ℕ × Str)) (x : Str) => (p.2.2.2, x)) :=
    Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact Primrec.option_bind (Primrec.decode.comp Primrec.snd) (Primrec.option_map h1 h2)

lemma step_gen (C : (Code × Str) × ℕ → Option (Str × Str)) (hC : Primrec C)
    (D : List (Str × Str) → Option (Str × Str) → List (Str × Str)) (hD : Primrec₂ D) :
    Primrec (fun p : (Code × Str) × ℕ => (Nat.rec [] (fun i L => D L (C (p.1, i))) p.2 : List (Str × Str))) := by
  have h1 : Primrec (fun r : ((Code × Str) × ℕ) × (ℕ × List (Str × Str)) => ((r.1.1, r.2.1) : (Code × Str) × ℕ)) :=
    Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h2 : Primrec₂ (fun (p : (Code × Str) × ℕ) (q : ℕ × List (Str × Str)) => D q.2 (C (p.1, q.1))) :=
    hD.comp (Primrec.snd.comp Primrec.snd) (hC.comp h1)
  exact Primrec.nat_rec' (f := fun p : (Code × Str) × ℕ => p.2) (g := fun _ => ([] : List (Str × Str)))
    Primrec.snd (Primrec.const _) h2

lemma acc_primrec : Primrec (fun p : (Code × Str) × ℕ => acc p.1.1 p.1.2 p.2) :=
  step_gen (fun p => cand p.1.1 p.1.2 p.2) cand_primrec add add_primrec

lemma univ_primrec : Primrec₂ Univ := by
  have hidx : Primrec (fun p : Str × Str => p.2.idxOf false) :=
    Primrec.list_idxOf.comp (Primrec.const false) Primrec.snd
  have h1 : Primrec (fun p : Str × Str =>
      (((Denumerable.ofNat Code (p.2.idxOf false), p.1), p.1.length) : (Code × Str) × ℕ)) :=
    Primrec.pair (Primrec.pair ((Primrec.ofNat Code).comp hidx) Primrec.fst) (Primrec.list_length.comp Primrec.fst)
  have h2 : Primrec (fun p : Str × Str => acc (Denumerable.ofNat Code (p.2.idxOf false)) p.1 p.1.length) :=
    acc_primrec.comp h1
  have h3 : Primrec (fun p : Str × Str => p.2.drop (p.2.idxOf false + 1)) :=
    Primrec.list_drop.comp (Primrec.succ.comp hidx) Primrec.snd
  have h4 : Primrec (fun p : Str × Str =>
      (acc (Denumerable.ofNat Code (p.2.idxOf false)) p.1 p.1.length).lookup (p.2.drop (p.2.idxOf false + 1))) :=
    (Primrec.listLookup.comp h3 h2).of_eq fun p => by
      rw [show (instBEqOfDecidableEq : BEq Str) = List.instBEq from lawful_beq_subsingleton _ _]
  refine Primrec.ite ?_ h4 (Primrec.const _)
  exact (Primrec.nat_lt.comp hidx (Primrec.list_length.comp Primrec.snd)).and
      (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst))

/-! Combinatorics of the accepted axioms. -/

lemma mem_add {L o p} (h : p ∈ add L o) : p ∈ L ∨ o = some p := by
  unfold add at h
  split at h
  · exact Or.inl h
  · split_ifs at h
    · exact Or.inl h
    · rcases List.mem_cons.1 h with h | h
      · right; rw [h]
      · exact Or.inl h

lemma sub_add {L o p} (h : p ∈ L) : p ∈ add L o := by
  unfold add
  split
  · exact h
  · split_ifs
    · exact h
    · exact List.mem_cons_of_mem _ h

lemma acc_mono (c α) {m n : ℕ} (h : m ≤ n) {p} (hp : p ∈ acc c α m) : p ∈ acc c α n := by
  induction n, h using Nat.le_induction with
  | base => exact hp
  | succ n _ ih => exact sub_add ih

lemma acc_sound (c α) {n : ℕ} {p} (hp : p ∈ acc c α n) : ∃ i < n, cand c α i = some p := by
  induction n with
  | zero => simp [acc] at hp
  | succ n ih =>
    rcases mem_add hp with h | h
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, h⟩

lemma acc_free (c α) (n : ℕ) : ∀ p ∈ acc c α n, ∀ q ∈ acc c α n, p.1 <+: q.1 → p = q := by
  induction n with
  | zero => intro p hp; simp [acc] at hp
  | succ n ih =>
    have e : acc c α (n + 1) = add (acc c α n) (cand c α n) := rfl
    rw [e]
    unfold add
    split
    · exact ih
    · rename_i r _
      split_ifs with h
      · exact ih
      · push Not at h
        intro p hp q hq hpq
        rcases List.mem_cons.1 hp with hp' | hp' <;> rcases List.mem_cons.1 hq with hq' | hq'
        · rw [hp', hq']
        · subst hp'; exact absurd (Or.inr hpq) (h q hq')
        · subst hq'; exact absurd (Or.inl hpq) (h p hp')
        · exact ih p hp' q hq' hpq

lemma cand_congr (c : Code) (α β : Str) {n : ℕ} (h : n ≤ α.length) : cand c (α ++ β) n = cand c α n := by
  unfold cand
  refine congrArg _ (funext fun q => ?_)
  rw [List.take_append_of_le_length ((min_le_right _ _).trans h)]

lemma acc_congr (c : Code) (α β : Str) {n : ℕ} (h : n ≤ α.length) : acc c (α ++ β) n = acc c α n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add (acc c (α ++ β) n) (cand c (α ++ β) n) = add (acc c α n) (cand c α n)
    rw [ih (by omega), cand_congr c α β (by omega)]

lemma lookup_mem {L : List (Str × Str)} {k x} (h : L.lookup k = some x) : (k, x) ∈ L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases a with ⟨a, b⟩
    rw [List.lookup_cons] at h
    by_cases hk : k = a
    · subst hk; simp at h; simp [h]
    · have : (k == a) = false := by simpa using hk
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

lemma mem_lookup {L : List (Str × Str)} (hL : ∀ p ∈ L, ∀ q ∈ L, p.1 <+: q.1 → p = q) {k x}
    (h : (k, x) ∈ L) : L.lookup k = some x := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases a with ⟨a, b⟩
    rw [List.lookup_cons]
    by_cases hk : k = a
    · subst hk
      have := hL _ h (k, b) (by simp) (List.prefix_refl _)
      simp at this; simp [this]
    · have h' : (k == a) = false := by simpa using hk
      rw [h']
      refine ih (fun p hp q hq => hL p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) ?_
      rcases List.mem_cons.1 h with h | h
      · simp at h; exact absurd h.1 hk
      · exact h

lemma univ_iff {α π x : Str} : Univ α π = some x ↔
    (π.idxOf false < π.length ∧ π.length ≤ α.length) ∧
      (π.drop (π.idxOf false + 1), x) ∈ acc (Denumerable.ofNat Code (π.idxOf false)) α α.length := by
  unfold Univ
  split_ifs with h
  · simp only [h, true_and, and_self]
    exact ⟨lookup_mem, mem_lookup (acc_free _ _ _)⟩
  · simp [h]

lemma univ_machine : IsOracleMachine Univ := by
  refine ⟨univ_primrec.to_comp, ?_, ?_⟩
  · intro α β ρ x h
    rw [univ_iff] at h ⊢
    refine ⟨⟨h.1.1, by simp; omega⟩, ?_⟩
    refine acc_mono _ _ (m := α.length) (by simp) ?_
    rw [acc_congr _ _ _ le_rfl]
    exact h.2
  · intro α ρ x h
    rw [univ_iff] at h
    exact h.1.2

lemma univ_prefixFree : IsPrefixFree Univ := by
  rintro α ρ ρ' x x' h h' ⟨r, rfl⟩
  rw [univ_iff] at h h'
  have hm : false ∈ ρ := List.idxOf_lt_length_iff.1 h.1.1
  have hi : (ρ ++ r).idxOf false = ρ.idxOf false := List.idxOf_append_of_mem hm
  have h2 := h'.2
  rw [hi, List.drop_append_of_le_length (by have := h.1.1; omega)] at h2
  have := acc_free _ _ _ _ h.2 _ h2 ⟨r, rfl⟩
  have h3 : r = [] := by simpa using congrArg Prod.fst this
  simp [h3]

/-! Computable bounds. -/

lemma pair_mono {a b c d : ℕ} (h1 : a ≤ c) (h2 : b ≤ d) : Nat.pair a b ≤ Nat.pair c d := by
  rcases h1.lt_or_eq with h1 | rfl
  · rcases h2.lt_or_eq with h2 | rfl
    · exact ((Nat.pair_lt_pair_left b h1).trans (Nat.pair_lt_pair_right c h2)).le
    · exact (Nat.pair_lt_pair_left _ h1).le
  · rcases h2.lt_or_eq with h2 | rfl
    · exact (Nat.pair_lt_pair_right _ h2).le
    · exact le_rfl

/-- Bound for the codes of strings of length at most `s`. -/
def bd (s : ℕ) : ℕ := Nat.rec 0 (fun _ r => (Nat.pair 1 r).succ) s

lemma bd_primrec : Primrec bd := by
  unfold bd
  exact Primrec.nat_rec₁ 0 (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.snd))

lemma bd_succ (s) : bd (s + 1) = (Nat.pair 1 (bd s)).succ := rfl

lemma bd_mono : Monotone bd := by
  refine monotone_nat_of_le_succ fun s => ?_
  rw [bd_succ]
  exact (Nat.right_le_pair 1 (bd s)).trans (Nat.le_succ _)

lemma encode_le_bd (l : Str) : encode l ≤ bd l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Encodable.encode_list_cons, List.length_cons, bd_succ]
    refine Nat.succ_le_succ (pair_mono ?_ ih)
    cases a <;> simp

lemma bound {g : Str × Str → ℕ} (hg : Computable g) : ∃ h : ℕ → ℕ, Computable h ∧ Monotone h ∧
    ∀ α σ : Str, σ.length ≤ α.length → g (α, σ) ≤ h α.length := by
  let g' : ℕ → ℕ := fun n => Option.casesOn (decode n : Option (Str × Str)) 0 g
  have hg' : Computable g' :=
    Computable.option_casesOn Computable.decode (Computable.const 0) (hg.comp Computable.snd)
  let S : ℕ → ℕ := fun n => Nat.rec (g' 0) (fun i r => max r (g' (i + 1))) n
  have hS : Computable S := by
    refine Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ => g' 0)
      (h := fun _ (p : ℕ × ℕ) => max p.2 (g' (p.1 + 1))) Computable.id (Computable.const _) ?_
    exact (Primrec.nat_max.to_comp).comp (Computable.snd.comp Computable.snd)
      (hg'.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  have hSm : Monotone S := monotone_nat_of_le_succ fun n => le_max_left _ _
  have hSg : ∀ n, g' n ≤ S n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨fun s => S (Nat.pair (bd s) (bd s)), ?_, ?_, ?_⟩
  · exact hS.comp (Primrec₂.natPair.comp bd_primrec bd_primrec).to_comp
  · exact fun a b h => hSm (pair_mono (bd_mono h) (bd_mono h))
  · intro α σ h
    have h1 : g' (encode (α, σ)) = g (α, σ) := by simp [g']
    rw [← h1]
    refine (hSg _).trans (hSm ?_)
    exact pair_mono (encode_le_bd α) ((encode_le_bd σ).trans (bd_mono h))

lemma univ_simulates (M : Str → Str → Option Str) (hM : IsOracleMachine M) (hpf : IsPrefixFree M) :
    ∃ τ : Str, ∃ h : ℕ → ℕ, Computable h ∧ Monotone h ∧ ∀ A : ℕ → Bool, ∀ ρ x,
      (Halts Univ A (τ ++ ρ) x ↔ Halts M A ρ x) ∧
      ∀ s, M (pre A s) ρ = some x → Univ (pre A (h s)) (τ ++ ρ) = some x := by
  have hMc : Computable (fun p : Str × Str => M p.1 p.2) := hM.computable
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hMc
  have hev : ∀ α ρ, encode (M α ρ) ∈ Nat.Partrec.Code.eval c (encode (α, ρ)) := by
    intro α ρ
    rw [hc]; simp
  -- number of steps
  have hk : ∃ k : Str × Str → ℕ, Computable k ∧ ∀ p, encode (M p.1 p.2) ∈ evaln (k p) c (encode p) := by
    have hp : Partrec (fun p : Str × Str => Nat.rfind fun k => Part.some (evaln k c (encode p)).isSome) := by
      refine Partrec.rfind ?_
      refine Computable.partrec (Primrec.to_comp ?_)
      refine Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const c)) (Primrec.encode.comp Primrec.fst)))
    have hd : ∀ p : Str × Str, (Nat.rfind fun k => Part.some (evaln k c (encode p)).isSome).Dom := by
      intro p
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 (hev p.1 p.2)
      refine Nat.rfind_dom.2 ⟨k, ?_, fun _ => trivial⟩
      have : evaln k c (encode p) = some _ := hk
      simp [this]
    refine ⟨fun p => (Nat.rfind fun k => Part.some (evaln k c (encode p)).isSome).get (hd p), ?_, ?_⟩
    · exact hp.of_eq fun p => by simp
    · intro p
      have h1 := Nat.rfind_spec (Part.get_mem (hd p))
      simp only [Part.mem_some_iff] at h1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1.symm
      have h2 := Nat.Partrec.Code.evaln_sound (show v ∈ _ from hv)
      have h3 := Part.mem_unique h2 (hev p.1 p.2)
      rw [← h3]; exact hv
  obtain ⟨k, hkc, hk⟩ := hk
  set e := encode c with he
  have hoe : Denumerable.ofNat Code e = c := by rw [he]; exact Denumerable.ofNat_encode c
  let τ : Str := List.replicate e true ++ [false]
  have hτ : ∀ ρ, (τ ++ ρ).idxOf false = e := by
    intro ρ
    have h1 : false ∉ List.replicate e true := by simp
    simp only [τ, List.append_assoc]
    rw [List.idxOf_append_of_notMem h1]; simp
  have hτl : τ.length = e + 1 := by simp [τ]
  have hτd : ∀ ρ, (τ ++ ρ).drop (e + 1) = ρ := by
    intro ρ; rw [← hτl]; simp
  have hU : ∀ α ρ x, Univ α (τ ++ ρ) = some x ↔
      (e + 1 + ρ.length ≤ α.length) ∧ (ρ, x) ∈ acc c α α.length := by
    intro α ρ x
    rw [univ_iff, hτ, hoe, hτd]
    simp only [List.length_append, hτl]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by omega, h⟩, h'⟩
  -- soundness
  have hsound : ∀ A : ℕ → Bool, ∀ s n ρ x, (ρ, x) ∈ acc c (pre A s) n → M (pre A s) ρ = some x := by
    intro A s n ρ x h
    obtain ⟨i, -, hi⟩ := acc_sound _ _ h
    unfold cand at hi
    simp only [dec, Option.bind_eq_some_iff, Option.map_eq_some_iff, id] at hi
    obtain ⟨q, -, x', ⟨m, hm, y, hy, hy'⟩, hq⟩ := hi
    have h1 := Part.mem_unique (Nat.Partrec.Code.evaln_sound hm) (hev _ _)
    rw [h1, Encodable.encodek] at hy
    simp only [Prod.mk.injEq] at hq
    obtain ⟨hq1, hq2⟩ := hq
    subst hq2
    rw [← hq1]
    have h2 : M ((pre A s).take (min q.2.1 i)) q.2.2 = some x' := by
      rw [Option.some.inj hy, hy']
    have h3 := hM.persists _ ((pre A s).drop (min q.2.1 i)) _ _ h2
    rwa [List.take_append_drop] at h3
  -- completeness with a time bound
  let g : Str × Str → ℕ := fun p => encode (k p, p.1.length, p.2) + 1 + (e + 1 + p.1.length)
  have hg : Computable g := by
    have h1 : Computable (fun p : Str × Str => encode (k p, p.1.length, p.2)) :=
      Computable.encode.comp (hkc.pair ((Computable.list_length.comp Computable.fst).pair Computable.snd))
    have h2 : Computable (fun p : Str × Str => e + 1 + p.1.length) :=
      (Primrec.nat_add.comp (Primrec.const (e + 1)) (Primrec.list_length.comp Primrec.fst)).to_comp
    exact (Primrec.nat_add.to_comp).comp (Computable.succ.comp h1) h2
  obtain ⟨h, hh, hhm, hhb⟩ := bound hg
  have hcompl : ∀ A : ℕ → Bool, ∀ ρ x s, M (pre A s) ρ = some x → Univ (pre A (h s)) (τ ++ ρ) = some x := by
    intro A ρ x s hx
    have hr := hM.reads _ _ _ hx
    have hb := hhb (pre A s) ρ hr
    rw [pre_length] at hr hb
    have hb' : encode (k (pre A s, ρ), s, ρ) + 1 + (e + 1 + s) ≤ h s := by
      simpa only [g, pre_length] using hb
    rw [hU, pre_length]
    refine ⟨by omega, ?_⟩
    set n := encode (k (pre A s, ρ), s, ρ) with hn
    refine acc_mono _ _ (m := n + 1) (by omega) ?_
    have hcand : cand c (pre A (h s)) n = some (ρ, x) := by
      unfold cand
      rw [hn, Encodable.encodek]
      simp only [Option.bind_some]
      have hsn : s ≤ n :=
        (Nat.left_le_pair s (encode ρ)).trans (Nat.right_le_pair (k (pre A s, ρ)) (Nat.pair s (encode ρ)))
      rw [← hn, min_eq_left hsn, take_pre A (by omega : s ≤ h s)]
      have h1 : evaln (k (pre A s, ρ)) c (encode (pre A s, ρ)) = some (encode (M (pre A s) ρ)) :=
        hk (pre A s, ρ)
      rw [h1]
      simp [hx, dec]
    change (ρ, x) ∈ add (acc c (pre A (h s)) n) (cand c (pre A (h s)) n)
    rw [hcand]
    unfold add
    simp only
    split_ifs with hq
    · obtain ⟨⟨ρ', x'⟩, hq, hq'⟩ := hq
      have h1 := hsound _ _ _ _ _ hq
      have h2 : M (pre A (h s)) ρ = some x := pers hM A (by omega) hx
      have h3 : ρ' = ρ := by
        rcases hq' with hq' | hq'
        · exact hpf _ _ _ _ _ h1 h2 hq'
        · exact (hpf _ _ _ _ _ h2 h1 hq').symm
      subst h3
      rw [h1] at h2
      cases h2
      exact hq
    · simp
  refine ⟨τ, h, hh, hhm, fun A ρ x => ⟨⟨?_, ?_⟩, hcompl A ρ x⟩⟩
  · rintro ⟨s, hs⟩
    rw [hU] at hs
    exact ⟨s, hsound _ _ _ _ _ hs.2⟩
  · rintro ⟨s, hs⟩
    exact ⟨h s, hcompl A ρ x s hs⟩

lemma univ_universal : IsUniversal Univ := ⟨univ_machine, univ_prefixFree, univ_simulates⟩

end C2_2112

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451_c2.main := by
  refine ⟨⟨C2_2112.Univ, C2_2112.univ_universal⟩, fun U hU => ⟨?_, ?_⟩⟩
  · exact C2_2112.part1 hU
  · exact C2_2112.part2 hU
