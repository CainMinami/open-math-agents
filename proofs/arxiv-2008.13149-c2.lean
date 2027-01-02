import OMAStatements.S_arxiv_2008_13149_c2
import Mathlib

/-!
Proof of arxiv-2008.13149-c2. Source of the statement: D. Benson and P. Etingof,
https://arxiv.org/abs/2008.13149 (case n = 1 of the main conjecture, recorded there as true and
referred to the theory of Brauer tree algebras; the additive computation is attributed to O. Dudas).

Argument. The simple module X_0 at the end of the chain has a minimal projective resolution
P_0, P_1, ..., P_(N-1), P_(N-1), ..., P_0, which then repeats with period 2N. Instead of working with the
resolution we add up its 2N syzygies: O is the sum of the syzygies over the cyclic index set
Fin (2N), P the sum of the projectives, and 0 -> O -> P -> O -> 0 is exact. Its class d in Ext^1(O, O) is
compatible with the idempotents of O (it shifts the index by one) and commutes with an endomorphism
q of O, given by the maps P_(t-1) -> P_t. Multiplication by d is bijective Ext^j(O, X_0) -> Ext^(j+1)(O, X_0)
because the resolution is minimal. As X_0 is a direct summand of O, this gives one class in every degree
divisible by 2N and one in every degree congruent to -1, and all products of them.
-/

namespace BE
open OMA.S_arxiv_2008_13149_c2 CategoryTheory CategoryTheory.Abelian TensorProduct
universe u

section based
variable {N : ℕ} {k : Type u} [Field k]

/-- pullback of functions along a map that may be undefined at some points -/
def L (k : Type u) [Field k] {β γ : Type} (φ : β → Option γ) : (γ → k) →ₗ[k] (β → k) where
  toFun f b := (φ b).elim 0 f
  map_add' f g := by ext b; cases h : φ b <;> simp [h]
  map_smul' c f := by ext b; cases h : φ b <;> simp [h]

lemma L_apply {β γ : Type} (φ : β → Option γ) (f : γ → k) (b : β) :
    L k φ f b = (φ b).elim 0 f := rfl

lemma L_comp {β γ δ : Type} (φ : β → Option γ) (ψ : γ → Option δ) (f : δ → k) :
    L k φ (L k ψ f) = L k (fun b => (φ b).bind ψ) f := by
  ext b; simp only [L_apply]; cases h : φ b <;> simp [L_apply]

/-- the image of a generator -/
noncomputable def gen (k : Type u) [Field k] (g : Gen N) : BrauerChain N k :=
  RingQuot.mkAlgHom k (Rel N k) (FreeAlgebra.ι k g)

/-- a based representation -/
structure BRep (N : ℕ) (β : Type) where
  act : Gen N → β → Option β
  one : ∀ b, ∃! i, act (.e i) b = some b
  one' : ∀ b i, act (.e i) b = some b ∨ act (.e i) b = none
  ee_same : ∀ i b, (act (.e i) b).bind (act (.e i)) = act (.e i) b
  ee_ne : ∀ i j b, i ≠ j → (act (.e i) b).bind (act (.e j)) = none
  ea : ∀ i j h b, (act (.e i) b).bind (act (.a i j h)) = act (.a i j h) b
  ae : ∀ i j h b, (act (.a i j h) b).bind (act (.e j)) = act (.a i j h) b
  es : ∀ i b, (act (.e i) b).bind (act (.s i)) = act (.s i) b
  se : ∀ i b, (act (.s i) b).bind (act (.e i)) = act (.s i) b
  aa_same : ∀ i j h h' b, (act (.a i j h) b).bind (act (.a j i h')) = act (.s i) b
  aa_ne : ∀ i j l h h' b, i ≠ l → (act (.a i j h) b).bind (act (.a j l h')) = none
  as : ∀ i j h b, (act (.a i j h) b).bind (act (.s j)) = none
  sa : ∀ i j h b, (act (.s i) b).bind (act (.a i j h)) = none
  ss : ∀ i b, (act (.s i) b).bind (act (.s i)) = none

variable {β : Type} (R : BRep N β)

/-- algebra map of a based representation -/
noncomputable def BRep.hom (k : Type u) [Field k] (R : BRep N β) :
    BrauerChain N k →ₐ[k] Module.End k (β → k) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun g => L k (R.act g)), by
    intro x y h
    induction h with
    | one =>
      simp only [map_sum, FreeAlgebra.lift_ι_apply, map_one]
      ext1 f
      ext b
      simp only [LinearMap.sum_apply, Finset.sum_apply, L_apply, Module.End.one_apply]
      obtain ⟨i, hi, hu⟩ := R.one b
      rw [Finset.sum_eq_single i]
      · rw [hi]; rfl
      · intro j _ hj
        rcases R.one' b j with h | h
        · exact absurd (hu j h) hj
        · rw [h]; rfl
      · simp
    | _ =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, map_zero]
      ext1 f
      simp only [Module.End.mul_apply, L_comp, LinearMap.zero_apply]
      ext b
      simp only [L_apply]
      first
        | rw [R.ee_same] | rw [R.ea] | rw [R.ae] | rw [R.es] | rw [R.se] | rw [R.aa_same]
        | (rw [R.ee_ne _ _ _ (by assumption)]; rfl)
        | (rw [R.aa_ne _ _ _ _ _ _ (by assumption)]; rfl)
        | (rw [R.as]; rfl) | (rw [R.sa]; rfl) | (rw [R.ss]; rfl)⟩

lemma BRep.hom_gen (R : BRep N β) (g : Gen N) : R.hom k (gen k g) = L k (R.act g) := by
  simp [BRep.hom, gen]

/-- the module of a based representation -/
def BRep.M (k : Type u) [Field k] (_R : BRep N β) : Type u := β → k

noncomputable instance : AddCommGroup (R.M k) := inferInstanceAs (AddCommGroup (β → k))
noncomputable instance : Module k (R.M k) := inferInstanceAs (Module k (β → k))
noncomputable instance : Module (BrauerChain N k) (R.M k) :=
  Module.compHom (β → k) (R.hom k).toRingHom

lemma BRep.smul_def (x : BrauerChain N k) (f : R.M k) : x • f = (R.hom k x : _ →ₗ[k] _) f := rfl
lemma BRep.gen_smul (g : Gen N) (f : R.M k) : gen k g • f = L k (R.act g) f := by
  rw [BRep.smul_def, BRep.hom_gen]

instance : IsScalarTower k (BrauerChain N k) (R.M k) where
  smul_assoc c x f := by
    rw [BRep.smul_def, BRep.smul_def, map_smul]; rfl

/-- linearity is checked on generators -/
lemma lin_of_gen {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] [Module k M] [Module k M']
    [Module (BrauerChain N k) M] [Module (BrauerChain N k) M'] [IsScalarTower k (BrauerChain N k) M]
    [IsScalarTower k (BrauerChain N k) M'] (f : M →ₗ[k] M')
    (h : ∀ (g : Gen N) (m : M), f (gen k g • m) = gen k g • f m) (x : BrauerChain N k) (m : M) :
    f (x • m) = x • f m := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel N k) x
  induction y using FreeAlgebra.induction generalizing m with
  | grade0 r => rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | grade1 g => exact h g m
  | mul a b ha hb => rw [map_mul, mul_smul, mul_smul, ha, hb]
  | add a b ha hb => rw [map_add, add_smul, add_smul, map_add, ha, hb]

/-- B-linear map from a k-linear one -/
def mkLin {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] [Module k M] [Module k M']
    [Module (BrauerChain N k) M] [Module (BrauerChain N k) M'] [IsScalarTower k (BrauerChain N k) M]
    [IsScalarTower k (BrauerChain N k) M'] (f : M →ₗ[k] M')
    (h : ∀ (g : Gen N) (m : M), f (gen k g • m) = gen k g • f m) : M →ₗ[BrauerChain N k] M' where
  toFun := f
  map_add' := map_add f
  map_smul' := lin_of_gen f h

/-- map of based representations -/
noncomputable def bmap {γ : Type} {R : BRep N β} {R' : BRep N γ} (φ : γ → Option β)
    (h : ∀ g b, (φ b).bind (R.act g) = (R'.act g b).bind φ) :
    R.M k →ₗ[BrauerChain N k] R'.M k :=
  mkLin (k := k) (M := R.M k) (M' := R'.M k) (show R.M k →ₗ[k] R'.M k from L k φ) (by
    intro g m
    rw [R.gen_smul, R'.gen_smul]
    have key : ∀ m : β → k, L k φ (L k (R.act g) m) = L k (R'.act g) (L k φ m) := by
      intro m
      rw [L_comp, L_comp]
      simp only [h]
    exact key m)

lemma bmap_apply {γ : Type} {R : BRep N β} {R' : BRep N γ} (φ : γ → Option β)
    (h : ∀ g b, (φ b).bind (R.act g) = (R'.act g b).bind φ) (f : R.M k) (c : γ) :
    (bmap φ h f : γ → k) c = (φ c).elim 0 (f : β → k) := rfl
end based
section comb
variable {N : ℕ}

def sg (t : Fin (2 * N)) : Fin (2 * N) :=
  ⟨if t.val + 1 < 2 * N then t.val + 1 else 0, by have := t.2; split_ifs <;> omega⟩
def tt (t : Fin (2 * N)) : Fin (2 * N) :=
  ⟨if t.val = 0 then 2 * N - 1 else t.val - 1, by have := t.2; split_ifs <;> omega⟩
def pi (t : Fin (2 * N)) : Fin N :=
  ⟨if t.val < N then t.val else 2 * N - 1 - t.val, by have := t.2; split_ifs <;> omega⟩
def turn (t : Fin (2 * N)) : Prop := t.val = 0 ∨ t.val = N
instance (t : Fin (2 * N)) : Decidable (turn t) := by unfold turn; infer_instance

lemma sgv (t : Fin (2 * N)) : (t.val + 1 < 2 * N ∧ (sg t).val = t.val + 1) ∨
    (t.val + 1 = 2 * N ∧ (sg t).val = 0) := by
  have := t.2; simp only [sg]; split_ifs <;> omega
lemma ttv (t : Fin (2 * N)) : (t.val = 0 ∧ (tt t).val + 1 = 2 * N) ∨
    (0 < t.val ∧ (tt t).val + 1 = t.val) := by
  have := t.2; simp only [tt]; split_ifs <;> omega
lemma piv (t : Fin (2 * N)) : (t.val < N ∧ (pi t).val = t.val) ∨
    (N ≤ t.val ∧ (pi t).val + 1 + t.val = 2 * N) := by
  have := t.2; simp only [pi]; split_ifs <;> omega
@[simp] lemma tt_sg (t : Fin (2 * N)) : tt (sg t) = t := by
  have := t.2; have := sgv t; have := ttv (sg t); ext; omega
@[simp] lemma sg_tt (t : Fin (2 * N)) : sg (tt t) = t := by
  have := t.2; have := ttv t; have := sgv (tt t); ext; omega
lemma F3 (t : Fin (2 * N)) (h : turn t) : pi (tt t) = pi t := by
  have := t.2; have := ttv t; have := piv t; have := piv (tt t)
  unfold turn at h; ext; omega
lemma F3' (t : Fin (2 * N)) (h : turn (sg t)) : pi (sg t) = pi t := by
  have := F3 _ h; rw [tt_sg] at this; exact this.symm
lemma F4 (t : Fin (2 * N)) (h : ¬ turn t) (h' : ¬ turn (sg t)) : pi (sg t) ≠ pi (tt t) := by
  have := t.2; have := ttv t; have := sgv t; have := piv (sg t); have := piv (tt t)
  unfold turn at h h'; intro h2; have h3 := congrArg Fin.val h2; omega
lemma F5 (t : Fin (2 * N)) (j : Fin N) (h : Adj (pi t) j) :
    (¬ turn (sg t) ∧ pi (sg t) = j) ∨ (¬ turn t ∧ pi (tt t) = j) := by
  have := t.2; have := j.2; have := ttv t; have := sgv t; have := piv (sg t); have := piv (tt t)
  have := piv t
  unfold Adj at h; unfold turn
  simp only [Fin.ext_iff]; omega
lemma F6 (t : Fin (2 * N)) (h : turn t) (h' : ¬ turn (sg t)) :
    ¬ turn (tt t) ∧ pi (tt (tt t)) = pi (sg t) := by
  have := t.2; have := ttv t; have := ttv (tt t); have := sgv t; have := piv (sg t)
  have := piv (tt (tt t))
  unfold turn at h h' ⊢
  simp only [Fin.ext_iff]; omega
lemma F6' (t : Fin (2 * N)) (h : turn t) (h' : ¬ turn (tt t)) : ¬ turn (sg t) := by
  have := t.2; have := ttv t; have := sgv t
  unfold turn at h h' ⊢; omega
lemma F7 (i : Fin N) : ¬ Adj i i := by unfold Adj; omega

inductive OB (N : ℕ) : Type
  | x (t : Fin (2 * N)) : OB N
  | v (t : Fin (2 * N)) (h : ¬ turn t) : OB N
  deriving DecidableEq
inductive PB (N : ℕ) : Type
  | x (t : Fin (2 * N)) : PB N
  | n (t : Fin (2 * N)) (h : ¬ turn (sg t)) : PB N
  | v (t : Fin (2 * N)) (h : ¬ turn t) : PB N
  | z (t : Fin (2 * N)) : PB N
  deriving DecidableEq

def actO : Gen N → OB N → Option (OB N)
  | .e i, .x t => if pi t = i then some (.x t) else none
  | .e i, .v t h => if pi (tt t) = i then some (.v t h) else none
  | .a _ _ _, .x _ => none
  | .a i j _, .v t _ => if pi (tt t) = i ∧ pi t = j then some (.x t) else none
  | .s _, _ => none

def actP : Gen N → PB N → Option (PB N)
  | .e i, .x t => if pi t = i then some (.x t) else none
  | .e i, .n t h => if pi (sg t) = i then some (.n t h) else none
  | .e i, .v t h => if pi (tt t) = i then some (.v t h) else none
  | .e i, .z t => if pi t = i then some (.z t) else none
  | .a _ _ _, .x _ => none
  | .a i j _, .n t _ => if pi (sg t) = i ∧ pi t = j then some (.x t) else none
  | .a i j _, .v t _ => if pi (tt t) = i ∧ pi t = j then some (.x t) else none
  | .a i j _, .z t => if pi t = i then
      (if h : ¬ turn (sg t) ∧ pi (sg t) = j then some (.n t h.1) else
        if h : ¬ turn t ∧ pi (tt t) = j then some (.v t h.1) else none) else none
  | .s i, .z t => if pi t = i then some (.x t) else none
  | .s _, .x _ => none
  | .s _, .n _ _ => none
  | .s _, .v _ _ => none

def RO (N : ℕ) : BRep N (OB N) where
  act := actO
  one b := by cases b <;> simp [actO, ExistsUnique]
  one' b i := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp
  ee_same i b := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  ee_ne i j b h := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  ea i j h b := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  ae i j h b := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  es i b := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  se i b := by cases b <;> simp [actO]
  aa_same i j h h' b := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  aa_ne i j l h h' b hne := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  as i j h b := by cases b <;> simp only [actO] <;> (try split_ifs) <;> simp_all [actO]
  sa i j h b := by cases b <;> simp [actO]
  ss i b := by cases b <;> simp [actO]

def RP (N : ℕ) : BRep N (PB N) where
  act := actP
  one b := by cases b <;> simp [actP, ExistsUnique]
  one' b i := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp
  ee_same i b := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  ee_ne i j b h := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  ea i j h b := by
    cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP] <;> (try split_ifs) <;>
      (try simp_all)
  ae i j h b := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  es i b := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  se i b := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  aa_same i j h h' b := by
    cases b with
    | z t =>
      simp only [actP]
      split_ifs with h1 h2 h3
      · simp [actP, h2.2, h1]
      · simp [actP, h3.2, h1]
      · subst h1; rcases F5 t j h with h4 | h4 <;> contradiction
      · rfl
    | _ => simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  aa_ne i j l h h' b hne := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  as i j h b := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  sa i j h b := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]
  ss i b := by cases b <;> simp only [actP] <;> (try split_ifs) <;> simp_all [actP]

def preI : PB N → Option (OB N)
  | .x _ => none
  | .v _ _ => none
  | .n t _ => some (.x (sg t))
  | .z t => if h : turn (sg t) then some (.x (sg t)) else some (.v (sg t) h)

def preP : OB N → Option (PB N)
  | .x t => some (.x t)
  | .v t h => some (.v t h)

def epO (s : Fin (2 * N)) : OB N → Option (OB N)
  | .x t => if t = s then some (.x t) else none
  | .v t h => if t = s then some (.v t h) else none

def epP (s : Fin (2 * N)) : PB N → Option (PB N)
  | .x t => if t = s then some (.x t) else none
  | .n t h => if t = s then some (.n t h) else none
  | .v t h => if t = s then some (.v t h) else none
  | .z t => if t = s then some (.z t) else none

def qtO : OB N → Option (OB N)
  | .x t => if turn t then some (.x (tt t)) else none
  | .v t _ => some (.x (tt t))

def qtP : PB N → Option (PB N)
  | .x t => if turn t then some (.x (tt t)) else none
  | .v t _ => some (.x (tt t))
  | .n t _ => if turn t then (if h : ¬ turn (tt t) then some (.v (tt t) h) else none) else none
  | .z t => if turn t then some (.z (tt t)) else
      if h : ¬ turn (sg (tt t)) then some (.n (tt t) h) else none

lemma cI (g : Gen N) (b : PB N) : (preI b).bind ((RO N).act g) = ((RP N).act g b).bind preI := by
  show (preI b).bind (actO g) = (actP g b).bind preI
  cases g <;> cases b <;> simp only [preI, actP] <;> (try split_ifs) <;> simp_all [actO, preI, F3']

lemma cP (g : Gen N) (b : OB N) : (preP b).bind ((RP N).act g) = ((RO N).act g b).bind preP := by
  show (preP b).bind (actP g) = (actO g b).bind preP
  cases g <;> cases b <;> simp only [preP, actO] <;> (try split_ifs) <;> simp_all [actP, preP]

lemma ceO (s : Fin (2 * N)) (g : Gen N) (b : OB N) :
    (epO s b).bind ((RO N).act g) = ((RO N).act g b).bind (epO s) := by
  show (epO s b).bind (actO g) = (actO g b).bind (epO s)
  cases g <;> cases b <;> simp only [epO, actO] <;> (try split_ifs) <;> simp_all [actO, epO]

lemma ceP (s : Fin (2 * N)) (g : Gen N) (b : PB N) :
    (epP s b).bind ((RP N).act g) = ((RP N).act g b).bind (epP s) := by
  show (epP s b).bind (actP g) = (actP g b).bind (epP s)
  cases g <;> cases b <;> simp only [epP, actP] <;> (try split_ifs) <;> simp_all [actP, epP] <;>
    (try split_ifs) <;> (try simp_all) <;> (try (subst_vars; simp_all))

lemma cqO (g : Gen N) (b : OB N) :
    (qtO b).bind ((RO N).act g) = ((RO N).act g b).bind qtO := by
  show (qtO b).bind (actO g) = (actO g b).bind qtO
  cases g <;> cases b <;> simp only [qtO, actO] <;> (try split_ifs) <;> simp_all [actO, qtO, F3]

lemma cqP (g : Gen N) (b : PB N) :
    (qtP b).bind ((RP N).act g) = ((RP N).act g b).bind qtP := by
  show (qtP b).bind (actP g) = (actP g b).bind qtP
  cases b with
  | x t => cases g <;> simp only [qtP, actP] <;> (try split_ifs) <;> simp_all [actP, qtP, F3]
  | v t h => cases g <;> simp only [qtP, actP] <;> (try split_ifs) <;> simp_all [actP, qtP, F3]
  | n t h =>
    by_cases ht : turn t
    · have h6 := F6 t ht h
      have h3 := F3 t ht
      cases g <;> simp only [qtP, actP, ht, h6.1] <;> (try split_ifs) <;> simp_all [actP, qtP]
    · cases g <;> simp only [qtP, actP, ht] <;> (try split_ifs) <;> simp_all [actP, qtP]
  | z t =>
    by_cases ht : turn t
    · have h3 := F3 t ht
      by_cases h6 : turn (sg t)
      · have h7 : turn (tt t) := by by_contra h8; exact F6' t ht h8 h6
        cases g <;> simp only [qtP, actP, ht, h6, h7] <;> (try split_ifs) <;> simp_all [actP, qtP]
      · have h7 := F6 t ht h6
        cases g <;> simp only [qtP, actP, ht, h6, h7] <;> (try split_ifs) <;> simp_all [actP, qtP]
    · have h4 := F4 t ht
      cases g <;> simp only [qtP, actP, ht] <;> (try split_ifs) <;> simp_all [actP, qtP] <;>
        (try exact Ne.symm (by assumption))
end comb
section rels
variable {N : ℕ} {k : Type u} [Field k]

lemma rel_eq {x y : FreeAlgebra k (Gen N)} (h : Rel N k x y) :
    RingQuot.mkAlgHom k (Rel N k) x = RingQuot.mkAlgHom k (Rel N k) y :=
  RingQuot.mkAlgHom_rel k h

lemma g_ee (i : Fin N) : gen k (.e i) * gen k (.e i) = gen k (.e i) := by
  simpa [gen] using rel_eq (Rel.ee_same (k := k) i)
lemma g_ee' (i j : Fin N) (h : i ≠ j) : gen k (.e i) * gen k (.e j) = 0 := by
  simpa [gen] using rel_eq (Rel.ee_ne (k := k) i j h)
lemma g_ea (i j : Fin N) (h) : gen k (.e i) * gen k (.a i j h) = gen k (.a i j h) := by
  simpa [gen] using rel_eq (Rel.ea (k := k) i j h)
lemma g_ae (i j : Fin N) (h) : gen k (.a i j h) * gen k (.e j) = gen k (.a i j h) := by
  simpa [gen] using rel_eq (Rel.ae (k := k) i j h)
lemma g_es (i : Fin N) : gen k (.e i) * gen k (.s i) = gen k (.s i) := by
  simpa [gen] using rel_eq (Rel.es (k := k) i)
lemma g_se (i : Fin N) : gen k (.s i) * gen k (.e i) = gen k (.s i) := by
  simpa [gen] using rel_eq (Rel.se (k := k) i)
lemma g_aa (i j : Fin N) (h h') : gen k (.a i j h) * gen k (.a j i h') = gen k (.s i) := by
  simpa [gen] using rel_eq (Rel.aa_same (k := k) i j h h')
lemma g_aa' (i j l : Fin N) (h h') (hne : i ≠ l) :
    gen k (.a i j h) * gen k (.a j l h') = 0 := by
  simpa [gen] using rel_eq (Rel.aa_ne (k := k) i j l h h' hne)
lemma g_as (i j : Fin N) (h) : gen k (.a i j h) * gen k (.s j) = 0 := by
  simpa [gen] using rel_eq (Rel.as (k := k) i j h)
lemma g_sa (i j : Fin N) (h) : gen k (.s i) * gen k (.a i j h) = 0 := by
  simpa [gen] using rel_eq (Rel.sa (k := k) i j h)
lemma g_ss (i : Fin N) : gen k (.s i) * gen k (.s i) = 0 := by
  simpa [gen] using rel_eq (Rel.ss (k := k) i)
lemma g_ea' (i j l : Fin N) (h) (hne : i ≠ j) : gen k (.e i) * gen k (.a j l h) = 0 := by
  rw [← g_ea j l h, ← mul_assoc, g_ee' _ _ hne, zero_mul]
lemma g_ae' (i j l : Fin N) (h) (hne : j ≠ l) : gen k (.a i j h) * gen k (.e l) = 0 := by
  rw [← g_ae i j h, mul_assoc, g_ee' _ _ hne, mul_zero]
lemma g_es' (i j : Fin N) (hne : i ≠ j) : gen k (.e i) * gen k (.s j) = 0 := by
  rw [← g_es j, ← mul_assoc, g_ee' _ _ hne, zero_mul]
lemma g_se' (i j : Fin N) (hne : i ≠ j) : gen k (.s i) * gen k (.e j) = 0 := by
  rw [← g_se i, mul_assoc, g_ee' _ _ hne, mul_zero]
lemma g_aa'' (i j j' l : Fin N) (h h') (hne : j ≠ j') :
    gen k (.a i j h) * gen k (.a j' l h') = 0 := by
  rw [← g_ea j' l h', ← mul_assoc, g_ae' _ _ _ _ hne, zero_mul]
lemma g_as' (i j l : Fin N) (h) (hne : j ≠ l) : gen k (.a i j h) * gen k (.s l) = 0 := by
  rw [← g_es l, ← mul_assoc, g_ae' _ _ _ _ hne, zero_mul]
lemma g_sa' (i j l : Fin N) (h) (hne : i ≠ j) : gen k (.s i) * gen k (.a j l h) = 0 := by
  rw [← g_ea j l h, ← mul_assoc, g_se' _ _ hne, zero_mul]
lemma g_ss' (i j : Fin N) (hne : i ≠ j) : gen k (.s i) * gen k (.s j) = 0 := by
  rw [← g_es j, ← mul_assoc, g_se' _ _ hne, zero_mul]

lemma adjn (t : Fin (2 * N)) (h : ¬ turn (sg t)) : Adj (pi (sg t)) (pi t) := by
  have := t.2; have := sgv t; have := piv (sg t); have := piv t
  unfold turn at h; unfold Adj; omega
lemma adjv (t : Fin (2 * N)) (h : ¬ turn t) : Adj (pi (tt t)) (pi t) := by
  have := t.2; have := ttv t; have := piv (tt t); have := piv t
  unfold turn at h; unfold Adj; omega

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (BrauerChain N k) M]
  [IsScalarTower k (BrauerChain N k) M]

/-- one summand of the map out of the projective -/
noncomputable def term (t : Fin (2 * N)) (w : M) : (PB N → k) →ₗ[k] M :=
  (LinearMap.proj (PB.x t)).smulRight w
  + (LinearMap.proj (PB.z t)).smulRight (gen k (.s (pi t)) • w)
  + (if h : ¬ turn (sg t) then
      (LinearMap.proj (PB.n t h)).smulRight (gen k (.a _ _ (adjn t h)) • w) else 0)
  + (if h : ¬ turn t then
      (LinearMap.proj (PB.v t h)).smulRight (gen k (.a _ _ (adjv t h)) • w) else 0)

lemma sc (c : k) (g : Gen N) (m : M) : gen k g • (c • m) = c • (gen k g • m) := by
  rw [← algebraMap_smul (BrauerChain N k) c m, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

lemma term_comm (t : Fin (2 * N)) (w : M) (hw : gen k (.e (pi t)) • w = w) (g : Gen N)
    (f : PB N → k) : term t w (L k (actP g) f) = gen k g • term t w f := by
  have h3 := F3 t
  have h3' := F3' t
  have h4 := F4 t
  cases g with
  | e i =>
    have e1 : gen k (.e i) • w = if pi t = i then w else 0 := by
      split_ifs with h
      · rw [← h, hw]
      · rw [← hw, ← mul_smul, g_ee' _ _ (Ne.symm h), zero_smul]
    have e2 : gen k (.e i) • gen k (.s (pi t)) • w =
        if pi t = i then gen k (.s (pi t)) • w else 0 := by
      split_ifs with h
      · rw [← h, ← mul_smul, g_es]
      · rw [← mul_smul, g_es' _ _ (Ne.symm h), zero_smul]
    have e3 : ∀ j h, gen k (.e i) • gen k (.a j (pi t) h) • w =
        if j = i then gen k (.a j (pi t) h) • w else 0 := by
      intro j h
      split_ifs with h'
      · subst h'; rw [← mul_smul, g_ea]
      · rw [← mul_smul, g_ea' _ _ _ _ (Ne.symm h'), zero_smul]
    simp only [term, LinearMap.add_apply, smul_add, LinearMap.smulRight_apply, LinearMap.proj_apply,
      L_apply, actP, sc, e1, e2]
    congr 1
    · congr 1
      · congr 1 <;> split_ifs <;> simp
      · split_ifs <;> simp_all [L_apply, actP, sc] <;> split_ifs <;> simp
    · split_ifs <;> simp_all [L_apply, actP, sc] <;> split_ifs <;> simp
  | s i =>
    have e1 : gen k (.s i) • w = if pi t = i then gen k (.s (pi t)) • w else 0 := by
      split_ifs with h
      · rw [← h]
      · rw [← hw, ← mul_smul, g_se' _ _ (Ne.symm h), zero_smul]
    have e2 : gen k (.s i) • gen k (.s (pi t)) • w = 0 := by
      by_cases h : i = pi t
      · rw [← h, ← mul_smul, g_ss, zero_smul]
      · rw [← mul_smul, g_ss' _ _ h, zero_smul]
    have e3 : ∀ j h, gen k (.s i) • gen k (.a j (pi t) h) • w = 0 := by
      intro j h
      by_cases h' : i = j
      · subst h'; rw [← mul_smul, g_sa, zero_smul]
      · rw [← mul_smul, g_sa' _ _ _ _ h', zero_smul]
    simp only [term, LinearMap.add_apply, smul_add, LinearMap.smulRight_apply, LinearMap.proj_apply,
      L_apply, actP, sc, e1, e2]
    by_cases c : pi t = i
    · by_cases c1 : turn (sg t) <;> by_cases c2 : turn t <;>
        simp [if_pos c, c1, c2, L_apply, actP, sc, e3]
    · by_cases c1 : turn (sg t) <;> by_cases c2 : turn t <;>
        simp [if_neg c, c1, c2, L_apply, actP, sc, e3]
  | a i j hij =>
    have e1 : gen k (.a i j hij) • w =
        if h : pi t = j then gen k (.a i (pi t) (h ▸ hij)) • w else 0 := by
      split_ifs with h
      · subst h; rfl
      · rw [← hw, ← mul_smul, g_ae' _ _ _ _ (Ne.symm h), zero_smul]
    have e2 : gen k (.a i j hij) • gen k (.s (pi t)) • w = 0 := by
      by_cases h : j = pi t
      · subst h; rw [← mul_smul, g_as, zero_smul]
      · rw [← mul_smul, g_as' _ _ _ _ h, zero_smul]
    have e3 : ∀ l h, gen k (.a i j hij) • gen k (.a l (pi t) h) • w =
        if pi t = i ∧ l = j then gen k (.s (pi t)) • w else 0 := by
      intro l h
      split_ifs with h'
      · obtain ⟨h1, h2⟩ := h'
        subst h1; subst h2; rw [← mul_smul, g_aa]
      · rw [← mul_smul]
        by_cases h1 : l = j
        · subst h1; rw [g_aa' _ _ _ _ _ (fun h2 => h' ⟨h2.symm, rfl⟩), zero_smul]
        · rw [g_aa'' _ _ _ _ _ _ (Ne.symm h1), zero_smul]
    have n1 : ∀ l, Adj l (pi t) → ¬ l = pi t := by
      intro l h h'; subst h'; exact F7 _ h
    simp only [term, LinearMap.add_apply, smul_add, LinearMap.smulRight_apply, LinearMap.proj_apply,
      L_apply, actP, sc, e1, e2]
    by_cases c3 : pi t = j
    · subst c3
      have ne1 : ¬ pi t = i := fun h => F7 i (h ▸ hij)
      rcases F5 t i (Or.symm hij) with ⟨c1, c4⟩ | ⟨c2, c4⟩
      · subst c4
        have m1 := n1 _ (adjn t c1)
        by_cases c2 : turn t
        · simp [c1, c2, L_apply, actP, sc, e3, ne1, m1]
        · have m2 := n1 _ (adjv t c2)
          have m3 : ¬ pi (tt t) = pi (sg t) := fun h => h4 c2 c1 h.symm
          simp [c1, c2, L_apply, actP, sc, e3, ne1, m1, m2, m3]
      · subst c4
        have m2 := n1 _ (adjv t c2)
        by_cases c1 : turn (sg t)
        · simp [c1, c2, L_apply, actP, sc, e3, ne1, m2]
        · have m1 := n1 _ (adjn t c1)
          have m3 := h4 c2 c1
          simp [c1, c2, L_apply, actP, sc, e3, ne1, m1, m2, m3]
    · by_cases c4 : pi t = i
      · subst c4
        by_cases c1 : turn (sg t) <;> by_cases c2 : turn t <;> by_cases c7 : pi (sg t) = j <;>
          by_cases c8 : pi (tt t) = j <;>
          first
            | (exact absurd (c7.trans c8.symm) (h4 c2 c1))
            | (simp [c1, c2, c3, c7, c8, L_apply, actP, sc, e3]; done)
      · by_cases c1 : turn (sg t) <;> by_cases c2 : turn t <;>
          simp [c1, c2, c3, c4, L_apply, actP, sc, e3]
end rels
section mods
variable {N : ℕ} {k : Type u} [Field k]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (BrauerChain N k) M]
  [IsScalarTower k (BrauerChain N k) M]

noncomputable def bigMap (w : Fin (2 * N) → M) (hw : ∀ t, gen k (.e (pi t)) • w t = w t) :
    (RP N).M k →ₗ[BrauerChain N k] M :=
  mkLin (k := k) (M := (RP N).M k) (show (RP N).M k →ₗ[k] M from ∑ t, term t (w t)) (by
    intro g m
    rw [BRep.gen_smul]
    have key : ∀ m : PB N → k,
        (∑ t, term t (w t)) (L k (actP g) m) = gen k g • (∑ t, term t (w t)) m := by
      intro m
      rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => term_comm t (w t) (hw t) g m
    exact key m)

lemma bigMap_apply (w : Fin (2 * N) → M) (hw : ∀ t, gen k (.e (pi t)) • w t = w t)
    (f : (RP N).M k) : bigMap w hw f = ∑ t, term t (w t) f := by
  have key : ∀ f : PB N → k, (∑ t, term t (w t)) f = ∑ t, term t (w t) f := by
    intro f; rw [LinearMap.sum_apply]
  exact key f

lemma map_term {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (BrauerChain N k) M']
    [IsScalarTower k (BrauerChain N k) M'] (F : M →ₗ[BrauerChain N k] M')
    (w : M) (t : Fin (2 * N)) (f : PB N → k) : F (term t w f) = term t (F w) f := by
  have h : ∀ (c : k) (m : M), F (c • m) = c • F m := fun c m => F.map_smul_of_tower c m
  simp only [term, LinearMap.add_apply, map_add, LinearMap.smulRight_apply, h, map_smul]
  congr 1
  · congr 1
    split_ifs <;> simp [h]
  · split_ifs <;> simp [h]

lemma map_bigMap {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (BrauerChain N k) M']
    [IsScalarTower k (BrauerChain N k) M'] (F : M →ₗ[BrauerChain N k] M')
    (w : Fin (2 * N) → M) (hw : ∀ t, gen k (.e (pi t)) • w t = w t) (f : (RP N).M k) :
    F (bigMap w hw f) = ∑ t, term t (F (w t)) f := by
  rw [bigMap_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => map_term F (w t) t f

def Xf (k : Type u) [Field k] (t : Fin (2 * N)) : PB N → k :=
  fun b => if b = PB.x t then 1 else 0
def Xs (k : Type u) [Field k] (t : Fin (2 * N)) : (RP N).M k := Xf k t

lemma Xs_e (t : Fin (2 * N)) : gen k (.e (pi t)) • Xs k t = Xs k t := by
  rw [BRep.gen_smul]
  funext b
  change L k (actP (.e (pi t))) (Xf k t) b = Xf k t b
  rw [L_apply]
  cases b <;> simp only [actP] <;> split_ifs <;> simp_all [Xf] <;>
    exact fun h => absurd (congrArg pi h) (by assumption)

def base : PB N → Fin (2 * N)
  | .x t => t
  | .n t _ => t
  | .v t _ => t
  | .z t => t

lemma term_Xs (t : Fin (2 * N)) (f : PB N → k) (b : PB N) :
    (term (M := (RP N).M k) t (Xs k t) f : PB N → k) b = if base b = t then f b else 0 := by
  have h4 := F4 t
  have e : ∀ g b, ((gen k g • Xs k t : (RP N).M k) : PB N → k) b
      = (actP g b).elim 0 (fun b' => if b' = PB.x t then 1 else 0) := by
    intro g b
    rw [BRep.gen_smul]
    change L k (actP g) (Xf k t) b = _
    rw [L_apply]
    rfl
  have e0 : ∀ b, (Xs k t : PB N → k) b = if b = PB.x t then 1 else 0 := fun _ => rfl
  have key : ∀ (c : k) (v : (RP N).M k) (b : PB N), ((c • v : (RP N).M k) : PB N → k) b
    = c * (v : PB N → k) b := fun _ _ _ => rfl
  have add : ∀ (v w : (RP N).M k) (b : PB N), ((v + w : (RP N).M k) : PB N → k) b
    = (v : PB N → k) b + (w : PB N → k) b := fun _ _ _ => rfl
  have zer : ∀ (b : PB N), ((0 : (RP N).M k) : PB N → k) b = 0 := fun _ => rfl
  simp only [term, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [add, add, add, key, key, e, e0]
  have m1 : ¬ turn (sg t) → ¬ pi (sg t) = pi t := fun h h' => F7 _ (h' ▸ adjn t h)
  have m2 : ¬ turn t → ¬ pi (tt t) = pi t := fun h h' => F7 _ (h' ▸ adjv t h)
  by_cases c1 : turn (sg t) <;> by_cases c2 : turn t
  · rcases b with s | ⟨s, h⟩ | ⟨s, h⟩ | s <;> by_cases hs : s = t <;> (try subst hs) <;>
      (try contradiction) <;>
      simp [*, key, zer, actP, base] <;> (try split_ifs) <;> simp [*]
  · have m2 := m2 c2
    have m2' : ¬ pi t = pi (tt t) := Ne.symm m2
    rcases b with s | ⟨s, h⟩ | ⟨s, h⟩ | s <;> by_cases hs : s = t <;> (try subst hs) <;>
      (try contradiction) <;>
      simp [*, key, zer, actP, base] <;> (try split_ifs) <;> simp [*]
  · have m1 := m1 c1
    have m1' : ¬ pi t = pi (sg t) := Ne.symm m1
    rcases b with s | ⟨s, h⟩ | ⟨s, h⟩ | s <;> by_cases hs : s = t <;> (try subst hs) <;>
      (try contradiction) <;>
      simp [*, key, zer, actP, base] <;> (try split_ifs) <;> simp [*]
  · have m1 := m1 c1
    have m1' : ¬ pi t = pi (sg t) := Ne.symm m1
    have m2 := m2 c2
    have m2' : ¬ pi t = pi (tt t) := Ne.symm m2
    have h4 := h4 c2 c1
    have h4' := h4.symm
    rcases b with s | ⟨s, h⟩ | ⟨s, h⟩ | s <;> by_cases hs : s = t <;> (try subst hs) <;>
      simp [*, key, zer, actP, base] <;> (try split_ifs) <;> simp [*]

lemma bigMap_Xs (f : (RP N).M k) : bigMap (Xs k) Xs_e f = f := by
  rw [bigMap_apply]
  funext b
  have : ∀ (s : Finset (Fin (2 * N))) (F : Fin (2 * N) → (RP N).M k),
      ((∑ t ∈ s, F t : (RP N).M k) : PB N → k) b = ∑ t ∈ s, (F t : PB N → k) b := by
    intro s F
    exact Finset.sum_apply b s F
  refine (this _ _).trans ?_
  refine (Finset.sum_congr rfl fun t _ => term_Xs t f b).trans ?_
  simp

instance : Module.Projective (BrauerChain N k) ((RP N).M k) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  choose m hm using fun t => hf (Xs k t)
  have hw : ∀ t, gen k (.e (pi t)) • (gen k (.e (pi t)) • m t) = gen k (.e (pi t)) • m t := by
    intro t; rw [← mul_smul, g_ee]
  refine ⟨bigMap (fun t => gen k (.e (pi t)) • m t) hw, ?_⟩
  ext1 x
  refine (map_bigMap (k := k) (M := (RP N).M k →₀ BrauerChain N k) f _ hw x).trans ?_
  have : ∀ t, f (gen k (.e (pi t)) • m t) = Xs k t := by
    intro t; rw [map_smul, hm, Xs_e]
  simp only [this]
  rw [← bigMap_apply _ Xs_e, bigMap_Xs]; rfl

/-- the simple module -/
def XM (N : ℕ) (k : Type u) [Field k] (_i : Fin N) : Type u := k
variable (i : Fin N)
noncomputable instance instA : AddCommGroup (XM N k i) := inferInstanceAs (AddCommGroup k)
noncomputable instance : Module k (XM N k i) := inferInstanceAs (Module k k)
noncomputable instance : Module (BrauerChain N k) (XM N k i) :=
  Module.compHom k (character N k i).toRingHom

lemma XM_smul (x : BrauerChain N k) (c : XM N k i) :
    x • c = (character N k i x : k) • c := rfl
instance : IsScalarTower k (BrauerChain N k) (XM N k i) where
  smul_assoc c x f := by
    rw [XM_smul, XM_smul, map_smul]; exact smul_assoc _ _ _

lemma char_e (j : Fin N) : character N k i (gen k (.e j)) = if j = i then 1 else 0 := by
  simp [character, gen]
lemma char_a (j l : Fin N) (h) : character N k i (gen k (.a j l h)) = 0 := by
  simp [character, gen]
lemma char_s (j : Fin N) : character N k i (gen k (.s j)) = 0 := by
  simp [character, gen]

lemma simple_eq : simpleModule N k i = ModuleCat.of (BrauerChain N k) (XM N k i) := rfl

noncomputable abbrev mO (N : ℕ) (k : Type u) [Field k] := ModuleCat.of (BrauerChain N k) ((RO N).M k)
noncomputable abbrev mP (N : ℕ) (k : Type u) [Field k] := ModuleCat.of (BrauerChain N k) ((RP N).M k)
noncomputable abbrev mX (N : ℕ) (k : Type u) [Field k] (i : Fin N) := ModuleCat.of (BrauerChain N k) (XM N k i)

lemma term_XM (t : Fin (2 * N)) (w : XM N k i) (f : PB N → k) (hf : f (.x t) = 0) :
    term t w f = 0 := by
  have e1 : ∀ j : Fin N, gen k (.s j) • w = 0 := by intro j; rw [XM_smul, char_s, zero_smul]
  have e2 : ∀ (j l : Fin N) (h), gen k (.a j l h) • w = 0 := by intro j l h; rw [XM_smul, char_a, zero_smul]
  simp only [term, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, hf, e1]
  split_ifs <;> simp [e2]

/-- radical acts by zero, so a map from the projective to the simple kills the syzygy -/
lemma hom_P_zero (h : (RP N).M k →ₗ[BrauerChain N k] XM N k i) (f : (RO N).M k) :
    h (bmap (k := k) preI cI f) = 0 := by
  rw [← bigMap_Xs (bmap (k := k) preI cI f), map_bigMap]
  refine Finset.sum_eq_zero fun t _ => ?_
  exact term_XM i t _ _ rfl

/-- the function supported at `x 0` -/
def iotaF (k : Type u) [Field k] (hN : 0 < N) : k →ₗ[k] (OB N → k) where
  toFun c b := match b with
    | .x t => if t.val = 0 then c else 0
    | .v _ _ => 0
  map_add' c d := by funext b; cases b <;> simp; split_ifs <;> simp
  map_smul' c d := by funext b; cases b <;> simp

lemma iotaF_comm (hN : 0 < N) (g : Gen N) (c : k) :
    iotaF k hN (character N k ⟨0, hN⟩ (gen k g) * c) = L k (actO g) (iotaF k hN c) := by
  funext b
  rw [L_apply]
  cases g with
  | e j =>
    rw [char_e]
    cases b with
    | x t =>
      by_cases ht : t.val = 0
      · have : pi t = ⟨0, hN⟩ := by ext; simp [pi, ht, hN]
        by_cases hj : j = ⟨0, hN⟩
        · subst hj; simp [actO, iotaF, this, ht]
        · have hj' : ¬ (⟨0, hN⟩ : Fin N) = j := Ne.symm hj
          simp [actO, iotaF, this, ht, hj, hj']
      · simp only [actO]; split_ifs <;> simp_all [iotaF]
    | v t h => simp only [actO]; split_ifs <;> simp_all [iotaF]
  | a j l h =>
    rw [char_a]
    cases b with
    | x t => simp [actO]
    | v t h =>
      have : t.val ≠ 0 := by intro h'; exact h (Or.inl h')
      simp only [actO]; split_ifs <;> simp_all [iotaF]
  | s j => rw [char_s]; simp [actO]

lemma co_comm (hN : 0 < N) (t : Fin (2 * N)) (ht : pi t = ⟨0, hN⟩) (g : Gen N) (f : OB N → k) :
    L k (actO g) f (OB.x t) = character N k ⟨0, hN⟩ (gen k g) * f (OB.x t) := by
  rw [L_apply]
  cases g with
  | e j =>
    rw [char_e]
    by_cases hj : j = ⟨0, hN⟩
    · subst hj; simp [actO, ht]
    · have hj' : ¬ (⟨0, hN⟩ : Fin N) = j := Ne.symm hj
      simp [actO, ht, hj, hj']
  | a j l h => rw [char_a]; simp [actO]
  | s j => rw [char_s]; simp [actO]

/-- a coordinate -/
def coF (k : Type u) [Field k] (t : Fin (2 * N)) : (OB N → k) →ₗ[k] k :=
  LinearMap.proj (OB.x t)

/-- the embedding of the simple module as the component `0` -/
noncomputable def iotaL (hN : 0 < N) : XM N k ⟨0, hN⟩ →ₗ[BrauerChain N k] (RO N).M k :=
  mkLin (k := k) (M := XM N k ⟨0, hN⟩) (M' := (RO N).M k)
    (show XM N k ⟨0, hN⟩ →ₗ[k] (RO N).M k from iotaF k hN) (by
    intro g c
    rw [BRep.gen_smul, XM_smul]
    exact iotaF_comm (k := k) hN g c)

/-- the projection to the coordinate `x t`, when `t` lies over the vertex `0` -/
noncomputable def coL (hN : 0 < N) (t : Fin (2 * N)) (ht : pi t = ⟨0, hN⟩) :
    (RO N).M k →ₗ[BrauerChain N k] XM N k ⟨0, hN⟩ :=
  mkLin (k := k) (M := (RO N).M k) (M' := XM N k ⟨0, hN⟩)
    (show (RO N).M k →ₗ[k] XM N k ⟨0, hN⟩ from (let F : (OB N → k) →ₗ[k] k := coF k t; F)) (by
    intro g f
    rw [BRep.gen_smul, XM_smul]
    exact co_comm (k := k) hN t ht g f)

/-- single vectors of the syzygy -/
def Of (k : Type u) [Field k] (t : Fin (2 * N)) : OB N → k := fun b => if b = OB.x t then 1 else 0
def Ov (k : Type u) [Field k] (t : Fin (2 * N)) (h : ¬ turn t) : OB N → k :=
  fun b => if b = OB.v t h then 1 else 0

def OfM (k : Type u) [Field k] (t : Fin (2 * N)) : (RO N).M k := Of k t
def OvM (k : Type u) [Field k] (t : Fin (2 * N)) (h : ¬ turn t) : (RO N).M k := Ov k t h

lemma O_decomp (f : OB N → k) :
    f = ∑ t, (f (.x t) • Of k t + if h : ¬ turn t then f (.v t h) • Ov k t h else 0) := by
  funext b
  rw [Finset.sum_apply]
  cases b with
  | x s =>
    rw [Finset.sum_eq_single s]
    · by_cases h : turn s <;> simp [h, Of, Ov]
    · intro t _ hts
      by_cases h : turn t <;> simp [h, Of, Ov, Ne.symm hts]
    · simp
  | v s hs =>
    rw [Finset.sum_eq_single s]
    · simp [hs, Of, Ov]
    · intro t _ hts
      by_cases h : turn t <;> simp [h, Of, Ov, Ne.symm hts]
    · simp

/-- every map from the syzygy to the simple module is a combination of two coordinates -/
lemma hom_O (hN : 0 < N) (g : (RO N).M k →ₗ[BrauerChain N k] XM N k ⟨0, hN⟩) :
    ∃ c1 c2 : k, ∀ f : OB N → k,
      (g (show (RO N).M k from f) : k) = c1 * f (.x ⟨0, by omega⟩) + c2 * f (.x ⟨2 * N - 1, by omega⟩) := by
  have gs : ∀ (c : k) (m : (RO N).M k), g (c • m) = c • g m := fun c m => g.map_smul_of_tower c m
  have h1 : ∀ t h, g (OvM k t h) = 0 := by
    intro t h
    have : OvM k t h = gen k (.a _ _ (adjv t h)) • OfM k t := by
      rw [BRep.gen_smul]
      funext b
      change Ov k t h b = L k (actO _) (Of k t) b
      rw [L_apply]
      cases b with
      | x s => simp [Ov, actO]
      | v s hs =>
        by_cases hst : s = t
        · subst hst; simp [Ov, Of, actO]
        · simp only [Ov, actO]; split_ifs <;> simp_all [Of]
    rw [this, map_smul, XM_smul, char_a, zero_smul]
  have h2 : ∀ t, pi t ≠ ⟨0, hN⟩ → g (OfM k t) = 0 := by
    intro t ht
    have : OfM k t = gen k (.e (pi t)) • OfM k t := by
      rw [BRep.gen_smul]
      funext b
      change Of k t b = L k (actO _) (Of k t) b
      rw [L_apply]
      cases b with
      | x s =>
        simp only [actO]; split_ifs <;> simp_all [Of] <;>
          exact fun h => absurd (congrArg pi h) (by assumption)
      | v s hs => simp only [actO]; split_ifs <;> simp_all [Of]
    rw [this, map_smul, XM_smul, char_e, if_neg ht, zero_smul]
  refine ⟨g (OfM k ⟨0, by omega⟩), g (OfM k ⟨2 * N - 1, by omega⟩), fun f => ?_⟩
  have h3 : g (show (RO N).M k from f) = ∑ t, (f (.x t) • g (OfM k t) : XM N k ⟨0, hN⟩) := by
    have := congrArg (fun f : OB N → k => g (show (RO N).M k from f)) (O_decomp f)
    refine this.trans ?_
    refine (map_sum g _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
    refine (map_add g _ _).trans ?_
    have h4 : g (show (RO N).M k from (if h : ¬ turn t then f (.v t h) • Ov k t h else 0 : OB N → k)) = 0 := by
      split_ifs with h
      · exact map_zero g
      · refine (gs _ _).trans ?_
        exact (congrArg (f (.v t h) • ·) (h1 t h)).trans (smul_zero _)
    rw [h4, add_zero]
    exact gs _ _
  rw [h3, Finset.sum_eq_add (⟨0, by omega⟩ : Fin (2 * N)) ⟨2 * N - 1, by omega⟩]
  · change f _ * _ + f _ * _ = _
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro t _ ht
    rw [h2, smul_zero]
    intro h
    have h5 := congrArg Fin.val h
    have := piv t
    have := t.2
    have h6 : t.val ≠ 0 := fun h => ht.1 (Fin.ext h)
    have h7 : t.val ≠ 2 * N - 1 := fun h => ht.2 (Fin.ext h)
    simp only at h5
    omega
  · simp
  · simp
end mods
section exts
variable {N : ℕ} {k : Type u} [Field k]

noncomputable def iI (N : ℕ) (k : Type u) [Field k] : mO N k ⟶ mP N k :=
  ModuleCat.ofHom (bmap preI cI)
noncomputable def pP (N : ℕ) (k : Type u) [Field k] : mP N k ⟶ mO N k :=
  ModuleCat.ofHom (bmap preP cP)
noncomputable def eO (k : Type u) [Field k] (s : Fin (2 * N)) : mO N k ⟶ mO N k :=
  ModuleCat.ofHom (bmap (epO s) (ceO s))
noncomputable def eP (k : Type u) [Field k] (s : Fin (2 * N)) : mP N k ⟶ mP N k :=
  ModuleCat.ofHom (bmap (epP s) (ceP s))
noncomputable def qO (N : ℕ) (k : Type u) [Field k] : mO N k ⟶ mO N k :=
  ModuleCat.ofHom (bmap qtO cqO)
noncomputable def qP (N : ℕ) (k : Type u) [Field k] : mP N k ⟶ mP N k :=
  ModuleCat.ofHom (bmap qtP cqP)

lemma comp_eq {α β γ δ : Type} {A : BRep N α} {B : BRep N β} {C : BRep N γ} {D : BRep N δ}
    (φ : β → Option α) (hφ) (ψ : γ → Option β) (hψ) (φ' : δ → Option α) (hφ')
    (ψ' : γ → Option δ) (hψ') (h : ∀ b, (ψ b).bind φ = (ψ' b).bind φ') :
    ModuleCat.ofHom (bmap (k := k) (R := A) (R' := B) φ hφ) ≫
      ModuleCat.ofHom (bmap (k := k) (R := B) (R' := C) ψ hψ) =
    ModuleCat.ofHom (bmap (k := k) (R := A) (R' := D) φ' hφ') ≫
      ModuleCat.ofHom (bmap (k := k) (R := D) (R' := C) ψ' hψ') := by
  have key : ∀ f : α → k, L k ψ (L k φ f) = L k ψ' (L k φ' f) := by
    intro f; rw [L_comp, L_comp]; simp only [h]
  ext f
  exact key f

lemma w0 : iI N k ≫ pP N k = 0 := by
  ext f
  have key : ∀ f : OB N → k, L k preP (L k preI f) = 0 := by
    intro f; funext b; cases b <;> simp [L_apply, preP, preI]
  exact key f

noncomputable def SS (N : ℕ) (k : Type u) [Field k] : ShortComplex (ModuleCat.{u} (BrauerChain N k)) :=
  ShortComplex.mk (iI N k) (pP N k) w0

def lft : OB N → Option (PB N)
  | .x t => if h : turn t then some (.z (tt t)) else
      if h : ¬ turn (sg (tt t)) then some (.n (tt t) h) else none
  | .v t _ => some (.z (tt t))

lemma lft_I (f : OB N → k) : L k lft (L k preI f) = f := by
  funext b
  rw [L_comp, L_apply]
  cases b with
  | x t => by_cases h : turn t <;> simp [lft, h, preI]
  | v t h => simp [lft, preI, h]

lemma I_lft (f : PB N → k) (hf : L k preP f = 0) : L k preI (L k lft f) = f := by
  have h1 : ∀ t, f (.x t) = 0 := fun t => congrFun hf (.x t)
  have h2 : ∀ t h, f (.v t h) = 0 := fun t h => congrFun hf (.v t h)
  funext b
  rw [L_comp, L_apply]
  cases b with
  | x t => simp [preI, h1]
  | v t h => simp [preI, h2]
  | n t h => simp [preI, lft, h]
  | z t => by_cases h : turn (sg t) <;> simp [preI, lft, h]

lemma SS_exact : (SS N k).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact ⟨(L k lft x : OB N → k), I_lft x hx⟩
  · rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have h := congrArg (fun f : PB N → k => L k lft f) hab
    exact (lft_I a).symm.trans (h.trans (lft_I b))
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    refine ⟨fun b => match b with
      | .x t => (y : OB N → k) (.x t)
      | .v t h => (y : OB N → k) (.v t h)
      | _ => 0, ?_⟩
    funext b
    cases b <;> rfl

lemma sg_inj {s t : Fin (2 * N)} (h : sg s = sg t) : s = t := by
  rw [← tt_sg s, h, tt_sg]
lemma tt_inj {s t : Fin (2 * N)} (h : tt s = tt t) : s = t := by
  rw [← sg_tt s, h, sg_tt]

lemma c1 (s : Fin (2 * N)) : eO k (sg s) ≫ iI N k = iI N k ≫ eP k s := by
  refine comp_eq _ _ _ _ _ _ _ _ fun b => ?_
  cases b with
  | x t => simp only [epP]; split_ifs <;> simp [preI]
  | v t h => simp only [epP]; split_ifs <;> simp [preI]
  | n t h =>
    by_cases hs : t = s
    · subst hs; simp [preI, epP, epO]
    · have : ¬ sg t = sg s := fun h => hs (sg_inj h)
      simp [preI, epP, epO, hs, this]
  | z t =>
    by_cases hs : t = s
    · subst hs; by_cases h : turn (sg t) <;> simp [preI, epP, epO, h]
    · have : ¬ sg t = sg s := fun h => hs (sg_inj h)
      by_cases h : turn (sg t) <;> simp [preI, epP, epO, hs, this, h]

lemma c2 (s : Fin (2 * N)) : eP k s ≫ pP N k = pP N k ≫ eO k s := by
  refine comp_eq _ _ _ _ _ _ _ _ fun b => ?_
  cases b <;> simp only [epO, preP] <;> split_ifs <;> simp_all [preP, epP]

lemma c3 : qO N k ≫ iI N k = iI N k ≫ qP N k := by
  refine comp_eq _ _ _ _ _ _ _ _ fun b => ?_
  cases b with
  | x t => simp only [qtP]; split_ifs <;> simp [preI]
  | v t h => simp [preI, qtP]
  | n t h =>
    by_cases ht : turn t <;> by_cases h2 : turn (tt t) <;> simp [preI, qtP, qtO, h, ht, h2]
  | z t =>
    by_cases ht : turn t <;> by_cases h2 : turn (sg t) <;> simp [preI, qtP, qtO, ht, h2]

lemma c4 : qP N k ≫ pP N k = pP N k ≫ qO N k := by
  refine comp_eq _ _ _ _ _ _ _ _ fun b => ?_
  cases b with
  | x t => by_cases ht : turn t <;> simp [preP, qtP, qtO, ht]
  | v t h => simp [preP, qtP, qtO]

noncomputable def se (k : Type u) [Field k] (s : Fin (2 * N)) : SS N k ⟶ SS N k where
  τ₁ := eO k (sg s)
  τ₂ := eP k s
  τ₃ := eO k s
  comm₁₂ := c1 s
  comm₂₃ := c2 s
noncomputable def sq (N : ℕ) (k : Type u) [Field k] : SS N k ⟶ SS N k where
  τ₁ := qO N k
  τ₂ := qP N k
  τ₃ := qO N k
  comm₁₂ := c3
  comm₂₃ := c4

noncomputable def dl (N : ℕ) (k : Type u) [Field k] : Ext.{u} (mO N k) (mO N k) 1 :=
  (SS_exact (N := N) (k := k)).extClass

lemma dl_e (s : Fin (2 * N)) : (dl N k).comp (Ext.mk₀ (eO k (sg s))) (add_zero 1) =
    (Ext.mk₀ (eO k s)).comp (dl N k) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality SS_exact SS_exact (se k s)
lemma dl_q : (dl N k).comp (Ext.mk₀ (qO N k)) (add_zero 1) =
    (Ext.mk₀ (qO N k)).comp (dl N k) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality SS_exact SS_exact (sq N k)

noncomputable def dp (N : ℕ) (k : Type u) [Field k] : ∀ n : ℕ, Ext.{u} (mO N k) (mO N k) n
  | 0 => Ext.mk₀ (𝟙 _)
  | n + 1 => (dl N k).comp (dp N k n) (add_comm 1 n)

lemma dp_add (m n p : ℕ) (h : m + n = p) : (dp N k m).comp (dp N k n) h = dp N k p := by
  induction m generalizing p with
  | zero =>
    obtain rfl : n = p := by omega
    exact Ext.mk₀_id_comp _
  | succ m ih =>
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨m + n, by omega⟩
    rw [dp, dp, Ext.comp_assoc (a₂₃ := p) _ _ _ _ (by omega) (by omega), ih p (by omega)]

lemma dp_q (n : ℕ) : (dp N k n).comp (Ext.mk₀ (qO N k)) (add_zero n) =
    (Ext.mk₀ (qO N k)).comp (dp N k n) (zero_add n) := by
  induction n with
  | zero => simp [dp]
  | succ n ih =>
    rw [dp, Ext.comp_assoc (a₂₃ := n) _ _ _ _ (by omega) (by omega), ih,
      ← Ext.comp_assoc (a₁₂ := 1) _ _ _ (by omega) (by omega) (by omega), dl_q,
      Ext.comp_assoc (a₂₃ := n + 1) _ _ _ _ (by omega) (by omega)]

def idx (hN : 0 < N) (n : ℕ) : Fin (2 * N) := ⟨n % (2 * N), Nat.mod_lt _ (by omega)⟩
lemma sg_idx (hN : 0 < N) (n : ℕ) : sg (idx hN n) = idx hN (n + 1) := by
  have h := sgv (idx hN n)
  ext
  have h1 : (idx hN n).val = n % (2 * N) := rfl
  have h2 : (idx hN (n + 1)).val = (n + 1) % (2 * N) := rfl
  have h3 := Nat.mod_lt n (show 0 < 2 * N by omega)
  rw [h2, Nat.add_mod]
  rcases Nat.lt_or_ge 1 (2 * N) with h4 | h4
  · rw [Nat.mod_eq_of_lt h4]
    rcases h with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show n % (2 * N) + 1 = 2 * N by omega, Nat.mod_self]; omega
  · omega

lemma dp_e (hN : 0 < N) (m n p : ℕ) (h : m + n = p) :
    (dp N k n).comp (Ext.mk₀ (eO k (idx hN p))) (add_zero n) =
    (Ext.mk₀ (eO k (idx hN m))).comp (dp N k n) (zero_add n) := by
  induction n generalizing m with
  | zero => obtain rfl : m = p := by omega
            simp [dp]
  | succ n ih =>
    rw [dp, Ext.comp_assoc (a₂₃ := n) _ _ _ _ (by omega) (by omega), ih (m + 1) (by omega),
      ← Ext.comp_assoc (a₁₂ := 1) _ _ _ (by omega) (by omega) (by omega), ← sg_idx, dl_e,
      Ext.comp_assoc (a₂₃ := n + 1) _ _ _ _ (by omega) (by omega)]

variable (hN : 0 < N)

lemma p0 : pi (idx hN 0) = ⟨0, hN⟩ := by
  have := piv (idx hN 0)
  have h1 : (idx hN 0).val = 0 := Nat.zero_mod _
  ext; simp only; omega
lemma p1 : pi (idx hN (2 * N - 1)) = ⟨0, hN⟩ := by
  have := piv (idx hN (2 * N - 1))
  have h1 : (idx hN (2 * N - 1)).val = 2 * N - 1 := Nat.mod_eq_of_lt (by omega)
  ext; simp only; omega

noncomputable def io (k : Type u) [Field k] : mX N k ⟨0, hN⟩ ⟶ mO N k := ModuleCat.ofHom (iotaL hN)
noncomputable def rr (k : Type u) [Field k] : mO N k ⟶ mX N k ⟨0, hN⟩ :=
  ModuleCat.ofHom (coL hN (idx hN 0) (p0 hN))
noncomputable def qq (k : Type u) [Field k] : mO N k ⟶ mX N k ⟨0, hN⟩ :=
  ModuleCat.ofHom (coL hN (idx hN (2 * N - 1)) (p1 hN))

lemma i0 : (idx hN 0).val = 0 := Nat.zero_mod _
lemma i1 : (idx hN (2 * N - 1)).val = 2 * N - 1 := Nat.mod_eq_of_lt (by omega)
lemma i01 : idx hN 0 ≠ idx hN (2 * N - 1) := by
  intro h; have := congrArg Fin.val h; rw [i0, i1] at this; omega
lemma t0 : turn (idx hN 0) := Or.inl (i0 hN)
lemma tt0 : tt (idx hN 0) = idx hN (2 * N - 1) := by
  have := ttv (idx hN 0); have := i0 hN; have := i1 hN; ext; omega

lemma io_rr : io hN k ≫ rr hN k = 𝟙 _ := by
  ext c
  have key : ∀ c : k, iotaF k hN c (.x (idx hN 0)) = c := by intro c; simp [iotaF, i0]
  exact key c
lemma rr_io : rr hN k ≫ io hN k = eO k (idx hN 0) := by
  ext f
  have key : ∀ f : OB N → k, iotaF k hN (f (.x (idx hN 0))) = L k (epO (idx hN 0)) f := by
    intro f; funext b
    have h0 := i0 hN
    cases b with
    | x t =>
      by_cases h : t = idx hN 0
      · subst h; simp [iotaF, L_apply, epO, h0]
      · have : ¬ t.val = 0 := fun h' => h (Fin.ext (h'.trans h0.symm))
        simp [iotaF, L_apply, epO, h, this]
    | v t h =>
      have : ¬ t = idx hN 0 := by rintro rfl; exact h (t0 hN)
      simp [iotaF, L_apply, epO, this]
  exact key f
lemma io_e : io hN k ≫ eO k (idx hN 0) = io hN k := by
  rw [← rr_io, ← Category.assoc, io_rr, Category.id_comp]
lemma e_co (s t : Fin (2 * N)) (ht) :
    eO k s ≫ ModuleCat.ofHom (coL (k := k) hN t ht) =
      if t = s then ModuleCat.ofHom (coL (k := k) hN t ht) else 0 := by
  have key : ∀ f : OB N → k, L k (epO s) f (.x t) = if t = s then f (.x t) else 0 := by
    intro f; simp only [L_apply, epO]; split_ifs <;> rfl
  split_ifs with h
  · ext f; exact (key f).trans (if_pos h)
  · ext f; exact (key f).trans (if_neg h)
lemma q_rr : qO N k ≫ rr hN k = qq hN k := by
  ext f
  have key : ∀ f : OB N → k, L k qtO f (.x (idx hN 0)) = f (.x (idx hN (2 * N - 1))) := by
    intro f; simp [L_apply, qtO, t0, tt0]
  exact key f
lemma q_qq (h1 : N = 1) : qO N k ≫ qq hN k = rr hN k := by
  ext f
  have ht : turn (idx hN (2 * N - 1)) := Or.inr (by rw [i1]; omega)
  have h2 : tt (idx hN (2 * N - 1)) = idx hN 0 := by
    have := ttv (idx hN (2 * N - 1)); have := i0 hN; have := i1 hN; ext; omega
  have key : ∀ f : OB N → k, L k qtO f (.x (idx hN (2 * N - 1))) = f (.x (idx hN 0)) := by
    intro f; simp [L_apply, qtO, ht, h2]
  exact key f
lemma e_q : eO k (idx hN (2 * N - 1)) ≫ qO N k = qO N k ≫ eO k (idx hN 0) := by
  refine comp_eq _ _ _ _ _ _ _ _ fun b => ?_
  cases b with
  | x t =>
    by_cases h : t = idx hN 0
    · subst h; simp [qtO, epO, t0, tt0]
    · have : ¬ tt t = idx hN (2 * N - 1) := fun h' => h (tt_inj (h'.trans (tt0 hN).symm))
      by_cases ht : turn t <;> simp [qtO, epO, h, this, ht]
  | v t hh =>
    by_cases h : t = idx hN 0
    · subst h; exact absurd (t0 hN) hh
    · have : ¬ tt t = idx hN (2 * N - 1) := fun h' => h (tt_inj (h'.trans (tt0 hN).symm))
      simp [qtO, epO, h, this]
end exts
section final1
variable {N : ℕ} {k : Type u} [Field k] (hN : 0 < N)

lemma dl_surj (d : ℕ) (y : Ext.{u} (mO N k) (mX N k ⟨0, hN⟩) (d + 1)) :
    ∃ x : Ext.{u} (mO N k) (mX N k ⟨0, hN⟩) d, (dl N k).comp x (add_comm 1 d) = y := by
  have : Projective (SS N k).X₂ := (inferInstance : Projective (mP N k))
  exact Ext.contravariant_sequence_exact₃ SS_exact _ y (Ext.eq_zero_of_projective _) (add_comm 1 d)

lemma dl_inj (d : ℕ) (x : Ext.{u} (mO N k) (mX N k ⟨0, hN⟩) d)
    (h : (dl N k).comp x (add_comm 1 d) = 0) : x = 0 := by
  have : Projective (SS N k).X₂ := (inferInstance : Projective (mP N k))
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ SS_exact _ x (add_comm 1 d) h
  cases d with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [← hy]
    have h0 : (SS N k).f ≫ g = 0 := by
      ext f
      exact hom_P_zero _ (ModuleCat.Hom.hom g) f
    rw [Ext.mk₀_comp_mk₀, h0, Ext.mk₀_zero]; rfl
  | succ d => rw [← hy, Ext.eq_zero_of_projective y, Ext.comp_zero]; rfl

/-- scalar multiplication on morphisms, from the linear structure of the category -/
noncomputable abbrev lsm {X Y : ModuleCat.{u} (BrauerChain N k)} (c : k) (g : X ⟶ Y) : X ⟶ Y :=
  (Linear.homModule (R := k) X Y).toSMul.smul c g

lemma smul_hom_apply (c : k) (g : mO N k ⟶ mX N k ⟨0, hN⟩) (f : (RO N).M k) :
    (show k from (lsm c g).hom f) = c * (show k from g.hom f) := by
  have : (lsm c g).hom f = (algebraMap k (BrauerChain N k) c) • (g.hom f) := rfl
  have h2 : ∀ x : XM N k ⟨0, hN⟩, (algebraMap k (BrauerChain N k) c) • x = c • x := by
    intro x; rw [XM_smul, AlgHom.commutes]; rfl
  exact this.trans (h2 _)

lemma hom_O' (g : mO N k ⟶ mX N k ⟨0, hN⟩) : ∃ c1 c2 : k, g = lsm c1 (rr hN k) + lsm c2 (qq hN k) := by
  obtain ⟨c1, c2, h⟩ := hom_O hN (ModuleCat.Hom.hom g)
  refine ⟨c1, c2, ?_⟩
  ext f
  refine (h f).trans ?_
  have e : (show k from (lsm c1 (rr hN k) + lsm c2 (qq hN k)).hom f) =
      (show k from (lsm c1 (rr hN k)).hom f) + (show k from (lsm c2 (qq hN k)).hom f) := rfl
  refine Eq.trans ?_ e.symm
  rw [smul_hom_apply, smul_hom_apply]
  have h0 : (⟨0, by omega⟩ : Fin (2 * N)) = idx hN 0 := Fin.ext (i0 hN).symm
  have h1 : (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) = idx hN (2 * N - 1) := Fin.ext (i1 hN).symm
  rw [h0, h1]
  rfl

lemma dp_inj (d : ℕ) (g : mO N k ⟶ mX N k ⟨0, hN⟩)
    (h : (dp N k d).comp (Ext.mk₀ g) (add_zero d) = 0) : g = 0 := by
  induction d with
  | zero => rw [dp, Ext.mk₀_comp_mk₀, Category.id_comp] at h; exact (Ext.mk₀_eq_zero_iff g).1 h
  | succ d ih =>
    apply ih
    apply dl_inj hN
    rw [dp, Ext.comp_assoc (a₂₃ := d) _ _ _ _ (by omega) (by omega)] at h
    exact h

lemma dp_surj (d : ℕ) (y : Ext.{u} (mO N k) (mX N k ⟨0, hN⟩) d) :
    ∃ g : mO N k ⟶ mX N k ⟨0, hN⟩, (dp N k d).comp (Ext.mk₀ g) (add_zero d) = y := by
  induction d with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    exact ⟨g, by rw [dp, Ext.mk₀_comp_mk₀, Category.id_comp]⟩
  | succ d ih =>
    obtain ⟨x, rfl⟩ := dl_surj hN d y
    obtain ⟨g, rfl⟩ := ih x
    exact ⟨g, by rw [dp, Ext.comp_assoc (a₂₃ := d) _ _ _ _ (by omega) (by omega)]⟩

/-- a map, then a power of the extension class, then a map -/
noncomputable def AA {X Y : ModuleCat.{u} (BrauerChain N k)} (f : X ⟶ mO N k) (d : ℕ)
    (g : mO N k ⟶ Y) : Ext.{u} X Y d :=
  (Ext.mk₀ f).comp ((dp N k d).comp (Ext.mk₀ g) (add_zero d)) (zero_add d)

variable {X Y Z : ModuleCat.{u} (BrauerChain N k)}

lemma AA_pre {X' : ModuleCat.{u} (BrauerChain N k)} (h : X' ⟶ X) (f : X ⟶ mO N k) (d : ℕ)
    (g : mO N k ⟶ Y) : (Ext.mk₀ h).comp (AA f d g) (zero_add d) = AA (h ≫ f) d g := by
  rw [AA, Ext.mk₀_comp_mk₀_assoc]; rfl

lemma AA_aux (f : X ⟶ mO N k) (d : ℕ) (g : mO N k ⟶ Y) (v v' : mO N k ⟶ mO N k)
    (h : (dp N k d).comp (Ext.mk₀ v) (add_zero d) = (Ext.mk₀ v').comp (dp N k d) (zero_add d)) :
    AA (f ≫ v') d g = AA f d (v ≫ g) := by
  have h1 : (Ext.mk₀ v').comp ((dp N k d).comp (Ext.mk₀ g) (add_zero d)) (zero_add d)
      = (dp N k d).comp (Ext.mk₀ (v ≫ g)) (add_zero d) := by
    rw [← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc (Ext.mk₀ v') (dp N k d) (Ext.mk₀ g) (zero_add d) (add_zero d) (by omega), ← h,
      Ext.comp_assoc (dp N k d) (Ext.mk₀ v) (Ext.mk₀ g) (add_zero d) (zero_add 0) (by omega)]
  rw [AA, AA, ← Ext.mk₀_comp_mk₀_assoc, h1]

lemma AA_q (f : X ⟶ mO N k) (d : ℕ) (g : mO N k ⟶ Y) :
    AA (f ≫ qO N k) d g = AA f d (qO N k ≫ g) := AA_aux f d g _ _ (dp_q d)

lemma AA_e (f : X ⟶ mO N k) (m d p : ℕ) (h : m + d = p) (g : mO N k ⟶ Y) :
    AA (f ≫ eO k (idx hN m)) d g = AA f d (eO k (idx hN p) ≫ g) :=
  AA_aux f d g _ _ (dp_e hN m d p h)

/-- product, when the middle map is absorbed on the left -/
lemma AA_mul (f : X ⟶ mO N k) (a : ℕ) (g : mO N k ⟶ Y) (f' : Y ⟶ mO N k) (b : ℕ)
    (g' : mO N k ⟶ Z) (c : ℕ) (hc : a + b = c) (F : X ⟶ mO N k)
    (h : AA f a (g ≫ f') = AA F a (𝟙 _)) :
    (AA f a g).comp (AA f' b g') hc = AA F c g' := by
  have h1 : (AA f a g).comp (Ext.mk₀ f') (add_zero a) = AA f a (g ≫ f') := by
    rw [AA, AA, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc (Ext.mk₀ f) _ (Ext.mk₀ f') (zero_add a) (add_zero a) (by omega),
      Ext.comp_assoc (dp N k a) (Ext.mk₀ g) (Ext.mk₀ f') (add_zero a) (zero_add 0) (by omega)]
  have h2 : (AA f' b g') = (Ext.mk₀ f').comp ((dp N k b).comp (Ext.mk₀ g') (add_zero b))
      (zero_add b) := rfl
  have h3 : AA F a (𝟙 (mO N k)) = (Ext.mk₀ F).comp (dp N k a) (zero_add a) := by
    rw [AA, Ext.comp_mk₀_id]
  rw [h2, ← Ext.comp_assoc (AA f a g) (Ext.mk₀ f') _ (add_zero a) (zero_add b) (by omega), h1, h, h3,
    Ext.comp_assoc (Ext.mk₀ F) (dp N k a) _ (zero_add a) hc (by omega),
    ← Ext.comp_assoc (dp N k a) (dp N k b) (Ext.mk₀ g') hc (add_zero b) (by omega), dp_add a b c hc]
  rfl

lemma idx_eq {a b : ℕ} (h : a % (2 * N) = b % (2 * N)) : idx hN a = idx hN b := Fin.ext h

noncomputable def YY (k : Type u) [Field k] (d : ℕ) : Ext.{u} (mX N k ⟨0, hN⟩) (mX N k ⟨0, hN⟩) d :=
  AA (io hN k) d (rr hN k)
noncomputable def HH (k : Type u) [Field k] (d : ℕ) : Ext.{u} (mX N k ⟨0, hN⟩) (mX N k ⟨0, hN⟩) d :=
  AA (io hN k) d (qq hN k)

lemma AA_zero (f : X ⟶ mO N k) (d : ℕ) : AA f d (0 : mO N k ⟶ Y) = 0 := by
  rw [AA, Ext.mk₀_zero, Ext.comp_zero, Ext.comp_zero]

lemma io_idx (a : ℕ) (g : mO N k ⟶ Y) :
    AA (io hN k) a g = AA (io hN k) a (eO k (idx hN a) ≫ g) := by
  rw [← AA_e hN (io hN k) 0 a a (by omega) g, io_e]

lemma YY_zero (d : ℕ) (hd : d % (2 * N) ≠ 0) : YY hN k d = 0 := by
  rw [YY, io_idx, rr, e_co, if_neg, AA_zero]
  intro h; have := congrArg Fin.val h; rw [i0] at this; exact hd this.symm
lemma HH_zero (d : ℕ) (hd : d % (2 * N) ≠ 2 * N - 1) : HH hN k d = 0 := by
  rw [HH, io_idx, qq, e_co, if_neg, AA_zero]
  intro h; have := congrArg Fin.val h; rw [i1] at this; exact hd this.symm

lemma YY_ne (d : ℕ) (hd : d % (2 * N) = 0) : YY hN k d ≠ 0 := by
  intro h
  have h1 : (Ext.mk₀ (rr hN k)).comp (YY hN k d) (zero_add d) = 0 := by rw [h, Ext.comp_zero]
  rw [YY, AA_pre, rr_io, ← Category.id_comp (eO k (idx hN 0)), AA_e hN _ 0 d d (by omega),
    idx_eq hN (a := d) (b := 0) (by rw [hd, Nat.zero_mod])] at h1
  have h2 : eO k (idx hN 0) ≫ rr hN k = rr hN k := by rw [rr, e_co, if_pos rfl]
  rw [h2, AA, Ext.mk₀_id_comp] at h1
  have h3 := dp_inj hN d _ h1
  have h4 := io_rr hN (k := k)
  rw [h3, Limits.comp_zero] at h4
  have h5 := congrArg (fun F : mX N k ⟨0, hN⟩ ⟶ mX N k ⟨0, hN⟩ => (F.hom (1 : k) : k)) h4
  exact zero_ne_one (α := k) h5

lemma HH_ne (d : ℕ) (hd : d % (2 * N) = 2 * N - 1) : HH hN k d ≠ 0 := by
  intro h
  have h1 : (Ext.mk₀ (rr hN k)).comp (HH hN k d) (zero_add d) = 0 := by rw [h, Ext.comp_zero]
  rw [HH, AA_pre, rr_io, ← Category.id_comp (eO k (idx hN 0)), AA_e hN _ 0 d d (by omega),
    idx_eq hN (a := d) (b := 2 * N - 1) (by rw [hd, Nat.mod_eq_of_lt (by omega)])] at h1
  have h2 : eO k (idx hN (2 * N - 1)) ≫ qq hN k = qq hN k := by rw [qq, e_co, if_pos rfl]
  rw [h2, AA, Ext.mk₀_id_comp] at h1
  have h3 := dp_inj hN d _ h1
  have h5 := congrArg (fun F : mO N k ⟶ mX N k ⟨0, hN⟩ =>
    (F.hom (OfM k (idx hN (2 * N - 1))) : k)) h3
  have h6 : Of k (idx hN (2 * N - 1)) (.x (idx hN (2 * N - 1))) = (0 : k) := h5
  simp [Of] at h6

lemma span_XX (d : ℕ) (z : Ext.{u} (mX N k ⟨0, hN⟩) (mX N k ⟨0, hN⟩) d) :
    ∃ c1 c2 : k, z = c1 • YY hN k d + c2 • HH hN k d := by
  obtain ⟨g, hg⟩ := dp_surj hN d ((Ext.mk₀ (rr hN k)).comp z (zero_add d))
  obtain ⟨c1, c2, rfl⟩ := hom_O' hN g
  refine ⟨c1, c2, ?_⟩
  have h : z = (Ext.mk₀ (io hN k)).comp ((Ext.mk₀ (rr hN k)).comp z (zero_add d)) (zero_add d) := by
    rw [Ext.mk₀_comp_mk₀_assoc, io_rr, Ext.mk₀_id_comp]
  have e1 : (Ext.mk₀ (io hN k)).comp ((dp N k d).comp (Ext.mk₀ (lsm c1 (rr hN k))) (add_zero d))
      (zero_add d) = c1 • YY hN k d := by
    have s1 : Ext.mk₀ (lsm c1 (rr hN k)) = c1 • Ext.mk₀ (rr hN k) := Ext.mk₀_smul c1 _
    rw [s1, Ext.comp_smul, Ext.comp_smul, YY, AA]
  have e2 : (Ext.mk₀ (io hN k)).comp ((dp N k d).comp (Ext.mk₀ (lsm c2 (qq hN k))) (add_zero d))
      (zero_add d) = c2 • HH hN k d := by
    have s2 : Ext.mk₀ (lsm c2 (qq hN k)) = c2 • Ext.mk₀ (qq hN k) := Ext.mk₀_smul c2 _
    rw [s2, Ext.comp_smul, Ext.comp_smul, HH, AA]
  have s3 : Ext.mk₀ (lsm c1 (rr hN k) + lsm c2 (qq hN k)) = Ext.mk₀ (lsm c1 (rr hN k)) + Ext.mk₀ (lsm c2 (qq hN k)) :=
    Ext.mk₀_add _ _
  rw [← e1, ← e2, h, ← hg, s3, Ext.comp_add, Ext.comp_add]

lemma YY_mul (a b c : ℕ) (hc : a + b = c) (ha : a % (2 * N) = 0)
    (g : mO N k ⟶ Y) : (YY hN k a).comp (AA (io hN k) b g) hc = AA (io hN k) c g := by
  refine AA_mul _ _ _ _ _ _ _ _ _ ?_
  rw [rr_io, io_idx hN a (𝟙 _), Category.comp_id,
    idx_eq hN (a := a) (b := 0) (by rw [ha, Nat.zero_mod])]

lemma HH_mul (a b c : ℕ) (hc : a + b = c) (ha : a % (2 * N) = 2 * N - 1)
    (g : mO N k ⟶ Y) :
    (HH hN k a).comp (AA (io hN k) b g) hc = AA (io hN k) c (qO N k ≫ g) := by
  rw [← AA_q]
  refine AA_mul _ _ _ _ _ _ _ _ _ ?_
  rw [AA_q, ← q_rr, Category.assoc, rr_io, ← e_q, Category.comp_id, io_idx hN a (qO N k),
    idx_eq hN (a := a) (b := 2 * N - 1) (by rw [ha, Nat.mod_eq_of_lt (by omega)])]

lemma YY_one : YY hN k 0 = Ext.mk₀ (𝟙 _) := by
  rw [YY, AA, dp, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Category.id_comp, io_rr]
end final1
section final2
variable {k : Type u} [Field k]

lemma build {A : Type u} [Ring A] [Algebra k A] (E : ℕ → Submodule k A) {B : Type u} [Ring B]
    [Algebra k B] (X : ModuleCat.{u} B) (m : ℕ → A) (W : ∀ d, Ext.{u} X X d)
    (hE : ∀ d, E d = Submodule.span k {m d}) (hW : ∀ d z, ∃ c : k, z = c • W d)
    (hz : ∀ d, m d = 0 ↔ W d = 0) (h1 : m 0 = 1) (h1' : W 0 = Ext.mk₀ (𝟙 X))
    (hm : ∀ a b c (h : a + b = c), ∃ r : k, m a * m b = r • m c ∧ (W a).comp (W b) h = r • W c) :
    ExtAlgebraIso E X := by
  have mem : ∀ d (c : k), c • m d ∈ E d := fun d c => by
    rw [hE]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have mem' : ∀ d (x : E d), ∃ c : k, c • m d = x := fun d x => by
    exact Submodule.mem_span_singleton.1 (le_of_eq (hE d) x.2)
  have hφ : ∀ d, ∃ φ : E d ≃ₗ[k] Ext.{u} X X d, ∀ (c : k), φ ⟨c • m d, mem d c⟩ = c • W d := by
    intro d
    by_cases h0 : m d = 0
    · have hw := (hz d).1 h0
      have s1 : Subsingleton (E d) := ⟨fun x y => by
        obtain ⟨c, hc⟩ := mem' d x
        obtain ⟨c', hc'⟩ := mem' d y
        ext; rw [← hc, ← hc', h0, smul_zero, smul_zero]⟩
      have s2 : Subsingleton (Ext.{u} X X d) := ⟨fun x y => by
        obtain ⟨c, hc⟩ := hW d x
        obtain ⟨c', hc'⟩ := hW d y
        rw [hc, hc', hw, smul_zero, smul_zero]⟩
      exact ⟨LinearEquiv.ofBijective 0 ⟨fun x y _ => Subsingleton.elim _ _,
        fun y => ⟨0, Subsingleton.elim _ _⟩⟩, fun c => Subsingleton.elim _ _⟩
    · have hw : W d ≠ 0 := fun h => h0 ((hz d).2 h)
      let ψ : k →ₗ[k] E d :=
        { toFun := fun c => ⟨c • m d, mem d c⟩
          map_add' := fun x y => by ext; exact add_smul _ _ _
          map_smul' := fun x y => by ext; exact mul_smul _ _ _ }
      let χ : k →ₗ[k] Ext.{u} X X d := LinearMap.toSpanSingleton k _ (W d)
      have hψ : Function.Bijective ψ := by
        refine ⟨fun x y h => ?_, fun y => ?_⟩
        · have h' : x • m d = y • m d := congrArg Subtype.val h
          exact smul_left_injective k h0 h'
        · obtain ⟨c, hc⟩ := mem' d y
          exact ⟨c, Subtype.ext hc⟩
      have hχ : Function.Bijective χ := by
        refine ⟨fun x y h => smul_left_injective k hw h, fun y => ?_⟩
        obtain ⟨c, hc⟩ := hW d y
        exact ⟨c, hc.symm⟩
      refine ⟨(LinearEquiv.ofBijective ψ hψ).symm.trans (LinearEquiv.ofBijective χ hχ), fun c => ?_⟩
      have : (LinearEquiv.ofBijective ψ hψ).symm ⟨c • m d, mem d c⟩ = c := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      rw [LinearEquiv.trans_apply, this]; rfl
  choose φ hφ using hφ
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · have := mem 0 1; rwa [one_smul, h1] at this
  · have h2 : ∀ h : (1 : A) ∈ E 0, (⟨1, h⟩ : E 0) = ⟨(1 : k) • m 0, mem 0 1⟩ :=
      fun h => Subtype.ext (by simp [h1])
    rw [h2, hφ, one_smul, h1']
  · intro a b c hc x y
    obtain ⟨r, hr⟩ := mem' a x
    obtain ⟨s, hs⟩ := mem' b y
    obtain ⟨q, hq1, hq2⟩ := hm a b c hc
    have e : (x : A) * (y : A) = (r * s * q) • m c := by
      rw [← hr, ← hs, smul_mul_smul_comm, hq1, smul_smul]
    have hx : x = ⟨r • m a, mem a r⟩ := Subtype.ext hr.symm
    have hy : y = ⟨s • m b, mem b s⟩ := Subtype.ext hs.symm
    refine ⟨by rw [e]; exact mem c _, ?_⟩
    have : φ c ⟨(x : A) * (y : A), by rw [e]; exact mem c _⟩ = (r * s * q) • W c := by
      rw [← hφ c]; congr 1; ext; exact e
    rw [this, hx, hy, hφ, hφ, Ext.smul_comp, Ext.comp_smul, hq2, smul_smul, smul_smul, mul_assoc]

/-- even case: the powers of `x ^ 2` -/
noncomputable def mE (k : Type u) [Field k] (d : ℕ) : MvPolynomial (Fin 1) k :=
  MvPolynomial.monomial (Finsupp.single 0 (2 * d)) 1

lemma mE_span (d : ℕ) : EvenE k 1 d = Submodule.span k {mE k d} := by
  have hw : ∀ b : Fin 1 →₀ ℕ,
      Finsupp.weight (fun i : Fin 1 => ((2 : ℚ) ^ (i.val + 1) - 1) / 2 ^ (i.val + 1)) b
        = (b 0 : ℚ) / 2 := by
    intro b
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp; ring
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_span_singleton]
    refine ⟨f.coeff (Finsupp.single 0 (2 * d)), ?_⟩
    ext b
    rw [mE, MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [← h]; simp
    · by_contra h2
      have h3 := hf (Ne.symm h2)
      rw [hw] at h3
      apply h
      refine Finsupp.ext fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have h4 : (b 0 : ℚ) = ((2 * d : ℕ) : ℚ) := by push_cast; linarith
      simpa using (Nat.cast_injective h4).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    rw [hw]; simp

lemma even_case : ExtAlgebraIso (EvenE k 1) (mX 1 k ⟨0, one_pos⟩) := by
  have hN : 0 < 1 := one_pos
  refine build _ _ (mE k) (fun d => if d % 2 = 0 then YY hN k d else HH hN k d) mE_span ?_ ?_ ?_ ?_ ?_
  · intro d z
    obtain ⟨c1, c2, rfl⟩ := span_XX hN d z
    by_cases h : d % 2 = 0
    · refine ⟨c1, ?_⟩
      simp only [h, if_true]; rw [HH_zero hN d (by omega), smul_zero, add_zero]
    · refine ⟨c2, ?_⟩
      simp only [h, if_false]; rw [YY_zero hN d (by omega), smul_zero, zero_add]
  · intro d
    have h1 : mE k d ≠ 0 := by simp [mE]
    have h2 : (if d % 2 = 0 then YY hN k d else HH hN k d) ≠ 0 := by
      split_ifs with h
      · exact YY_ne hN d (by omega)
      · exact HH_ne hN d (by omega)
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · simp [mE]
  · simp only [Nat.zero_mod, if_true]; exact YY_one hN
  · intro a b c h
    refine ⟨1, ?_, ?_⟩
    · rw [one_smul, mE, mE, mE, MvPolynomial.monomial_mul, ← Finsupp.single_add, one_mul, ← h,
        mul_add]
    · rw [one_smul]
      by_cases ha : a % 2 = 0
      · by_cases hb : b % 2 = 0
        · have hc : c % 2 = 0 := by omega
          simp only [ha, hb, hc, if_true]
          exact YY_mul hN a b c h (by omega) _
        · have hc : ¬ c % 2 = 0 := by omega
          simp only [ha, hb, hc, if_true, if_false]
          exact YY_mul hN a b c h (by omega) _
      · by_cases hb : b % 2 = 0
        · have hc : ¬ c % 2 = 0 := by omega
          simp only [ha, hb, hc, if_true, if_false]
          refine (HH_mul hN a b c h (by omega) _).trans ?_
          rw [q_rr]; rfl
        · have hc : c % 2 = 0 := by omega
          simp only [ha, hb, hc, if_true, if_false]
          refine (HH_mul hN a b c h (by omega) _).trans ?_
          rw [q_qq hN rfl]; rfl
end final2
section final3
variable {k : Type u} [Field k]

/-- the exterior generator -/
noncomputable def xi (k : Type u) [Field k] : ExteriorAlgebra k (Fin 1 → k) :=
  ExteriorAlgebra.ι k (Pi.single 0 (1 : k) : Fin 1 → k)

noncomputable def mono (k : Type u) [Field k] (n : ℕ) : MvPolynomial (Fin 1) k :=
  MvPolynomial.monomial (Finsupp.single 0 n) 1

lemma xi_sq : xi k * xi k = 0 := ExteriorAlgebra.ι_sq_zero _

lemma xi_ne : xi k ≠ 0 := by
  intro h
  have h1 := (ExteriorAlgebra.ι_eq_zero_iff (R := k) _).1 h
  have h2 := congrFun h1 0
  simp at h2

lemma mono_ne (n : ℕ) : mono k n ≠ 0 := by simp [mono]

lemma tmul_ne {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[k] w ≠ 0 := by
  intro h
  have h1 := mt (Module.forall_dual_apply_eq_zero_iff k v).1 hv
  have h2 := mt (Module.forall_dual_apply_eq_zero_iff k w).1 hw
  push Not at h1 h2
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  have h3 := congrArg (fun z => TensorProduct.lid k k (TensorProduct.map f g z)) h
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero, smul_eq_mul] at h3
  exact mul_ne_zero hf hg h3

/-- odd case: the monomials -/
noncomputable def mD (p : ℕ) (k : Type u) [Field k] (d : ℕ) :
    MvPolynomial (Fin 1) k ⊗[k] ExteriorAlgebra k (Fin 1 → k) :=
  if d % (2 * (p - 1)) = 0 then mono k (p * (d / (2 * (p - 1)))) ⊗ₜ[k] 1
  else if d % (2 * (p - 1)) = 2 * (p - 1) - 1 then
    mono k (p * ((d + 1) / (2 * (p - 1))) - 1) ⊗ₜ[k] xi k
  else 0

lemma ar1 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (n d : ℕ)
    (h : n * (2 * (p - 1)) = p * d) : ∃ m, n = p * m ∧ d = 2 * (p - 1) * m := by
  have h3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  have c : Nat.Coprime p (2 * (p - 1)) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.coprime_primes hp Nat.prime_two).2 h2
    · exact (Nat.coprime_self_sub_right (by omega : 1 ≤ p)).2 (Nat.coprime_one_right p)
  have h4 : p ∣ n := c.dvd_of_dvd_mul_right (h ▸ dvd_mul_right p d)
  obtain ⟨m, rfl⟩ := h4
  refine ⟨m, rfl, ?_⟩
  have : p * (2 * (p - 1) * m) = p * d := by rw [← h]; ring
  exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm

lemma deg0 (p : ℕ) (hp : p.Prime) (n d : ℕ) :
    ((n : ℚ) * (2 * ((p : ℚ) ^ (0 + 1) - 1) / (p : ℚ) ^ (0 + 1)) = d) ↔
      n * (2 * (p - 1)) = p * d := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp.one_le]; simp
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast [e]
  rw [pow_one, mul_div_assoc', div_eq_iff hp0, mul_comm (d : ℚ)]

lemma deg1 (p : ℕ) (hp : p.Prime) (n d : ℕ) :
    ((n : ℚ) * (2 * ((p : ℚ) ^ (0 + 1) - 1) / (p : ℚ) ^ (0 + 1))
      + ((p : ℚ) ^ (0 + 1) - 2) / (p : ℚ) ^ (0 + 1) = d) ↔
      (n + 1) * (2 * (p - 1)) = p * (d + 1) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp.one_le]; simp
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast [e]
  rw [pow_one, mul_div_assoc', ← add_div, div_eq_iff hp0]
  constructor <;> intro h <;> linarith

lemma mD_span (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (d : ℕ) :
    OddE p k 1 d = Submodule.span k {mD p k d} := by
  have h3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  have hL : 0 < 2 * (p - 1) := by omega
  apply le_antisymm
  · rw [OddE, Submodule.span_le]
    rintro x ⟨b, l, hdeg, rfl⟩
    have hb : b = Finsupp.single 0 (b 0) := by
      refine Finsupp.ext fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp
    have hl : l = List.replicate l.length 0 :=
      List.eq_replicate_iff.2 ⟨rfl, fun x _ => Subsingleton.elim _ _⟩
    rw [Fin.sum_univ_one] at hdeg
    generalize b 0 = n at hb hdeg
    generalize l.length = m at hl
    subst hb; subst hl
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    match m, hdeg with
    | 0, hdeg =>
      simp only [List.replicate_zero, List.map_nil, List.sum_nil, add_zero] at hdeg
      have h4 := (deg0 p hp n d).1 hdeg
      obtain ⟨m, rfl, rfl⟩ := ar1 p hp h2 _ _ h4
      refine ⟨1, ?_⟩
      rw [one_smul, mD, if_pos (Nat.mul_mod_right _ _), Nat.mul_div_cancel_left _ hL]
      simp [mono]
    | 1, hdeg =>
      simp only [List.replicate_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at hdeg
      have h4 := (deg1 p hp n d).1 hdeg
      obtain ⟨m, h5, h6⟩ := ar1 p hp h2 _ _ h4
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; omega
        · exact h
      obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      refine ⟨1, ?_⟩
      have h7 : d = 2 * (p - 1) * m + (2 * (p - 1) - 1) := by
        rw [mul_add, mul_one] at h6; omega
      have h8 : d % (2 * (p - 1)) = 2 * (p - 1) - 1 := by
        rw [h7, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have h9 : n = p * ((d + 1) / (2 * (p - 1))) - 1 := by
        rw [h6, Nat.mul_div_cancel_left _ hL]; omega
      rw [one_smul, mD, if_neg (by omega), if_pos h8, ← h9]
      simp [mono, xi]
    | m + 2, hdeg =>
      refine ⟨0, ?_⟩
      have : ((List.replicate (m + 2) (0 : Fin 1)).map
          (fun i => ExteriorAlgebra.ι k (Pi.single i (1 : k) : Fin 1 → k))).prod = 0 := by
        rw [List.replicate_succ, List.replicate_succ, List.map_cons, List.map_cons, List.prod_cons,
          List.prod_cons, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      rw [this, zero_smul, TensorProduct.tmul_zero]
  · rw [Submodule.span_singleton_le_iff_mem, mD]
    split_ifs with c1 c2
    · refine Submodule.subset_span ⟨Finsupp.single 0 (p * (d / (2 * (p - 1)))), [], ?_, by simp [mono]⟩
      rw [Fin.sum_univ_one]
      simp only [List.map_nil, List.sum_nil, add_zero, Finsupp.single_eq_same]
      refine (deg0 p hp _ d).2 ?_
      have := Nat.div_add_mod d (2 * (p - 1))
      rw [c1, add_zero] at this
      calc p * (d / (2 * (p - 1))) * (2 * (p - 1)) = p * (2 * (p - 1) * (d / (2 * (p - 1)))) := by ring
        _ = p * d := by rw [this]
    · refine Submodule.subset_span
        ⟨Finsupp.single 0 (p * ((d + 1) / (2 * (p - 1))) - 1), [0], ?_, by simp [mono, xi]⟩
      rw [Fin.sum_univ_one]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finsupp.single_eq_same]
      refine (deg1 p hp _ d).2 ?_
      have h5 := Nat.div_add_mod d (2 * (p - 1))
      have h6 : d + 1 = 2 * (p - 1) * (d / (2 * (p - 1)) + 1) := by rw [mul_add, mul_one]; omega
      have h7 : (d + 1) / (2 * (p - 1)) = d / (2 * (p - 1)) + 1 := by
        rw [h6, Nat.mul_div_cancel_left _ hL]
      rw [h7]
      have h8 : 0 < p * (d / (2 * (p - 1)) + 1) := Nat.mul_pos hp.pos (Nat.succ_pos _)
      rw [Nat.sub_add_cancel h8, h6]
      ring
    · exact Submodule.zero_mem _

lemma odd_case (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hN : 0 < p - 1) :
    ExtAlgebraIso (OddE p k 1) (mX (p - 1) k ⟨0, hN⟩) := by
  have h3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  have hL : 0 < 2 * (p - 1) := by omega
  have hL4 : 4 ≤ 2 * (p - 1) := by omega
  have ne1 : (1 : ExteriorAlgebra k (Fin 1 → k)) ≠ 0 := by
    intro h
    exact one_ne_zero (α := k) ((ExteriorAlgebra.algebraMap_eq_zero_iff (Fin 1 → k) (1 : k)).1
      (by rw [map_one]; exact h))
  have mm : ∀ a b, mono k a * mono k b = mono k (a + b) := by
    intro a b
    rw [mono, mono, mono, MvPolynomial.monomial_mul, ← Finsupp.single_add, one_mul]
  refine build _ _ (mD p k)
    (fun d => if d % (2 * (p - 1)) = 0 then YY hN k d else HH hN k d) (mD_span p hp h2) ?_ ?_ ?_ ?_ ?_
  · intro d z
    obtain ⟨c1, c2, rfl⟩ := span_XX hN d z
    by_cases h : d % (2 * (p - 1)) = 0
    · refine ⟨c1, ?_⟩
      simp only [h, if_true]; rw [HH_zero hN d (by omega), smul_zero, add_zero]
    · refine ⟨c2, ?_⟩
      simp only [h, if_false]; rw [YY_zero hN d h, smul_zero, zero_add]
  · intro d
    by_cases h : d % (2 * (p - 1)) = 0
    · have h4 : mD p k d ≠ 0 := by rw [mD, if_pos h]; exact tmul_ne (mono_ne _) ne1
      simp only [h, if_true]
      exact ⟨fun h' => absurd h' h4, fun h' => absurd h' (YY_ne hN d h)⟩
    · by_cases h' : d % (2 * (p - 1)) = 2 * (p - 1) - 1
      · have h4 : mD p k d ≠ 0 := by
          rw [mD, if_neg h, if_pos h']; exact tmul_ne (mono_ne _) xi_ne
        simp only [h, if_false]
        exact ⟨fun h' => absurd h' h4, fun h'' => absurd h'' (HH_ne hN d h')⟩
      · simp only [h, if_false]
        exact ⟨fun _ => HH_zero hN d h', fun _ => by rw [mD, if_neg h, if_neg h']⟩
  · rw [mD, if_pos (Nat.zero_mod _)]
    simp [mono, Algebra.TensorProduct.one_def]
  · simp only [Nat.zero_mod, if_true]; exact YY_one hN
  · intro a b c hc
    have da := Nat.div_add_mod a (2 * (p - 1))
    have db := Nat.div_add_mod b (2 * (p - 1))
    have divmod : ∀ n q r, r < 2 * (p - 1) → n = 2 * (p - 1) * q + r →
        n / (2 * (p - 1)) = q ∧ n % (2 * (p - 1)) = r := by
      intro n q r hr hn
      subst hn
      exact ⟨by rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hr, add_zero],
        by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    generalize hqa : a / (2 * (p - 1)) = x at da
    generalize hqb : b / (2 * (p - 1)) = y at db
    have hp0 := hp.pos
    by_cases ha : a % (2 * (p - 1)) = 0
    · by_cases hb : b % (2 * (p - 1)) = 0
      · obtain ⟨c1, c2⟩ := divmod c (x + y) 0 (by omega) (by rw [mul_add]; omega)
        refine ⟨1, ?_, ?_⟩
        · rw [mD, mD, mD, if_pos ha, if_pos hb, if_pos c2, Algebra.TensorProduct.tmul_mul_tmul, mm,
            one_mul, one_smul, hqa, hqb, c1, mul_add]
        · simp only [ha, hb, c2, if_true, one_smul]
          exact YY_mul hN a b c hc ha _
      · by_cases hb' : b % (2 * (p - 1)) = 2 * (p - 1) - 1
        · obtain ⟨c1, c2⟩ := divmod c (x + y) (2 * (p - 1) - 1) (by omega) (by rw [mul_add]; omega)
          obtain ⟨c3, -⟩ := divmod (c + 1) (x + y + 1) 0 (by omega)
            (by rw [mul_add, mul_add, mul_one]; omega)
          obtain ⟨c4, -⟩ := divmod (b + 1) (y + 1) 0 (by omega) (by rw [mul_add, mul_one]; omega)
          have c5 : ¬ c % (2 * (p - 1)) = 0 := by omega
          refine ⟨1, ?_, ?_⟩
          · rw [mD, mD, mD, if_pos ha, if_neg hb, if_pos hb', if_neg c5, if_pos c2,
              Algebra.TensorProduct.tmul_mul_tmul, mm, one_mul, one_smul, hqa, c3, c4]
            congr 2
            have : 0 < p * (y + 1) := Nat.mul_pos hp0 (Nat.succ_pos _)
            have e : p * (x + y + 1) = p * x + p * (y + 1) := by ring
            omega
          · simp only [ha, hb, c5, if_true, if_false, one_smul]
            exact YY_mul hN a b c hc ha _
        · refine ⟨0, ?_, ?_⟩
          · have : mD p k b = 0 := by rw [mD, if_neg hb, if_neg hb']
            rw [this, mul_zero, zero_smul]
          · simp only [hb, if_false]
            rw [HH_zero hN b hb', Ext.comp_zero, zero_smul]
    · by_cases ha' : a % (2 * (p - 1)) = 2 * (p - 1) - 1
      · by_cases hb : b % (2 * (p - 1)) = 0
        · obtain ⟨c1, c2⟩ := divmod c (x + y) (2 * (p - 1) - 1) (by omega) (by rw [mul_add]; omega)
          obtain ⟨c3, -⟩ := divmod (c + 1) (x + y + 1) 0 (by omega)
            (by rw [mul_add, mul_add, mul_one]; omega)
          obtain ⟨c4, -⟩ := divmod (a + 1) (x + 1) 0 (by omega) (by rw [mul_add, mul_one]; omega)
          have c5 : ¬ c % (2 * (p - 1)) = 0 := by omega
          refine ⟨1, ?_, ?_⟩
          · rw [mD, mD, mD, if_neg ha, if_pos ha', if_pos hb, if_neg c5, if_pos c2,
              Algebra.TensorProduct.tmul_mul_tmul, mm, mul_one, one_smul, hqb, c3, c4]
            congr 2
            have : 0 < p * (x + 1) := Nat.mul_pos hp0 (Nat.succ_pos _)
            have e : p * (x + y + 1) = p * (x + 1) + p * y := by ring
            omega
          · simp only [ha, hb, c5, if_true, if_false, one_smul]
            refine (HH_mul hN a b c hc ha' _).trans ?_
            rw [q_rr]; rfl
        · by_cases hb' : b % (2 * (p - 1)) = 2 * (p - 1) - 1
          · obtain ⟨c1, c2⟩ := divmod c (x + y + 1) (2 * (p - 1) - 2) (by omega)
              (by rw [mul_add, mul_add, mul_one]; omega)
            refine ⟨0, ?_, ?_⟩
            · rw [mD, mD, if_neg ha, if_pos ha', if_neg hb, if_pos hb',
                Algebra.TensorProduct.tmul_mul_tmul, xi_sq, TensorProduct.tmul_zero, zero_smul]
            · rw [zero_smul]
              obtain ⟨r, s, hrs⟩ := span_XX hN c
                ((if a % (2 * (p - 1)) = 0 then YY hN k a else HH hN k a).comp
                  (if b % (2 * (p - 1)) = 0 then YY hN k b else HH hN k b) hc)
              rw [YY_zero hN c (by omega), HH_zero hN c (by omega), smul_zero, smul_zero,
                add_zero] at hrs
              exact hrs
          · refine ⟨0, ?_, ?_⟩
            · have : mD p k b = 0 := by rw [mD, if_neg hb, if_neg hb']
              rw [this, mul_zero, zero_smul]
            · simp only [hb, if_false]
              rw [HH_zero hN b hb', Ext.comp_zero, zero_smul]
      · refine ⟨0, ?_, ?_⟩
        · have : mD p k a = 0 := by rw [mD, if_neg ha, if_neg ha']
          rw [this, zero_mul, zero_smul]
        · simp only [ha, if_false]
          rw [HH_zero hN a ha', Ext.zero_comp, zero_smul]
end final3

end BE

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149_c2.main := by
  intro p hp k _ _
  refine ⟨?_, fun h => BE.odd_case p hp h _⟩
  rintro rfl
  exact BE.even_case
