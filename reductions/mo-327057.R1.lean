import OMAStatements.S_mo_327057

-- Reduction mo-327057.R1 of Finite axiomatizability and PA^top
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Model-theoretic reduction for non-finite-axiomatizability of PA^top

We connect PA^top to bounded arithmetic I_Delta_0 and Ehrenfeucht-Fraisse games in the
relational language `arith = {le, add, mul}` of `OMA.S_mo_327057`:

1. Unconditionally proved here (`hasIDelta0EndExt_imp_isPATop`): any `arith`-structure
   embedding as an initial segment `[0, top]` of a model of `I_Delta_0` satisfies `IsPATop`
   (via explicit bounded-formula relativization on `FirstOrder.Language.BoundedFormula`).
2. Unconditionally proved here (`finite_isPATop_hasIDelta0EndExt`): every finite model of
   `IsPATop` embeds as an initial segment of `ℕ` with its standard `I_Delta_0` structure.
3. Unconditionally proved here (`efEquiv_sound`): `q`-round Ehrenfeucht-Fraisse equivalence
   preserves truth of all `arith`-sentences of quantifier rank `≤ q`.

This splits `OMA.S_mo_327057.main` without over-strengthening into:
- `H1` (classical Paris-Dimitracopoulos / Jerabek theorem): every infinite model of `PA^top`
  admits an end extension to a model of `I_Delta_0`.
- `H2` (exact open combinatorial-game core): for every `q : ℕ`, there exist `q`-EF-equivalent
  `arith`-structures separating the property of admitting an `I_Delta_0` end extension.
-/

namespace OMA.R_mo_327057_R1

open FirstOrder FirstOrder.Language OMA.S_mo_327057
open FirstOrder.Language.BoundedFormula (falsum equal rel imp all)
open FirstOrder.Language.Term (var relabel)
open Fin (snoc cons elim0 last castSucc)

-- ============================================================================
-- Private definitions (internal to proof; H1 and H2 are completely self-contained)
-- ============================================================================

private inductive IsDelta0 {α : Type*} : ∀ {n : ℕ}, arith.BoundedFormula α n → Prop
  | falsum {n : ℕ} : IsDelta0 (BoundedFormula.falsum : arith.BoundedFormula α n)
  | equal {n : ℕ} (t₁ t₂ : arith.Term (α ⊕ Fin n)) : IsDelta0 (BoundedFormula.equal t₁ t₂)
  | rel {n l : ℕ} (R : arith.Relations l) (ts : Fin l → arith.Term (α ⊕ Fin n)) :
      IsDelta0 (BoundedFormula.rel R ts)
  | imp {n : ℕ} {φ₁ φ₂ : arith.BoundedFormula α n} :
      IsDelta0 φ₁ → IsDelta0 φ₂ → IsDelta0 (BoundedFormula.imp φ₁ φ₂)
  | ball {n : ℕ} (b : arith.Term (α ⊕ Fin n)) {φ : arith.BoundedFormula α (n + 1)} :
      IsDelta0 φ →
      IsDelta0 (BoundedFormula.all
        (BoundedFormula.imp
          (BoundedFormula.rel Rel.le
            ![Term.var (Sum.inr (Fin.last n)), b.relabel (Sum.map id Fin.castSucc)])
          φ))

private structure IsIDelta0 (K : Type) [arith.Structure K] : Prop where
  le_refl (x : K) : Le x x
  le_trans (x y z : K) : Le x y → Le y z → Le x z
  le_antisymm (x y : K) : Le x y → Le y x → x = y
  le_total (x y : K) : Le x y ∨ Le y x
  exists_zero : ∃ z : K, IsZero z
  exists_succ (x : K) : ∃ y : K, IsSucc x y
  add_zero (x z w : K) : IsZero z → (Add x z w ↔ w = x)
  add_succ (x y y' w : K) : IsSucc y y' → (Add x y' w ↔ ∃ v, Add x y v ∧ IsSucc v w)
  mul_zero (x z w : K) : IsZero z → (Mul x z w ↔ w = z)
  mul_succ (x y y' w : K) : IsSucc y y' → (Mul x y' w ↔ ∃ v, Mul x y v ∧ Add v x w)
  add_le_left (x y z : K) : Add x y z → Le x z
  add_total (x y : K) : ∃ z : K, Add x y z
  mul_total (x y : K) : ∃ z : K, Mul x y z
  delta0_induction (k : ℕ) (φ : arith.Formula (Fin (k + 1))) (hφ : IsDelta0 φ)
      (p : Fin k → K) :
    (∀ z, IsZero z → φ.Realize (Fin.cons z p : Fin (k + 1) → K)) →
    (∀ x y, IsSucc x y → φ.Realize (Fin.cons x p : Fin (k + 1) → K) →
      φ.Realize (Fin.cons y p : Fin (k + 1) → K)) →
    ∀ x, φ.Realize (Fin.cons x p : Fin (k + 1) → K)

private def HasIDelta0EndExt (M : Type) [arith.Structure M] : Prop :=
  ∃ (K : Type) (_ : arith.Structure K) (f : M → K) (topK : K),
    IsIDelta0 K ∧
    Function.Injective f ∧
    (∀ k : K, Le k topK ↔ ∃ x : M, f x = k) ∧
    (∀ x y : M, Le x y ↔ Le (f x) (f y)) ∧
    (∀ x y z : M, Add x y z ↔ Add (f x) (f y) (f z)) ∧
    (∀ x y z : M, Mul x y z ↔ Mul (f x) (f y) (f z))

private def PartIso {M₁ M₂ : Type} [arith.Structure M₁] [arith.Structure M₂]
    {n : ℕ} (a : Fin n → M₁) (b : Fin n → M₂) : Prop :=
  (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
  (∀ i j : Fin n, Le (a i) (a j) ↔ Le (b i) (b j)) ∧
  (∀ i j k : Fin n, Add (a i) (a j) (a k) ↔ Add (b i) (b j) (b k)) ∧
  (∀ i j k : Fin n, Mul (a i) (a j) (a k) ↔ Mul (b i) (b j) (b k))

private def EFGame {M₁ M₂ : Type} [arith.Structure M₁] [arith.Structure M₂] :
    ∀ (_q : ℕ) {n : ℕ}, (Fin n → M₁) → (Fin n → M₂) → Prop
  | 0, _, a, b => PartIso a b
  | q + 1, _, a, b =>
      PartIso a b ∧
      (∀ x : M₁, ∃ y : M₂, EFGame q (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : M₂, ∃ x : M₁, EFGame q (Fin.snoc a x) (Fin.snoc b y))

private def EFEquiv (q : ℕ) (M₁ M₂ : Type) [arith.Structure M₁] [arith.Structure M₂] : Prop :=
  EFGame q (Fin.elim0 : Fin 0 → M₁) (Fin.elim0 : Fin 0 → M₂)

-- ============================================================================
-- Private helpers: Part 1 (Relativization and HasIDelta0EndExt -> IsPATop)
-- ============================================================================

private def shiftFree (k : ℕ) : Fin (k + 1) → Fin (k + 2) :=
  Fin.cases 0 (fun i => i.succ.succ)

private def relativize (k : ℕ) :
    ∀ {n : ℕ}, arith.BoundedFormula (Fin (k + 1)) n → arith.BoundedFormula (Fin (k + 2)) n
  | _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, BoundedFormula.equal t₁ t₂ =>
      BoundedFormula.equal
        (t₁.relabel (Sum.map (shiftFree k) id))
        (t₂.relabel (Sum.map (shiftFree k) id))
  | _, BoundedFormula.rel R ts =>
      BoundedFormula.rel R (fun i => (ts i).relabel (Sum.map (shiftFree k) id))
  | _, BoundedFormula.imp φ₁ φ₂ =>
      BoundedFormula.imp (relativize k φ₁) (relativize k φ₂)
  | n, BoundedFormula.all φ =>
      BoundedFormula.all
        (BoundedFormula.imp
          (BoundedFormula.rel Rel.le
            ![Term.var (Sum.inr (Fin.last n)),
              (Term.var (Sum.inl (1 : Fin (k + 2))) : arith.Term (Fin (k + 2) ⊕ Fin n)).relabel
                (Sum.map id Fin.castSucc)])
          (relativize k φ))

private theorem isDelta0_relativize (k : ℕ) :
    ∀ {n : ℕ} (φ : arith.BoundedFormula (Fin (k + 1)) n), IsDelta0 (relativize k φ)
  | _, BoundedFormula.falsum => IsDelta0.falsum
  | _, BoundedFormula.equal _ _ => IsDelta0.equal _ _
  | _, BoundedFormula.rel _ _ => IsDelta0.rel _ _
  | _, BoundedFormula.imp φ₁ φ₂ =>
      IsDelta0.imp (isDelta0_relativize k φ₁) (isDelta0_relativize k φ₂)
  | _, BoundedFormula.all φ =>
      IsDelta0.ball (Term.var (Sum.inl (1 : Fin (k + 2)))) (isDelta0_relativize k φ)

private theorem arithTerm_eq_var {α : Type*} (t : arith.Term α) : ∃ a : α, t = Term.var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f _ => exact Empty.elim f

private theorem relMap_le_iff {M : Type} [arith.Structure M] (v : Fin 2 → M) :
    Language.Structure.RelMap (L := arith) Rel.le v ↔ Le (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  rfl

private theorem relMap_add_iff {M : Type} [arith.Structure M] (v : Fin 3 → M) :
    Language.Structure.RelMap (L := arith) Rel.add v ↔ Add (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  rfl

private theorem relMap_mul_iff {M : Type} [arith.Structure M] (v : Fin 3 → M) :
    Language.Structure.RelMap (L := arith) Rel.mul v ↔ Mul (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  rfl

private theorem term_realize_relativize {M K : Type} [arith.Structure M] [arith.Structure K]
    {k n : ℕ} (f : M → K) (topK : K) (v : Fin (k + 1) → M) (xs : Fin n → M)
    (t : arith.Term (Fin (k + 1) ⊕ Fin n)) :
    (t.relabel (Sum.map (shiftFree k) id)).realize
        (Sum.elim (Fin.cons (f (v 0)) (Fin.cons topK (fun i => f (v i.succ)))) (f ∘ xs)) =
      f (t.realize (Sum.elim v xs)) := by
  obtain ⟨s, rfl⟩ := arithTerm_eq_var t
  cases s with
  | inl j =>
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [shiftFree, Term.relabel, Term.realize]
  | inr i =>
      simp [Term.relabel, Term.realize]

private theorem realize_relativize {M K : Type} [arith.Structure M] [arith.Structure K]
    {k : ℕ} (f : M → K) (topK : K)
    (hfinj : Function.Injective f)
    (hrange : ∀ u : K, Le u topK ↔ ∃ x : M, f x = u)
    (hle : ∀ x y : M, Le x y ↔ Le (f x) (f y))
    (hadd : ∀ x y z : M, Add x y z ↔ Add (f x) (f y) (f z))
    (hmul : ∀ x y z : M, Mul x y z ↔ Mul (f x) (f y) (f z)) :
    ∀ {n : ℕ} (φ : arith.BoundedFormula (Fin (k + 1)) n)
      (v : Fin (k + 1) → M) (xs : Fin n → M),
      φ.Realize v xs ↔
        (relativize k φ).Realize
          (Fin.cons (f (v 0)) (Fin.cons topK (fun i => f (v i.succ)))) (f ∘ xs)
  | _, BoundedFormula.falsum, _, _ => Iff.rfl
  | _, BoundedFormula.equal t₁ t₂, v, xs => by
      simp only [relativize, BoundedFormula.Realize,
        term_realize_relativize f topK v xs t₁,
        term_realize_relativize f topK v xs t₂]
      exact hfinj.eq_iff.symm
  | _, BoundedFormula.rel R ts, v, xs => by
      cases R with
      | le =>
          simp only [relativize, BoundedFormula.Realize, relMap_le_iff,
            term_realize_relativize f topK v xs]
          exact hle _ _
      | add =>
          simp only [relativize, BoundedFormula.Realize, relMap_add_iff,
            term_realize_relativize f topK v xs]
          exact hadd _ _ _
      | mul =>
          simp only [relativize, BoundedFormula.Realize, relMap_mul_iff,
            term_realize_relativize f topK v xs]
          exact hmul _ _ _
  | _, BoundedFormula.imp φ₁ φ₂, v, xs => by
      simp only [relativize, BoundedFormula.Realize]
      rw [realize_relativize f topK hfinj hrange hle hadd hmul φ₁ v xs,
          realize_relativize f topK hfinj hrange hle hadd hmul φ₂ v xs]
  | n, BoundedFormula.all φ, v, xs => by
      simp only [relativize, BoundedFormula.Realize]
      constructor
      · intro h y hy
        have hle_y : Le y topK := by
          simpa [relMap_le_iff, Term.relabel, Term.realize, Fin.snoc] using hy
        obtain ⟨x, rfl⟩ := (hrange y).mp hle_y
        have hsnoc : Fin.snoc (f ∘ xs) (f x) = f ∘ Fin.snoc xs x := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
        rw [hsnoc]
        exact (realize_relativize f topK hfinj hrange hle hadd hmul φ v (Fin.snoc xs x)).mp (h x)
      · intro h x
        have hle_fx : Le (f x) topK := (hrange (f x)).mpr ⟨x, rfl⟩
        have hy : Language.Structure.RelMap (L := arith) Rel.le
            (fun i =>
              (![Term.var (Sum.inr (Fin.last n)),
                (Term.var (Sum.inl (1 : Fin (k + 2))) : arith.Term (Fin (k + 2) ⊕ Fin n)).relabel
                  (Sum.map id Fin.castSucc)] i).realize
              (Sum.elim (Fin.cons (f (v 0)) (Fin.cons topK (fun i => f (v i.succ))))
                (Fin.snoc (f ∘ xs) (f x)))) := by
          simpa [relMap_le_iff, Term.relabel, Term.realize, Fin.snoc] using hle_fx
        have hres := h (f x) hy
        have hsnoc : Fin.snoc (f ∘ xs) (f x) = f ∘ Fin.snoc xs x := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
        rw [hsnoc] at hres
        exact (realize_relativize f topK hfinj hrange hle hadd hmul φ v (Fin.snoc xs x)).mpr hres

private theorem hasIDelta0EndExt_imp_isPATop {M : Type} [arith.Structure M]
    (h : HasIDelta0EndExt M) : IsPATop M := by
  obtain ⟨K, instK, f, topK, hK, hfinj, hrange, hle, hadd, hmul⟩ := h
  have hle_top : ∀ x : M, Le (f x) topK := fun x => (hrange (f x)).mpr ⟨x, rfl⟩
  have hisZero_iff : ∀ z : M, IsZero z ↔ IsZero (f z) := by
    intro z
    constructor
    · intro hz u
      obtain ⟨zK, hzK⟩ := hK.exists_zero
      obtain ⟨zM, hzM⟩ := (hrange zK).mp (hzK topK)
      have hzz : f z = zK := by
        apply hK.le_antisymm
        · rw [← hzM]
          exact (hle z zM).mp (hz zM)
        · exact hzK (f z)
      rw [hzz]
      exact hzK u
    · intro hz x
      exact (hle z x).mpr (hz (f x))
  have hisSucc_iff : ∀ x y : M, IsSucc x y ↔ IsSucc (f x) (f y) := by
    intro x y
    constructor
    · rintro ⟨hne, hxy, hmin⟩
      refine ⟨fun heq => hne (hfinj heq), (hle x y).mp hxy, fun w hxw hwx => ?_⟩
      rcases hK.le_total w topK with hw | hw
      · obtain ⟨u, rfl⟩ := (hrange w).mp hw
        exact (hle y u).mp (hmin u ((hle x u).mpr hxw) (fun heq => hwx (congrArg f heq)))
      · exact hK.le_trans (f y) topK w (hle_top y) hw
    · rintro ⟨hne, hxy, hmin⟩
      refine ⟨fun heq => hne (congrArg f heq), (hle x y).mpr hxy, fun w hxw hwx => ?_⟩
      exact (hle y w).mpr (hmin (f w) ((hle x w).mp hxw) (fun heq => hwx (hfinj heq)))
  refine
    { le_refl := fun x => (hle x x).mpr (hK.le_refl (f x))
      le_trans := fun x y z h1 h2 =>
        (hle x z).mpr (hK.le_trans (f x) (f y) (f z) ((hle x y).mp h1) ((hle y z).mp h2))
      le_antisymm := fun x y h1 h2 =>
        hfinj (hK.le_antisymm (f x) (f y) ((hle x y).mp h1) ((hle y x).mp h2))
      le_total := fun x y => by
        rcases hK.le_total (f x) (f y) with h1 | h1
        · exact Or.inl ((hle x y).mpr h1)
        · exact Or.inr ((hle y x).mpr h1)
      exists_zero := by
        obtain ⟨zK, hzK⟩ := hK.exists_zero
        obtain ⟨zM, hzM⟩ := (hrange zK).mp (hzK topK)
        refine ⟨zM, (hisZero_iff zM).mpr ?_⟩
        rw [hzM]
        exact hzK
      exists_top := by
        obtain ⟨tM, htM⟩ := (hrange topK).mp (hK.le_refl topK)
        refine ⟨tM, fun x => (hle x tM).mpr ?_⟩
        rw [htM]
        exact hle_top x
      exists_succ := by
        intro x ⟨y, hnyx⟩
        have hxy : Le (f x) (f y) := by
          rcases hK.le_total (f x) (f y) with h1 | h1
          · exact h1
          · exact False.elim (hnyx ((hle y x).mpr h1))
        have hne : f y ≠ f x := fun heq => hnyx ((hle y x).mpr (heq ▸ hK.le_refl (f x)))
        obtain ⟨sK, hsK⟩ := hK.exists_succ (f x)
        have hsle : Le sK topK := hK.le_trans sK (f y) topK (hsK.2.2 (f y) hxy hne) (hle_top y)
        obtain ⟨sM, hsM⟩ := (hrange sK).mp hsle
        refine ⟨sM, (hisSucc_iff x sM).mpr ?_⟩
        rw [hsM]
        exact hsK
      add_zero := fun x z w hz => by
        rw [hadd, hK.add_zero (f x) (f z) (f w) ((hisZero_iff z).mp hz)]
        exact hfinj.eq_iff
      add_succ := fun x y y' w hy => by
        rw [hadd, hK.add_succ (f x) (f y) (f y') (f w) ((hisSucc_iff y y').mp hy)]
        constructor
        · rintro ⟨vK, h1, h2⟩
          have hvle : Le vK topK := hK.le_trans vK (f w) topK h2.2.1 (hle_top w)
          obtain ⟨vM, rfl⟩ := (hrange vK).mp hvle
          exact ⟨vM, (hadd x y vM).mpr h1, (hisSucc_iff vM w).mpr h2⟩
        · rintro ⟨vM, h1, h2⟩
          exact ⟨f vM, (hadd x y vM).mp h1, (hisSucc_iff vM w).mp h2⟩
      mul_zero := fun x z w hz => by
        rw [hmul, hK.mul_zero (f x) (f z) (f w) ((hisZero_iff z).mp hz)]
        exact hfinj.eq_iff
      mul_succ := fun x y y' w hy => by
        rw [hmul, hK.mul_succ (f x) (f y) (f y') (f w) ((hisSucc_iff y y').mp hy)]
        constructor
        · rintro ⟨vK, h1, h2⟩
          have hvle : Le vK topK :=
            hK.le_trans vK (f w) topK (hK.add_le_left vK (f x) (f w) h2) (hle_top w)
          obtain ⟨vM, rfl⟩ := (hrange vK).mp hvle
          exact ⟨vM, (hmul x y vM).mpr h1, (hadd vM x w).mpr h2⟩
        · rintro ⟨vM, h1, h2⟩
          exact ⟨f vM, (hmul x y vM).mp h1, (hadd vM x w).mp h2⟩
      induction := fun k φ p hbase hstep x => by
        let ψ : arith.Formula (Fin (k + 2)) :=
          BoundedFormula.imp
            (BoundedFormula.rel Rel.le
              ![Term.var (Sum.inl (0 : Fin (k + 2))), Term.var (Sum.inl (1 : Fin (k + 2)))])
            (relativize k φ)
        have hψ : IsDelta0 ψ :=
          IsDelta0.imp (IsDelta0.rel _ _) (isDelta0_relativize k φ)
        let p' : Fin (k + 1) → K := Fin.cons topK (f ∘ p)
        have hrel_eval : ∀ u : M,
            φ.Realize (Fin.cons u p) ↔
              Formula.Realize (relativize k φ) (Fin.cons (f u) p' : Fin (k + 2) → K) := by
          intro u
          have h := realize_relativize (k := k) f topK hfinj hrange hle hadd hmul
            φ (Fin.cons u p) (default : Fin 0 → M)
          have hcons :
              (Fin.cons (f ((Fin.cons u p : Fin (k + 1) → M) 0))
                (Fin.cons topK (fun i : Fin k => f ((Fin.cons u p : Fin (k + 1) → M) i.succ))) :
                Fin (k + 2) → K) =
              (Fin.cons (f u) p' : Fin (k + 2) → K) := by
            ext j
            refine Fin.cases ?_ (fun i => ?_) j
            · rfl
            · refine Fin.cases ?_ (fun m => ?_) i <;> rfl
          have helim : f ∘ (default : Fin 0 → M) = (default : Fin 0 → K) := by
            ext i
            exact Fin.elim0 i
          rw [Formula.Realize, Formula.Realize, ← hcons, ← helim]
          exact h
        have hle_guard : ∀ u : K,
            (BoundedFormula.rel (L := arith) (α := Fin (k + 2)) (n := 0) Rel.le
              ![Term.var (Sum.inl (0 : Fin (k + 2))),
                Term.var (Sum.inl (1 : Fin (k + 2)))]).Realize
              (Fin.cons u p') Fin.elim0 ↔ Le u topK := by
          intro u
          simp [BoundedFormula.Realize, relMap_le_iff, p']
        have hind := hK.delta0_induction (k + 1) ψ hψ p'
          (fun zK hzK => by
            intro hguard
            have hle_z : Le zK topK := (hle_guard zK).mp hguard
            obtain ⟨zM, rfl⟩ := (hrange zK).mp hle_z
            exact (hrel_eval zM).mp (hbase zM ((hisZero_iff zM).mpr hzK)))
          (fun xK yK hxy hxK => by
            intro hguard
            have hle_y : Le yK topK := (hle_guard yK).mp hguard
            have hle_x : Le xK topK := hK.le_trans xK yK topK hxy.2.1 hle_y
            obtain ⟨xM, rfl⟩ := (hrange xK).mp hle_x
            obtain ⟨yM, rfl⟩ := (hrange yK).mp hle_y
            have hxM : φ.Realize (Fin.cons xM p) :=
              (hrel_eval xM).mpr (hxK ((hle_guard (f xM)).mpr hle_x))
            exact (hrel_eval yM).mp (hstep xM yM ((hisSucc_iff xM yM).mpr hxy) hxM))
          (f x)
        exact (hrel_eval x).mpr (hind ((hle_guard (f x)).mpr (hle_top x))) }

-- ============================================================================
-- Private helpers: Part 2 (Standard N |= I_Delta_0 and Finite PA^top models)
-- ============================================================================

private abbrev natArith : arith.Structure ℕ where
  funMap f := Empty.elim f
  RelMap
    | Rel.le, v => v 0 ≤ v 1
    | Rel.add, v => v 0 + v 1 = v 2
    | Rel.mul, v => v 0 * v 1 = v 2

private theorem nat_le_iff (a b : ℕ) : @Le ℕ natArith a b ↔ a ≤ b := Iff.rfl
private theorem nat_add_iff (a b c : ℕ) : @Add ℕ natArith a b c ↔ a + b = c := Iff.rfl
private theorem nat_mul_iff (a b c : ℕ) : @Mul ℕ natArith a b c ↔ a * b = c := Iff.rfl

private theorem nat_isZero_iff (z : ℕ) : @IsZero ℕ natArith z ↔ z = 0 := by
  constructor
  · intro hz
    exact Nat.eq_zero_of_le_zero (hz 0)
  · rintro rfl x
    exact Nat.zero_le x

private theorem nat_isSucc_iff (x y : ℕ) : @IsSucc ℕ natArith x y ↔ y = x + 1 := by
  constructor
  · rintro ⟨hne, hxy, hmin⟩
    have h1 : x + 1 ≤ y := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hxy hne)
    have h2 : y ≤ x + 1 := hmin (x + 1) (Nat.le_succ x) (Nat.succ_ne_self x)
    omega
  · rintro rfl
    refine ⟨by omega, Nat.le_succ x, fun w hxw hwx => ?_⟩
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hxw hwx.symm)

private theorem isIDelta0_nat : @IsIDelta0 ℕ natArith := by
  let _ : arith.Structure ℕ := natArith
  refine
    { le_refl := Nat.le_refl
      le_trans := fun _ _ _ => Nat.le_trans
      le_antisymm := fun _ _ => Nat.le_antisymm
      le_total := Nat.le_total
      exists_zero := ⟨0, (nat_isZero_iff 0).mpr rfl⟩
      exists_succ := fun x => ⟨x + 1, (nat_isSucc_iff x (x + 1)).mpr rfl⟩
      add_zero := fun x z w hz => by
        rw [nat_isZero_iff] at hz
        subst hz
        simp [nat_add_iff, eq_comm]
      add_succ := fun x y y' w hy => by
        rw [nat_isSucc_iff] at hy
        subst hy
        simp only [nat_add_iff, nat_isSucc_iff]
        constructor
        · intro h
          exact ⟨x + y, rfl, by omega⟩
        · rintro ⟨v, rfl, rfl⟩
          omega
      mul_zero := fun x z w hz => by
        rw [nat_isZero_iff] at hz
        subst hz
        simp [nat_mul_iff, eq_comm]
      mul_succ := fun x y y' w hy => by
        rw [nat_isSucc_iff] at hy
        subst hy
        simp only [nat_mul_iff, nat_add_iff]
        constructor
        · intro h
          exact ⟨x * y, rfl, by rw [Nat.mul_succ] at h; exact h⟩
        · rintro ⟨v, rfl, rfl⟩
          rw [Nat.mul_succ]
      add_le_left := fun x y z h => by
        rw [nat_add_iff] at h
        rw [nat_le_iff]
        omega
      add_total := fun x y => ⟨x + y, rfl⟩
      mul_total := fun x y => ⟨x * y, rfl⟩
      delta0_induction := fun k φ _ p hbase hstep x => by
        induction x with
        | zero => exact hbase 0 ((nat_isZero_iff 0).mpr rfl)
        | succ n ih => exact hstep n (n + 1) ((nat_isSucc_iff n (n + 1)).mpr rfl) ih }

private theorem finite_isPATop_hasIDelta0EndExt {M : Type} [arith.Structure M]
    [Finite M] (hM : IsPATop M) : HasIDelta0EndExt M := by
  classical
  have _ : Fintype M := Fintype.ofFinite M
  let rank : M → ℕ := fun x => (Finset.univ.filter (fun u : M => Le u x ∧ u ≠ x)).card
  have hlt_mono : ∀ x y : M, Le x y → x ≠ y → rank x < rank y := by
    intro x y hxy hne
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨hM.le_trans u x y hu.1 hxy, fun heq => ?_⟩
      subst heq
      exact hu.2 (hM.le_antisymm u x hu.1 hxy)
    · intro heq
      have hx : x ∈ Finset.univ.filter (fun u : M => Le u y ∧ u ≠ y) := by
        simp [hxy, hne]
      rw [← heq] at hx
      simp at hx
  have hle_iff : ∀ x y : M, Le x y ↔ rank x ≤ rank y := by
    intro x y
    constructor
    · intro hxy
      by_cases hne : x = y
      · subst hne; exact le_rfl
      · exact le_of_lt (hlt_mono x y hxy hne)
    · intro hrank
      rcases hM.le_total x y with hxy | hyx
      · exact hxy
      · by_cases hne : y = x
        · subst hne; exact hM.le_refl y
        · exact False.elim (not_lt_of_ge hrank (hlt_mono y x hyx hne))
  have hinj : Function.Injective rank := by
    intro x y heq
    exact hM.le_antisymm x y ((hle_iff x y).mpr (le_of_eq heq))
      ((hle_iff y x).mpr (le_of_eq heq.symm))
  have hrank_zero : ∀ z : M, IsZero z ↔ rank z = 0 := by
    intro z
    constructor
    · intro hz
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ ⟨huz, hne⟩
      exact hne (hM.le_antisymm u z huz (hz u))
    · intro hz x
      exact (hle_iff z x).mpr (by omega)
  have hrank_succ : ∀ x y : M, IsSucc x y ↔ rank y = rank x + 1 := by
    intro x y
    constructor
    · rintro ⟨hne, hxy, hmin⟩
      have hset : Finset.univ.filter (fun u : M => Le u y ∧ u ≠ y) =
          insert x (Finset.univ.filter (fun u : M => Le u x ∧ u ≠ x)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨huy, huney⟩
          rcases hM.le_total u x with hux | hxu
          · by_cases hux_eq : u = x
            · exact Or.inl hux_eq
            · exact Or.inr ⟨hux, hux_eq⟩
          · by_cases hux_eq : u = x
            · exact Or.inl hux_eq
            · exact False.elim (huney (hM.le_antisymm u y huy (hmin u hxu hux_eq)))
        · rintro (rfl | ⟨hux, hunex⟩)
          · exact ⟨hxy, hne⟩
          · refine ⟨hM.le_trans u x y hux hxy, fun heq => ?_⟩
            subst heq
            exact hunex (hM.le_antisymm u x hux hxy)
      have hxnot : x ∉ Finset.univ.filter (fun u : M => Le u x ∧ u ≠ x) := by simp
      dsimp only [rank]
      rw [hset, Finset.card_insert_of_notMem hxnot]
    · intro hEq
      refine ⟨fun heq => by rw [heq] at hEq; omega,
        (hle_iff x y).mpr (by omega), fun w hxw hwx => ?_⟩
      have hlt : rank x < rank w := hlt_mono x w hxw hwx.symm
      exact (hle_iff y w).mpr (by omega)
  obtain ⟨topM, htopM⟩ := hM.exists_top
  obtain ⟨zM, hzM⟩ := hM.exists_zero
  have hrange : ∀ k : ℕ, k ≤ rank topM ↔ ∃ x : M, rank x = k := by
    intro k
    constructor
    · intro hk
      induction k with
      | zero => exact ⟨zM, (hrank_zero zM).mp hzM⟩
      | succ m ih =>
          obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hk)
          have hntop : ∃ y : M, ¬ Le y x := by
            refine ⟨topM, fun hle => ?_⟩
            have := (hle_iff topM x).mp hle
            omega
          obtain ⟨y, hy⟩ := hM.exists_succ x hntop
          exact ⟨y, by rw [(hrank_succ x y).mp hy, hx]⟩
    · rintro ⟨x, rfl⟩
      exact (hle_iff x topM).mp (htopM x)
  have hadd_iff : ∀ (n : ℕ) (x y z : M), rank y = n → (Add x y z ↔ rank x + rank y = rank z) := by
    intro n
    induction n with
    | zero =>
        intro x y z hy
        have hy0 : IsZero y := (hrank_zero y).mpr hy
        rw [hM.add_zero x y z hy0, hy, Nat.add_zero, eq_comm]
        exact hinj.eq_iff.symm
    | succ m ih =>
        intro x y z hy
        have hm_le : m ≤ rank topM := by
          have := (hle_iff y topM).mp (htopM y)
          omega
        obtain ⟨y₀, hy₀⟩ := (hrange m).mp hm_le
        have hsy : IsSucc y₀ y := (hrank_succ y₀ y).mpr (by omega)
        rw [hM.add_succ x y₀ y z hsy]
        constructor
        · rintro ⟨v, hv1, hv2⟩
          have h1 := (ih x y₀ v hy₀).mp hv1
          have h2 := (hrank_succ v z).mp hv2
          omega
        · intro heq
          have hv_le : rank x + m ≤ rank topM := by
            have := (hle_iff z topM).mp (htopM z)
            omega
          obtain ⟨v, hv⟩ := (hrange (rank x + m)).mp hv_le
          refine ⟨v, (ih x y₀ v hy₀).mpr (by omega), (hrank_succ v z).mpr (by omega)⟩
  have hmul_iff : ∀ (n : ℕ) (x y z : M), rank y = n → (Mul x y z ↔ rank x * rank y = rank z) := by
    intro n
    induction n with
    | zero =>
        intro x y z hy
        have hy0 : IsZero y := (hrank_zero y).mpr hy
        rw [hM.mul_zero x y z hy0, hy, Nat.mul_zero]
        constructor
        · rintro rfl; exact hy.symm
        · intro hz; exact hinj (by omega)
    | succ m ih =>
        intro x y z hy
        have hm_le : m ≤ rank topM := by
          have := (hle_iff y topM).mp (htopM y)
          omega
        obtain ⟨y₀, hy₀⟩ := (hrange m).mp hm_le
        have hsy : IsSucc y₀ y := (hrank_succ y₀ y).mpr (by omega)
        rw [hM.mul_succ x y₀ y z hsy]
        constructor
        · rintro ⟨v, hv1, hv2⟩
          have h1 := (ih x y₀ v hy₀).mp hv1
          have h2 := (hadd_iff (rank x) v x z rfl).mp hv2
          rw [hy₀] at h1
          rw [hy, Nat.mul_succ]
          omega
        · intro heq
          rw [hy, Nat.mul_succ] at heq
          have hv_le : rank x * m ≤ rank topM := by
            have := (hle_iff z topM).mp (htopM z)
            omega
          obtain ⟨v, hv⟩ := (hrange (rank x * m)).mp hv_le
          refine ⟨v, (ih x y₀ v hy₀).mpr (by rw [hy₀]; exact hv.symm),
            (hadd_iff (rank x) v x z rfl).mpr (by omega)⟩
  exact ⟨ℕ, natArith, rank, rank topM, isIDelta0_nat, hinj,
    fun k => (nat_le_iff k (rank topM)).trans (hrange k),
    fun x y => (hle_iff x y).trans (nat_le_iff (rank x) (rank y)).symm,
    fun x y z => (hadd_iff (rank y) x y z rfl).trans (nat_add_iff (rank x) (rank y) (rank z)).symm,
    fun x y z => (hmul_iff (rank y) x y z rfl).trans (nat_mul_iff (rank x) (rank y) (rank z)).symm⟩

-- ============================================================================
-- Private helpers: Part 3 (Quantifier rank, EF soundness, and inline bridges)
-- ============================================================================

private def qrank {α : Type*} : ∀ {n : ℕ}, arith.BoundedFormula α n → ℕ
  | _, BoundedFormula.falsum => 0
  | _, BoundedFormula.equal _ _ => 0
  | _, BoundedFormula.rel _ _ => 0
  | _, BoundedFormula.imp φ₁ φ₂ => max (qrank φ₁) (qrank φ₂)
  | _, BoundedFormula.all φ => qrank φ + 1

private theorem efGame_partIso {M₁ M₂ : Type} [arith.Structure M₁] [arith.Structure M₂]
    {q n : ℕ} {a : Fin n → M₁} {b : Fin n → M₂} (h : EFGame q a b) : PartIso a b := by
  cases q with
  | zero => exact h
  | succ _ => exact h.1

private theorem emptyTerm_eq_var {n : ℕ} (t : arith.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, t = Term.var (Sum.inr i) := by
  obtain ⟨s, rfl⟩ := arithTerm_eq_var t
  cases s with
  | inl e => exact Empty.elim e
  | inr i => exact ⟨i, rfl⟩

private theorem efGame_realize {M₁ M₂ : Type} [arith.Structure M₁] [arith.Structure M₂] :
    ∀ {n : ℕ} (φ : arith.BoundedFormula Empty n) (q : ℕ) (a : Fin n → M₁) (b : Fin n → M₂),
      qrank φ ≤ q → EFGame q a b →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)
  | _, BoundedFormula.falsum, _, _, _, _, _ => Iff.rfl
  | _, BoundedFormula.equal t₁ t₂, _, a, b, _, hef => by
      obtain ⟨i, rfl⟩ := emptyTerm_eq_var t₁
      obtain ⟨j, rfl⟩ := emptyTerm_eq_var t₂
      exact (efGame_partIso hef).1 i j
  | _, BoundedFormula.rel R ts, _, a, b, _, hef => by
      have hp := efGame_partIso hef
      cases R with
      | le =>
          obtain ⟨i, hi⟩ := emptyTerm_eq_var (ts 0)
          obtain ⟨j, hj⟩ := emptyTerm_eq_var (ts 1)
          simp only [BoundedFormula.Realize, relMap_le_iff, hi, hj, Term.realize, Sum.elim_inr]
          exact hp.2.1 i j
      | add =>
          obtain ⟨i, hi⟩ := emptyTerm_eq_var (ts 0)
          obtain ⟨j, hj⟩ := emptyTerm_eq_var (ts 1)
          obtain ⟨k, hk⟩ := emptyTerm_eq_var (ts 2)
          simp only [BoundedFormula.Realize, relMap_add_iff, hi, hj, hk, Term.realize, Sum.elim_inr]
          exact hp.2.2.1 i j k
      | mul =>
          obtain ⟨i, hi⟩ := emptyTerm_eq_var (ts 0)
          obtain ⟨j, hj⟩ := emptyTerm_eq_var (ts 1)
          obtain ⟨k, hk⟩ := emptyTerm_eq_var (ts 2)
          simp only [BoundedFormula.Realize, relMap_mul_iff, hi, hj, hk, Term.realize, Sum.elim_inr]
          exact hp.2.2.2 i j k
  | _, BoundedFormula.imp φ₁ φ₂, q, a, b, hq, hef => by
      simp only [qrank, max_le_iff] at hq
      simp only [BoundedFormula.Realize]
      rw [efGame_realize φ₁ q a b hq.1 hef, efGame_realize φ₂ q a b hq.2 hef]
  | _, BoundedFormula.all φ, q, a, b, hq, hef => by
      cases q with
      | zero => simp [qrank] at hq
      | succ q' =>
          have hq' : qrank φ ≤ q' := Nat.le_of_succ_le_succ hq
          simp only [BoundedFormula.Realize]
          constructor
          · intro h1 y
            obtain ⟨x, hxy⟩ := hef.2.2 y
            exact (efGame_realize φ q' (Fin.snoc a x) (Fin.snoc b y) hq' hxy).mp (h1 x)
          · intro h2 x
            obtain ⟨y, hxy⟩ := hef.2.1 x
            exact (efGame_realize φ q' (Fin.snoc a x) (Fin.snoc b y) hq' hxy).mpr (h2 y)

private theorem efEquiv_sound {q : ℕ} {M₁ M₂ : Type} [arith.Structure M₁] [arith.Structure M₂]
    (hef : EFEquiv q M₁ M₂) {σ : arith.Sentence} (hq : qrank σ ≤ q) :
    M₁ ⊨ σ ↔ M₂ ⊨ σ := by
  change BoundedFormula.Realize σ (default : Empty → M₁) elim0 ↔
    BoundedFormula.Realize σ (default : Empty → M₂) elim0
  rw [Subsingleton.elim (default : Empty → M₁) Empty.elim,
      Subsingleton.elim (default : Empty → M₂) Empty.elim]
  exact efGame_realize σ q elim0 elim0 hq hef

private theorem isDelta0_iff_church {α : Type*} {n : ℕ} (φ : arith.BoundedFormula α n) :
    IsDelta0 φ ↔
      ∀ D : ∀ m, arith.BoundedFormula α m → Prop,
        (∀ m, D m falsum) →
        (∀ m t₁ t₂, D m (equal t₁ t₂)) →
        (∀ m {l} (R : arith.Relations l) ts, D m (rel R ts)) →
        (∀ m φ₁ φ₂, D m φ₁ → D m φ₂ → D m (imp φ₁ φ₂)) →
        (∀ m (b : arith.Term (α ⊕ Fin m)) ψ, D (m + 1) ψ →
          D m (all (imp (rel Rel.le ![var (Sum.inr (last m)), relabel (Sum.map id castSucc) b]) ψ))) →
        D n φ := by
  constructor
  · intro h D hbot heq hrel himp hball
    induction h with
    | falsum => exact hbot _
    | equal t₁ t₂ => exact heq _ t₁ t₂
    | rel R ts => exact hrel _ R ts
    | imp _ _ ih1 ih2 => exact himp _ _ _ ih1 ih2
    | ball b _ ih => exact hball _ b _ ih
  · intro h
    exact h (fun _ ψ => IsDelta0 ψ) (fun _ => IsDelta0.falsum) (fun _ => IsDelta0.equal)
      (fun _ _ => IsDelta0.rel) (fun _ _ _ => IsDelta0.imp) (fun _ b _ => IsDelta0.ball b)

private theorem efGame_of_system {M₁ M₂ : Type} [arith.Structure M₁] [arith.Structure M₂]
    (E : ℕ → ∀ n, (Fin n → M₁) → (Fin n → M₂) → Prop)
    (hpart : ∀ r n (a : Fin n → M₁) (b : Fin n → M₂), E r n a b → PartIso a b)
    (hstep : ∀ r n (a : Fin n → M₁) (b : Fin n → M₂), E (r + 1) n a b →
      (∀ x, ∃ y, E r (n + 1) (snoc a x) (snoc b y)) ∧
      (∀ y, ∃ x, E r (n + 1) (snoc a x) (snoc b y))) :
    ∀ (r : ℕ) {n : ℕ} (a : Fin n → M₁) (b : Fin n → M₂), E r n a b → EFGame r a b := by
  intro r
  induction r with
  | zero => exact fun a b hab => hpart 0 _ a b hab
  | succ r ih =>
      intro n a b hab
      refine ⟨hpart (r + 1) n a b hab, ?_, ?_⟩
      · intro x
        obtain ⟨y, hy⟩ := (hstep r n a b hab).1 x
        exact ⟨y, ih (snoc a x) (snoc b y) hy⟩
      · intro y
        obtain ⟨x, hx⟩ := (hstep r n a b hab).2 y
        exact ⟨x, ih (snoc a x) (snoc b y) hx⟩

-- ============================================================================
-- Reduction hypotheses and main theorem
-- ============================================================================

/-- Classical theorem (Paris-Dimitracopoulos / Jerabek): every infinite model of `PA^top`
admits an end extension to a model of `I_Delta_0`. -/
def H1 : Prop :=
  ∀ (M : Type) [arith.Structure M] [Infinite M], IsPATop M →
  ∃ (K : Type) (_ : arith.Structure K) (f : M → K) (topK : K),
    (∃ z : K, IsZero z) ∧
    (∀ x y z : K, Le x x ∧ (Le x y → Le y z → Le x z) ∧
      (Le x y → Le y x → x = y) ∧ (Le x y ∨ Le y x) ∧ (∃ s, IsSucc x s) ∧
      (IsZero y → (Add x y z ↔ z = x) ∧ (Mul x y z ↔ z = y)) ∧
      (Add x y z → Le x z) ∧ (∃ w, Add x y w) ∧ (∃ w, Mul x y w)) ∧
    (∀ x y y' w : K, IsSucc y y' →
      (Add x y' w ↔ ∃ v, Add x y v ∧ IsSucc v w) ∧
      (Mul x y' w ↔ ∃ v, Mul x y v ∧ Add v x w)) ∧
    (∀ k (φ : arith.Formula (Fin (k + 1))),
      (∀ D : ∀ m, arith.BoundedFormula (Fin (k + 1)) m → Prop,
        (∀ m, D m falsum) → (∀ m t₁ t₂, D m (equal t₁ t₂)) →
        (∀ m {l} (R : arith.Relations l) ts, D m (rel R ts)) →
        (∀ m φ₁ φ₂, D m φ₁ → D m φ₂ → D m (imp φ₁ φ₂)) →
        (∀ m b ψ, D (m + 1) ψ →
          D m (all (imp (rel Rel.le ![var (Sum.inr (last m)), relabel (Sum.map id castSucc) b]) ψ))) →
        D 0 φ) →
      ∀ p : Fin k → K, (∀ z, IsZero z → φ.Realize (cons z p)) →
        (∀ x y, IsSucc x y → φ.Realize (cons x p) → φ.Realize (cons y p)) →
        ∀ x, φ.Realize (cons x p)) ∧
    Function.Injective f ∧ (∀ k : K, Le k topK ↔ ∃ x : M, f x = k) ∧
    ∀ x y z : M, (Le x y ↔ Le (f x) (f y)) ∧
      (Add x y z ↔ Add (f x) (f y) (f z)) ∧ (Mul x y z ↔ Mul (f x) (f y) (f z))

/-- Open core: for every `q : ℕ`, there exist `q`-Ehrenfeucht-Fraisse equivalent
`arith`-structures separating the property of admitting an `I_Delta_0` end extension. -/
def H2 : Prop :=
  let HasExt : ∀ (M : Type) [arith.Structure M], Prop := fun M _ =>
    ∃ (K : Type) (_ : arith.Structure K) (f : M → K) (topK : K),
      (∃ z : K, IsZero z) ∧
      (∀ x y z : K, Le x x ∧ (Le x y → Le y z → Le x z) ∧
        (Le x y → Le y x → x = y) ∧ (Le x y ∨ Le y x) ∧ (∃ s, IsSucc x s) ∧
        (IsZero y → (Add x y z ↔ z = x) ∧ (Mul x y z ↔ z = y)) ∧
        (Add x y z → Le x z) ∧ (∃ w, Add x y w) ∧ (∃ w, Mul x y w)) ∧
      (∀ x y y' w : K, IsSucc y y' →
        (Add x y' w ↔ ∃ v, Add x y v ∧ IsSucc v w) ∧
        (Mul x y' w ↔ ∃ v, Mul x y v ∧ Add v x w)) ∧
      (∀ k (φ : arith.Formula (Fin (k + 1))),
        (∀ D : ∀ m, arith.BoundedFormula (Fin (k + 1)) m → Prop,
          (∀ m, D m falsum) → (∀ m t₁ t₂, D m (equal t₁ t₂)) →
          (∀ m {l} (R : arith.Relations l) ts, D m (rel R ts)) →
          (∀ m φ₁ φ₂, D m φ₁ → D m φ₂ → D m (imp φ₁ φ₂)) →
          (∀ m b ψ, D (m + 1) ψ →
            D m (all (imp (rel Rel.le ![var (Sum.inr (last m)), relabel (Sum.map id castSucc) b]) ψ))) →
          D 0 φ) →
        ∀ p : Fin k → K, (∀ z, IsZero z → φ.Realize (cons z p)) →
          (∀ x y, IsSucc x y → φ.Realize (cons x p) → φ.Realize (cons y p)) →
          ∀ x, φ.Realize (cons x p)) ∧
      Function.Injective f ∧ (∀ k : K, Le k topK ↔ ∃ x : M, f x = k) ∧
      ∀ x y z : M, (Le x y ↔ Le (f x) (f y)) ∧
        (Add x y z ↔ Add (f x) (f y) (f z)) ∧ (Mul x y z ↔ Mul (f x) (f y) (f z))
  ∀ q, ∃ (M₁ M₂ : Type) (_ : arith.Structure M₁) (_ : arith.Structure M₂)
    (_ : Nonempty M₁) (_ : Nonempty M₂),
    (∃ E : ℕ → ∀ n, (Fin n → M₁) → (Fin n → M₂) → Prop, E q 0 elim0 elim0 ∧
      (∀ r n a b, E r n a b → ∀ i j k, (a i = a j ↔ b i = b j) ∧ (Le (a i) (a j) ↔ Le (b i) (b j)) ∧
        (Add (a i) (a j) (a k) ↔ Add (b i) (b j) (b k)) ∧ (Mul (a i) (a j) (a k) ↔ Mul (b i) (b j) (b k))) ∧
      (∀ r n a b, E (r + 1) n a b →
        (∀ x, ∃ y, E r (n + 1) (snoc a x) (snoc b y)) ∧ (∀ y, ∃ x, E r (n + 1) (snoc a x) (snoc b y)))) ∧
    HasExt M₁ ∧ ¬ HasExt M₂

theorem main : H1 → H2 → type_of% @OMA.S_mo_327057.main := by
  intro h1 h2 ⟨T, hTfin, hTmod⟩
  dsimp only [H2] at h2
  let q : ℕ := hTfin.toFinset.sup qrank
  obtain ⟨M₁, M₂, inst₁, inst₂, hne₁, hne₂, ⟨E, hE0, hEpart, hEstep⟩, hext₁_raw, hnoext₂_raw⟩ := h2 q
  have hof : ∀ {M : Type} [arith.Structure M],
      (∃ (K : Type) (_ : arith.Structure K) (f : M → K) (topK : K),
        (∃ z : K, IsZero z) ∧
        (∀ x y z : K, Le x x ∧ (Le x y → Le y z → Le x z) ∧
          (Le x y → Le y x → x = y) ∧ (Le x y ∨ Le y x) ∧ (∃ s, IsSucc x s) ∧
          (IsZero y → (Add x y z ↔ z = x) ∧ (Mul x y z ↔ z = y)) ∧
          (Add x y z → Le x z) ∧ (∃ w, Add x y w) ∧ (∃ w, Mul x y w)) ∧
        (∀ x y y' w : K, IsSucc y y' →
          (Add x y' w ↔ ∃ v, Add x y v ∧ IsSucc v w) ∧
          (Mul x y' w ↔ ∃ v, Mul x y v ∧ Add v x w)) ∧
        (∀ k (φ : arith.Formula (Fin (k + 1))),
          (∀ D : ∀ m, arith.BoundedFormula (Fin (k + 1)) m → Prop,
            (∀ m, D m falsum) → (∀ m t₁ t₂, D m (equal t₁ t₂)) →
            (∀ m {l} (R : arith.Relations l) ts, D m (rel R ts)) →
            (∀ m φ₁ φ₂, D m φ₁ → D m φ₂ → D m (imp φ₁ φ₂)) →
            (∀ m b ψ, D (m + 1) ψ →
              D m (all (imp (rel Rel.le ![var (Sum.inr (last m)), relabel (Sum.map id castSucc) b]) ψ))) →
            D 0 φ) →
          ∀ p : Fin k → K, (∀ z, IsZero z → φ.Realize (cons z p)) →
            (∀ x y, IsSucc x y → φ.Realize (cons x p) → φ.Realize (cons y p)) →
            ∀ x, φ.Realize (cons x p)) ∧
        Function.Injective f ∧ (∀ k : K, Le k topK ↔ ∃ x : M, f x = k) ∧
        ∀ x y z : M, (Le x y ↔ Le (f x) (f y)) ∧
          (Add x y z ↔ Add (f x) (f y) (f z)) ∧ (Mul x y z ↔ Mul (f x) (f y) (f z))) ↔
      HasIDelta0EndExt M := by
    intro M _
    constructor
    · rintro ⟨K, instK, f, topK, hz, hbase, hsucc, hind, hfinj, hrg, hpres⟩
      refine ⟨K, instK, f, topK,
        ⟨fun x => (hbase x x x).1,
         fun x y z => (hbase x y z).2.1,
         fun x y => (hbase x y x).2.2.1,
         fun x y => (hbase x y x).2.2.2.1,
         hz,
         fun x => (hbase x x x).2.2.2.2.1,
         fun x z w hz' => ((hbase x z w).2.2.2.2.2.1 hz').1,
         fun x y y' w hy => (hsucc x y y' w hy).1,
         fun x z w hz' => ((hbase x z w).2.2.2.2.2.1 hz').2,
         fun x y y' w hy => (hsucc x y y' w hy).2,
         fun x y z => (hbase x y z).2.2.2.2.2.2.1,
         fun x y => (hbase x y x).2.2.2.2.2.2.2.1,
         fun x y => (hbase x y x).2.2.2.2.2.2.2.2,
         fun k φ hφ => hind k φ ((isDelta0_iff_church φ).mp hφ)⟩,
        hfinj, hrg,
        fun x y => (hpres x y x).1,
        fun x y z => (hpres x y z).2.1,
        fun x y z => (hpres x y z).2.2⟩
    · rintro ⟨K, instK, f, topK, hK, hfinj, hrg, hle, hadd, hmul⟩
      exact ⟨K, instK, f, topK, hK.exists_zero,
        fun x y z => ⟨hK.le_refl x, hK.le_trans x y z, hK.le_antisymm x y, hK.le_total x y,
          hK.exists_succ x, fun hy => ⟨hK.add_zero x y z hy, hK.mul_zero x y z hy⟩,
          hK.add_le_left x y z, hK.add_total x y, hK.mul_total x y⟩,
        fun x y y' w hy => ⟨hK.add_succ x y y' w hy, hK.mul_succ x y y' w hy⟩,
        fun k φ hφ => hK.delta0_induction k φ ((isDelta0_iff_church φ).mpr hφ),
        hfinj, hrg, fun x y z => ⟨hle x y, hadd x y z, hmul x y z⟩⟩
  have hext₁ : HasIDelta0EndExt M₁ := hof.mp hext₁_raw
  have hnoext₂ : ¬ HasIDelta0EndExt M₂ := fun h => hnoext₂_raw (hof.mpr h)
  have hEpart' : ∀ r n (a : Fin n → M₁) (b : Fin n → M₂), E r n a b → PartIso a b := by
    intro r n a b hab
    refine ⟨fun i j => (hEpart r n a b hab i j i).1,
      fun i j => (hEpart r n a b hab i j i).2.1,
      fun i j k => (hEpart r n a b hab i j k).2.2.1,
      fun i j k => (hEpart r n a b hab i j k).2.2.2⟩
  have hef : EFEquiv q M₁ M₂ := efGame_of_system E hEpart' hEstep q elim0 elim0 hE0
  have hpa₁ : IsPATop M₁ := hasIDelta0EndExt_imp_isPATop hext₁
  have hmod₁ : M₁ ⊨ T := (hTmod M₁).mpr hpa₁
  have hmod₂ : M₂ ⊨ T := by
    rw [FirstOrder.Language.Theory.model_iff]
    intro σ hσ
    have hq : qrank σ ≤ q := Finset.le_sup (f := qrank) (hTfin.mem_toFinset.mpr hσ)
    have hσ₁ : M₁ ⊨ σ := (FirstOrder.Language.Theory.model_iff (L := arith) (M := M₁) (T := T)).mp hmod₁ σ hσ
    exact (efEquiv_sound hef hq).mp hσ₁
  have hpa₂ : IsPATop M₂ := (hTmod M₂).mp hmod₂
  rcases finite_or_infinite M₂ with hfin₂ | hinf₂
  · exact hnoext₂ (finite_isPATop_hasIDelta0EndExt hpa₂)
  · exact hnoext₂ (hof.mp (h1 M₂ hpa₂))

end OMA.R_mo_327057_R1
