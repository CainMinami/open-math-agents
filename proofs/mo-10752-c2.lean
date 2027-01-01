import OMAStatements.S_mo_10752_c2

open OMA.S_mo_10752_c2
open scoped Classical
noncomputable section
namespace CountTori

variable {X Y : Type} (f g : X → Y)

abbrev MatchP := {s : Equiv.Perm X // ∀ x, g (s x) = f x}

def restrictP (s : MatchP f g) (y : Y) :
    {x // f x = y} ≃ {x // g x = y} where
  toFun x := ⟨s.val x, (s.property x).trans x.property⟩
  invFun x := ⟨s.val.symm x, by rw [← s.property, Equiv.apply_symm_apply, x.property]⟩
  left_inv x := Subtype.ext (s.val.symm_apply_apply x)
  right_inv x := Subtype.ext (s.val.apply_symm_apply x)

def assemble (e : ∀ y, {x // f x = y} ≃ {x // g x = y}) : MatchP f g :=
  ⟨(Equiv.sigmaFiberEquiv f).symm |>.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun x => (e (f x) ⟨x, rfl⟩).property⟩

def splitP : MatchP f g ≃ (∀ y, {x // f x = y} ≃ {x // g x = y}) where
  toFun := restrictP f g
  invFun := assemble f g
  left_inv s := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv e := by
    funext y
    apply Equiv.ext
    rintro ⟨x, rfl⟩
    apply Subtype.ext
    rfl

variable {r c q : ℕ} [NeZero r] [NeZero c]
variable (h w : ℕ) [NeZero h] [NeZero w] (a : Grid r c q)

abbrev Same := {b : Grid r c q // ∀ t : Block h w q, mult b t = mult a t}

lemma origin (p : Pos r c) : window h w a p 0 0 = a p := by
  change a (p.1 + (0 : Fin r), p.2 + (0 : Fin c)) = _
  simp

def decode (s : {σ : Equiv.Perm (Pos r c) // fits h w a σ}) :
    Σ b : Same h w a, MatchP (window h w b.val) (window h w a) := by
  let b : Grid r c q := fun p => window h w a (s.val p) 0 0
  let m : MatchP (window h w b) (window h w a) :=
    ⟨s.val, fun p => funext fun i => funext fun j => s.property p i j⟩
  exact ⟨⟨b, fun t => Fintype.card_congr (restrictP _ _ m t)⟩, m⟩

def encode (z : Σ b : Same h w a, MatchP (window h w b.val) (window h w a)) :
    {σ : Equiv.Perm (Pos r c) // fits h w a σ} :=
  ⟨z.2.val, by
    intro p i j
    rw [z.2.property, z.2.property, origin]
    rfl⟩

lemma fiberExt {P : X → Prop} {Q : X → Prop} (h : P = Q)
    (u : Subtype P) (v : Subtype Q) (e : u.val = v.val) : HEq u v := by
  subst Q
  exact heq_of_eq (Subtype.ext e)

def classify : {σ : Equiv.Perm (Pos r c) // fits h w a σ} ≃
    Σ b : Same h w a, MatchP (window h w b.val) (window h w a) where
  toFun := decode h w a
  invFun := encode h w a
  left_inv _ := rfl
  right_inv z := by
    have hb : (decode h w a (encode h w a z)).1 = z.1 := by
      apply Subtype.ext
      funext p
      change window h w a (z.2.val p) 0 0 = _
      rw [z.2.property, origin]
    apply Sigma.ext hb
    refine fiberExt ?_ (decode h w a (encode h w a z)).2 z.2 ?_
    · rw [hb]
    · rfl

lemma removeOne [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (x : X) (hx : P x) :
    Fintype.card {y // y ≠ x ∧ P y} = Fintype.card {y // P y} - 1 := by
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_erase_of_mem
    (show x ∈ Finset.univ.filter P from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)]
  congr 1
  ext
  simp

end CountTori
open CountTori

theorem OMA.solution : type_of% @OMA.S_mo_10752_c2.main := by
  intro r c q h w _ _ _ _ _ a
  have count : Fintype.card {σ : Equiv.Perm (Pos r c) // fits h w a σ} =
      Fintype.card (Same h w a) * ∏ t : Block h w q, (mult a t).factorial := by
    rw [Fintype.card_congr (classify h w a), Fintype.card_sigma]
    have term (b : Same h w a) :
        Fintype.card (MatchP (window h w b.val) (window h w a)) =
        ∏ t : Block h w q, (mult a t).factorial := by
      rw [Fintype.card_congr (splitP _ _), Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro t _
      rw [← b.property t]
      exact Fintype.card_equiv (Fintype.equivOfCardEq (b.property t))
    simp_rw [term]
    simp
  rw [count, Nat.mul_div_cancel _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)]
  exact removeOne (fun b => ∀ t : Block h w q, mult b t = mult a t) a (fun _ => rfl)
