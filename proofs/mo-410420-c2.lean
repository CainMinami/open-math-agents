import OMAStatements.S_mo_410420_c2

namespace OMA.S_mo_410420_c2
open T

private theorem composeRen (t : T) (ρ τ : Nat → Nat) :
    ren ρ (ren τ t) = ren (ρ ∘ τ) t := by
  have h (f g : Nat → Nat) : up f ∘ up g = up (f ∘ g) := by
    funext n
    cases n <;> rfl
  induction t generalizing ρ τ <;> simp [ren, *]

private theorem subRen (t : T) (σ : Nat → T) (ρ : Nat → Nat) :
    sub σ (ren ρ t) = sub (σ ∘ ρ) t := by
  have h (f : Nat → T) (g : Nat → Nat) : liftSub f ∘ up g = liftSub (f ∘ g) := by
    funext n
    cases n <;> rfl
  induction t generalizing σ ρ <;> simp [ren, sub, *]

private theorem subId (t : T) : sub v t = t := by
  have h : liftSub v = v := by
    funext n
    cases n <;> rfl
  induction t <;> simp [sub, *]

private theorem cancel (t a : T) : inst (wk t) a = t := by
  unfold inst wk
  rw [subRen]
  exact subId t

private theorem fresh (t : T) : inst (under t) (v 0) = t := by
  have h : topSub (v 0) ∘ up Nat.succ = v := by
    funext n
    cases n <;> rfl
  unfold inst under
  rw [subRen, h, subId]

private theorem commute (t : T) : under (wk t) = wk (wk t) := by
  unfold under wk
  rw [composeRen, composeRen]
  rfl

private theorem applyFresh {Γ : List T} {A B f : T} {i : Nat}
    (ha : Has Γ A (U i)) (hf : Has Γ f (pi A B)) :
    Has (A :: Γ) (ap (wk f) (v 0)) B := by
  have h : Has (A :: Γ) (wk f) (pi (wk A) (under B)) := Has.weak ha hf
  have r := Has.app h (Has.var ha)
  rw [fresh] at r
  exact r

private theorem mkPair {Γ : List T} {A B : T} {i j : Nat}
    (ha : Has Γ A (U i)) (hb : Has (A :: Γ) B (U j)) :
    Has (B :: A :: Γ) xy (wk (wk (sg A B))) := by
  have a' : Has (A :: Γ) (wk A) (U i) := Has.weak ha ha
  have b' : Has (wk A :: A :: Γ) (under B) (U j) := Has.weakUnder ha ha hb
  have b'' : Has (wk (wk A) :: B :: A :: Γ) (under (under B)) (U j) :=
    Has.weakUnder a' hb b'
  have e : inst (under (under B)) (v 1) = wk B := by
    unfold inst under
    rw [subRen, subRen]
    have eq : (topSub (v 1) ∘ up Nat.succ) ∘ up Nat.succ = v ∘ Nat.succ := by
      funext n
      cases n <;> rfl
    rw [eq, ← subRen, subId]
    rfl
  have y : Has (B :: A :: Γ) (v 0) (inst (under (under B)) (v 1)) := by
    rw [e]
    exact Has.var hb
  exact Has.pack b'' (Has.weak hb (Has.var ha)) y

end OMA.S_mo_410420_c2

open OMA.S_mo_410420_c2 OMA.S_mo_410420_c2.T

theorem OMA.solution : type_of% @OMA.S_mo_410420_c2.main := by
  intro Γ A B i j ha hb
  have hs := Has.sgForm ha hb
  constructor
  · intro C d c hc hd ht
    have hm : Has (sg A B :: Γ) (ap (wk C) (v 0)) (U 0) := applyFresh hs hc
    have hbody : Has (B :: A :: Γ) (body d) (ap (wk (wk C)) xy) :=
      applyFresh hb (applyFresh ha hd)
    refine ⟨Has.weak hb (Has.var ha), Has.var hb, hbody, ?_⟩
    have e : atPair (ap (wk C) (v 0)) = ap (wk (wk C)) xy := by
      change ap (inst (under (under (wk C))) xy) xy = _
      rw [commute, commute, cancel]
    rw [← e] at hbody
    have r := Has.split ha hb hm ht hbody
    change Has Γ _ (ap (inst (wk C) c) c) at r
    rw [cancel] at r
    exact r
  · intro M b hm h
    have hc := Has.abs hs hm
    refine ⟨hc, Has.abs ha (Has.abs hb ?_)⟩
    have hw : Has (B :: A :: Γ) (wk (wk (lam M))) (pi (wk (wk (sg A B))) (U 0)) :=
      Has.weak hb (Has.weak ha hc)
    have ht : Has (B :: A :: Γ) (ap (lam (under (under M))) xy) (U 0) :=
      Has.app hw (mkPair ha hb)
    exact Has.betaExpand ht h
