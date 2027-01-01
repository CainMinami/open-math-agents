import OMAStatements.S_mo_65280_c2

namespace CactusProof
open OMA.S_mo_65280_c2
variable {n : ℕ}

lemma bounds (i : Seg n) : lo i < hi i := i.property

def flipAt (i : Seg n) (x : Fin n) : Fin n :=
  ⟨if lo i ≤ x ∧ x ≤ hi i then (lo i).val + (hi i).val - x.val else x.val,
    by split <;> omega⟩

lemma twice (i : Seg n) (x : Fin n) : flipAt i (flipAt i x) = x := by
  apply Fin.ext
  simp only [flipAt, Fin.le_def]
  split_ifs <;> omega

def rev (i : Seg n) : Equiv.Perm (Fin n) :=
  ⟨flipAt i, flipAt i, twice i, twice i⟩

lemma rev_val (i : Seg n) (x : Fin n) : (rev i x).val =
    if (lo i).val ≤ x.val ∧ x.val ≤ (hi i).val then
      (lo i).val + (hi i).val - x.val else x.val := rfl

lemma respects {G : Type} [Group G] (f : Seg n → G)
    (sq : ∀ i, f i * f i = 1)
    (dis : ∀ i j, Apart i j → f i * f j = f j * f i)
    (nest : ∀ i j k, Mirror i j k → f i * f j = f k * f i) :
    ∀ r ∈ rels n, FreeGroup.lift f r = 1 := by
  rintro r (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, k, h, rfl⟩)
  · simp [sq]
  · simp [dis i j h]
  · simp [nest i j k h]

lemma projection (n : ℕ) : ∃ π : J n →* Equiv.Perm (Fin n), Projects π := by
  have h : ∀ r ∈ rels n, FreeGroup.lift rev r = 1 := by
    apply respects
    · intro i
      exact Equiv.Perm.ext (twice i)
    · intro i j ha
      unfold Apart at ha
      apply Equiv.Perm.ext
      intro x
      apply Fin.ext
      simp only [Equiv.Perm.mul_apply, rev_val]
      split_ifs <;> omega
    · intro i j k hm
      unfold Mirror at hm
      have hj := bounds j
      apply Equiv.Perm.ext
      intro x
      apply Fin.ext
      simp only [Equiv.Perm.mul_apply, rev_val]
      split_ifs <;> omega
  refine ⟨PresentedGroup.toGroup h, ?_⟩
  intro i x
  rw [PresentedGroup.toGroup.of]
  rfl

lemma gen (π : J n →* Equiv.Perm (Fin n)) (h : Projects π) (i : Seg n) :
    π (PresentedGroup.of i) = rev i :=
  Equiv.Perm.ext fun x => Fin.ext (h i x)

lemma cons (π : J n →* Equiv.Perm (Fin n)) (h : Projects π) (i : Seg n)
    (w : List (Seg n)) : π (liftWord (i :: w)) = rev i * π (liftWord w) := by
  simp [liftWord, gen π h]

lemma words (π : J n →* Equiv.Perm (Fin n)) (h : Projects π)
    (m : ℕ) (hm : m ≤ n) (σ : Equiv.Perm (Fin n))
    (fixes : ∀ x : Fin n, m ≤ x.val → σ x = x) :
    ∃ w, π (liftWord w) = σ := by
  induction m generalizing σ with
  | zero =>
    refine ⟨[], ?_⟩
    simp only [liftWord, List.map_nil, List.prod_nil, map_one]
    exact Equiv.Perm.ext fun x => (fixes x (Nat.zero_le _)).symm
  | succ m ih =>
    let t : Fin n := ⟨m, hm⟩
    have ht : t.val = m := rfl
    by_cases he : σ t = t
    · apply ih (by omega)
      intro x hx
      by_cases e : x = t
      · exact e.symm ▸ he
      · exact fixes x (by omega)
    have lt : σ t < t := by
      by_contra! hn
      exact he (σ.injective (fixes (σ t) (by omega)))
    let i : Seg n := ⟨toLex (σ t, t), lt⟩
    have hi' : hi i = t := rfl
    have lo' : lo i = σ t := rfl
    have fixed : ∀ x : Fin n, m ≤ x.val → (rev i * σ) x = x := by
      intro x hx
      rw [Equiv.Perm.mul_apply]
      apply Fin.ext
      rw [rev_val, hi', lo']
      by_cases e : x = t
      · subst x
        split <;> omega
      · rw [fixes x (by omega)]
        split <;> omega
    obtain ⟨w, hw⟩ := ih (by omega) _ fixed
    refine ⟨i :: w, ?_⟩
    rw [cons π h, hw]
    exact Equiv.Perm.ext fun x => twice i (σ x)

lemma normalExists (π : J n →* Equiv.Perm (Fin n)) (h : Projects π)
    (σ : Equiv.Perm (Fin n)) : ∃! w, Normal π σ w := by
  let S : Set (List (Seg n)) := {w | π (liftWord w) = σ}
  have hs : S.Nonempty := words π h n le_rfl σ (by intro x hx; omega)
  have wf : WellFounded (List.Shortlex (α := Seg n) (· < ·)) :=
    List.Shortlex.wf wellFounded_lt
  have mem := wf.min_mem S hs
  refine ⟨wf.min S hs, ⟨mem, fun _ hv => wf.not_lt_min S hv⟩, ?_⟩
  intro v hv
  exact Std.Trichotomous.trichotomous (r := List.Shortlex (· < ·)) _ _
    (wf.not_lt_min S hv.1) (hv.2 _ mem)

def a : Seg 3 := ⟨toLex (0, 1), by decide⟩
def b : Seg 3 := ⟨toLex (1, 2), by decide⟩
def c : Seg 3 := ⟨toLex (0, 2), by decide⟩

def parity (i : Seg 3) : Multiplicative (ZMod 2) :=
  if (hi i).val = (lo i).val + 2 then Multiplicative.ofAdd 1 else 1

lemma distinct : liftWord [a,b] ≠ liftWord [c,a] := by
  have hp : ∀ r ∈ rels 3, FreeGroup.lift parity r = 1 := by
    apply respects
    · intro i
      unfold parity
      split <;> decide
    · exact fun i j _ => mul_comm _ _
    · intro i j k hm
      unfold Mirror at hm
      have e : parity j = parity k := by
        unfold parity
        split_ifs <;> first | rfl | omega
      rw [e, mul_comm]
  intro h
  have e := congrArg (PresentedGroup.toGroup hp) h
  simp only [liftWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, map_mul, PresentedGroup.toGroup.of] at e
  exact (by decide : parity a * parity b ≠ parity c * parity a) e

lemma shortSquare (π : J 3 →* Equiv.Perm (Fin 3)) (h : Projects π)
    (w : List (Seg 3)) (hw : w.length < 2) :
    π (liftWord w) * π (liftWord w) = 1 := by
  cases w with
  | nil => simp [liftWord]
  | cons i w =>
    cases w with
    | nil =>
      rw [cons π h]
      simp only [liftWord, List.map_nil, List.prod_nil, map_one, mul_one]
      exact Equiv.Perm.ext (twice i)
    | cons j w => simp at hw

end CactusProof

open OMA.S_mo_65280_c2 CactusProof

theorem OMA.solution : type_of% @OMA.S_mo_65280_c2.main := by
  constructor
  · intro n
    obtain ⟨π, h⟩ := projection n
    choose w hw using fun σ => (normalExists π h σ).exists
    refine ⟨π, fun σ => liftWord (w σ), h, fun σ => (hw σ).1, ?_⟩
    intro σ
    exact ⟨normalExists π h σ, fun v hv =>
      congrArg liftWord ((normalExists π h σ).unique (hw σ) hv)⟩
  · intro π h
    have proj (i j : Seg 3) : π (liftWord [i,j]) = rev i * rev j := by
      simp [liftWord, gen π h]
    refine ⟨[a,b], [c,a], ?_, rfl, ?_, distinct⟩
    · rw [proj, proj]
      apply Equiv.Perm.ext
      intro x
      fin_cases x <;> decide
    · intro w hw
      by_contra! hs
      have e := shortSquare π h w hs
      rw [hw, proj] at e
      have bad := DFunLike.congr_fun e (0 : Fin 3)
      revert bad
      decide
