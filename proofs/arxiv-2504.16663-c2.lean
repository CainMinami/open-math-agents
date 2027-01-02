import OMAStatements.S_arxiv_2504_16663_c2
import Mathlib

-- Credit: @MonMothma1ABY

/-!
The answer to the question is no: there is a computable distributive lattice on `ℕ` that is not isomorphic to a
primitive recursive one.

The lattice is an ordinal sum of finite planar distributive lattices ("blocks"). Block `k` is the set of points of a
staircase strip with `2 * k + 7` rows of four points, with one extra antichain of three points at each end. In the
graph of incomparability the two antichains are joined by a path whose length is fixed by `k`, so the order of
block `k` embeds in no other block (`uniq`). The blocks are placed one after another, always next to the same gap in the
sum. For each primitive recursive structure there is a block `k` that watches it. As soon as the structure shows a copy
of block `k`, the structure also has to show, at once, more elements than the lattice has so far; if too many of them
are to the left of the copy, the gap is moved to the right of block `k`, and the left side stays as it is. Otherwise too
many are on the right, and the gap stays on the left. This is a finite injury construction (`St`, `outcome`).
-/

namespace OMA.P_arxiv_2504_16663_c2

/-! ### A computable universal function for the primitive recursive functions -/

section Universal

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- Codes without unbounded search. -/
def tot (c : Code) : Bool :=
  Nat.Partrec.Code.recOn (motive := fun _ => Bool) c true true true true
    (fun _ _ x y => x && y) (fun _ _ x y => x && y) (fun _ _ x y => x && y) (fun _ _ => false)

theorem tot_computable : Computable tot := by
  have hand : Computable₂ (fun (_ : Code) (p : Code × Code × Bool × Bool) => p.2.2.1 && p.2.2.2) :=
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to_comp
  exact computable_recOn (c := fun c : Code => c) Computable.id
    (z := fun _ => true) (Computable.const _) (s := fun _ => true) (Computable.const _)
    (l := fun _ => true) (Computable.const _) (r := fun _ => true) (Computable.const _)
    (pr := fun _ p => p.2.2.1 && p.2.2.2) hand
    (co := fun _ p => p.2.2.1 && p.2.2.2) hand
    (pc := fun _ p => p.2.2.1 && p.2.2.2) hand
    (rf := fun _ _ => false) (Computable.const _)

theorem tot_dom : ∀ c : Code, tot c = true → ∀ n, (eval c n).Dom := by
  intro c
  induction c with
  | zero => intro _ n; exact trivial
  | succ => intro _ n; exact trivial
  | left => intro _ n; exact trivial
  | right => intro _ n; exact trivial
  | pair a b iha ihb =>
    intro h n
    have h' : tot a = true ∧ tot b = true := by simpa [tot] using h
    have ha := iha h'.1 n
    have hb := ihb h'.2 n
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 ha
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hb
    rw [Part.dom_iff_mem]
    refine ⟨Nat.pair x y, ?_⟩
    rw [← Part.eq_some_iff] at hx hy ⊢
    simp [eval, hx, hy, Seq.seq]
  | comp a b iha ihb =>
    intro h n
    have h' : tot a = true ∧ tot b = true := by simpa [tot] using h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (ihb h'.2 n)
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 (iha h'.1 y)
    rw [Part.dom_iff_mem]
    refine ⟨x, ?_⟩
    rw [← Part.eq_some_iff] at hx hy ⊢
    simp only [eval]
    rw [hy]
    exact (Part.bind_some _ _).trans hx
  | prec a b iha ihb =>
    intro h n
    have h' : tot a = true ∧ tot b = true := by simpa [tot] using h
    have key : ∀ p m, (eval (prec a b) (Nat.pair p m)).Dom := by
      intro p m
      induction m with
      | zero => rw [eval_prec_zero]; exact iha h'.1 p
      | succ m ih =>
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 ih
        obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 (ihb h'.2 (Nat.pair p (Nat.pair m y)))
        rw [Part.dom_iff_mem]
        refine ⟨x, ?_⟩
        rw [← Part.eq_some_iff] at hx hy ⊢
        rw [← Nat.succ_eq_add_one, eval_prec_succ, hy]
        simp [hx]
    have := key n.unpair.1 n.unpair.2
    rwa [Nat.pair_unpair] at this
  | rfind' a iha => intro h; simp [tot] at h

theorem exists_tot_code {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : Code, tot c = true ∧ ∀ n, eval c n = Part.some (f n) := by
  induction hf with
  | zero => exact ⟨Code.zero, rfl, fun n => rfl⟩
  | succ => exact ⟨Code.succ, rfl, fun n => rfl⟩
  | left => exact ⟨Code.left, rfl, fun n => rfl⟩
  | right => exact ⟨Code.right, rfl, fun n => rfl⟩
  | pair _ _ hf hg =>
    obtain ⟨a, ha, ha'⟩ := hf
    obtain ⟨b, hb, hb'⟩ := hg
    exact ⟨Code.pair a b, by simpa [tot] using And.intro ha hb,
      fun n => by simp [eval, ha', hb', Seq.seq]⟩
  | comp _ _ hf hg =>
    obtain ⟨a, ha, ha'⟩ := hf
    obtain ⟨b, hb, hb'⟩ := hg
    exact ⟨Code.comp a b, by simpa [tot] using And.intro ha hb,
      fun n => by
        simp only [eval]
        rw [hb']
        exact (Part.bind_some _ _).trans (ha' _)⟩
  | @prec f g _ _ hf hg =>
    obtain ⟨a, ha, ha'⟩ := hf
    obtain ⟨b, hb, hb'⟩ := hg
    refine ⟨Code.prec a b, by simpa [tot] using And.intro ha hb, ?_⟩
    have key : ∀ p m, eval (Code.prec a b) (Nat.pair p m) =
        Part.some (Nat.rec (f p) (fun y IH => g (Nat.pair p (Nat.pair y IH))) m) := by
      intro p m
      induction m with
      | zero => exact (eval_prec_zero a b p).trans (ha' p)
      | succ m ih =>
        rw [← Nat.succ_eq_add_one, eval_prec_succ, ih]
        simp [hb']
    intro n
    have := key n.unpair.1 n.unpair.2
    rw [Nat.pair_unpair] at this
    exact this

/-- The universal function. -/
def U (c : Code) (n : ℕ) : ℕ :=
  if h : tot c = true then (eval c n).get (tot_dom c h n) else 0

theorem U_computable : Computable₂ U := by
  have h1 : Partrec (fun p : Code × ℕ => cond (tot p.1) (eval p.1 p.2) (Part.some 0)) :=
    Partrec.cond (tot_computable.comp Computable.fst)
      (eval_part.comp Computable.fst Computable.snd) (Computable.const 0).partrec
  refine (Partrec.of_eq_tot h1 (g := fun p : Code × ℕ => U p.1 p.2) ?_)
  intro p
  unfold U
  by_cases h : tot p.1 = true
  · rw [dif_pos h, h]
    exact Part.get_mem _
  · rw [dif_neg h]
    simp only [Bool.not_eq_true] at h
    rw [h]
    exact Part.mem_some 0

theorem exists_U {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ c : Code, ∀ x y, U c (Nat.pair x y) = f x y := by
  have h1 : Nat.Primrec (Nat.unpaired f) := Primrec₂.unpaired'.2 hf
  obtain ⟨c, hc, hc'⟩ := exists_tot_code h1
  refine ⟨c, fun x y => ?_⟩
  unfold U
  rw [dif_pos hc]
  have := hc' (Nat.pair x y)
  apply Part.get_eq_of_mem
  rw [this]
  simp

end Universal

/-! ### The blocks: a code `x` is an element of block `blk x` with coordinates `(cl x, rk x)` -/

section Coordinates

/-- The block of `x`. Block `k` has `2 * k + 7` rows of four elements. -/
def blk (x : ℕ) : ℕ := Nat.sqrt (x / 4 + 9) - 3

/-- The row (second coordinate). -/
def rk (x : ℕ) : ℕ := x / 4 - (blk x * blk x + 6 * blk x)

/-- The least first coordinate in row `b` of block `k`. -/
def lo (k b : ℕ) : ℕ := max 1 (min b (2 * k + 5))

/-- The first coordinate. -/
def cl (x : ℕ) : ℕ := lo (blk x) (rk x) + x % 4

/-- The element of block `k` with coordinates `(a, b)`. -/
def enc (k a b : ℕ) : ℕ := 4 * (k * k + 6 * k + b) + (a - lo k b)

/-- The number of elements in the blocks before `s`. -/
def bz (s : ℕ) : ℕ := 4 * (s * s + 6 * s)

/-- The points of block `k`. -/
def Reg (k a b : ℕ) : Prop := b ≤ 2 * k + 6 ∧ lo k b ≤ a ∧ a ≤ lo k b + 3

theorem Reg_iff (k a b : ℕ) : Reg k a b ↔
    (b = 0 ∧ 1 ≤ a ∧ a ≤ 4) ∨ (1 ≤ b ∧ b ≤ 2 * k + 5 ∧ b ≤ a ∧ a ≤ b + 3) ∨
      (b = 2 * k + 6 ∧ 2 * k + 5 ≤ a ∧ a ≤ 2 * k + 8) := by
  unfold Reg lo
  omega

theorem div_eq (x : ℕ) :
    x / 4 = blk x * blk x + 6 * blk x + rk x ∧ rk x ≤ 2 * blk x + 6 := by
  have h1 := Nat.sqrt_le (x / 4 + 9)
  have h2 := Nat.lt_succ_sqrt (x / 4 + 9)
  have h3 : 3 ≤ Nat.sqrt (x / 4 + 9) := Nat.le_sqrt.2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
  have hb : blk x = k := by unfold blk; omega
  unfold rk
  rw [hb]
  rw [hk] at h1 h2
  have e1 : (3 + k) * (3 + k) = k * k + 6 * k + 9 := by ring
  have e2 : Nat.succ (3 + k) * Nat.succ (3 + k) = k * k + 8 * k + 16 := by
    simp only [Nat.succ_eq_add_one]; ring
  rw [e1] at h1
  rw [e2] at h2
  omega

theorem Reg_self (x : ℕ) : Reg (blk x) (cl x) (rk x) := by
  have h := (div_eq x).2
  unfold Reg cl
  omega

theorem enc_self (x : ℕ) : enc (blk x) (cl x) (rk x) = x := by
  have h := (div_eq x).1
  unfold enc cl
  rw [← h]
  omega

theorem enc_div {k a b : ℕ} (h : Reg k a b) : enc k a b / 4 = k * k + 6 * k + b := by
  unfold Reg at h
  unfold enc
  omega

theorem blk_enc {k a b : ℕ} (h : Reg k a b) : blk (enc k a b) = k := by
  have h1 := enc_div h
  unfold blk
  rw [h1, show k * k + 6 * k + b + 9 = (k + 3) * (k + 3) + b by ring,
    Nat.sqrt_add_eq (k + 3) (by have := h.1; omega)]
  omega

theorem rk_enc {k a b : ℕ} (h : Reg k a b) : rk (enc k a b) = b := by
  unfold rk
  rw [blk_enc h, enc_div h]
  omega

theorem cl_enc {k a b : ℕ} (h : Reg k a b) : cl (enc k a b) = a := by
  unfold cl
  rw [blk_enc h, rk_enc h]
  unfold Reg at h
  unfold enc
  omega

theorem Reg_max {k a b a' b' : ℕ} (h : Reg k a b) (h' : Reg k a' b') :
    Reg k (max a a') (max b b') := by
  rw [Reg_iff] at h h' ⊢
  omega

theorem Reg_min {k a b a' b' : ℕ} (h : Reg k a b) (h' : Reg k a' b') :
    Reg k (min a a') (min b b') := by
  rw [Reg_iff] at h h' ⊢
  omega

theorem coord_inj {x y : ℕ} (h : blk x = blk y) (h1 : cl x = cl y) (h2 : rk x = rk y) : x = y := by
  rw [← enc_self x, ← enc_self y, h, h1, h2]

theorem lt_bz {x s : ℕ} : x < bz s ↔ blk x < s := by
  have h := div_eq x
  unfold bz
  constructor
  · intro hx
    by_contra hs
    have := Nat.mul_self_le_mul_self (not_lt.1 hs)
    omega
  · intro hs
    have h1 := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt hs)
    have h2 : Nat.succ (blk x) * Nat.succ (blk x) = blk x * blk x + 2 * blk x + 1 := by
      simp only [Nat.succ_eq_add_one]; ring
    rw [h2] at h1
    omega

end Coordinates

/-! ### The stages: a stack of blocks with flags, one place for each requirement -/

section Stage

variable (T : ℕ → ℕ → ℕ → ℕ → Bool)

/-- One action. Place `s.unpair.1` of the stack is tested with the witness `s.unpair.2.unpair.1`. If the test
succeeds, its flag is raised and everything above it is dropped. -/
def act (s : ℕ) (S : List (ℕ × Bool)) : List (ℕ × Bool) :=
  Option.elim (S[s.unpair.1]?) S (fun p =>
    cond (!p.2 && T s.unpair.1 p.1 s.unpair.2.unpair.1 s) (S.take s.unpair.1 ++ [(p.1, true)]) S)

/-- The stack at stage `s`. -/
def St : ℕ → List (ℕ × Bool)
  | 0 => []
  | s + 1 => act T (s + 1) (St s ++ [(s, false)])

theorem act_of {s k : ℕ} {S : List (ℕ × Bool)} (h : S[s.unpair.1]? = some (k, false))
    (hT : T s.unpair.1 k s.unpair.2.unpair.1 s = true) :
    act T s S = S.take s.unpair.1 ++ [(k, true)] := by
  unfold act
  rw [h]
  simp [hT]

theorem act_cases (s : ℕ) (S : List (ℕ × Bool)) : act T s S = S ∨
    ∃ k, S[s.unpair.1]? = some (k, false) ∧ T s.unpair.1 k s.unpair.2.unpair.1 s = true ∧
      act T s S = S.take s.unpair.1 ++ [(k, true)] := by
  rcases h : S[s.unpair.1]? with _ | ⟨k, f⟩
  · left; unfold act; rw [h]; rfl
  · cases f
    · cases hT : T s.unpair.1 k s.unpair.2.unpair.1 s
      · left; unfold act; rw [h]; simp [hT]
      · right; exact ⟨k, rfl, hT, act_of T h hT⟩
    · left; unfold act; rw [h]; simp

/-- Strictly increasing blocks. -/
def Srt (S : List (ℕ × Bool)) : Prop := S.Pairwise (fun p q => p.1 < q.1)

theorem Srt.eq {S : List (ℕ × Bool)} (h : Srt S) {p q : ℕ × Bool} (hp : p ∈ S) (hq : q ∈ S)
    (e : p.1 = q.1) : p = q := by
  unfold Srt at h
  induction S with
  | nil => simp at hp
  | cons a S ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · have := h.1 _ hq'; omega
    · have := h.1 _ hp'; omega
    · exact ih h.2 hp' hq'

theorem take_get {S : List (ℕ × Bool)} {i k : ℕ} {f : Bool} (h : S[i]? = some (k, f)) :
    S.take (i + 1) = S.take i ++ [(k, f)] := by
  rw [List.take_add_one, h]; rfl

theorem act_sorted (s : ℕ) {S : List (ℕ × Bool)} (h : Srt S) : Srt (act T s S) := by
  rcases act_cases T s S with e | ⟨k, h1, -, e⟩
  · rw [e]; exact h
  · rw [e]
    have h2 : Srt (S.take (s.unpair.1 + 1)) := List.Pairwise.sublist (List.take_sublist _ _) h
    rw [take_get h1] at h2
    unfold Srt at h2 ⊢
    rw [List.pairwise_append] at h2 ⊢
    refine ⟨h2.1, by simp, fun a ha b hb => ?_⟩
    have := h2.2.2 a ha (k, false) (by simp)
    simp only [List.mem_singleton] at hb
    rw [hb]; exact this

theorem St_sorted (s : ℕ) : Srt (St T s) ∧ ∀ p ∈ St T s, p.1 < s := by
  induction s with
  | zero => exact ⟨List.Pairwise.nil, by simp [St]⟩
  | succ s ih =>
    have h1 : Srt (St T s ++ [(s, false)]) := by
      unfold Srt
      rw [List.pairwise_append]
      refine ⟨ih.1, by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      rw [hb]; exact ih.2 a ha
    have h2 : ∀ p ∈ St T s ++ [(s, false)], p.1 < s + 1 := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · have := ih.2 p hp; omega
      · simp only [List.mem_singleton] at hp; rw [hp]; exact Nat.lt_succ_self s
    refine ⟨act_sorted T _ h1, ?_⟩
    intro p hp
    change p ∈ act T (s + 1) (St T s ++ [(s, false)]) at hp
    rcases act_cases T (s + 1) (St T s ++ [(s, false)]) with e | ⟨k, h3, -, e⟩
    · rw [e] at hp; exact h2 p hp
    · rw [e] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h2 p (List.mem_of_mem_take hp)
      · simp only [List.mem_singleton] at hp
        rw [hp]; exact h2 (k, false) (List.mem_of_getElem? h3)

theorem left_step {k j : ℕ} (hk : k ≠ j) (h : (k, false) ∈ St T (j + 1)) : (k, false) ∈ St T j := by
  change _ ∈ act T (j + 1) (St T j ++ [(j, false)]) at h
  have key : (k, false) ∈ St T j ++ [(j, false)] := by
    rcases act_cases T (j + 1) (St T j ++ [(j, false)]) with e | ⟨k', h3, -, e⟩
    · rw [e] at h; exact h
    · rw [e] at h
      rcases List.mem_append.1 h with h | h
      · exact List.mem_of_mem_take h
      · simp at h
  rcases List.mem_append.1 key with h | h
  · exact h
  · simp at h; exact absurd h hk

theorem left_mono {k j j' : ℕ} (hk : k < j) (hj : j ≤ j') (h : (k, false) ∈ St T j') :
    (k, false) ∈ St T j := by
  induction j', hj using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact ih (left_step T (by omega) h)

theorem cut_step {i m j : ℕ} (h : (i, false) ∈ St T m) (h' : (i, false) ∉ St T (m + 1)) (hj : i < j) :
    (j, false) ∉ St T (m + 1) := by
  intro hj'
  change (i, false) ∉ act T (m + 1) (St T m ++ [(m, false)]) at h'
  change (j, false) ∈ act T (m + 1) (St T m ++ [(m, false)]) at hj'
  have hS : Srt (St T m ++ [(m, false)]) := by
    unfold Srt
    rw [List.pairwise_append]
    refine ⟨(St_sorted T m).1, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    rw [hb]; exact (St_sorted T m).2 a ha
  have hi : (i, false) ∈ St T m ++ [(m, false)] := List.mem_append_left _ h
  rcases act_cases T (m + 1) (St T m ++ [(m, false)]) with e | ⟨k', h3, -, e⟩
  · rw [e] at h'; exact h' hi
  · rw [e] at h' hj'
    have h4 : (i, false) ∉ (St T m ++ [(m, false)]).take (m + 1).unpair.1 :=
      fun h5 => h' (List.mem_append_left _ h5)
    have h6 : (j, false) ∈ (St T m ++ [(m, false)]).take (m + 1).unpair.1 := by
      rcases List.mem_append.1 hj' with h | h
      · exact h
      · simp at h
    unfold Srt at hS
    rw [← List.take_append_drop (m + 1).unpair.1 (St T m ++ [(m, false)])] at hi hS
    have h7 := (List.mem_append.1 hi).resolve_left h4
    have := (List.pairwise_append.1 hS).2.2 _ h6 _ h7
    simp only at this
    omega

theorem cut {i j j' : ℕ} (hij : i < j) (hj : j ≤ j') (h : (i, false) ∈ St T j)
    (h' : (i, false) ∉ St T j') : j < j' → (j, false) ∉ St T j' := by
  induction j', hj using Nat.le_induction with
  | base => exact absurd h h'
  | succ m hm ih =>
    intro _
    by_cases h1 : (i, false) ∈ St T m
    · exact cut_step T h1 h' hij
    · intro h2
      rcases Nat.eq_or_lt_of_le hm with rfl | hm'
      · exact h1 h
      · exact ih h1 hm' (left_step T (by omega) h2)

end Stage

/-! ### Finite injury: every place of the stack becomes constant -/

section Outcome

variable (T : ℕ → ℕ → ℕ → ℕ → Bool)

/-- The change of the places in one step. -/
theorem step_get (s : ℕ) :
    (St T (s + 1) = St T s ++ [(s, false)]) ∨
    ∃ k, (St T s ++ [(s, false)])[(s + 1).unpair.1]? = some (k, false) ∧
      T (s + 1).unpair.1 k (s + 1).unpair.2.unpair.1 (s + 1) = true ∧
      (∀ i < (s + 1).unpair.1, (St T (s + 1))[i]? = (St T s ++ [(s, false)])[i]?) ∧
      (St T (s + 1))[(s + 1).unpair.1]? = some (k, true) ∧
      ∀ i, (s + 1).unpair.1 < i → (St T (s + 1))[i]? = none := by
  rcases act_cases T (s + 1) (St T s ++ [(s, false)]) with e | ⟨k, h1, h2, e⟩
  · left; exact e
  · right
    have e' : St T (s + 1) =
      (St T s ++ [(s, false)]).take (s + 1).unpair.1 ++ [(k, true)] := e
    have hl : (s + 1).unpair.1 < (St T s ++ [(s, false)]).length := by
      by_contra h
      rw [List.getElem?_eq_none (not_lt.1 h)] at h1
      simp at h1
    have hl' : ((St T s ++ [(s, false)]).take (s + 1).unpair.1).length = (s + 1).unpair.1 := by
      rw [List.length_take]; omega
    refine ⟨k, h1, h2, fun i hi => ?_, ?_, fun i hi => ?_⟩
    · rw [e', List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
    · rw [e', List.getElem?_append_right (by omega), hl']
      simp
    · rw [e']
      apply List.getElem?_eq_none
      rw [List.length_append, hl', List.length_singleton]
      omega

theorem get_push {s i : ℕ} {p : ℕ × Bool} (h : (St T s)[i]? = some p) :
    (St T s ++ [(s, false)])[i]? = some p := by
  have hl : i < (St T s).length := by
    by_contra h'
    rw [List.getElem?_eq_none (not_lt.1 h')] at h
    simp at h
  rw [List.getElem?_append_left hl]; exact h

theorem stab (i : ℕ) : ∃ s0, ∀ j < i, ∃ p, ∀ s ≥ s0, (St T s)[j]? = some p := by
  induction i with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    obtain ⟨s0, h0⟩ := ih
    -- no later action at a smaller place
    have hq : ∀ s ≥ s0, St T (s + 1) ≠ St T s ++ [(s, false)] → i ≤ (s + 1).unpair.1 := by
      intro s hs hne
      by_contra hlt
      obtain ⟨p, hp⟩ := h0 _ (not_le.1 hlt)
      rcases step_get T s with e | ⟨k, h1, -, -, h4, -⟩
      · exact hne e
      · rw [get_push T (hp s hs)] at h1
        rw [hp (s + 1) (by omega)] at h4
        rw [h1] at h4
        simp at h4
    have hlen : ∀ s ≥ s0, i < (St T s ++ [(s, false)]).length := by
      intro s hs
      rw [List.length_append, List.length_singleton]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · omega
      · obtain ⟨p, hp⟩ := h0 (i - 1) (by omega)
        have := hp s hs
        by_contra h'
        rw [List.getElem?_eq_none (by omega)] at this
        simp at this
    -- the place is present from `s0 + 1` on
    have hex : ∃ p, (St T (s0 + 1))[i]? = some p := by
      have hS : ∃ p, (St T s0 ++ [(s0, false)])[i]? = some p :=
        ⟨_, List.getElem?_eq_getElem (hlen s0 le_rfl)⟩
      rcases step_get T s0 with e | ⟨k, h1, -, h3, h4, -⟩
      · rw [e]; exact hS
      · rcases Nat.lt_or_ge i (s0 + 1).unpair.1 with hi | hi
        · rw [h3 i hi]; exact hS
        · by_cases e : St T (s0 + 1) = St T s0 ++ [(s0, false)]
          · rw [e]; exact hS
          · have := hq s0 le_rfl e
            rw [le_antisymm this hi]; exact ⟨_, h4⟩
    -- one step later
    have hst : ∀ s ≥ s0, ∀ k f, (St T s)[i]? = some (k, f) →
        (St T (s + 1))[i]? = some (k, f) ∨ (f = false ∧ (St T (s + 1))[i]? = some (k, true)) := by
      intro s hs k f h
      by_cases e : St T (s + 1) = St T s ++ [(s, false)]
      · left; rw [e]; exact get_push T h
      · have h5 := hq s hs e
        rcases step_get T s with e' | ⟨k', h1, -, h3, h4, -⟩
        · exact absurd e' e
        · rcases Nat.eq_or_lt_of_le h5 with h6 | h6
          · right
            rw [← h6, get_push T h] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rw [← h6] at h4
            exact ⟨h1.2, by rw [h4, h1.1]⟩
          · left; rw [h3 i h6]; exact get_push T h
    have htrue : ∀ s1 ≥ s0, ∀ k, (St T s1)[i]? = some (k, true) →
        ∀ s ≥ s1, (St T s)[i]? = some (k, true) := by
      intro s1 hs1 k hk s hs
      induction s, hs using Nat.le_induction with
      | base => exact hk
      | succ s hs ih =>
        rcases hst s (by omega) k true ih with h | h
        · exact h
        · exact h.2
    have hmain : ∃ s1 ≥ s0, ∃ p, ∀ s ≥ s1, (St T s)[i]? = some p := by
      obtain ⟨⟨k, f⟩, hp⟩ := hex
      by_cases h : ∃ s1 ≥ s0 + 1, (St T s1)[i]? = some (k, true)
      · obtain ⟨s1, hs1, h1⟩ := h
        exact ⟨s1, by omega, (k, true), htrue s1 (by omega) k h1⟩
      · refine ⟨s0 + 1, by omega, (k, f), fun s hs => ?_⟩
        induction s, hs using Nat.le_induction with
        | base => exact hp
        | succ s hs ih =>
          rcases hst s (by omega) k f ih with h' | h'
          · exact h'
          · exact absurd ⟨s + 1, by omega, h'.2⟩ h
    obtain ⟨s1, hs1, p, hp⟩ := hmain
    refine ⟨s1, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i with hj' | hj'
    · obtain ⟨p', hp'⟩ := h0 j hj'
      exact ⟨p', fun s hs => hp' s (by omega)⟩
    · have : j = i := by omega
      rw [this]; exact ⟨p, hp⟩

/-- A raised flag was raised at some stage. -/
theorem flag_origin (j : ℕ) : ∀ i k, (St T j)[i]? = some (k, true) →
    ∃ s w, k < s ∧ T i k w s = true ∧ (k, true) ∈ St T s := by
  induction j with
  | zero => intro i k h; simp [St] at h
  | succ j ih =>
    intro i k h
    have hold : (St T j ++ [(j, false)])[i]? = some (k, true) → (St T j)[i]? = some (k, true) := by
      intro h'
      rcases Nat.lt_or_ge i (St T j).length with hl | hl
      · rwa [List.getElem?_append_left hl] at h'
      · have := List.mem_of_getElem? h'
        rw [List.getElem?_append_right hl] at h'
        have := List.mem_of_getElem? h'
        simp at this
    rcases step_get T j with e | ⟨k', h1, h2, h3, h4, h5⟩
    · rw [e] at h; exact ih i k (hold h)
    · rcases Nat.lt_trichotomy i (j + 1).unpair.1 with hi | hi | hi
      · rw [h3 i hi] at h; exact ih i k (hold h)
      · have hm := List.mem_of_getElem? h
        rw [hi, h4] at h
        simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
        refine ⟨j + 1, (j + 1).unpair.2.unpair.1, (St_sorted T (j + 1)).2 _ hm, ?_, hm⟩
        rw [hi, ← h]; exact h2
      · rw [h5 i hi] at h; simp at h

/-- The result of the construction for requirement `i`. Either its block `k` saw a successful test at a stage
`s` and all blocks from `s` on are placed to the right of `k`, or all later blocks are placed to the left of `k` and
each witness failed the test at some stage after `k`. -/
theorem outcome (i : ℕ) : ∃ k, (∃ s w, k < s ∧ T i k w s = true ∧ ∀ j ≥ s, (k, false) ∉ St T j) ∨
    ((∀ j > k, (k, false) ∈ St T j) ∧ ∀ w, ∃ s > k, T i k w s = false) := by
  obtain ⟨s1, h⟩ := stab T (i + 1)
  obtain ⟨⟨k, f⟩, hp⟩ := h i (Nat.lt_succ_self i)
  refine ⟨k, ?_⟩
  cases f with
  | true =>
    left
    obtain ⟨s, w, h1, h2, h3⟩ := flag_origin T s1 i k (hp s1 le_rfl)
    refine ⟨s, w, h1, h2, fun j hj hm => ?_⟩
    have := (St_sorted T s).1.eq h3 (left_mono T h1 hj hm) rfl
    simp at this
  | false =>
    right
    constructor
    · intro j hj
      exact left_mono T hj (le_max_left j s1) (List.mem_of_getElem? (hp _ (le_max_right j s1)))
    · intro w
      have hge : s1 + k + 1 ≤ Nat.pair i (Nat.pair w (s1 + k + 1)) :=
        (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
      refine ⟨Nat.pair i (Nat.pair w (s1 + k + 1)), by omega, ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, Nat.pair i (Nat.pair w (s1 + k + 1)) = t + 1 :=
        Nat.exists_eq_add_of_le' (by omega)
      by_contra hT
      rw [Bool.not_eq_false] at hT
      have hi : (t + 1).unpair.1 = i := by rw [← ht]; simp
      have hw : (t + 1).unpair.2.unpair.1 = w := by rw [← ht]; simp
      have h1 := get_push T (hp t (by omega))
      have h2 := act_of T (s := t + 1) (k := k) (S := St T t ++ [(t, false)]) (by rw [hi]; exact h1)
        (by rw [hi, hw, ← ht]; exact hT)
      have h3 := hp (t + 1) (by omega)
      change (act T (t + 1) (St T t ++ [(t, false)]))[i]? = _ at h3
      have hl : i < (St T t ++ [(t, false)]).length := by
        by_contra h'
        rw [List.getElem?_eq_none (not_lt.1 h')] at h1
        simp at h1
      have hl' : ((St T t ++ [(t, false)]).take i).length = i := by
        rw [List.length_take]; omega
      rw [h2, hi, List.getElem?_append_right (by omega), hl'] at h3
      simp at h3

end Outcome

/-! ### The order of the blocks and the lattice -/

section Lattice

variable (T : ℕ → ℕ → ℕ → ℕ → Bool)

/-- Block `i` is to the left of block `j`. The later one of the two blocks was placed to the left of the earlier one
if and only if the earlier one was on the stack with its flag down. -/
def blt (i j : ℕ) : Prop :=
  (i < j ∧ (i, false) ∉ St T j) ∨ (j < i ∧ (j, false) ∈ St T i)

noncomputable instance : DecidableRel (blt T) := Classical.decRel _

theorem blt_irrefl (i : ℕ) : ¬ blt T i i := by
  unfold blt; omega

theorem blt_tri (i j : ℕ) : blt T i j ∨ i = j ∨ blt T j i := by
  unfold blt
  rcases Nat.lt_trichotomy i j with h | h | h
  · by_cases h' : (i, false) ∈ St T j
    · right; right; right; exact ⟨h, h'⟩
    · left; left; exact ⟨h, h'⟩
  · right; left; exact h
  · by_cases h' : (j, false) ∈ St T i
    · left; right; exact ⟨h, h'⟩
    · right; right; left; exact ⟨h, h'⟩

theorem blt_trans {i j k : ℕ} (h1 : blt T i j) (h2 : blt T j k) : blt T i k := by
  unfold blt at h1 h2 ⊢
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
  · left
    exact ⟨by omega, fun h => b (left_mono T a (by omega) h)⟩
  · rcases Nat.lt_trichotomy i k with h | h | h
    · left
      refine ⟨h, fun h' => ?_⟩
      exact cut T h (by omega) h' b c d
    · subst h; exact absurd d b
    · right
      exact ⟨h, left_mono T h (by omega) d⟩
  · rcases Nat.lt_trichotomy i k with h | h | h
    · left
      exact ⟨h, cut T a (by omega) b d h⟩
    · subst h; exact absurd b d
    · right
      exact absurd (left_mono T c (by omega) b) d
  · right
    refine ⟨by omega, ?_⟩
    by_contra h
    exact cut T c (by omega) d h a b

/-- The natural numbers, ordered as blocks. -/
def BT (_ : ℕ → ℕ → ℕ → ℕ → Bool) : Type := ℕ

/-- The order of the blocks, on the type of blocks. -/
def bltB (i j : BT T) : Prop := blt T i j

theorem bltB_sto : IsStrictTotalOrder (BT T) (bltB T) :=
  { trichotomous := fun i j h1 h2 => ((blt_tri T i j).resolve_left h1).resolve_right h2
    irrefl := blt_irrefl T
    trans := fun _ _ _ => blt_trans T }

/-- The blocks are linearly ordered. -/
noncomputable abbrev blockOrder : LinearOrder (BT T) :=
  @linearOrderOfSTO (BT T) (bltB T) (bltB_sto T) (Classical.decRel _)

noncomputable instance : LinearOrder (BT T) := blockOrder T

theorem BT_lt (i j : BT T) : i < j ↔ blt T i j := Iff.rfl

/-- The join. -/
noncomputable def lsup (x y : ℕ) : ℕ :=
  if blk x = blk y then enc (blk x) (max (cl x) (cl y)) (max (rk x) (rk y))
  else if blt T (blk x) (blk y) then y else x

/-- The meet. -/
noncomputable def linf (x y : ℕ) : ℕ :=
  if blk x = blk y then enc (blk x) (min (cl x) (cl y)) (min (rk x) (rk y))
  else if blt T (blk x) (blk y) then x else y

/-- The carrier. -/
def Car (_ : ℕ → ℕ → ℕ → ℕ → Bool) : Type := ℕ

/-- The block of `x`, as an element of the linear order of the blocks. -/
def bB (x : ℕ) : BT T := blk x

/-- The embedding in a product of two linear orders. -/
def emb (x : ℕ) : (Lex (BT T × ℕ)) × (Lex (BT T × ℕ)) :=
  (toLex (bB T x, cl x), toLex (bB T x, rk x))

theorem max_lex (i j : BT T) (a b : ℕ) :
    max (toLex (i, a)) (toLex (j, b)) =
      if i = j then toLex (i, max a b) else if i < j then toLex (j, b) else toLex (i, a) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.ne, if_pos h]
    exact max_eq_right (Prod.Lex.toLex_le_toLex.2 (Or.inl h))
  · subst h
    rw [if_pos rfl]
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact max_eq_right (Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩))
    · rw [max_eq_left h]
      exact max_eq_left (Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩))
  · rw [if_neg h.ne', if_neg h.not_gt]
    exact max_eq_left (Prod.Lex.toLex_le_toLex.2 (Or.inl h))

theorem min_lex (i j : BT T) (a b : ℕ) :
    min (toLex (i, a)) (toLex (j, b)) =
      if i = j then toLex (i, min a b) else if i < j then toLex (i, a) else toLex (j, b) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.ne, if_pos h]
    exact min_eq_left (Prod.Lex.toLex_le_toLex.2 (Or.inl h))
  · subst h
    rw [if_pos rfl]
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact min_eq_left (Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩))
    · rw [min_eq_right h]
      exact min_eq_right (Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩))
  · rw [if_neg h.ne', if_neg h.not_gt]
    exact min_eq_right (Prod.Lex.toLex_le_toLex.2 (Or.inl h))

theorem emb_inj : Function.Injective (emb T) := by
  intro x y h
  have h1 := congrArg (fun p => ofLex p.1) h
  have h2 := congrArg (fun p => ofLex p.2) h
  simp only [emb, ofLex_toLex] at h1 h2
  exact coord_inj (congrArg Prod.fst h1) (congrArg Prod.snd h1) (congrArg Prod.snd h2)

theorem emb_sup (x y : ℕ) : emb T (lsup T x y) = max (emb T x) (emb T y) := by
  have e : max (emb T x) (emb T y) =
    (max (toLex (bB T x, cl x)) (toLex (bB T y, cl y)),
      max (toLex (bB T x, rk x)) (toLex (bB T y, rk y))) := rfl
  rw [e, max_lex, max_lex]
  unfold lsup
  by_cases h : blk x = blk y
  · have hr := Reg_max (Reg_self x) (h ▸ Reg_self y)
    have hB : bB T x = bB T y := h
    rw [if_pos h, if_pos hB, if_pos hB]
    unfold emb bB
    rw [blk_enc hr, cl_enc hr, rk_enc hr]
  · have hB : ¬ bB T x = bB T y := h
    rw [if_neg h, if_neg hB, if_neg hB]
    by_cases h' : blt T (blk x) (blk y)
    · have hL : bB T x < bB T y := h'
      rw [if_pos h', if_pos hL, if_pos hL]; rfl
    · have hL : ¬ bB T x < bB T y := h'
      rw [if_neg h', if_neg hL, if_neg hL]; rfl

theorem emb_inf (x y : ℕ) : emb T (linf T x y) = min (emb T x) (emb T y) := by
  have e : min (emb T x) (emb T y) =
    (min (toLex (bB T x, cl x)) (toLex (bB T y, cl y)),
      min (toLex (bB T x, rk x)) (toLex (bB T y, rk y))) := rfl
  rw [e, min_lex, min_lex]
  unfold linf
  by_cases h : blk x = blk y
  · have hr := Reg_min (Reg_self x) (h ▸ Reg_self y)
    have hB : bB T x = bB T y := h
    rw [if_pos h, if_pos hB, if_pos hB]
    unfold emb bB
    rw [blk_enc hr, cl_enc hr, rk_enc hr]
  · have hB : ¬ bB T x = bB T y := h
    rw [if_neg h, if_neg hB, if_neg hB]
    by_cases h' : blt T (blk x) (blk y)
    · have hL : bB T x < bB T y := h'
      rw [if_pos h', if_pos hL, if_pos hL]; rfl
    · have hL : ¬ bB T x < bB T y := h'
      rw [if_neg h', if_neg hL, if_neg hL]; rfl

/-- The distributive lattice. -/
noncomputable abbrev Lat : DistribLattice ℕ :=
  letI : Max (Car T) := ⟨lsup T⟩
  letI : Min (Car T) := ⟨linf T⟩
  letI : LE (Car T) := ⟨fun x y => emb T x ≤ emb T y⟩
  letI : LT (Car T) := ⟨fun x y => emb T x < emb T y⟩
  (Function.Injective.distribLattice (α := Car T) (emb T) (emb_inj T) Iff.rfl Iff.rfl (emb_sup T) (emb_inf T) :
    DistribLattice (Car T))

theorem Lat_sup (x y : ℕ) : (Lat T).sup x y = lsup T x y := rfl

theorem Lat_inf (x y : ℕ) : (Lat T).inf x y = linf T x y := rfl

/-- The order of the lattice. -/
def lle (x y : ℕ) : Prop :=
  (blk x = blk y ∧ cl x ≤ cl y ∧ rk x ≤ rk y) ∨ blt T (blk x) (blk y)

theorem lsup_eq_iff (x y : ℕ) : lsup T x y = y ↔ lle T x y := by
  unfold lsup lle
  by_cases h : blk x = blk y
  · have hr := Reg_max (Reg_self x) (h ▸ Reg_self y)
    rw [if_pos h]
    constructor
    · intro e
      left
      have h1 := cl_enc hr
      have h2 := rk_enc hr
      rw [e] at h1 h2
      omega
    · rintro (⟨-, h1, h2⟩ | h1)
      · rw [max_eq_right h1, max_eq_right h2, h]; exact enc_self y
      · rw [h] at h1; exact absurd h1 (blt_irrefl T _)
  · rw [if_neg h]
    by_cases h' : blt T (blk x) (blk y)
    · rw [if_pos h']; simp [h']
    · rw [if_neg h']
      constructor
      · intro e; rw [e] at h; exact absurd rfl h
      · rintro (⟨h1, -⟩ | h1)
        · exact absurd h1 h
        · exact absurd h1 h'

end Lattice

/-! ### Only block `k` contains a copy of block `k` -/

section Unique

/-- Three pairwise incomparable points of a block are at the lower or at the upper end. -/
theorem tri {j a b a' b' a'' b'' : ℕ} (h : Reg j a b) (h' : Reg j a' b') (h'' : Reg j a'' b'')
    (i1 : (a < a' ∧ b' < b) ∨ (a' < a ∧ b < b')) (i2 : (a < a'' ∧ b'' < b) ∨ (a'' < a ∧ b < b''))
    (i3 : (a' < a'' ∧ b'' < b') ∨ (a'' < a' ∧ b' < b'')) :
    (a + b = 4 ∧ a' + b' = 4 ∧ a'' + b'' = 4) ∨
      (a + b = 4 * j + 11 ∧ a' + b' = 4 * j + 11 ∧ a'' + b'' = 4 * j + 11) := by
  rw [Reg_iff] at h h' h''
  rcases i1 with i1 | i1 <;> rcases i2 with i2 | i2 <;> rcases i3 with i3 | i3 <;> omega

/-- The sum of the coordinates changes by at most one between incomparable points, away from the ends. -/
theorem lip {j a b a' b' : ℕ} (h : Reg j a b) (h' : Reg j a' b')
    (i1 : (a < a' ∧ b' < b) ∨ (a' < a ∧ b < b')) :
    min (a + b) (4 * j + 10) ≤ max (a' + b') 5 + 1 := by
  rw [Reg_iff] at h h'
  rcases i1 with i1 | i1 <;> omega

variable (T : ℕ → ℕ → ℕ → ℕ → Bool)

theorem uniq {k : ℕ} {g : ℕ → ℕ}
    (hg : ∀ x y, blk x = k → blk y = k → (lle T (g x) (g y) ↔ cl x ≤ cl y ∧ rk x ≤ rk y)) :
    blk (g (enc k 4 0)) = k := by
  -- incomparable points stay incomparable, in one block
  have inc : ∀ a b a' b', Reg k a b → Reg k a' b' → a' < a → b < b' →
      blk (g (enc k a b)) = blk (g (enc k a' b')) ∧
      ((cl (g (enc k a b)) < cl (g (enc k a' b')) ∧ rk (g (enc k a' b')) < rk (g (enc k a b))) ∨
       (cl (g (enc k a' b')) < cl (g (enc k a b)) ∧ rk (g (enc k a b)) < rk (g (enc k a' b')))) := by
    intro a b a' b' h h' ha hb
    have h1 := hg (enc k a b) (enc k a' b') (blk_enc h) (blk_enc h')
    have h2 := hg (enc k a' b') (enc k a b) (blk_enc h') (blk_enc h)
    rw [cl_enc h, cl_enc h', rk_enc h, rk_enc h'] at h1 h2
    have h3 : ¬ lle T (g (enc k a b)) (g (enc k a' b')) := fun h3 => by have := h1.1 h3; omega
    have h4 : ¬ lle T (g (enc k a' b')) (g (enc k a b)) := fun h4 => by have := h2.1 h4; omega
    unfold lle at h3 h4
    have e : blk (g (enc k a b)) = blk (g (enc k a' b')) := by
      rcases blt_tri T (blk (g (enc k a b))) (blk (g (enc k a' b'))) with h | h | h
      · exact absurd (Or.inr h) h3
      · exact h
      · exact absurd (Or.inr h) h4
    refine ⟨e, ?_⟩
    have h5 : ¬ (cl (g (enc k a b)) ≤ cl (g (enc k a' b')) ∧
      rk (g (enc k a b)) ≤ rk (g (enc k a' b'))) := fun h => h3 (Or.inl ⟨e, h⟩)
    have h6 : ¬ (cl (g (enc k a' b')) ≤ cl (g (enc k a b)) ∧
      rk (g (enc k a' b')) ≤ rk (g (enc k a b))) := fun h => h4 (Or.inl ⟨e.symm, h⟩)
    clear h1 h2 h3 h4 hg
    omega
  -- the sum of the coordinates is strictly increasing in a block
  have mono : ∀ a b a' b', Reg k a b → Reg k a' b' → a ≤ a' → b ≤ b' → a + b < a' + b' →
      blk (g (enc k a b)) = blk (g (enc k a' b')) →
      cl (g (enc k a b)) + rk (g (enc k a b)) < cl (g (enc k a' b')) + rk (g (enc k a' b')) := by
    intro a b a' b' h h' ha hb hab e
    have h1 := hg (enc k a b) (enc k a' b') (blk_enc h) (blk_enc h')
    have h2 := hg (enc k a' b') (enc k a b) (blk_enc h') (blk_enc h)
    rw [cl_enc h, cl_enc h', rk_enc h, rk_enc h'] at h1 h2
    have h3 := h1.2 ⟨ha, hb⟩
    have h4 : ¬ lle T (g (enc k a' b')) (g (enc k a b)) := fun h4 => by have := h2.1 h4; omega
    unfold lle at h3 h4
    have h5 := h3.resolve_right (by rw [e]; exact blt_irrefl T _)
    have h6 : ¬ (cl (g (enc k a' b')) ≤ cl (g (enc k a b)) ∧
      rk (g (enc k a' b')) ≤ rk (g (enc k a b))) := fun h => h4 (Or.inl ⟨e.symm, h⟩)
    clear h1 h2 h3 h4 inc hg
    omega
  have reg : ∀ x, Reg (blk (g x)) (cl (g x)) (rk (g x)) := fun x => Reg_self _
  have r00 : Reg k 4 0 := by rw [Reg_iff]; omega
  have r01 : Reg k 3 1 := by rw [Reg_iff]; omega
  have r02 : Reg k 2 2 := by rw [Reg_iff]; omega
  have rr : ∀ i ≤ 2 * k + 3, Reg k (i + 4) (i + 1) := fun i hi => by rw [Reg_iff]; omega
  have rq : ∀ i ≤ 2 * k + 3, Reg k (i + 2) (i + 2) := fun i hi => by rw [Reg_iff]; omega
  have rs : ∀ i ≤ 2 * k + 2, Reg k (i + 4) (i + 2) := fun i hi => by rw [Reg_iff]; omega
  have r11 : Reg k (2 * k + 6) (2 * k + 5) := by rw [Reg_iff]; omega
  have r12 : Reg k (2 * k + 5) (2 * k + 6) := by rw [Reg_iff]; omega
  generalize hJ : blk (g (enc k 4 0)) = J
  -- everything needed is in block `J`
  have blks : ∀ i ≤ 2 * k + 3, blk (g (enc k (i + 4) (i + 1))) = J ∧
      blk (g (enc k (i + 2) (i + 2))) = J := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 := (inc 4 0 2 2 r00 r02 (by omega) (by omega)).1
      have h2 := (inc 4 1 2 2 (rr 0 (by omega)) r02 (by omega) (by omega)).1
      exact ⟨by rw [← hJ, h1]; exact h2, by rw [← hJ, h1]⟩
    | succ i ih =>
      intro hi
      have h0 := (ih (by omega)).1
      have h1 := (inc (i + 4) (i + 1) (i + 1 + 2) (i + 1 + 2) (rr i (by omega)) (rq (i + 1) hi)
        (by omega) (by omega)).1
      have h2 := (inc (i + 1 + 4) (i + 1 + 1) (i + 1 + 2) (i + 1 + 2) (rr (i + 1) hi) (rq (i + 1) hi)
        (by omega) (by omega)).1
      exact ⟨by rw [h2, ← h1, h0], by rw [← h1, h0]⟩
  -- the two triangles
  have t1 := inc 4 0 3 1 r00 r01 (by omega) (by omega)
  have t2 := inc 4 0 2 2 r00 r02 (by omega) (by omega)
  have t3 := inc 3 1 2 2 r01 r02 (by omega) (by omega)
  have rl := rr (2 * k + 3) le_rfl
  have u1 := inc (2 * k + 3 + 4) (2 * k + 3 + 1) (2 * k + 6) (2 * k + 5) rl r11 (by omega) (by omega)
  have u2 := inc (2 * k + 3 + 4) (2 * k + 3 + 1) (2 * k + 5) (2 * k + 6) rl r12 (by omega) (by omega)
  have u3 := inc (2 * k + 6) (2 * k + 5) (2 * k + 5) (2 * k + 6) r11 r12 (by omega) (by omega)
  have bl := (blks (2 * k + 3) le_rfl).1
  have T0 := tri (j := J) (hJ ▸ reg (enc k 4 0)) ((t1.1.symm.trans hJ) ▸ reg (enc k 3 1))
    ((t2.1.symm.trans hJ) ▸ reg (enc k 2 2)) t1.2 t2.2 t3.2
  have T1 := tri (j := J) (bl ▸ reg (enc k (2 * k + 3 + 4) (2 * k + 3 + 1)))
    ((u1.1.symm.trans bl) ▸ reg (enc k (2 * k + 6) (2 * k + 5)))
    ((u2.1.symm.trans bl) ▸ reg (enc k (2 * k + 5) (2 * k + 6))) u1.2 u2.2 u3.2
  have m0 := mono 4 0 (2 * k + 3 + 4) (2 * k + 3 + 1) r00 rl (by omega) (by omega) (by omega)
    (hJ.trans bl.symm)
  -- a long chain between the triangles
  have chain : ∀ i ≤ 2 * k + 3,
      5 + 2 * i ≤ cl (g (enc k (i + 4) (i + 1))) + rk (g (enc k (i + 4) (i + 1))) := by
    intro i
    induction i with
    | zero =>
      intro _
      have := mono 4 0 4 1 r00 (rr 0 (by omega)) (by omega) (by omega) (by omega)
        (hJ.trans (blks 0 (by omega)).1.symm)
      simp only [Nat.zero_add]
      omega
    | succ i ih =>
      intro hi
      have h0 := ih (by omega)
      have b1 := (blks i (by omega)).1
      have b2 := (blks (i + 1) hi).1
      have b3 := (blks (i + 1) hi).2
      have b4 := (inc (i + 4) (i + 2) (i + 1 + 2) (i + 1 + 2) (rs i (by omega)) (rq (i + 1) hi)
        (by omega) (by omega)).1.trans b3
      have h1 := mono (i + 4) (i + 1) (i + 4) (i + 2) (rr i (by omega)) (rs i (by omega))
        (by omega) (by omega) (by omega) (b1.trans b4.symm)
      have h2 := mono (i + 4) (i + 2) (i + 1 + 4) (i + 1 + 1) (rs i (by omega)) (rr (i + 1) hi)
        (by omega) (by omega) (by omega) (b4.trans b2.symm)
      omega
  have c1 := chain (2 * k + 3) le_rfl
  -- a short path between the triangles
  have path : ∀ i ≤ 2 * k + 1,
      min (cl (g (enc k (i + 1 + 4) (i + 1 + 1))) + rk (g (enc k (i + 1 + 4) (i + 1 + 1))))
        (4 * J + 10) ≤ 7 + 2 * i := by
    intro i
    induction i with
    | zero =>
      intro _
      have a1 := inc 4 0 (0 + 1 + 2) (0 + 1 + 2) r00 (rq (0 + 1) (by omega)) (by omega) (by omega)
      have a2 := inc (0 + 1 + 4) (0 + 1 + 1) (0 + 1 + 2) (0 + 1 + 2) (rr (0 + 1) (by omega))
        (rq (0 + 1) (by omega)) (by omega) (by omega)
      have b1 := (blks (0 + 1) (by omega)).1
      have b2 := (blks (0 + 1) (by omega)).2
      have l1 := lip (j := J) (b2 ▸ reg (enc k (0 + 1 + 2) (0 + 1 + 2))) (hJ ▸ reg (enc k 4 0))
        (by omega)
      have l2 := lip (j := J) (b1 ▸ reg (enc k (0 + 1 + 4) (0 + 1 + 1)))
        (b2 ▸ reg (enc k (0 + 1 + 2) (0 + 1 + 2))) (by omega)
      omega
    | succ i ih =>
      intro hi
      have h0 := ih (by omega)
      have a1 := inc (i + 1 + 4) (i + 1 + 1) (i + 1 + 1 + 2) (i + 1 + 1 + 2) (rr (i + 1) (by omega))
        (rq (i + 1 + 1) (by omega)) (by omega) (by omega)
      have a2 := inc (i + 1 + 1 + 4) (i + 1 + 1 + 1) (i + 1 + 1 + 2) (i + 1 + 1 + 2)
        (rr (i + 1 + 1) (by omega)) (rq (i + 1 + 1) (by omega)) (by omega) (by omega)
      have b0 := (blks (i + 1) (by omega)).1
      have b1 := (blks (i + 1 + 1) (by omega)).1
      have b2 := (blks (i + 1 + 1) (by omega)).2
      have l1 := lip (j := J) (b2 ▸ reg (enc k (i + 1 + 1 + 2) (i + 1 + 1 + 2)))
        (b0 ▸ reg (enc k (i + 1 + 4) (i + 1 + 1))) (by omega)
      have l2 := lip (j := J) (b1 ▸ reg (enc k (i + 1 + 1 + 4) (i + 1 + 1 + 1)))
        (b2 ▸ reg (enc k (i + 1 + 1 + 2) (i + 1 + 1 + 2))) (by omega)
      omega
  have p1 := path (2 * k + 1) le_rfl
  have b0 := (blks (2 * k + 1 + 1) (by omega)).1
  have v1 := inc (2 * k + 1 + 1 + 4) (2 * k + 1 + 1 + 1) (2 * k + 5) (2 * k + 6)
    (rr (2 * k + 1 + 1) (by omega)) r12 (by omega) (by omega)
  have l1 := lip (j := J) ((u2.1.symm.trans bl) ▸ reg (enc k (2 * k + 5) (2 * k + 6)))
    (b0 ▸ reg (enc k (2 * k + 1 + 1 + 4) (2 * k + 1 + 1 + 1))) (by omega)
  omega

end Unique

/-! ### Computability -/

section Comp

open Nat.Partrec (Code)

/-- Bounded universal quantifier. -/
def ballB (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun x acc => acc && p x) n

/-- Bounded counting. -/
def cntB (n : ℕ) (p : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun x acc => acc + cond (p x) 1 0) n

theorem ballB_iff (n : ℕ) (p : ℕ → Bool) : ballB n p = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [ballB]
  | succ n ih =>
    have h : ballB (n + 1) p = (ballB n p && p n) := rfl
    rw [h, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

theorem cntB_eq (n : ℕ) (p : ℕ → Bool) :
    cntB n p = ((Finset.range n).filter (fun x => p x = true)).card := by
  induction n with
  | zero => simp [cntB]
  | succ n ih =>
    have h : cntB (n + 1) p = cntB n p + cond (p n) 1 0 := rfl
    rw [h, ih, Finset.range_add_one, Finset.filter_insert]
    cases hp : p n <;> simp

section
variable {α : Type*} [Primcodable α]

theorem app3 {σ : Type*} [Primcodable σ] {F : ℕ → ℕ → ℕ → σ} {a b c : α → ℕ}
    (hF : Computable fun p : ℕ × ℕ × ℕ => F p.1 p.2.1 p.2.2)
    (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => F (a x) (b x) (c x) := by
  have hg : Computable (fun x => (a x, b x, c x)) := ha.pair (hb.pair hc)
  exact Computable.comp (f := fun p : ℕ × ℕ × ℕ => F p.1 p.2.1 p.2.2)
    (g := fun x => (a x, b x, c x)) hF hg

theorem app4 {σ : Type*} [Primcodable σ] {F : ℕ → ℕ → ℕ → ℕ → σ} {a b c d : α → ℕ}
    (hF : Computable fun p : ℕ × ℕ × ℕ × ℕ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (ha : Computable a) (hb : Computable b) (hc : Computable c) (hd : Computable d) :
    Computable fun x => F (a x) (b x) (c x) (d x) := by
  have hg : Computable (fun x => (a x, b x, c x, d x)) := ha.pair (hb.pair (hc.pair hd))
  exact Computable.comp (f := fun p : ℕ × ℕ × ℕ × ℕ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (g := fun x => (a x, b x, c x, d x)) hF hg

theorem ballB_comp {f : α → ℕ} {p : α → ℕ → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => ballB (f a) (p a) :=
  Computable.nat_rec (h := fun a q => q.2 && p a q.1) hf (Computable.const true)
    ((Primrec₂.to_comp Primrec.and).comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd)))

theorem cntB_comp {f : α → ℕ} {p : α → ℕ → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => cntB (f a) (p a) :=
  Computable.nat_rec (h := fun a q => q.2 + cond (p a q.1) 1 0) hf (Computable.const 0)
    ((Primrec₂.to_comp Primrec.nat_add).comp (Computable.snd.comp Computable.snd)
      (Computable.cond (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.const 1) (Computable.const 0)))

end

theorem bz_prim : Primrec bz :=
  Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp Primrec.id Primrec.id) (Primrec.nat_mul.comp (Primrec.const 6) Primrec.id))

theorem blk_prim : Primrec blk :=
  Primrec.nat_sub.comp (Primrec.nat_sqrt.comp (Primrec.nat_add.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 4)) (Primrec.const 9))) (Primrec.const 3)

theorem rk_prim : Primrec rk :=
  Primrec.nat_sub.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 4))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp blk_prim blk_prim)
      (Primrec.nat_mul.comp (Primrec.const 6) blk_prim))

theorem lo_prim : Primrec₂ lo :=
  Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_min.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 5)))

theorem cl_prim : Primrec cl :=
  Primrec.nat_add.comp (lo_prim.comp blk_prim rk_prim)
    (Primrec.nat_mod.comp Primrec.id (Primrec.const 4))

theorem enc_prim : Primrec (fun p : ℕ × ℕ × ℕ => enc p.1 p.2.1 p.2.2) := by
  have hb : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have ha : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 6) Primrec.fst)) hb))
    (Primrec.nat_sub.comp ha (lo_prim.comp Primrec.fst hb))

variable {T : ℕ → ℕ → ℕ → ℕ → Bool}

theorem act_comp (hT : Computable fun p : ℕ × ℕ × ℕ × ℕ => T p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable₂ (act T) := by
  have hi : Computable (fun q : ℕ × List (ℕ × Bool) => q.1.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.fst)
  have hw : Computable (fun q : ℕ × List (ℕ × Bool) => q.1.unpair.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
      (Computable.unpair.comp Computable.fst)))
  have ho : Computable (fun q : ℕ × List (ℕ × Bool) => q.2[q.1.unpair.1]?) :=
    Computable.list_getElem?.comp Computable.snd hi
  have hg : Computable₂ (fun (q : ℕ × List (ℕ × Bool)) (p : ℕ × Bool) =>
      cond (!p.2 && T q.1.unpair.1 p.1 q.1.unpair.2.unpair.1 q.1)
        (q.2.take q.1.unpair.1 ++ [(p.1, true)]) q.2) := by
    have h1 : Computable (fun r : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) => r.2.1) :=
      Computable.fst.comp Computable.snd
    have h2 : Computable (fun r : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) => !r.2.2) :=
      Primrec.not.to_comp.comp (Computable.snd.comp Computable.snd)
    have h3 : Computable (fun r : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) =>
        T r.1.1.unpair.1 r.2.1 r.1.1.unpair.2.unpair.1 r.1.1) :=
      app4 (F := T) hT (hi.comp Computable.fst) h1 (hw.comp Computable.fst)
        (Computable.fst.comp Computable.fst)
    have h4 : Computable (fun r : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) =>
        r.1.2.take r.1.1.unpair.1) :=
      (Primrec₂.to_comp Primrec.list_take).comp (hi.comp Computable.fst)
        (Computable.snd.comp Computable.fst)
    have h5 : Computable (fun r : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) =>
        (!r.2.2 && T r.1.1.unpair.1 r.2.1 r.1.1.unpair.2.unpair.1 r.1.1)) :=
      Computable₂.comp (f := and) (Primrec₂.to_comp Primrec.and) h2 h3
    have h6 : Computable (fun r : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) => [(r.2.1, true)]) :=
      Computable₂.comp (f := List.cons) Computable.list_cons (h1.pair (Computable.const true))
        (Computable.const [])
    have h7 : Computable (fun r : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) =>
        r.1.2.take r.1.1.unpair.1 ++ [(r.2.1, true)]) := Computable.list_append.comp h4 h6
    exact Computable.cond h5 h7 (Computable.snd.comp Computable.fst)
  refine (Computable.option_casesOn ho Computable.snd hg).of_eq (fun q => ?_)
  unfold act
  cases q.2[q.1.unpair.1]? <;> rfl

theorem St_comp (hT : Computable fun p : ℕ × ℕ × ℕ × ℕ => T p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable (St T) := by
  have h : Computable₂ (fun (_ : ℕ) (q : ℕ × List (ℕ × Bool)) =>
      act T (q.1 + 1) (q.2 ++ [(q.1, false)])) :=
    (act_comp hT).comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
      (Computable.list_append.comp (Computable.snd.comp Computable.snd)
        (Computable.list_cons.comp ((Computable.fst.comp Computable.snd).pair
          (Computable.const false)) (Computable.const [])))
  refine (Computable.nat_rec Computable.id (Computable.const []) h).of_eq (fun s => ?_)
  induction s with
  | zero => rfl
  | succ s ih =>
    change act T (s + 1) (Nat.rec _ _ s ++ [(s, false)]) = act T (s + 1) (St T s ++ [(s, false)])
    exact congrArg (fun S => act T (s + 1) (S ++ [(s, false)])) ih

/-- Membership in the stack. -/
def lftB (T : ℕ → ℕ → ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  !((St T j).length - @List.idxOf (ℕ × Bool) instBEqOfDecidableEq (i, false) (St T j) == 0)

theorem lftB_iff (i j : ℕ) : lftB T i j = true ↔ (i, false) ∈ St T j := by
  rw [← @List.idxOf_lt_length_iff (ℕ × Bool) instBEqOfDecidableEq]
  unfold lftB
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  omega

theorem lftB_comp (hT : Computable fun p : ℕ × ℕ × ℕ × ℕ => T p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable₂ (lftB T) := by
  have h1 : Computable (fun p : ℕ × ℕ => St T p.2) := (St_comp hT).comp Computable.snd
  exact Primrec.not.to_comp.comp ((Primrec₂.to_comp Primrec.beq).comp
    ((Primrec₂.to_comp Primrec.nat_sub).comp (Computable.list_length.comp h1)
      ((Primrec₂.to_comp Primrec.list_idxOf).comp
        (Computable.fst.pair (Computable.const false)) h1)) (Computable.const 0))

/-- The order of the blocks. -/
def bltC (T : ℕ → ℕ → ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  cond (j - i == 0) (lftB T j i) (!(lftB T i j))

theorem bltC_iff (i j : ℕ) : bltC T i j = true ↔ blt T i j := by
  unfold bltC blt
  rcases Nat.lt_or_ge i j with h | h
  · have h1 : (j - i == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    rw [h1, cond_false, Bool.not_eq_true', ← Bool.not_eq_true, lftB_iff]
    constructor
    · intro h2; exact Or.inl ⟨h, h2⟩
    · rintro (⟨-, h2⟩ | ⟨h2, -⟩)
      · exact h2
      · omega
  · have h1 : (j - i == 0) = true := by rw [beq_iff_eq]; omega
    rw [h1, cond_true, lftB_iff]
    constructor
    · intro h2
      have := (St_sorted T i).2 _ h2
      exact Or.inr ⟨this, h2⟩
    · rintro (⟨h2, -⟩ | ⟨-, h2⟩)
      · omega
      · exact h2

theorem bltC_comp (hT : Computable fun p : ℕ × ℕ × ℕ × ℕ => T p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable₂ (bltC T) :=
  Computable.cond ((Primrec₂.to_comp Primrec.beq).comp
      ((Primrec₂.to_comp Primrec.nat_sub).comp Computable.snd Computable.fst) (Computable.const 0))
    ((lftB_comp hT).comp Computable.snd Computable.fst)
    (Primrec.not.to_comp.comp ((lftB_comp hT).comp Computable.fst Computable.snd))

theorem lsup_comp (hT : Computable fun p : ℕ × ℕ × ℕ × ℕ => T p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable₂ (lsup T) := by
  have hb : Computable (fun p : ℕ × ℕ => blk p.1 == blk p.2) :=
    (Primrec₂.to_comp Primrec.beq).comp (blk_prim.to_comp.comp Computable.fst)
      (blk_prim.to_comp.comp Computable.snd)
  have he : Computable (fun p : ℕ × ℕ =>
      enc (blk p.1) (max (cl p.1) (cl p.2)) (max (rk p.1) (rk p.2))) :=
    (enc_prim.comp ((blk_prim.comp Primrec.fst).pair
      ((Primrec.nat_max.comp (cl_prim.comp Primrec.fst) (cl_prim.comp Primrec.snd)).pair
        (Primrec.nat_max.comp (rk_prim.comp Primrec.fst) (rk_prim.comp Primrec.snd))))).to_comp
  have hc : Computable (fun p : ℕ × ℕ => bltC T (blk p.1) (blk p.2)) :=
    (bltC_comp hT).comp (blk_prim.to_comp.comp Computable.fst) (blk_prim.to_comp.comp Computable.snd)
  refine (Computable.cond hb he (Computable.cond hc Computable.snd Computable.fst)).of_eq
    (fun p => ?_)
  unfold lsup
  by_cases h : blk p.1 = blk p.2
  · rw [if_pos h, beq_iff_eq.2 h, cond_true]
  · rw [if_neg h, beq_eq_false_iff_ne.2 h, cond_false]
    by_cases h' : blt T (blk p.1) (blk p.2)
    · rw [if_pos h', (bltC_iff _ _).2 h', cond_true]
    · rw [if_neg h', Bool.eq_false_iff.2 (fun h'' => h' ((bltC_iff _ _).1 h'')), cond_false]

theorem linf_comp (hT : Computable fun p : ℕ × ℕ × ℕ × ℕ => T p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable₂ (linf T) := by
  have hb : Computable (fun p : ℕ × ℕ => blk p.1 == blk p.2) :=
    (Primrec₂.to_comp Primrec.beq).comp (blk_prim.to_comp.comp Computable.fst)
      (blk_prim.to_comp.comp Computable.snd)
  have he : Computable (fun p : ℕ × ℕ =>
      enc (blk p.1) (min (cl p.1) (cl p.2)) (min (rk p.1) (rk p.2))) :=
    (enc_prim.comp ((blk_prim.comp Primrec.fst).pair
      ((Primrec.nat_min.comp (cl_prim.comp Primrec.fst) (cl_prim.comp Primrec.snd)).pair
        (Primrec.nat_min.comp (rk_prim.comp Primrec.fst) (rk_prim.comp Primrec.snd))))).to_comp
  have hc : Computable (fun p : ℕ × ℕ => bltC T (blk p.1) (blk p.2)) :=
    (bltC_comp hT).comp (blk_prim.to_comp.comp Computable.fst) (blk_prim.to_comp.comp Computable.snd)
  refine (Computable.cond hb he (Computable.cond hc Computable.fst Computable.snd)).of_eq
    (fun p => ?_)
  unfold linf
  by_cases h : blk p.1 = blk p.2
  · rw [if_pos h, beq_iff_eq.2 h, cond_true]
  · rw [if_neg h, beq_eq_false_iff_ne.2 h, cond_false]
    by_cases h' : blt T (blk p.1) (blk p.2)
    · rw [if_pos h', (bltC_iff _ _).2 h', cond_true]
    · rw [if_neg h', Bool.eq_false_iff.2 (fun h'' => h' ((bltC_iff _ _).1 h'')), cond_false]

end Comp

/-! ### The test and the contradiction -/

section Final

open Nat.Partrec (Code)

/-- The order of the structure with code `i`, whose join is the universal function. -/
def leB (i u v : ℕ) : Bool := U (Denumerable.ofNat Code i) (Nat.pair u v) == v

/-- Entry `x` of the list with code `w`. -/
def getw (w x : ℕ) : ℕ := ((Encodable.decode w : Option (List ℕ)).getD []).getD x 0

/-- The order inside one block. -/
def inB (x y : ℕ) : Bool := (cl x - cl y == 0) && (rk x - rk y == 0)

/-- The first half of the test: the list `w` is a copy of block `k` in the structure `i`. -/
def copyB (i k w : ℕ) : Bool :=
  ballB (bz (k + 1)) (fun x => ballB (bz (k + 1)) (fun y =>
    !(blk x == k && blk y == k) || (leB i (getw w x) (getw w y) == inB x y)))

/-- The second half: more than `bz s` of the first `2 * bz s + 1` elements are below a point of the copy. -/
def manyB (i k w s : ℕ) : Bool :=
  !(cntB (2 * bz s + 1) (fun x => leB i x (getw w (enc k 4 0))) - bz s == 0)

/-- The test. -/
def Tst (i k w s : ℕ) : Bool := copyB i k w && manyB i k w s

theorem leB_comp : Computable (fun p : ℕ × ℕ × ℕ => leB p.1 p.2.1 p.2.2) :=
  (Primrec₂.to_comp Primrec.beq).comp (U_computable.comp ((Computable.ofNat Code).comp Computable.fst)
    ((Primrec₂.to_comp Primrec₂.natPair).comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))) (Computable.snd.comp Computable.snd)

theorem getw_comp : Computable₂ getw :=
  Primrec₂.to_comp ((Primrec.list_getD 0).comp (Primrec.option_getD.comp
    (Primrec.decode.comp Primrec.fst) (Primrec.const [])) Primrec.snd)

theorem inB_comp : Computable₂ inB :=
  Primrec₂.to_comp (Primrec.and.comp
    (Primrec.beq.comp (Primrec.nat_sub.comp (cl_prim.comp Primrec.fst) (cl_prim.comp Primrec.snd))
      (Primrec.const 0))
    (Primrec.beq.comp (Primrec.nat_sub.comp (rk_prim.comp Primrec.fst) (rk_prim.comp Primrec.snd))
      (Primrec.const 0)))

theorem and_comp : Computable₂ and := Primrec₂.to_comp Primrec.and

theorem or_comp : Computable₂ or := Primrec₂.to_comp Primrec.or

theorem beqN_comp : Computable₂ (fun a b : ℕ => a == b) := Primrec₂.to_comp Primrec.beq

theorem beqB_comp : Computable₂ (fun a b : Bool => a == b) := Primrec₂.to_comp Primrec.beq

theorem sub_comp : Computable₂ (fun a b : ℕ => a - b) := Primrec₂.to_comp Primrec.nat_sub

theorem mul_comp : Computable₂ (fun a b : ℕ => a * b) := Primrec₂.to_comp Primrec.nat_mul

theorem not_comp : Computable not := Primrec.not.to_comp

theorem blk_comp : Computable blk := blk_prim.to_comp

theorem bz_comp : Computable bz := bz_prim.to_comp

theorem cell_comp : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
    !(blk r.1.2 == r.1.1.2.1 && blk r.2 == r.1.1.2.1) ||
      (leB r.1.1.1 (getw r.1.1.2.2 r.1.2) (getw r.1.1.2.2 r.2) == inB r.1.2 r.2)) := by
  have hi : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => r.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hk : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => r.1.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hw : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => r.1.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hx : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => r.1.2) := Computable.snd.comp Computable.fst
  have hy : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => r.2) := Computable.snd
  have a1 : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => blk r.1.2 == r.1.1.2.1) :=
    beqN_comp.comp (blk_comp.comp hx) hk
  have a2 : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => blk r.2 == r.1.1.2.1) :=
    beqN_comp.comp (blk_comp.comp hy) hk
  have a3 : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      !(blk r.1.2 == r.1.1.2.1 && blk r.2 == r.1.1.2.1)) := not_comp.comp (and_comp.comp a1 a2)
  have b1 : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => getw r.1.1.2.2 r.1.2) := getw_comp.comp hw hx
  have b2 : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => getw r.1.1.2.2 r.2) := getw_comp.comp hw hy
  have b4 : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      leB r.1.1.1 (getw r.1.1.2.2 r.1.2) (getw r.1.1.2.2 r.2)) := app3 (F := leB) leB_comp hi b1 b2
  have b5 : Computable (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => inB r.1.2 r.2) := inB_comp.comp hx hy
  exact or_comp.comp a3 (beqB_comp.comp b4 b5)

theorem copyB_comp : Computable (fun p : ℕ × ℕ × ℕ => copyB p.1 p.2.1 p.2.2) := by
  have hn : Computable (fun p : ℕ × ℕ × ℕ => bz (p.2.1 + 1)) :=
    bz_comp.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
  have hn' : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ => bz (q.1.2.1 + 1)) := hn.comp Computable.fst
  have h1 : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ => ballB (bz (q.1.2.1 + 1)) (fun y =>
      !(blk q.2 == q.1.2.1 && blk y == q.1.2.1) ||
        (leB q.1.1 (getw q.1.2.2 q.2) (getw q.1.2.2 y) == inB q.2 y))) :=
    ballB_comp (p := fun (q : (ℕ × ℕ × ℕ) × ℕ) y =>
      !(blk q.2 == q.1.2.1 && blk y == q.1.2.1) ||
        (leB q.1.1 (getw q.1.2.2 q.2) (getw q.1.2.2 y) == inB q.2 y)) hn' cell_comp
  exact ballB_comp (p := fun (p : ℕ × ℕ × ℕ) x => ballB (bz (p.2.1 + 1)) (fun y =>
    !(blk x == p.2.1 && blk y == p.2.1) || (leB p.1 (getw p.2.2 x) (getw p.2.2 y) == inB x y))) hn h1

theorem manyB_comp : Computable (fun p : ℕ × ℕ × ℕ × ℕ => manyB p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hi : Computable (fun p : ℕ × ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hk : Computable (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hs : Computable (fun p : ℕ × ℕ × ℕ × ℕ => bz p.2.2.2) :=
    bz_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hz1 : Computable (fun p : ℕ × ℕ × ℕ × ℕ => enc p.2.1 4 0) :=
    app3 (F := enc) enc_prim.to_comp hk (Computable.const 4) (Computable.const 0)
  have hz : Computable (fun p : ℕ × ℕ × ℕ × ℕ => getw p.2.2.1 (enc p.2.1 4 0)) :=
    getw_comp.comp hw hz1
  have hn0 : Computable (fun p : ℕ × ℕ × ℕ × ℕ => 2 * bz p.2.2.2) :=
    mul_comp.comp (Computable.const 2) hs
  have hn : Computable (fun p : ℕ × ℕ × ℕ × ℕ => 2 * bz p.2.2.2 + 1) := Computable.succ.comp hn0
  have hp : Computable (fun r : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      leB r.1.1 r.2 (getw r.1.2.2.1 (enc r.1.2.1 4 0))) := app3 (F := leB) leB_comp (hi.comp Computable.fst) Computable.snd
        (hz.comp Computable.fst)
  have hc : Computable (fun p : ℕ × ℕ × ℕ × ℕ =>
      cntB (2 * bz p.2.2.2 + 1) (fun x => leB p.1 x (getw p.2.2.1 (enc p.2.1 4 0)))) :=
    cntB_comp (p := fun (p : ℕ × ℕ × ℕ × ℕ) x => leB p.1 x (getw p.2.2.1 (enc p.2.1 4 0))) hn hp
  have hd : Computable (fun p : ℕ × ℕ × ℕ × ℕ =>
      cntB (2 * bz p.2.2.2 + 1) (fun x => leB p.1 x (getw p.2.2.1 (enc p.2.1 4 0))) -
        bz p.2.2.2) := sub_comp.comp hc hs
  have hf : Computable (fun p : ℕ × ℕ × ℕ × ℕ =>
      (cntB (2 * bz p.2.2.2 + 1) (fun x => leB p.1 x (getw p.2.2.1 (enc p.2.1 4 0))) -
        bz p.2.2.2 == 0)) := beqN_comp.comp hd (Computable.const 0)
  exact not_comp.comp hf

theorem Tst_comp : Computable fun p : ℕ × ℕ × ℕ × ℕ => Tst p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 : Computable (fun p : ℕ × ℕ × ℕ × ℕ => copyB p.1 p.2.1 p.2.2.1) :=
    app3 (F := copyB) copyB_comp Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
  exact and_comp.comp h1 manyB_comp

theorem inB_iff (x y : ℕ) : inB x y = true ↔ cl x ≤ cl y ∧ rk x ≤ rk y := by
  unfold inB
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  omega

theorem copyB_iff (i k w : ℕ) : copyB i k w = true ↔
    ∀ x y, blk x = k → blk y = k → (leB i (getw w x) (getw w y) = true ↔ cl x ≤ cl y ∧ rk x ≤ rk y) := by
  unfold copyB
  simp only [ballB_iff, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro h x y hx hy
    have h1 := h x (lt_bz.2 (by omega)) y (lt_bz.2 (by omega))
    rw [← inB_iff]
    rcases h1 with (h1 | h1) | h1
    · exact absurd hx h1
    · exact absurd hy h1
    · rw [h1]
  · intro h x _ y _
    by_cases hx : blk x = k
    · by_cases hy : blk y = k
      · right
        have := h x y hx hy
        rw [← inB_iff] at this
        exact Bool.eq_iff_iff.2 this
      · left; right; exact hy
    · left; left; exact hx

theorem manyB_iff (i k w s : ℕ) : manyB i k w s = true ↔
    bz s < ((Finset.range (2 * bz s + 1)).filter
      (fun x => leB i x (getw w (enc k 4 0)) = true)).card := by
  unfold manyB
  rw [cntB_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  omega

theorem no_copy (M : DistribLattice ℕ) (hM : Primrec₂ M.sup) (e : ℕ ≃ ℕ)
    (he : ∀ a b, e ((Lat Tst).sup a b) = M.sup (e a) (e b)) : False := by
  obtain ⟨c, hc⟩ := exists_U hM
  obtain ⟨k, hk⟩ := outcome Tst (Encodable.encode c)
  have hle : ∀ u v, leB (Encodable.encode c) u v = true ↔ lle Tst (e.symm u) (e.symm v) := by
    intro u v
    unfold leB
    rw [Denumerable.ofNat_encode, hc, beq_iff_eq, ← lsup_eq_iff, ← Lat_sup]
    have h1 := he (e.symm u) (e.symm v)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [← h1]
    exact ⟨fun h => ((e.symm_apply_eq).2 h.symm).symm, fun h => by rw [h, e.apply_symm_apply]⟩
  have hr : Reg k 4 0 := by rw [Reg_iff]; omega
  rcases hk with ⟨s, w, hks, hT, hout⟩ | ⟨hleft, hw⟩
  · -- the left side of block `k` is closed, and the other structure has too many elements there
    unfold Tst at hT
    rw [Bool.and_eq_true, copyB_iff, manyB_iff] at hT
    obtain ⟨h1, h2⟩ := hT
    have h3 : blk (e.symm (getw w (enc k 4 0))) = k :=
      uniq Tst (g := fun x => e.symm (getw w x)) (fun x y hx hy => by rw [← hle]; exact h1 x y hx hy)
    have h4 : ((Finset.range (2 * bz s + 1)).filter
        (fun x => leB (Encodable.encode c) x (getw w (enc k 4 0)) = true)).card ≤
        (Finset.range (bz s)).card := by
      refine Finset.card_le_card_of_injOn e.symm ?_ (e.symm.injective.injOn)
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rw [hle] at hx'
      refine Finset.mem_coe.2 (Finset.mem_range.2 (lt_bz.2 ?_))
      by_contra hs
      unfold lle at hx'
      rw [h3] at hx'
      rcases hx' with hx' | hx'
      · omega
      · rcases hx' with hx' | hx'
        · omega
        · exact hout _ (not_lt.1 hs) hx'.2
    rw [Finset.card_range] at h4
    omega
  · -- the right side of block `k` is closed, and the other structure has too many elements there
    have hget : ∀ x < bz (k + 1),
        getw (Encodable.encode ((List.range (bz (k + 1))).map e)) x = e x := by
      intro x hx
      unfold getw
      rw [Encodable.encodek, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hx]
      rfl
    obtain ⟨s, hs, hT⟩ := hw (Encodable.encode ((List.range (bz (k + 1))).map e))
    have h1 : copyB (Encodable.encode c) k (Encodable.encode ((List.range (bz (k + 1))).map e)) =
        true := by
      rw [copyB_iff]
      intro x y hx hy
      rw [hget x (lt_bz.2 (by omega)), hget y (lt_bz.2 (by omega)), hle, e.symm_apply_apply,
        e.symm_apply_apply]
      unfold lle
      constructor
      · rintro (h | h)
        · exact h.2
        · rw [hx, hy] at h; exact absurd h (blt_irrefl _ _)
      · intro h; exact Or.inl ⟨by rw [hx, hy], h⟩
    unfold Tst at hT
    rw [h1, Bool.true_and, ← Bool.not_eq_true, manyB_iff,
      hget _ (lt_bz.2 (by rw [blk_enc hr]; omega))] at hT
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * bz s + 1))
      (fun x => leB (Encodable.encode c) x (e (enc k 4 0)) = true)
    have h4 : ((Finset.range (2 * bz s + 1)).filter
        (fun x => ¬ leB (Encodable.encode c) x (e (enc k 4 0)) = true)).card ≤
        (Finset.range (bz s)).card := by
      refine Finset.card_le_card_of_injOn e.symm ?_ (e.symm.injective.injOn)
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rw [hle, e.symm_apply_apply] at hx'
      refine Finset.mem_coe.2 (Finset.mem_range.2 (lt_bz.2 ?_))
      by_contra hs'
      apply hx'
      right
      rw [blk_enc hr]
      right
      exact ⟨by omega, hleft _ (by omega)⟩
    rw [Finset.card_range] at h4 h2
    omega

end Final

end OMA.P_arxiv_2504_16663_c2

/-- There is a computable distributive lattice on `ℕ` that is not isomorphic to a primitive recursive one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_16663_c2.main) := by
  intro H
  obtain ⟨M, h1, -, e, he⟩ := H (OMA.P_arxiv_2504_16663_c2.Lat OMA.P_arxiv_2504_16663_c2.Tst)
    (OMA.P_arxiv_2504_16663_c2.lsup_comp OMA.P_arxiv_2504_16663_c2.Tst_comp)
    (OMA.P_arxiv_2504_16663_c2.linf_comp OMA.P_arxiv_2504_16663_c2.Tst_comp)
  exact OMA.P_arxiv_2504_16663_c2.no_copy M h1 e (fun a b => (he a b).1)
