import OMAReductions.R_oeis_a309782_R1_H1_R1
import Mathlib

open Finset
/- Number the distinct sums in order of appearance, using labels 0 to 3.
   Each bit of a mask represents one assignment of values 1 to 18 to
   the four labels. The initial mask requires pairwise distinct values.
   For the digit read at the current label, remember the two labels
   that followed its previous visit. This pair determines that old digit
   by the recurrence, so a single intersection checks the next digit
   simultaneously for every assignment. A zero mask prunes the branch. -/

namespace RotorI

def join (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => join f n ||| f n

def slab (p j a x : ℕ) :=
  if j = 0 then x <<< (p * (a-1)) else join (fun i => x <<< (p*i)) 18

def slot (j a : ℕ) :=
  slab 5832 (if j = 3 then 0 else 1) a
    (slab 324 (if j = 2 then 0 else 1) a
      (slab 18 (if j = 1 then 0 else 1) a
        (slab 1 (if j = 0 then 0 else 1) a 1)))

def apart (i j : ℕ) :=
  join (fun a => slot i (a+1) &&& join (fun b =>
    if a = b then 0 else slot j (b+1)) 18) 18

def start := apart 0 1 &&& apart 0 2 &&& apart 0 3 &&&
  apart 1 2 &&& apart 1 3 &&& apart 2 3

def edge (i j d : ℕ) :=
  join (fun a => slot i (a+1) &&& slot j (d + if a+1 ≤ 9 then a+1 else 1)) 18

def filt (i j k m : ℕ) :=
  if i = 4 then join (edge k m) 10
  else join (fun d => edge i j d &&& edge k m ((d+1)%10)) 10

-- Enumerate the four labels explicitly so kernel reduction can share filters.
def fixed (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  cond (x == 0) (f 0) (cond (x == 1) (f 1) (cond (x == 2) (f 2) (cond (x == 3) (f 3) (f x))))

theorem fixed_eq (x : ℕ) (f : ℕ → ℕ) : fixed x f = f x := by
  unfold fixed
  by_cases h0 : x = 0
  · subst x; rfl
  by_cases h1 : x = 1
  · subst x; rfl
  by_cases h2 : x = 2
  · subst x; rfl
  by_cases h3 : x = 3
  · subst x; rfl
  rw [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
    beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3]
  rfl

def rule (i j k m : ℕ) :=
  if i = 4 then filt 4 4 k m
  else fixed i fun a => fixed j fun b => filt a b k m

def branches (u : ℕ) (f : ℕ → Bool) :=
  f 0 && f 1 && ((u < 2) || f 2) && ((u < 3) || f 3)

-- r and t store those two following labels. The sentinel 4 is a fresh rotor.
def go : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Bool
  | 0, _, _, _, w, _, _ => w == 0
  | n+1, a, b, u, w, r, t =>
    (w == 0) || branches u (fun c =>
      go n b c (max u (c+1)) (w &&& rule (r a) (t a) b c)
        (fun i => cond (i == a) b (r i)) (fun i => cond (i == a) c (t i)))

def test (b : ℕ) := go 12 0 b (b+1) start (fun _ => 4) (fun _ => 4)

theorem mem_join {f : ℕ → ℕ} {i x m : ℕ} (hi : i < m) (h : (f i).testBit x = true) :
    (join f m).testBit x = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [join, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
    · subst i; exact Or.inr h
    exact Or.inl (ih lt)

theorem shifted {x k : ℕ} (p : ℕ) (h : x.testBit k = true) :
    (x <<< p).testBit (k+p) = true := by
  rw [Nat.testBit_shiftLeft]
  simp [h]

def addr (v : ℕ → ℕ) :=
  (v 0 - 1) + 18 * (v 1 - 1) + 324 * (v 2 - 1) + 5832 * (v 3 - 1)

def Small (v : ℕ → ℕ) := ∀ i < 4, 1 ≤ v i ∧ v i ≤ 18

theorem slab_ok {x k i j : ℕ} {v : ℕ → ℕ} (hv : Small v) (hi : i < 4)
    (p : ℕ) (h : x.testBit k = true) :
    (slab p (if j = i then 0 else 1) (v j) x).testBit (k + p*(v i-1)) = true := by
  by_cases e : j = i
  · subst j
    simpa [slab] using shifted (p*(v i-1)) h
  simp only [slab, if_neg e, if_neg (by decide : (1 : ℕ) ≠ 0)]
  exact mem_join (i := v i-1) (by have := hv i hi; omega) (shifted _ h)

theorem slot_ok {v : ℕ → ℕ} (hv : Small v) (i : ℕ) :
    (slot i (v i)).testBit (addr v) = true := by
  have h0 := slab_ok (j := i) hv (i := 0) (by decide) 1 (x := 1) (k := 0) (by decide)
  have h1 := slab_ok (j := i) hv (i := 1) (by decide) 18 h0
  have h2 := slab_ok (j := i) hv (i := 2) (by decide) 324 h1
  have h3 := slab_ok (j := i) hv (i := 3) (by decide) 5832 h2
  simpa only [slot, addr, one_mul, zero_add] using h3

def Separated (v : ℕ → ℕ) :=
  ∀ i < 4, ∀ j < 4, v i = v j → i = j

theorem apart_ok {v : ℕ → ℕ} (hv : Small v) (sep : Separated v)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (ne : i ≠ j) :
    (apart i j).testBit (addr v) = true := by
  have h1 := hv i hi
  have h2 := hv j hj
  have e : v i - 1 ≠ v j - 1 := fun h => ne (sep i hi j hj (by omega))
  refine mem_join (i := v i-1) (by omega) ?_
  rw [Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, mem_join (i := v j-1) (by omega) ?_⟩
  · rw [Nat.sub_add_cancel h1.1]; exact slot_ok hv i
  · rw [if_neg e, Nat.sub_add_cancel h2.1]; exact slot_ok hv j

theorem start_ok {v : ℕ → ℕ} (hv : Small v) (sep : Separated v) :
    start.testBit (addr v) = true := by
  simp only [start, Nat.testBit_and, Bool.and_eq_true]
  repeat' first | constructor | exact apart_ok hv sep (by decide) (by decide) (by decide)

theorem edge_ok {v : ℕ → ℕ} (hv : Small v) {i j d : ℕ} (hi : i < 4)
    (h : v j = d + if v i ≤ 9 then v i else 1) :
    (edge i j d).testBit (addr v) = true := by
  have h1 := hv i hi
  refine mem_join (i := v i-1) (by omega) ?_
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.sub_add_cancel h1.1, ← h]
  exact ⟨slot_ok hv i, slot_ok hv j⟩

theorem branch_ok {f : ℕ → Bool} {u : ℕ} (h : branches u f = true)
    {c : ℕ} (hc : c < 4) (hu : c ≤ u) : f c = true := by
  simp only [branches, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  interval_cases c
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2.resolve_left (by omega)
  · exact h.2.resolve_left (by omega)

def ct (s : ℕ → ℕ) (i : ℕ) := ((range i).image s).card

theorem ct_mono (s : ℕ → ℕ) : Monotone (ct s) :=
  fun _ _ h => card_le_card (image_mono s (range_mono h))

theorem ct_step (s : ℕ → ℕ) (i : ℕ) :
    ct s (i+1) ≤ ct s i + 1 := by
  unfold ct
  rw [range_add_one, image_insert]
  exact card_insert_le _ _

theorem occ (s : ℕ → ℕ) (i : ℕ) : ∃ k, s k = s i := ⟨i, rfl⟩

noncomputable def fstIdx (s : ℕ → ℕ) (i : ℕ) := Nat.find (occ s i)
noncomputable def lab (s : ℕ → ℕ) (i : ℕ) := ct s (fstIdx s i)

theorem fst_le (s : ℕ → ℕ) (i : ℕ) : fstIdx s i ≤ i :=
  Nat.find_min' (occ s i) rfl

theorem fst_val (s : ℕ → ℕ) (i : ℕ) : s (fstIdx s i) = s i :=
  Nat.find_spec (occ s i)

theorem lab_le (s : ℕ → ℕ) (i : ℕ) : lab s i ≤ ct s i :=
  ct_mono s (fst_le s i)

theorem lab_lt (s : ℕ → ℕ) (i : ℕ) : lab s i < ct s (i+1) := by
  have hi : s i ∉ (range (fstIdx s i)).image s := by
    intro h
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    exact Nat.find_min (occ s i) (mem_range.mp hk) e
  apply lt_of_lt_of_le _ (ct_mono s (Nat.succ_le_succ (fst_le s i)))
  unfold lab ct
  rw [range_add_one, image_insert, fst_val s i, card_insert_of_notMem hi]
  omega


theorem ct_extend (s : ℕ → ℕ) {i u : ℕ} (h : ct s i ≤ u) :
    ct s (i+1) ≤ max u (lab s i + 1) := by
  rcases (fst_le s i).eq_or_lt with e|e
  · exact (ct_step s i).trans (le_max_of_le_right (by unfold lab; rw [e]))
  · have hm : s i ∈ (range i).image s := mem_image.mpr ⟨_, mem_range.mpr e, fst_val s i⟩
    apply le_max_of_le_left
    unfold ct at *
    rwa [range_add_one, image_insert, insert_eq_of_mem hm]

theorem earlier (s : ℕ → ℕ) {i j : ℕ} (e : fstIdx s i < fstIdx s j) :
    lab s i < lab s j := by
  apply lt_of_lt_of_le _ (ct_mono s (Nat.succ_le_of_lt e))
  have t := lab_lt s (fstIdx s i)
  have f : fstIdx s (fstIdx s i) = fstIdx s i := by
    apply le_antisymm (fst_le _ _)
    exact Nat.find_min' (occ s i) ((fst_val _ _).trans (fst_val _ _))
  unfold lab at t
  rwa [f] at t

theorem same (s : ℕ → ℕ) (i j : ℕ) : lab s i = lab s j ↔ s i = s j := by
  constructor
  · intro h
    rcases lt_trichotomy (fstIdx s i) (fstIdx s j) with e|e|e
    · exact False.elim ((earlier s e).ne h)
    · rw [← fst_val s i, e, fst_val s j]
    · exact False.elim ((earlier s e).ne h.symm)
  · intro h
    have e : fstIdx s i = fstIdx s j := by
      apply le_antisymm
      · exact Nat.find_min' (occ s i) ((fst_val s j).trans h.symm)
      · exact Nat.find_min' (occ s j) ((fst_val s i).trans h)
    unfold lab
    rw [e]

theorem names (s : ℕ → ℕ) (hs : ∀ i < 14, 1 ≤ s i ∧ s i ≤ 18)
    (hc : ct s 14 ≤ 4) :
    ∃ v, Small v ∧ Separated v ∧ ∀ i < 14, v (lab s i) = s i := by
  classical
  let T := (range 14).image s
  let U := Icc 1 18 \ T
  have hu : Fintype.card (Fin 4) ≤ Fintype.card ↥U := by
    rw [Fintype.card_fin, Fintype.card_coe]
    have e := card_le_card_sdiff_add_card (s := Icc 1 18) (t := T)
    have hc' : T.card ≤ 4 := hc
    rw [show #(Icc 1 18 : Finset ℕ) = 18 by decide] at e
    unfold U
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hu
  let P := fun j => ∃ i < 14, lab s i = j
  let v := fun j => if h : P j then s h.choose
    else if hj : j < 4 then (f ⟨j,hj⟩).val else 1
  have on : ∀ i < 14, v (lab s i) = s i := by
    intro i hi
    have e : P (lab s i) := ⟨i,hi,rfl⟩
    dsimp only [v]
    rw [dif_pos e]
    exact (same s _ _).mp e.choose_spec.2
  have off : ∀ j (hj : j < 4), ¬ P j → v j = (f ⟨j,hj⟩).val := by
    intro j hj e
    simp only [v,dif_neg e,dif_pos hj]
  have fresh : ∀ j (hj : j < 4), ¬ P j → v j ∉ T := by
    intro j hj e
    rw [off j hj e]
    exact (mem_sdiff.mp (f ⟨j,hj⟩).property).2
  refine ⟨v, ?_, ?_, on⟩
  · intro j hj
    by_cases e : P j
    · obtain ⟨i,hi,rfl⟩ := e
      rw [on i hi]
      exact hs i hi
    rw [off j hj e]
    exact mem_Icc.mp (mem_sdiff.mp (f ⟨j,hj⟩).property).1
  · intro i hi j hj h
    by_cases a : P i
    · obtain ⟨k,hk,rfl⟩ := a
      rw [on k hk] at h
      by_cases b : P j
      · obtain ⟨l,hl,rfl⟩ := b
        rw [on l hl] at h
        exact (same s k l).mpr h
      exact False.elim (fresh j hj b (mem_image.mpr ⟨k,mem_range.mpr hk,h⟩))
    by_cases b : P j
    · obtain ⟨l,hl,rfl⟩ := b
      rw [on l hl] at h
      exact False.elim (fresh i hi a (mem_image.mpr ⟨l,mem_range.mpr hl,h.symm⟩))
    rw [off i hi a, off j hj b] at h
    exact congrArg Fin.val (f.injective (Subtype.ext h))

def History (z : ℕ → ℕ) (i : ℕ) (r t : ℕ → ℕ) : Prop :=
  ∀ a, r a = 4 ∨ ∃ k < i, z k = a ∧ r a = z (k+1) ∧ t a = z (k+2) ∧
    ∀ j, k < j → j < i → z j ≠ a

theorem advance {z r t : ℕ → ℕ} {i : ℕ} (h : History z i r t) :
    History z (i+1) (fun a => cond (a == z i) (z (i+1)) (r a))
      (fun a => cond (a == z i) (z (i+2)) (t a)) := by
  intro a
  by_cases e : a = z i
  · subst a
    simp only [beq_self_eq_true, cond_true]
    exact Or.inr ⟨i,by omega,rfl,rfl,rfl,by intros; omega⟩
  simp only [beq_eq_false_iff_ne.mpr e, cond_false]
  rcases h a with u | ⟨k,hk,ha,hr,ht,hg⟩
  · exact Or.inl u
  refine Or.inr ⟨k,by omega,ha,hr,ht,?_⟩
  intro j hj hj'
  rcases (Nat.le_of_lt_succ hj').eq_or_lt with hji|hji
  · subst j; exact Ne.symm e
  exact hg _ hj hji

def Walk (s l : ℕ → ℕ) : Prop :=
  (∀ i < 14, l i < 10) ∧
  (∀ k, k+2 < 14 → s (k+2) = l k + (if s (k+1) ≤ 9 then s (k+1) else 1)) ∧
  (∀ i j, i < j → j < 14 → s i = s j → (∀ k, i < k → k < j → s k ≠ s i) →
    l j = (l i+1)%10)

theorem lab_small {s : ℕ → ℕ} (hc : ct s 14 ≤ 4) {i : ℕ} (hi : i < 14) :
    lab s i < 4 :=
  lt_of_lt_of_le (lab_lt s i) ((ct_mono s (Nat.succ_le_of_lt hi)).trans hc)

theorem rule_ok {s l v : ℕ → ℕ} (hs : Walk s l) (hc : ct s 14 ≤ 4)
    (hv : Small v) (hn : ∀ i < 14, v (lab s i) = s i)
    {i : ℕ} (hi : i+2 < 14) {r t : ℕ → ℕ} (hr : History (lab s) i r t) :
    (rule (r (lab s i)) (t (lab s i)) (lab s (i+1)) (lab s (i+2))).testBit
      (addr v) = true := by
  have good : ∀ k, k+2 < 14 →
      (edge (lab s (k+1)) (lab s (k+2)) (l k)).testBit (addr v) = true := by
    intro k hk
    apply edge_ok hv (lab_small hc (by omega))
    rw [hn _ hk, hn _ (by omega)]
    exact hs.2.1 k hk
  by_cases he : r (lab s i) = 4
  · rw [rule, if_pos he, filt, if_pos rfl]
    exact mem_join (hs.1 i (by omega)) (good i hi)
  rw [rule, if_neg he, fixed_eq, fixed_eq, filt, if_neg he]
  obtain ⟨k,hk,ha,hb,hd,gap⟩ := (hr _).resolve_left he
  have rot := hs.2.2 k i hk (by omega) ((same s _ _).mp ha) (by
    intro j hj hj' e
    exact gap j hj hj' (((same s _ _).mpr e).trans ha))
  refine mem_join (hs.1 k (by omega)) ?_
  rw [Nat.testBit_and, Bool.and_eq_true, hb, hd, ← rot]
  exact ⟨good k (by omega), good i hi⟩

theorem nonzero {w k : ℕ} (h : w.testBit k = true) : w ≠ 0 := by
  intro e
  simp [e] at h

theorem follows {s l v : ℕ → ℕ} (hs : Walk s l) (hc : ct s 14 ≤ 4)
    (hv : Small v) (hn : ∀ i < 14, v (lab s i) = s i)
    (n i u w : ℕ) (r t : ℕ → ℕ) (hi : i+n = 12) (hu : ct s (i+2) ≤ u)
    (hr : History (lab s) i r t) (hw : w.testBit (addr v) = true)
    (h : go n (lab s i) (lab s (i+1)) u w r t = true) : False := by
  induction n generalizing i u w r t with
  | zero =>
    rw [go, beq_iff_eq] at h
    exact nonzero hw h
  | succ n ih =>
    have sz : i+2 < 14 := by omega
    rw [go, Bool.or_eq_true, beq_iff_eq] at h
    have step := branch_ok (h.resolve_left (nonzero hw))
      (lab_small hc sz) ((lab_le s _).trans hu)
    refine ih (i+1) _ _ _ _ (by omega) (ct_extend s hu) (advance hr) ?_ step
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hw,rule_ok hs hc hv hn sz hr⟩

theorem finish (h0 : test 0 = true) (h1 : test 1 = true) :
    OMA.R_oeis_a309782_R1_H1_R1.H1 := by
  intro s l hs hl he hr
  by_contra! hc
  change ct s 14 ≤ 4 at hc
  obtain ⟨v,hv,sep,hn⟩ := names s hs hc
  have zero : lab s 0 = 0 := Nat.eq_zero_of_le_zero
    ((lab_le s 0).trans (by simp [ct]))
  have one : lab s 1 ≤ 1 := (lab_le s 1).trans (by simp [ct])
  have hb : ct s 2 ≤ lab s 1 + 1 := by
    have h := ct_extend s (i := 1) (u := 1) (by simp [ct])
    exact h.trans (max_le (Nat.succ_le_succ (Nat.zero_le _)) le_rfl)
  have hw : Walk s l := ⟨hl,he,hr⟩
  refine follows hw hc hv hn 12 0 (lab s 1 + 1) start (fun _ => 4) (fun _ => 4)
    rfl hb (fun _ => Or.inl rfl) (start_ok hv sep) ?_
  rw [zero]
  change test (lab s 1) = true
  rcases (show lab s 1 = 0 ∨ lab s 1 = 1 by omega) with h|h
  · rw [h]; exact h0
  · rw [h]; exact h1

set_option maxRecDepth 8000 in
private def sameStart : PLift (test 0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8000 in
private def diffStart : PLift (test 1 = true) := ⟨by decide +kernel⟩

end RotorI

theorem OMA.solution : OMA.R_oeis_a309782_R1_H1_R1.H1 :=
  RotorI.finish RotorI.sameStart.down RotorI.diffStart.down
