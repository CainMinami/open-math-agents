import OMAReductions.R_oeis_a073316_R1_H2_R1_H2_R1

/-!
# Four common shifts with sharp bounds

For 71 ≤ n ≤ 4096 and 1 ≤ j < n, at least four positive shifts d at most
min (⌊149n/79⌋) 731 make 2j+d and 2n+d prime. Neither bound can be reduced,
and even allowing every d < 2n cannot guarantee five shifts.

We sieve a single bit vector P. For each gap g = n-j, the word
(P AND (P shifted right by 2g)) shifted right once marks the starts of
prime pairs after a positive shift. A window starting at 2j with width w
tests the shifts 1 through w. Joining adjacent windows tracks all four
count thresholds simultaneously for all starting positions. The final
equalities test the even positions for each band, including its endpoints.
-/

namespace PrimeRun

def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let w := multiples d t
    w ||| (w <<< (d * 2^t))

theorem stride_iff {d t i : ℕ} (hd : 0 < d) :
    (multiples d t).testBit i = true ↔ ∃ j : ℕ, j < 2^t ∧ i = d*j := by
  induction t generalizing i with
  | zero =>
    rw [multiples, Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp
  | succ t ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, Nat.pow_succ]
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨hi, j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨2^t + j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge (d*j) (d*2^t) with h | h
      · exact Or.inl ⟨j, (Nat.mul_lt_mul_left hd).mp h, rfl⟩
      · have hle : 2^t ≤ j := Nat.le_of_mul_le_mul_left h hd
        exact Or.inr ⟨h, j - 2^t, by omega, (Nat.mul_sub d j (2^t)).symm⟩


def bound : ℕ := 9217

def strike (d : ℕ) := multiples d (14 - d.log2) <<< (2*d)

def union (l : List ℕ) (f : ℕ → ℕ) := l.foldr (fun i r => f i ||| r) 0

def bad := 3 ||| union (List.range 96) (fun i => strike (i+2))

def low := 2^bound-1
def P := low ^^^ (bad &&& low)


private theorem prime_of_avoids {n : ℕ} (lo : 2 ≤ n) (hi : n < bound)
    (h : ∀ d : ℕ, 2 ≤ d → d ≤ 97 → ¬ ∃ j : ℕ, n = 2*d+d*j) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
  intro d hd hs hdvd
  have hn : n.sqrt < 97 := Nat.sqrt_lt.mpr (by unfold bound at hi; omega)
  have ds : d < n := lt_of_le_of_lt hs (Nat.sqrt_lt_self lo)
  obtain ⟨c,hc⟩ := hdvd
  have hc2 : 2 ≤ c := by
    by_contra! bad
    interval_cases c <;> simp_all
  refine h d hd (by omega) ⟨c-2,?_⟩
  rw [mul_comm 2,← Nat.mul_add,Nat.add_sub_of_le hc2,hc]

private theorem bit_union (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (union l f).testBit i = true ↔ ∃ x ∈ l, (f x).testBit i = true := by
  induction l with
  | nil => simp [union]
  | cons x l ih =>
    change (f x ||| union l f).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp

private theorem capacity (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 97) :
    bound ≤ d*2^(14-d.log2) := by
  have tab : ∀ i : Fin 96, bound ≤ (i.val+2)*2^(14-(i.val+2).log2) := by
    decide +kernel
  have h := tab ⟨d-2,by omega⟩
  change bound ≤ (d-2+2)*2^(14-(d-2+2).log2) at h
  rwa [Nat.sub_add_cancel hd] at h

theorem hit {d n : ℕ} (hd : 2 ≤ d) (hu : d ≤ 97) (hn : n < bound) :
    (strike d).testBit n = true ↔ ∃ j : ℕ, n = 2*d+d*j := by
  rw [strike,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    stride_iff (by omega : 0 < d)]
  constructor
  · rintro ⟨_,j,_,h⟩
    exact ⟨j,by omega⟩
  · rintro ⟨j,h⟩
    have hl : d*j < d*2^(14-d.log2) := lt_of_lt_of_le (by omega) (capacity d hd hu)
    exact ⟨by omega,j,(Nat.mul_lt_mul_left (by omega : 0 < d)).mp hl,by omega⟩

theorem unmarked {n : ℕ} (h : n < bound) :
    bad.testBit n = false ↔
      2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d → d ≤ 97 → ¬ ∃ j : ℕ, n = 2*d+d*j := by
  have three : (3 : ℕ).testBit n = decide (n < 2) := Nat.testBit_two_pow_sub_one 2 n
  rw [bad,Nat.testBit_or,Bool.or_eq_false_iff,three,decide_eq_false_iff_not,not_lt]
  refine and_congr_right fun _ => ?_
  rw [← Bool.not_eq_true,bit_union]
  constructor
  · intro no d hd hu ex
    apply no
    refine ⟨d-2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hd]
    exact (hit hd hu h).mpr ex
  · rintro no ⟨i,hi,t⟩
    have := List.mem_range.mp hi
    exact no (i+2) (by omega) (by omega) ((hit (by omega) (by omega) h).mp t)

theorem bit_P {n : ℕ} (hn : n < bound) :
    P.testBit n = true ↔ n.Prime := by
  have e : low.testBit n = true := by
    rw [low,Nat.testBit_two_pow_sub_one,decide_eq_true hn]
  rw [P,Nat.testBit_xor,Nat.testBit_and,e,Bool.and_true,Bool.true_xor,Bool.not_eq_true',
    unmarked hn]
  constructor
  · rintro ⟨h,hh⟩
    exact prime_of_avoids h hn hh
  · intro hp
    refine ⟨hp.two_le,?_⟩
    rintro d hd _ ⟨j,h⟩
    have hdv : d ∣ n := by
      rw [h]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)
    rcases (Nat.dvd_prime hp).mp hdv with a|a <;> omega

/-- The four bits at position i indicate at least one, two, three or four
set bits in a window starting at i, respectively. -/
structure Levels where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

def single (x : ℕ) : Levels := ⟨x, 0, 0, 0⟩

def join (a : ℕ) (s t : Levels) : Levels :=
  let u := t.one >>> a
  let v := t.two >>> a
  let w := t.three >>> a
  let z := t.four >>> a
  ⟨s.one ||| u,
   s.two ||| (s.one &&& u) ||| v,
   s.three ||| (s.two &&& u) ||| (s.one &&& v) ||| w,
   s.four ||| (s.three &&& u) ||| (s.two &&& v) ||| (s.one &&& w) ||| z⟩

def windows (x : ℕ) : ℕ → ℕ → Levels
  | 0, _ => single x
  | t+1, w =>
    if w ≤ 1 then single x else
      let s := windows x t (w/2)
      let r := join (w/2) s s
      if w % 2 = 0 then r else join (w-1) r (single x)

def word (gap : ℕ) := (P &&& (P >>> (2*gap))) >>> 1

def positions (lo hi gap : ℕ) :=
  let a := 2 * max 1 (lo-gap)
  let b := 2 * (hi-gap) + 1
  (multiples 2 13 &&& (2^b - 1)) >>> a

def covers (lo hi w gap : ℕ) : Bool :=
  let m := positions lo hi gap
  let a := 2 * max 1 (lo-gap)
  decide (m &&& ((windows (word gap) 10 w).four >>> a) = m)

open Finset

def cnt (x i w : ℕ) : ℕ :=
  ((Ico i (i+w)).filter fun d => x.testBit d = true).card

theorem cnt_add (x i a b : ℕ) : cnt x i (a+b) = cnt x i a + cnt x (i+a) b := by
  unfold cnt
  rw [← Nat.add_assoc, ← Ico_union_Ico_eq_Ico (Nat.le_add_right i a)
    (Nat.le_add_right (i+a) b), filter_union, card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive i (i+a) (i+a+b)).mono
    (filter_subset _ _) (filter_subset _ _)

theorem cnt_one (x i : ℕ) : cnt x i 1 = (x.testBit i).toNat := by
  have h : Ico i (i+1) = {i} := by
    ext d
    simp only [mem_Ico, mem_singleton]
    omega
  unfold cnt
  rw [h, filter_singleton]
  cases e : x.testBit i <;> simp


def Correct (x a : ℕ) (s : Levels) : Prop :=
  ∀ i, (s.one.testBit i = true ↔ 1 ≤ cnt x i a) ∧
    (s.two.testBit i = true ↔ 2 ≤ cnt x i a) ∧
    (s.three.testBit i = true ↔ 3 ≤ cnt x i a) ∧
    (s.four.testBit i = true ↔ 4 ≤ cnt x i a)

theorem single_ok (x : ℕ) : Correct x 1 (single x) := by
  intro i
  rw [cnt_one]
  cases e : x.testBit i <;> simp [single, e]

theorem join_ok {x a b : ℕ} {s t : Levels} (h : Correct x a s) (g : Correct x b t) :
    Correct x (a+b) (join a s t) := by
  intro i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h i
  obtain ⟨g₁,g₂,g₃,g₄⟩ := g (i+a)
  simp only [join, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, Nat.add_comm a i, h₁, h₂, h₃, h₄, g₁, g₂, g₃, g₄, cnt_add]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem windows_ok (x t w : ℕ) (hw : 0 < w) (ht : w ≤ 2^t) :
    Correct x w (windows x t w) := by
  induction t generalizing w with
  | zero =>
    rw [pow_zero] at ht
    obtain rfl : w = 1 := by omega
    exact single_ok x
  | succ t ih =>
    rw [pow_succ] at ht
    rw [windows]
    split
    · obtain rfl : w = 1 := by omega
      exact single_ok x
    · have c := ih (w/2) (by omega) (by omega)
      have d := join_ok c c
      split
      · rwa [show w/2+w/2=w by omega] at d
      · rw [show w/2+w/2=w-1 by omega] at d
        have e := join_ok d (single_ok x)
        rwa [Nat.sub_add_cancel hw] at e

theorem count_of_covers {lo hi w gap j : ℕ}
    (hl : lo ≤ j+gap) (hu : j+gap ≤ hi) (hj : 1 ≤ j) (hm : hi ≤ 4096)
    (hw : 0 < w) (hw' : w ≤ 1024) (h : covers lo hi w gap = true) :
    4 ≤ cnt (word gap) (2*j) w := by
  let a := 2 * max 1 (lo-gap)
  let b := 2 * (hi-gap) + 1
  have ha : a ≤ 2*j := by unfold a; omega
  have hb : 2*j < b := by unfold b; omega
  have he : (multiples 2 13).testBit (2*j) = true :=
    (stride_iff (by decide : 0 < 2)).mpr ⟨j, by norm_num; omega, rfl⟩
  have hm' : (positions lo hi gap).testBit (2*j-a) = true := by
    change ((multiples 2 13 &&& (2^b - 1)) >>> a).testBit (2*j-a) = true
    rw [Nat.testBit_shiftRight, Nat.add_sub_of_le ha, Nat.testBit_and, he,
        Nat.testBit_two_pow_sub_one, decide_eq_true hb, Bool.true_and]
  unfold covers at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  have eq := congrArg (fun z : ℕ => z.testBit (2*j-a)) h
  change (positions lo hi gap &&& ((windows (word gap) 10 w).four >>> a)).testBit
      (2*j-a) = (positions lo hi gap).testBit (2*j-a) at eq
  rw [Nat.testBit_and, hm', Bool.true_and, Nat.testBit_shiftRight, Nat.add_sub_of_le ha] at eq
  exact ((windows_ok (word gap) 10 w hw hw' (2*j)).2.2.2).mp eq


def Valid (n j d : ℕ) : Prop := 0 < d ∧ (2*j+d).Prime ∧ (2*n+d).Prime

instance (n j d : ℕ) : Decidable (Valid n j d) := by
  unfold Valid
  infer_instance

theorem below_cap (d : ℕ) (h : Valid 79 45 d) (hd : d < 149) :
    d ∈ ({23, 41, 83} : Finset ℕ) := by
  have hcheck : ∀ i : Fin 149, Valid 79 45 i.val → i.val ∈ ({23, 41, 83} : Finset ℕ) := by
    decide +kernel
  exact hcheck ⟨d, hd⟩ h

theorem sharp_ratio {B : ℕ → ℕ}
    (h : 4 ≤ ((Finset.Icc 1 (B 79)).filter (Valid 79 45)).card) : 149 ≤ B 79 := by
  by_contra! hB
  have hsub : (Finset.Icc 1 (B 79)).filter (Valid 79 45) ⊆ ({23, 41, 83} : Finset ℕ) := by
    intro d hd
    obtain ⟨hd', hv⟩ := Finset.mem_filter.mp hd
    exact below_cap d hv (lt_of_le_of_lt (Finset.mem_Icc.mp hd').2 hB)
  exact (show ¬ 4 ≤ ({23, 41, 83} : Finset ℕ).card by decide)
    (h.trans (Finset.card_le_card hsub))


theorem shift_card {x n j w D : ℕ}
    (h : ∀ y, 2*j ≤ y → y < 2*j+w → x.testBit y = true → Valid n j (y+1-2*j))
    (hw : w ≤ D) :
    cnt x (2*j) w ≤ ((Icc 1 D).filter (Valid n j)).card := by
  unfold cnt
  refine card_le_card_of_injOn (fun y => y+1-2*j) ?_ ?_
  · intro y hy
    obtain ⟨hyI, hbit⟩ := mem_filter.mp hy
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hyI
    exact mem_filter.mpr ⟨mem_Icc.mpr (show 1 ≤ y+1-2*j ∧ y+1-2*j ≤ D from by omega), h y hlo hhi hbit⟩
  · intro y hy z hz he
    have hy' := (mem_Ico.mp (mem_filter.mp hy).1).1
    have hz' := (mem_Ico.mp (mem_filter.mp hz).1).1
    change y+1-2*j = z+1-2*j at he
    omega


theorem exactly_four (d : ℕ) (h : Valid 76 42 d) (hd : d < 2*76) :
    d ∈ ({5, 29, 47, 89} : Finset ℕ) := by
  have hc : ∀ i : Fin 152, Valid 76 42 i.val → i.val ∈ ({5, 29, 47, 89} : Finset ℕ) := by
    decide +kernel
  exact hc ⟨d, hd⟩ h

theorem at_most_four : ((Ico 1 (2*76)).filter (Valid 76 42)).card ≤ 4 := by
  have sub : (Ico 1 (2*76)).filter (Valid 76 42) ⊆ ({5, 29, 47, 89} : Finset ℕ) := by
    intro d hd
    obtain ⟨h, h'⟩ := mem_filter.mp hd
    exact exactly_four d h' (mem_Ico.mp h).2
  exact (card_le_card sub).trans (by decide)

theorem valid_of_word {n j w : ℕ} (hj : j < n) (hn : n ≤ 4096) (hw : w ≤ 1024)
    (y : ℕ) (hl : 2*j ≤ y) (hu : y < 2*j+w) (h : (word (n-j)).testBit y = true) :
    Valid n j (y+1-2*j) := by
  rw [word, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight,
    Bool.and_eq_true, Nat.add_comm 1 y, Nat.add_comm (2*(n-j)) (y+1)] at h
  refine ⟨by omega, ?_, ?_⟩
  · rw [show 2*j+(y+1-2*j) = y+1 by omega]
    exact (bit_P (by unfold bound; omega : y+1 < bound)).mp h.1
  · rw [show 2*n+(y+1-2*j) = y+1+2*(n-j) by omega]
    exact (bit_P (by unfold bound; omega : y+1+2*(n-j) < bound)).mp h.2

def cap (n : ℕ) := min (149*n / 79) 731

theorem of_table {lo hi w : ℕ} (hm : hi ≤ 4096) (hp : 0 < w)
    (hb : w ≤ 731) (hw : w*79 ≤ 149*lo)
    (check : ∀ i : Fin hi, covers lo hi w i.val = true)
    {n j : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) (hj : 1 ≤ j) (hlt : j < n) :
    4 ≤ ((Icc 1 (cap n)).filter (Valid n j)).card := by
  have hb' : w ≤ 1024 := by omega
  have h := check ⟨n-j, by omega⟩
  have c := count_of_covers (gap := n-j) (j := j) (lo := lo) (hi := hi) (w := w)
    (by omega) (by omega) hj hm hp hb' h
  exact c.trans (shift_card (valid_of_word hlt (hhi.trans hm) hb') (by unfold cap; omega))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab78 : ∀ i : Fin 78, covers 71 78 129 i.val = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab99 : ∀ i : Fin 99, covers 79 99 149 i.val = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab104 : ∀ i : Fin 104, covers 100 104 167 i.val = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab158 : ∀ i : Fin 158, covers 105 158 197 i.val = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab370 : ∀ i : Fin 370, covers 159 370 257 i.val = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab640 : ∀ i : Fin 640, covers 371 640 347 i.val = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab1024 : ∀ i : Fin 1024, covers 641 1024 497 i.val = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem tab4096 : ∀ i : Fin 4096, covers 1025 4096 731 i.val = true := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem sharp_cap {B : ℕ} (h : 4 ≤ ((Icc 1 B).filter (Valid 3436 3360)).card) :
    731 ≤ B := by
  by_contra! hB
  have tab : ∀ i : Fin 731, P.testBit (6720+i.val) = true →
      P.testBit (6872+i.val) = true → i.val ∈ ({197, 257, 587} : Finset ℕ) := by
    decide +kernel
  have sub : (Icc 1 B).filter (Valid 3436 3360) ⊆ ({197, 257, 587} : Finset ℕ) := by
    intro d hd
    obtain ⟨h₁, _, h₂, h₃⟩ := mem_filter.mp hd
    have := (mem_Icc.mp h₁).2
    exact tab ⟨d, by omega⟩ ((bit_P (by unfold bound; omega : 6720+d < bound)).mpr h₂)
      ((bit_P (by unfold bound; omega : 6872+d < bound)).mpr h₃)
  exact (show ¬ 4 ≤ ({197, 257, 587} : Finset ℕ).card by decide)
    (h.trans (card_le_card sub))

theorem four {n j : ℕ} (lo : 71 ≤ n) (hi : n ≤ 4096) (hj : 1 ≤ j) (hlt : j < n) :
    4 ≤ ((Icc 1 (cap n)).filter (Valid n j)).card := by
  by_cases h78 : n ≤ 78
  · exact of_table (by decide) (by decide) (by decide) (by decide)
      tab78 (by omega) h78 hj hlt
  by_cases h99 : n ≤ 99
  · exact of_table (by decide) (by decide) (by decide) (by decide)
      tab99 (by omega) h99 hj hlt
  by_cases h104 : n ≤ 104
  · exact of_table (by decide) (by decide) (by decide) (by decide)
      tab104 (by omega) h104 hj hlt
  by_cases h158 : n ≤ 158
  · exact of_table (by decide) (by decide) (by decide) (by decide)
      tab158 (by omega) h158 hj hlt
  by_cases h370 : n ≤ 370
  · exact of_table (by decide) (by decide) (by decide) (by decide)
      tab370 (by omega) h370 hj hlt
  by_cases h640 : n ≤ 640
  · exact of_table (by decide) (by decide) (by decide) (by decide)
      tab640 (by omega) h640 hj hlt
  by_cases h1024 : n ≤ 1024
  · exact of_table (by decide) (by decide) (by decide) (by decide)
      tab1024 (by omega) h1024 hj hlt
  exact of_table (by decide) (by decide) (by decide) (by decide)
      tab4096 (by omega) hi hj hlt

theorem one_shift {n j : ℕ} (lo : 71 ≤ n) (hi : n ≤ 4096) (hj : 1 ≤ j) (hlt : j < n) :
    ∃ d : ℕ, 0 < d ∧ d < 2*n ∧ (2*j+d).Prime ∧ (2*n+d).Prime := by
  obtain ⟨d, hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (four lo hi hj hlt))
  obtain ⟨hb, hp, h₁, h₂⟩ := mem_filter.mp hd
  have := (mem_Icc.mp hb).2
  unfold cap at this
  exact ⟨d, hp, by omega, h₁, h₂⟩

end PrimeRun

theorem OMA.solution : OMA.R_oeis_a073316_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ j hj hlt
  exact PrimeRun.one_shift lo (by omega) hj hlt
