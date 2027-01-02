import OMAStatements.S_oeis_a165381_c2
import Mathlib

/-!
逐色证明割判据与有限状态计数等价。后半部分的转移表、数值证书和
幂级数论证改编自上游 oeis-a165381 的证明（VestigeClub）。
所有转移表与初值均针对下文证明正确的新状态重新由内核检查。
-/
namespace Strip
open OMA.S_oeis_a165381_c2 PowerSeries

/-- 当前层的标记为 u，整个条带用过的标记为 m。 -/
def Realizes (xs : List Bits) (u m : Bits) : Prop :=
  ∃ us, respects xs us ∧ us.headD emptyBits = u ∧ marksUsed xs us = m

theorem realize_cons (x : Bits) (xs : List Bits) (u m : Bits) :
    Realizes (x :: xs) u m ↔ ∃ v w, Realizes xs v w ∧
      localCut x (xs.headD emptyBits) u v ∧ includeMarks x u w = m := by
  constructor
  · rintro ⟨_ | ⟨t, ts⟩, h, hu, hm⟩
    · exact False.elim h
    change t = u at hu
    subst t
    exact ⟨_, _, ⟨ts, h.2, rfl, rfl⟩, h.1, hm⟩
  · rintro ⟨v, w, ⟨us, h, rfl, rfl⟩, hl, hm⟩
    exact ⟨u :: us, ⟨hl,h⟩, rfl, hm⟩

/-- 发生度数冲突，或有一个非平凡割在边界上全为 false。
后一情形即使增添任意新层，也可把割延伸为非平凡割。 -/
def Lost (xs : List Bits) := ¬ degreeOK xs ∨ Realizes xs emptyBits bothBits

theorem lost_cons (x : Bits) {xs : List Bits} (h : Lost xs) : Lost (x :: xs) := by
  rcases h with h | h
  · exact Or.inl fun a => h a.2
  · right
    apply (realize_cons ..).2
    exact ⟨_, _, h, by simp [localCut, emptyBits], rfl⟩

inductive Mode where
  | fresh | closed | inner | outer | separate | joined | innerFull | joinedFull | bad
  deriving DecidableEq

open Mode
def iBit : Bits := (true,false)
def oBit : Bits := (false,true)

def face : Mode → Bits
  | Mode.inner | innerFull => iBit
  | outer => oBit
  | separate | joined | joinedFull => bothBits
  | _ => emptyBits

def full : Mode → Bool
  | innerFull | joinedFull => true
  | _ => false

/-- 列出所有可行的 (边界标记, 全局标记集)。分离的两个边界点
能独立赋值。已连接的两个点只能同时取相同的值。 -/
def profile (s : Mode) : List (Bits × Bits) :=
  match s with
  | fresh => [(emptyBits,emptyBits)]
  | separate => [(emptyBits,iBit), (bothBits,oBit), (iBit,bothBits), (oBit,bothBits)]
  | _ => [(emptyBits,iBit), (face s,oBit)]

def step (s : Mode) (x : Bits) : Mode :=
  if s = bad then bad
  else if full s && x == bothBits then bad
  else if x = emptyBits then
    if s = separate then bad else if s = fresh then fresh else closed
  else if s = closed then bad
  else if !x.1 then
    if s = separate ∨ s = outer then bad else outer
  else if x.2 then
    if (face s).2 && (face s).1 then joinedFull
    else if (face s).1 then joined else separate
  else if (face s).2 && (face s).1 then innerFull else Mode.inner

def Sound (xs : List Bits) (s : Mode) : Prop :=
  if s = bad then Lost xs else
    degreeOK xs ∧ xs.headD emptyBits = face s ∧ centerAndNext xs = full s ∧
    ∀ u m, Realizes xs u m ↔ (u,m) ∈ profile s

def Extend (s : Mode) (x u m : Bits) : Prop :=
  ∃ z ∈ profile s, localCut x (face s) u z.1 ∧ includeMarks x u z.2 = m

instance (s : Mode) (x u m : Bits) : Decidable (Extend s x u m) := by
  unfold Extend localCut
  exact decidable_of_iff ((profile s).any (fun z => decide
    (((u.1 → x.1) ∧ (u.2 → x.2) ∧
      (x.1 → (face s).1 → u.1 = z.1.1) ∧ (x.1 → (face s).2 → u.1 = z.1.2) ∧
      (x.2 → (face s).1 → u.2 = z.1.1)) ∧ includeMarks x u z.2 = m)) = true)
    (by simp only [List.any_eq_true, decide_eq_true_eq])

theorem testIf (P : Prop) [Decidable P] (A B : Prop) :
    (if P then A else B) ↔ ((P → A) ∧ (¬P → B)) := by
  by_cases h : P <;> simp [h]

set_option synthInstance.maxSize 4096 in
theorem table (s : Mode) : ∀ a b : Bool, s ≠ bad →
    let x := (a,b)
    let t := step s x
    if t = bad then (x = bothBits ∧ full s = true) ∨ Extend s x emptyBits bothBits
    else
      ¬ (x = bothBits ∧ full s = true) ∧ x = face t ∧
      (a && (face s == bothBits)) = full t ∧
      ∀ i j k l : Bool, Extend s x (i,j) (k,l) ↔ ((i,j),(k,l)) ∈ profile t := by
  simp only [testIf]
  cases s <;> decide +kernel

theorem sound_cons (x : Bits) {xs : List Bits} {s : Mode} (h : Sound xs s) :
    Sound (x :: xs) (step s x) := by
  by_cases hb : s = bad
  · subst s
    rw [Sound, if_pos rfl] at h
    rw [Sound, if_pos (show step bad x = bad by rfl)]
    exact lost_cons x h
  rw [Sound, if_neg hb] at h
  obtain ⟨hd,hf,hn,hp⟩ := h
  have he (u m : Bits) : Realizes (x :: xs) u m ↔ Extend s x u m := by
    rw [realize_cons, hf]
    simp only [hp]
    constructor
    · rintro ⟨v,w,hw,hl,hm⟩
      exact ⟨(v,w),hw,hl,hm⟩
    · rintro ⟨⟨v,w⟩,hw,hl,hm⟩
      exact ⟨v,w,hw,hl,hm⟩
  obtain ⟨a,b⟩ := x
  have ht := table s a b hb
  dsimp only at ht
  unfold Sound
  split <;> rename_i hstep
  · rw [if_pos hstep] at ht
    rcases ht with hdeg | hcut
    · left
      rw [degreeOK, hn]
      exact fun q => q.1 hdeg
    · exact Or.inr ((he ..).2 hcut)
  · rw [if_neg hstep] at ht
    refine ⟨by rw [degreeOK, hn]; exact ⟨ht.1,hd⟩, ht.2.1, ?_, ?_⟩
    · change (a && (xs.headD emptyBits == bothBits)) = _
      rw [hf]
      exact ht.2.2.1
    · rintro ⟨i,j⟩ ⟨k,l⟩
      exact (he ..).trans (ht.2.2.2 i j k l)

def scan : List Bits → Mode
  | [] => fresh
  | x :: xs => step (scan xs) x

theorem sound_scan (xs : List Bits) : Sound xs (scan xs) := by
  induction xs with
  | nil =>
    rw [scan, Sound, if_neg (by decide)]
    refine ⟨True.intro, rfl, rfl, ?_⟩
    intro u m
    constructor
    · rintro ⟨_ | ⟨v,vs⟩, h, rfl, rfl⟩
      · exact List.mem_cons_self
      · exact False.elim h
    · simp only [profile, List.mem_singleton, Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact ⟨[], True.intro, rfl, rfl⟩
  | cons x xs ih => exact sound_cons x ih

def good (s : Mode) : Bool := decide (s ≠ bad ∧ s ≠ separate)

theorem scan_correct (xs : List Bits) : legalColor xs ↔ good (scan xs) = true := by
  have h := sound_scan xs
  generalize scan xs = s at h ⊢
  rw [Sound] at h
  split at h
  · subst s
    constructor
    · rintro ⟨hc,hd⟩
      exfalso
      rcases h with h | ⟨us,hr,_,hm⟩
      · exact h hd
      exact hc ⟨us,hr,hm⟩
    · simp [good]
  · rename_i hs
    have hp := h.2.2.2
    have hc : Connected xs ↔ ¬ ∃ u, (u,bothBits) ∈ profile s := by
      constructor
      · rintro ha ⟨u,hu⟩
        obtain ⟨us,hr,_,hm⟩ := (hp ..).2 hu
        exact ha ⟨us,hr,hm⟩
      · rintro ha ⟨us,hr,hm⟩
        exact ha ⟨_, (hp ..).1 ⟨us,hr,rfl,hm⟩⟩
    rw [legalColor, hc, and_iff_left h.1]
    cases s <;> simp_all [profile, good, bothBits, iBit, oBit, emptyBits, ne_eq]

abbrev St := Mode × Mode × Mode × Mode

def state (b : Board) : St :=
  (scan (b.map (occupied 1)), scan (b.map (occupied 2)),
   scan (b.map (occupied 3)), scan (b.map (occupied 4)))

def advance (s : St) (x : Layer) : St :=
  (step s.1 (occupied 1 x), step s.2.1 (occupied 2 x),
   step s.2.2.1 (occupied 3 x), step s.2.2.2 (occupied 4 x))

def live (s : St) : Bool :=
  decide (s.1 ≠ bad ∧ s.2.1 ≠ bad ∧ s.2.2.1 ≠ bad ∧ s.2.2.2 ≠ bad)

def accept (s : St) : Bool :=
  good s.1 && good s.2.1 && good s.2.2.1 && good s.2.2.2

theorem valid_iff (b : Board) : Valid b ↔ accept (state b) = true := by
  simp only [Valid, scan_correct, state, accept, Bool.and_eq_true, and_assoc]

theorem accept_live {s : St} (h : accept s = true) : live s = true := by
  simp only [accept, Bool.and_eq_true, good, decide_eq_true_eq] at h
  exact decide_eq_true ⟨h.1.1.1.1,h.1.1.2.1,h.1.2.1,h.2.1⟩

theorem prev_live {s : St} {x : Layer} (h : live (advance s x) = true) :
    live s = true := by
  have back {t : Mode} {u : Bits} (ht : step t u ≠ bad) : t ≠ bad := by
    rintro rfl
    exact ht rfl
  unfold live at h ⊢
  have h := of_decide_eq_true h
  apply decide_eq_true
  exact ⟨back h.1,back h.2.1,back h.2.2.1,back h.2.2.2⟩

def keep (s : St) : List St := if live s then [s] else []

def nextLayer (s : St) (p : Phase) : List St :=
  p.flatMap fun x => keep (advance s x)

def run : List Phase → List St
  | [] => [(fresh,fresh,fresh,fresh)]
  | p :: ps => (run ps).flatMap fun s => nextLayer s p

theorem keep_next (p : Phase) (s : St) :
    ((keep s).flatMap fun t => nextLayer t p) = nextLayer s p := by
  by_cases h : live s = true
  · simp [keep,h]
  simp [keep, h, nextLayer, show ∀ x, ¬live (advance s x) = true from fun _ => mt prev_live h]

/-- 每个染色按其实际出现次数贡献一个状态。只剪去无法补救的染色。 -/
theorem run_eq (ps : List Phase) :
    run ps = (boards ps).flatMap (fun b => keep (state b)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [run, ih, boards, List.flatMap_assoc, List.flatMap_assoc]
    simp only [keep_next, List.flatMap_map]
    rfl

def score (s : St) : ℕ := if accept s then 1 else 0

open scoped Classical in
theorem sum_boards (bs : List Board) :
    (((bs.flatMap fun b => keep (state b))).map score).sum =
      (bs.filter fun b => decide (Valid b)).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.filter_cons]
    by_cases h : accept (state b) = true
    · simp [valid_iff, h, keep, accept_live h, score, Nat.add_comm]
    · cases hl : live (state b) <;> simp [valid_iff, h, keep, hl, score]

theorem count_run (ps : List Phase) :
    countBoards ps = ((run ps.reverse).map score).sum := by
  rw [run_eq, sum_boards]
  rfl

def weight : List Phase → St → ℕ
  | [], s => score s
  | p :: ps, s => ((nextLayer s p).map (weight ps)).sum

theorem total_next (ss : List St) (p : Phase) (ps : List Phase) :
    ((ss.flatMap fun s => nextLayer s p).map (weight ps)).sum =
      (ss.map (weight (p :: ps))).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, weight]

theorem cut_count (ps qs : List Phase) :
    countBoards (ps ++ qs) = ((run ps.reverse).map (weight qs)).sum := by
  induction qs generalizing ps with
  | nil => rw [List.append_nil, count_run]; rfl
  | cons p qs ih =>
    rw [show ps ++ p :: qs = (ps ++ [p]) ++ qs by simp, ih,
      List.reverse_append, List.reverse_singleton, List.singleton_append, run, total_next]

def starterStates := run top.reverse
def nl (s : St) := nextLayer s freeLayer
def finish := weight bottom
def ways (k : ℕ) := weight (List.replicate k freeLayer ++ bottom)
def b (j : ℕ) : ℕ := (starterStates.map (ways j)).sum

theorem a_b (k : ℕ) : a (k + 3) = b (2 * k) := by
  rw [a, List.append_assoc, cut_count]
  rfl

theorem ways_succ (k : ℕ) (s : St) :
    ways (k + 1) s = ((nl s).map (ways k)).sum := by
  unfold ways
  rw [List.replicate_succ, List.cons_append, weight]
  rfl

theorem a2 : a 2 = 37 := by rw [a, count_run]; decide +kernel
/- 以下证书只需检查有限个四元组。用十进制位作数值表的索引。
每个状态的数值和所有后继仍由 Lean 从定义逐一核对。 -/
def digit : Mode → ℕ
  | fresh => 0
  | closed => 1
  | Mode.inner => 2
  | outer => 3
  | separate => 4
  | joined => 5
  | innerFull => 6
  | joinedFull => 7
  | bad => 8

def key (s : St) := digit s.1 + 10 * digit s.2.1 +
  100 * digit s.2.2.1 + 1000 * digit s.2.2.2

def s7 : St := (outer, Mode.inner, fresh, fresh)
def s11 : St := (Mode.inner, outer, fresh, fresh)
def s37 : St := (closed, separate, fresh, fresh)
def s38 : St := (closed, outer, Mode.inner, fresh)
def s39 : St := (closed, outer, fresh, Mode.inner)
def s42 : St := (closed, Mode.inner, outer, fresh)
def s47 : St := (closed, Mode.inner, fresh, outer)
def s56 : St := (separate, closed, fresh, fresh)
def s58 : St := (outer, closed, Mode.inner, fresh)
def s59 : St := (outer, closed, fresh, Mode.inner)
def s66 : St := (Mode.inner, closed, outer, fresh)
def s71 : St := (Mode.inner, closed, fresh, outer)
def s93 : St := (closed, closed, separate, fresh)
def s94 : St := (closed, closed, outer, Mode.inner)
def s98 : St := (closed, closed, Mode.inner, outer)
def s99 : St := (closed, closed, fresh, separate)
def s107 : St := (outer, Mode.inner, closed, fresh)
def s111 : St := (Mode.inner, outer, closed, fresh)
def s137 : St := (closed, separate, closed, fresh)
def s139 : St := (closed, outer, closed, Mode.inner)
def s147 : St := (closed, Mode.inner, closed, outer)
def s156 : St := (separate, closed, closed, fresh)
def s159 : St := (outer, closed, closed, Mode.inner)
def s171 : St := (Mode.inner, closed, closed, outer)
def s199 : St := (closed, closed, closed, separate)
def s207 : St := (outer, Mode.inner, fresh, closed)
def s211 : St := (Mode.inner, outer, fresh, closed)
def s237 : St := (closed, separate, fresh, closed)
def s238 : St := (closed, outer, Mode.inner, closed)
def s242 : St := (closed, Mode.inner, outer, closed)
def s256 : St := (separate, closed, fresh, closed)
def s258 : St := (outer, closed, Mode.inner, closed)
def s266 : St := (Mode.inner, closed, outer, closed)
def s293 : St := (closed, closed, separate, closed)
def s337 : St := (closed, separate, closed, closed)
def s356 : St := (separate, closed, closed, closed)
def s437 : St := (closed, joined, fresh, fresh)
def s456 : St := (joined, closed, fresh, fresh)
def s493 : St := (closed, closed, joined, fresh)
def s499 : St := (closed, closed, fresh, joined)
def s537 : St := (closed, joined, closed, fresh)
def s556 : St := (joined, closed, closed, fresh)
def s599 : St := (closed, closed, closed, joined)
def s637 : St := (closed, joined, fresh, closed)
def s656 : St := (joined, closed, fresh, closed)
def s693 : St := (closed, closed, joined, closed)
def s737 : St := (closed, joined, closed, closed)
def s756 : St := (joined, closed, closed, closed)
def s811 : St := (innerFull, outer, fresh, fresh)
def s838 : St := (closed, outer, innerFull, fresh)
def s839 : St := (closed, outer, fresh, innerFull)
def s842 : St := (closed, innerFull, outer, fresh)
def s847 : St := (closed, innerFull, fresh, outer)
def s866 : St := (innerFull, closed, outer, fresh)
def s871 : St := (innerFull, closed, fresh, outer)
def s894 : St := (closed, closed, outer, innerFull)
def s898 : St := (closed, closed, innerFull, outer)
def s939 : St := (closed, outer, closed, innerFull)
def s947 : St := (closed, innerFull, closed, outer)
def s971 : St := (innerFull, closed, closed, outer)
def s1038 : St := (closed, outer, innerFull, closed)
def s1042 : St := (closed, innerFull, outer, closed)
def s1066 : St := (innerFull, closed, outer, closed)
def s1237 : St := (closed, joinedFull, fresh, fresh)
def s1256 : St := (joinedFull, closed, fresh, fresh)
def s1293 : St := (closed, closed, joinedFull, fresh)
def s1299 : St := (closed, closed, fresh, joinedFull)
def s1337 : St := (closed, joinedFull, closed, fresh)
def s1356 : St := (joinedFull, closed, closed, fresh)
def s1399 : St := (closed, closed, closed, joinedFull)
def s1437 : St := (closed, joinedFull, fresh, closed)
def s1456 : St := (joinedFull, closed, fresh, closed)
def s1493 : St := (closed, closed, joinedFull, closed)
def s1537 : St := (closed, joinedFull, closed, closed)
def s1556 : St := (joinedFull, closed, closed, closed)

def SX : List (St × List St) := [
  (s7, [s56, s11, s66, s71, s437, s42, s47, s38, s93, s98, s39, s94, s99]),
  (s11, [s456, s66, s71, s7, s37, s42, s47, s58, s93, s98, s59, s94, s99]),
  (s37, [s1237, s842, s847]),
  (s38, [s137, s42, s147, s493, s98, s94, s199]),
  (s39, [s237, s242, s47, s293, s98, s94, s499]),
  (s42, [s537, s147, s38, s93, s98, s139, s199]),
  (s47, [s637, s242, s238, s293, s39, s94, s99]),
  (s56, [s1256, s866, s871]),
  (s58, [s156, s66, s171, s493, s98, s94, s199]),
  (s59, [s256, s266, s71, s293, s98, s94, s499]),
  (s66, [s556, s171, s58, s93, s98, s159, s199]),
  (s71, [s656, s266, s258, s293, s59, s94, s99]),
  (s93, [s1293, s898]),
  (s94, [s293, s98, s599]),
  (s98, [s693, s94, s199]),
  (s99, [s894, s1299]),
  (s107, [s156, s111, s171, s537, s147, s139, s199]),
  (s111, [s556, s171, s107, s137, s147, s159, s199]),
  (s137, [s1337, s947]),
  (s139, [s337, s147, s599]),
  (s147, [s737, s139, s199]),
  (s156, [s1356, s971]),
  (s159, [s356, s171, s599]),
  (s171, [s756, s159, s199]),
  (s199, [s1399]),
  (s207, [s256, s211, s266, s637, s242, s238, s293]),
  (s211, [s656, s266, s207, s237, s242, s258, s293]),
  (s237, [s1437, s1042]),
  (s238, [s337, s242, s693]),
  (s242, [s737, s238, s293]),
  (s256, [s1456, s1066]),
  (s258, [s356, s266, s693]),
  (s266, [s756, s258, s293]),
  (s293, [s1493]),
  (s337, [s1537]),
  (s356, [s1556]),
  (s437, [s1237, s842, s847, s38, s93, s98, s39, s94, s99]),
  (s456, [s1256, s866, s871, s58, s93, s98, s59, s94, s99]),
  (s493, [s1293, s898, s94, s199]),
  (s499, [s293, s98, s894, s1299]),
  (s537, [s1337, s947, s139, s199]),
  (s556, [s1356, s971, s159, s199]),
  (s599, [s1399]),
  (s637, [s1437, s1042, s238, s293]),
  (s656, [s1456, s1066, s258, s293]),
  (s693, [s1493]),
  (s737, [s1537]),
  (s756, [s1556]),
  (s811, [s66, s71, s7, s37, s42, s47, s58, s93, s98, s59, s94, s99]),
  (s838, [s137, s42, s147, s98, s94, s199]),
  (s839, [s237, s242, s47, s293, s98, s94]),
  (s842, [s147, s38, s93, s98, s139, s199]),
  (s847, [s242, s238, s293, s39, s94, s99]),
  (s866, [s171, s58, s93, s98, s159, s199]),
  (s871, [s266, s258, s293, s59, s94, s99]),
  (s894, [s293, s98]),
  (s898, [s94, s199]),
  (s939, [s337, s147]),
  (s947, [s139, s199]),
  (s971, [s159, s199]),
  (s1038, [s337, s242]),
  (s1042, [s238, s293]),
  (s1066, [s258, s293]),
  (s1237, [s842, s847, s38, s93, s98, s39, s94, s99]),
  (s1256, [s866, s871, s58, s93, s98, s59, s94, s99]),
  (s1293, [s898, s94, s199]),
  (s1299, [s293, s98, s894]),
  (s1337, [s947, s139, s199]),
  (s1356, [s971, s159, s199]),
  (s1399, []),
  (s1437, [s1042, s238, s293]),
  (s1456, [s1066, s258, s293]),
  (s1493, []),
  (s1537, []),
  (s1556, [])]

def S : List St := SX.map Prod.fst

theorem SX_ok : ∀ p ∈ SX, nl p.1 = p.2 := by decide +kernel

theorem closed0 : ∀ p ∈ SX, ∀ x ∈ p.2, x ∈ S := by decide +kernel

theorem mem_S {s : St} (hs : s ∈ S) : (s, nl s) ∈ SX := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
  rw [SX_ok p hp]; exact hp

theorem closedOnS : ∀ s ∈ S, ∀ x ∈ nl s, x ∈ S := by
  intro s hs x hx
  exact closed0 _ (mem_S hs) x hx

theorem viaSX {f g : St → ℕ} (h : ∀ p ∈ SX, (p.2.map f).sum = g p.1) :
    ∀ s ∈ S, ((nl s).map f).sum = g s := fun _ hs => h _ (mem_S hs)

def lk (l : List (ℕ × ℕ)) (s : St) : ℕ := (l.lookup (key s)).getD 0

theorem lift {k : ℕ} {f g : St → ℕ} (hf : ∀ s ∈ S, ways k s = f s)
    (hg : ∀ s ∈ S, ((nl s).map f).sum = g s) : ∀ s ∈ S, ways (k + 1) s = g s := by
  intro s hs
  rw [ways_succ, ← hg s hs]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact hf x (closedOnS s hs x hx)

def T0 : List (ℕ × ℕ) := [(23, 25), (32, 25), (41, 8), (231, 17), (2031, 2), (321, 3), (3021, 2), (14, 8), (213, 17), (2013, 2), (312, 3), (3012, 2), (411, 3), (3211, 2), (4011, 1), (51, 13), (15, 13), (511, 5), (5011, 1), (36, 25), (631, 12), (6031, 2), (361, 3), (3061, 2), (316, 3), (3016, 2), (3611, 2), (71, 13), (17, 13), (711, 2), (7011, 1)]

def T1 : List (ℕ × ℕ) := [(23, 81), (32, 81), (41, 18), (231, 10), (2031, 5), (321, 22), (3021, 3), (14, 18), (213, 10), (2013, 5), (312, 22), (3012, 3), (411, 4), (2311, 2), (4011, 1), (51, 43), (15, 43), (511, 4), (5011, 3), (36, 68), (631, 5), (6031, 4), (361, 22), (3061, 3), (316, 22), (3016, 3), (6311, 2), (71, 30), (17, 30), (711, 2), (7011, 2)]

def T2 : List (ℕ × ℕ) := [(23, 214), (32, 214), (41, 55), (231, 28), (2031, 8), (321, 14), (3021, 8), (14, 55), (213, 28), (2013, 8), (312, 14), (3012, 8), (411, 2), (3211, 2), (4011, 4), (51, 77), (15, 77), (511, 4), (5011, 4), (36, 171), (631, 24), (6031, 5), (361, 14), (3061, 8), (316, 14), (3016, 8), (3611, 2), (71, 47), (17, 47), (711, 2), (7011, 2)]

def T3 : List (ℕ × ℕ) := [(23, 434), (32, 434), (41, 69), (231, 20), (2031, 14), (321, 32), (3021, 12), (14, 69), (213, 20), (2013, 14), (312, 32), (3012, 12), (411, 4), (2311, 2), (4011, 2), (51, 113), (15, 113), (511, 4), (5011, 4), (36, 357), (631, 16), (6031, 10), (361, 32), (3061, 12), (316, 32), (3016, 12), (6311, 2), (71, 66), (17, 66), (711, 2), (7011, 2)]

def T4 : List (ℕ × ℕ) := [(23, 746), (32, 746), (41, 110), (231, 38), (2031, 18), (321, 24), (3021, 18), (14, 110), (213, 38), (2013, 18), (312, 24), (3012, 18), (411, 2), (3211, 2), (4011, 4), (51, 152), (15, 152), (511, 4), (5011, 4), (36, 633), (631, 34), (6031, 14), (361, 24), (3061, 18), (316, 24), (3016, 18), (3611, 2), (71, 86), (17, 86), (711, 2), (7011, 2)]

def T5 : List (ℕ × ℕ) := [(23, 1156), (32, 1156), (41, 128), (231, 30), (2031, 24), (321, 42), (3021, 22), (14, 128), (213, 30), (2013, 24), (312, 42), (3012, 22), (411, 4), (2311, 2), (4011, 2), (51, 192), (15, 192), (511, 4), (5011, 4), (36, 1004), (631, 26), (6031, 20), (361, 42), (3061, 22), (316, 42), (3016, 22), (6311, 2), (71, 106), (17, 106), (711, 2), (7011, 2)]

def T6 : List (ℕ × ℕ) := [(23, 1666), (32, 1666), (41, 170), (231, 48), (2031, 28), (321, 34), (3021, 28), (14, 170), (213, 48), (2013, 28), (312, 34), (3012, 28), (411, 2), (3211, 2), (4011, 4), (51, 232), (15, 232), (511, 4), (5011, 4), (36, 1474), (631, 44), (6031, 24), (361, 34), (3061, 28), (316, 34), (3016, 28), (3611, 2), (71, 126), (17, 126), (711, 2), (7011, 2)]

def T7 : List (ℕ × ℕ) := [(23, 2276), (32, 2276), (41, 188), (231, 40), (2031, 34), (321, 52), (3021, 32), (14, 188), (213, 40), (2013, 34), (312, 52), (3012, 32), (411, 4), (2311, 2), (4011, 2), (51, 272), (15, 272), (511, 4), (5011, 4), (36, 2044), (631, 36), (6031, 30), (361, 52), (3061, 32), (316, 52), (3016, 32), (6311, 2), (71, 146), (17, 146), (711, 2), (7011, 2)]

def T8 : List (ℕ × ℕ) := [(23, 2986), (32, 2986), (41, 230), (231, 58), (2031, 38), (321, 44), (3021, 38), (14, 230), (213, 58), (2013, 38), (312, 44), (3012, 38), (411, 2), (3211, 2), (4011, 4), (51, 312), (15, 312), (511, 4), (5011, 4), (36, 2714), (631, 54), (6031, 34), (361, 44), (3061, 38), (316, 44), (3016, 38), (3611, 2), (71, 166), (17, 166), (711, 2), (7011, 2)]

def T9 : List (ℕ × ℕ) := [(23, 3796), (32, 3796), (41, 248), (231, 50), (2031, 44), (321, 62), (3021, 42), (14, 248), (213, 50), (2013, 44), (312, 62), (3012, 42), (411, 4), (2311, 2), (4011, 2), (51, 352), (15, 352), (511, 4), (5011, 4), (36, 3484), (631, 46), (6031, 40), (361, 62), (3061, 42), (316, 62), (3016, 42), (6311, 2), (71, 186), (17, 186), (711, 2), (7011, 2)]

def T10 : List (ℕ × ℕ) := [(23, 4706), (32, 4706), (41, 290), (231, 68), (2031, 48), (321, 54), (3021, 48), (14, 290), (213, 68), (2013, 48), (312, 54), (3012, 48), (411, 2), (3211, 2), (4011, 4), (51, 392), (15, 392), (511, 4), (5011, 4), (36, 4354), (631, 64), (6031, 44), (361, 54), (3061, 48), (316, 54), (3016, 48), (3611, 2), (71, 206), (17, 206), (711, 2), (7011, 2)]

def T11 : List (ℕ × ℕ) := [(23, 5716), (32, 5716), (41, 308), (231, 60), (2031, 54), (321, 72), (3021, 52), (14, 308), (213, 60), (2013, 54), (312, 72), (3012, 52), (411, 4), (2311, 2), (4011, 2), (51, 432), (15, 432), (511, 4), (5011, 4), (36, 5324), (631, 56), (6031, 50), (361, 72), (3061, 52), (316, 72), (3016, 52), (6311, 2), (71, 226), (17, 226), (711, 2), (7011, 2)]

set_option maxHeartbeats 2000000 in
theorem L0 : ∀ s ∈ S, ways 0 s = lk T0 s := by
  have h : ∀ s ∈ S, finish s = lk T0 s := by decide +kernel
  intro s hs; exact h s hs

theorem C1 : ∀ s ∈ S, ((nl s).map (lk T0)).sum = lk T1 s :=
  viaSX (g := lk T1) (by decide +kernel)

theorem L1 : ∀ s ∈ S, ways 1 s = lk T1 s := lift L0 C1

theorem C2 : ∀ s ∈ S, ((nl s).map (lk T1)).sum = lk T2 s :=
  viaSX (g := lk T2) (by decide +kernel)

theorem L2 : ∀ s ∈ S, ways 2 s = lk T2 s := lift L1 C2

theorem C3 : ∀ s ∈ S, ((nl s).map (lk T2)).sum = lk T3 s :=
  viaSX (g := lk T3) (by decide +kernel)

theorem L3 : ∀ s ∈ S, ways 3 s = lk T3 s := lift L2 C3

theorem C4 : ∀ s ∈ S, ((nl s).map (lk T3)).sum = lk T4 s :=
  viaSX (g := lk T4) (by decide +kernel)

theorem L4 : ∀ s ∈ S, ways 4 s = lk T4 s := lift L3 C4

theorem C5 : ∀ s ∈ S, ((nl s).map (lk T4)).sum = lk T5 s :=
  viaSX (g := lk T5) (by decide +kernel)

theorem L5 : ∀ s ∈ S, ways 5 s = lk T5 s := lift L4 C5

theorem C6 : ∀ s ∈ S, ((nl s).map (lk T5)).sum = lk T6 s :=
  viaSX (g := lk T6) (by decide +kernel)

theorem L6 : ∀ s ∈ S, ways 6 s = lk T6 s := lift L5 C6

theorem C7 : ∀ s ∈ S, ((nl s).map (lk T6)).sum = lk T7 s :=
  viaSX (g := lk T7) (by decide +kernel)

theorem L7 : ∀ s ∈ S, ways 7 s = lk T7 s := lift L6 C7

theorem C8 : ∀ s ∈ S, ((nl s).map (lk T7)).sum = lk T8 s :=
  viaSX (g := lk T8) (by decide +kernel)

theorem L8 : ∀ s ∈ S, ways 8 s = lk T8 s := lift L7 C8

theorem C9 : ∀ s ∈ S, ((nl s).map (lk T8)).sum = lk T9 s :=
  viaSX (g := lk T9) (by decide +kernel)

theorem L9 : ∀ s ∈ S, ways 9 s = lk T9 s := lift L8 C9

theorem C10 : ∀ s ∈ S, ((nl s).map (lk T9)).sum = lk T10 s :=
  viaSX (g := lk T10) (by decide +kernel)

theorem L10 : ∀ s ∈ S, ways 10 s = lk T10 s := lift L9 C10

theorem C11 : ∀ s ∈ S, ((nl s).map (lk T10)).sum = lk T11 s :=
  viaSX (g := lk T11) (by decide +kernel)

theorem L11 : ∀ s ∈ S, ways 11 s = lk T11 s := lift L10 C11

theorem rec5 : ∀ s ∈ S, lk T11 s + 3 * lk T7 s = 3 * lk T9 s + lk T5 s := by
  decide +kernel

/-- 从第 5 层的向量等式出发，每次对所有后继求和，得到所有后续层的等式。 -/
theorem vrec : ∀ m : ℕ, ∀ s ∈ S,
    ways (m + 11) s + 3 * ways (m + 7) s = 3 * ways (m + 9) s + ways (m + 5) s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    rw [L11 s hs, L7 s hs, L9 s hs, L5 s hs]
    exact rec5 s hs
  | succ m ih =>
    intro s hs
    rw [show m + 1 + 11 = (m + 11) + 1 by ring, show m + 1 + 7 = (m + 7) + 1 by ring,
      show m + 1 + 9 = (m + 9) + 1 by ring, show m + 1 + 5 = (m + 5) + 1 by ring,
      ways_succ, ways_succ, ways_succ, ways_succ, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro x hx
    exact ih x (closedOnS s hs x hx)


theorem startS : ∀ s ∈ starterStates, s ∈ S := by decide +kernel

theorem brec (m : ℕ) : b (m + 11) + 3 * b (m + 7) = 3 * b (m + 9) + b (m + 5) := by
  unfold b
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  exact vrec m x (startS x hx)

theorem b_tab {j : ℕ} {T : List (ℕ × ℕ)} (h : ∀ s ∈ S, ways j s = lk T s) :
    b j = (starterStates.map (lk T)).sum := by
  unfold b
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  exact h x (startS x hx)


theorem a0 : a 0 = 0 := rfl
theorem a1 : a 1 = 0 := rfl
theorem a3 : a 3 = 285 := by rw [a_b 0, b_tab L0]; decide +kernel
theorem a4 : a 4 = 1012 := by rw [a_b 1, b_tab L2]; decide +kernel
theorem a5 : a 5 = 2467 := by rw [a_b 2, b_tab L4]; decide +kernel
theorem a6 : a 6 = 4708 := by rw [a_b 3, b_tab L6]; decide +kernel
theorem a7 : a 7 = 7748 := by rw [a_b 4, b_tab L8]; decide +kernel
theorem a8 : a 8 = 11588 := by rw [a_b 5, b_tab L10]; decide +kernel

theorem arec (m : ℕ) : a (m + 9) + 3 * a (m + 7) = 3 * a (m + 8) + a (m + 6) := by
  rw [show m + 9 = (m + 6) + 3 by ring, show m + 7 = (m + 4) + 3 by ring,
    show m + 8 = (m + 5) + 3 by ring, show m + 6 = (m + 3) + 3 by ring, a_b, a_b, a_b, a_b]
  have := brec (2 * m + 1)
  rw [show 2 * m + 1 + 11 = 2 * (m + 6) by ring, show 2 * m + 1 + 7 = 2 * (m + 4) by ring,
    show 2 * m + 1 + 9 = 2 * (m + 5) by ring, show 2 * m + 1 + 5 = 2 * (m + 3) by ring] at this
  exact this

theorem arecQ (m : ℕ) : (a (m + 9) : ℚ) = 3 * a (m + 8) - 3 * a (m + 7) + a (m + 6) := by
  have h := arec m
  have h' : ((a (m + 9) + 3 * a (m + 7) : ℕ) : ℚ) = ((3 * a (m + 8) + a (m + 6) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  linarith

theorem closed_form : ∀ n : ℕ, 5 < n → (a n : ℚ) = 4 * (817 - 540 * (n : ℚ) + 100 * (n : ℚ) ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n by omega) with rfl | rfl | rfl | h9
    · rw [a6]; norm_num
    · rw [a7]; norm_num
    · rw [a8]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      rw [arecQ, ih (m + 8) (by omega) (by omega), ih (m + 7) (by omega) (by omega),
        ih (m + 6) (by omega) (by omega)]
      push_cast
      ring

theorem part3 : ∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
    show m + 9 - 3 = m + 6 by omega]
  exact arecQ m

theorem part1 : (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^3 =
       X^2 * (37 + 174*X + 268*X^2 + 249*X^3 + 58*X^4 + 13*X^5 + X^6)) := by
  intro X
  have hv0 : (a 0 : ℚ) = 0 := by rw [a0]; norm_num
  have hv1 : (a 1 : ℚ) = 0 := by rw [a1]; norm_num
  have hv2 : (a 2 : ℚ) = 37 := by rw [a2]; norm_num
  have hv3 : (a 3 : ℚ) = 285 := by rw [a3]; norm_num
  have hv4 : (a 4 : ℚ) = 1012 := by rw [a4]; norm_num
  have hv5 : (a 5 : ℚ) = 2467 := by rw [a5]; norm_num
  have hv6 : (a 6 : ℚ) = 4708 := by rw [a6]; norm_num
  have hv7 : (a 7 : ℚ) = 7748 := by rw [a7]; norm_num
  have hv8 : (a 8 : ℚ) = 11588 := by rw [a8]; norm_num
  have hrec := arecQ
  generalize a = A at hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hrec ⊢
  simp only [X]
  set Fs := PowerSeries.mk (fun n => (A n : ℚ)) with hFs
  rw [show Fs * (1 - PowerSeries.X) ^ 3 = Fs - 3 * (Fs * PowerSeries.X ^ 1) +
    3 * (Fs * PowerSeries.X ^ 2) - Fs * PowerSeries.X ^ 3 by ring]
  rw [show (PowerSeries.X ^ 2 * (37 + 174 * PowerSeries.X + 268 * PowerSeries.X ^ 2 +
      249 * PowerSeries.X ^ 3 + 58 * PowerSeries.X ^ 4 + 13 * PowerSeries.X ^ 5 +
      PowerSeries.X ^ 6) : PowerSeries ℚ) =
    37 * PowerSeries.X ^ 2 + 174 * PowerSeries.X ^ 3 + 268 * PowerSeries.X ^ 4 +
      249 * PowerSeries.X ^ 5 + 58 * PowerSeries.X ^ 6 + 13 * PowerSeries.X ^ 7 +
      PowerSeries.X ^ 8 by ring]
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm,
    show (37 : PowerSeries ℚ) = C (37 : ℚ) from (map_ofNat C 37).symm,
    show (174 : PowerSeries ℚ) = C (174 : ℚ) from (map_ofNat C 174).symm,
    show (268 : PowerSeries ℚ) = C (268 : ℚ) from (map_ofNat C 268).symm,
    show (249 : PowerSeries ℚ) = C (249 : ℚ) from (map_ofNat C 249).symm,
    show (58 : PowerSeries ℚ) = C (58 : ℚ) from (map_ofNat C 58).symm,
    show (13 : PowerSeries ℚ) = C (13 : ℚ) from (map_ofNat C 13).symm]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mul_X_pow', hFs, coeff_mk]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n
    by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
  · norm_num [hv0]
  · norm_num [hv0, hv1]
  · norm_num [hv0, hv1, hv2]
  · norm_num [hv0, hv1, hv2, hv3]
  · norm_num [hv1, hv2, hv3, hv4]
  · norm_num [hv2, hv3, hv4, hv5]
  · norm_num [hv3, hv4, hv5, hv6]
  · norm_num [hv4, hv5, hv6, hv7]
  · norm_num [hv5, hv6, hv7, hv8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [show 1 ≤ m + 9 by omega, show m + 9 - 1 = m + 8 by omega,
      show 2 ≤ m + 9 by omega, show m + 9 - 2 = m + 7 by omega,
      show 3 ≤ m + 9 by omega, show m + 9 - 3 = m + 6 by omega,
      show m + 9 ≠ 2 by omega, show m + 9 ≠ 3 by omega, show m + 9 ≠ 4 by omega,
      show m + 9 ≠ 5 by omega, show m + 9 ≠ 6 by omega, show m + 9 ≠ 7 by omega,
      show m + 9 ≠ 8 by omega, if_true, if_false]
    rw [hrec m]; ring

end Strip

theorem OMA.solution : type_of% @OMA.S_oeis_a165381_c2.main :=
  ⟨Strip.part1, Strip.closed_form, Strip.part3⟩
