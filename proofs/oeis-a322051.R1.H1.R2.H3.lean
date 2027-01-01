import OMAReductions.R_oeis_a322051_R1_H1_R2
import Mathlib

/-! A bit-parallel evaluation of the knight automaton. Each move contributes a
shifted copy of the previous board. Two masks track the union of all copies
and the sites hit exactly once. The representation is needed only inside a
shrinking square, so the proof does not depend on any boundary convention. -/
-- Credit: @sashaMSU. Local update lemmas from @lucianotolomei in the parent.

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R2

namespace KnightCheck
private abbrev Pt := ℤ × ℤ
private def moves : List Pt :=
  [(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]

private def index (t : ℕ) (z : Pt) :=
  (12236 + 322*(t:ℤ) + z.1 + 160*z.2).toNat
private def shift (d : Pt) := (322 - d.1 - 160*d.2).toNat

private def masks (w : ℕ) : List Pt → ℕ × ℕ
  | [] => (0,0)
  | d::ds =>
    let m := masks w ds
    let x := w <<< shift d
    (x ||| m.1, (x ||| m.2) ^^^ (x &&& m.1))

private def board : ℕ → ℕ
  | 0 => 2^12236
  | t+1 => (board t <<< 322) ||| (masks (board t) moves).2

private def count (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count f n + f n

private def cell (q : ℕ × ℕ) : Pt := ((q.1:ℤ)-38,(q.2:ℤ)-38)
private def total (t : ℕ) :=
  count (fun x => count (fun y =>
    if (board t).testBit (index t (cell (x,y))) then 1 else 0) 77) 77

private def hits (w i : ℕ) (d : Pt) := (w <<< shift d).testBit i = true
private instance (w i : ℕ) (d : Pt) : Decidable (hits w i d) := by unfold hits; infer_instance

private lemma masks_spec (w i : ℕ) (ds : List Pt) (hd : ds.Nodup) :
    let k := (ds.toFinset.filter (hits w i)).card
    ((masks w ds).1.testBit i = true ↔ 0 < k) ∧
    ((masks w ds).2.testBit i = true ↔ k = 1) := by
  induction ds with
  | nil => simp [masks]
  | cons d ds ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨h₁,h₂⟩ := ih hd
    have hnot : d ∉ ds.toFinset.filter (hits w i) := by simp [hn]
    simp only [masks,List.toFinset_cons,filter_insert,Nat.testBit_or,Nat.testBit_xor,
      Nat.testBit_and]
    by_cases h : hits w i d
    · rw [if_pos h,card_insert_of_notMem hnot]
      unfold hits at h
      simp [h, Bool.eq_false_iff, h₁]
    · rw [if_neg h]
      have h' : (w <<< shift d).testBit i = false := Bool.eq_false_iff.mpr h
      simp [h',h₁,h₂]

private def box (r : ℤ) (z : Pt) : Prop :=
  -r ≤ z.1 ∧ z.1 ≤ r ∧ -r ≤ z.2 ∧ z.2 ≤ r

private lemma small {d : Pt} (h : d ∈ knight) : box 2 d := by
  simp [knight] at h
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num [box]

private lemma aligned (w t : ℕ) (z d : Pt)
    (hz : box (76-2*((t:ℤ)+1)) z) (hd : box 2 d) :
    (w <<< shift d).testBit (index (t+1) z) = w.testBit (index t (z+d)) := by
  rw [Nat.testBit_shiftLeft]
  unfold box at hz hd
  simp only [index,shift,Prod.fst_add,Prod.snd_add,Nat.cast_succ]
  rw [decide_eq_true (by omega), Bool.true_and]
  congr 1
  omega

private lemma correct (t : ℕ) (z : Pt) (hz : box (76-2*(t:ℤ)) z) :
    (board t).testBit (index t z) = true ↔ z ∈ gen t := by
  induction t generalizing z with
  | zero =>
    rw [board,Nat.testBit_two_pow,decide_eq_true_eq,gen,mem_singleton]
    simp only [index,Prod.ext_iff]
    unfold box at hz
    omega
  | succ t ih =>
    rw [board, Nat.testBit_or, Bool.or_eq_true, mem_gen_succ', nbr_card]
    rw [Nat.cast_succ] at hz
    have ha := aligned (board t) t z 0 hz (by norm_num [box])
    rw [add_zero] at ha
    change (board t <<< 322).testBit _ = _ at ha
    have same : box (76-2*(t:ℤ)) z := by unfold box at *; omega
    rw [ha,ih z same,(masks_spec _ _ moves (by decide)).2,
      show moves.toFinset = knight by decide]
    have eq : knight.filter (hits (board t) (index (t+1) z)) =
        knight.filter (fun d => z+d ∈ gen t) := by
      refine filter_congr fun d hd => ?_
      have hs := small hd
      unfold hits
      rw [aligned _ _ _ _ hz hs, ih]
      simp only [box,Prod.fst_add,Prod.snd_add] at hz hs ⊢
      omega
    rw [eq]
    tauto

private lemma inside (t : ℕ) {z : Pt} (hz : z ∈ gen t) : box (2*(t:ℤ)) z := by
  induction t generalizing z with
  | zero =>
    rw [gen,mem_singleton] at hz
    norm_num [box,hz]
  | succ t ih =>
    rw [mem_gen_succ] at hz
    rcases hz with h | ⟨⟨p,hp,hz⟩,_⟩
    · have h' := ih h
      simp only [box,Nat.cast_succ] at h' ⊢
      omega
    · have hs := small ((mem_nbrs p z).mp hz)
      have h' := ih hp
      simp only [box,Prod.fst_sub,Prod.snd_sub,Nat.cast_succ] at hs h' ⊢
      omega

private lemma count_eq (f : ℕ → ℕ) (n : ℕ) : count f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, ih, sum_range_succ]

set_option maxRecDepth 8192 in
private lemma card_eq (t : ℕ) (ht : t ≤ 19) : (gen t).card = total t := by
  let W := (range 77 ×ˢ range 77).filter (fun q => (board t).testBit (index t (cell q)) = true)
  have eq : W.card = total t := by simp only [W,card_filter,sum_product,total,count_eq]
  rw [← eq]
  symm
  apply card_bij (fun q _ => cell q)
  · intro q hq
    simp only [W,mem_filter,mem_product,mem_range] at hq
    apply (correct t _ _).mp hq.2
    unfold box cell
    dsimp
    omega
  · intro q _ r _ h
    simp only [cell,Prod.ext_iff] at h ⊢
    omega
  · intro z hz
    have hs := inside t hz
    unfold box at hs
    let q := ((z.1+38).toNat,(z.2+38).toNat)
    have h : cell q = z := by simp only [cell,q,Prod.ext_iff]; omega
    refine ⟨q,?_,h⟩
    simp only [W,mem_filter,mem_product,mem_range,h]
    exact ⟨by dsimp [q]; omega, (correct t z (by unfold box; omega)).mpr hz⟩

set_option maxRecDepth 8192 in
private theorem totals : total 10 = 377 ∧ total 11 = 617 ∧ total 18 = 1313 ∧ total 19 = 1553 := by
  decide +kernel

private lemma entry (k x y : ℕ) (h : 2^k+1+3-1=x) (g : 2^k+1+3-2=y)
    (hx : x ≤ 19) (hy : y ≤ 19) :
    row k 3 = (total x - total y)/8 := by
  unfold row b
  rw [h,g,card_eq x hx,card_eq y hy]

theorem solve : H3 := by
  unfold H3
  rw [entry 3 11 10 (by decide) (by decide) (by decide) (by decide),
      entry 4 19 18 (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨a,b,c,d⟩ := totals
  simp only [a,b,c,d]

end KnightCheck

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R2.H3 := KnightCheck.solve
