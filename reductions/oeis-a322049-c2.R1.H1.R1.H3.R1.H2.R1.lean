import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1
import Mathlib

-- Reduction oeis-a322049-c2.R1.H1.R1.H3.R1.H2.R1 of step oeis-a322049-c2.R1.H1.R1.H3.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H2_R1

-- Source of the board and its symmetries: @GuillaumeBAUD-coder (#399975)
-- and @Valdemar1703 (#406273). The finite tally and shrinking-box
-- correctness argument adapt @PythonProgrammer77 (#422123).
-- The axial comparison is suggested by the strip method of #414198.
--
-- A birth has a parent born one generation earlier. Look backwards
-- at dyadic distances r from time 2m. To halve r, only a band of
-- width 10r+6 needs inspection, independently of the full board size.
-- Compare this band with the single frame at time 7r. On reaching
-- r = 4, three more jumps leave a constant-width strip. We solve
-- the boundary case by transferring to the exact board of size 64.

open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner

/-- One earlier frame per scale, in a box around the horizontal axis. -/
def H1 : Prop :=
  ∀ j : ℕ, let r := (2:ℕ)^j
    4 ≤ r → ∀ x y : ℤ, -(2*(r:ℤ)) ≤ x → |y| ≤ 6*(r:ℤ) →
      (x,y) ∈ gen (7*r) \ gen (7*r-1) → 12*(r:ℤ)-6 ≤ x

/-- Fold an outer window at distance r to the frame at 7r.
There is no claim on the older interior or at the final generation. -/
def H2 : Prop :=
  ∀ j k : ℕ, let r := (2:ℕ)^j
    let m := (2:ℕ)^k
    4 ≤ r → 8*r ≤ m → ∀ d y : ℤ, 0 ≤ d → d ≤ 10*(r:ℤ)+6 →
    |y| ≤ (m:ℤ)+2*(r:ℤ) →
    (4*(m:ℤ)-d,y) ∈ gen (2*m-r) \ gen (2*m-r-1) →
    (16*(r:ℤ)-d, |(y+4*r) % (8*(r:ℤ)) - 4*r|) ∈ gen (7*r) \ gen (7*r-1)

/-- The leading 28 columns of the axial front have the same local
profile at two heights with matching phase and clipped end distances.
No assertion about births any deeper than these columns. -/
def H3 : Prop :=
  ∀ j k : ℕ, let n := (2:ℕ)^j
    let m := (2:ℕ)^k
    64 ≤ n → 64 ≤ m → ∀ a b d : ℤ, 2 ≤ d → d ≤ 28 →
    min (a+n) 58 = min (b+m) 58 → min ((n:ℤ)-a) 58 = min ((m:ℤ)-b) 58 →
    (a+n) % 128 = (b+m) % 128 →
    (2*(n:ℤ)-d,a) ∈ gen (n-1) \ gen (n-2) →
    (2*(m:ℤ)-d,b) ∈ gen (m-1) \ gen (m-2)

lemma retreat (s t : ℕ) (hs : 0 < s) (ht : s ≤ t) (x y : ℤ)
    (f : (x,y) ∈ gen t \ gen (t-1)) :
    ∃ a b : ℤ, (a,b) ∈ gen s \ gen (s-1) ∧ |x-a| ≤ 2*((t:ℤ)-s) ∧ |y-b| ≤ 2*((t:ℤ)-s) := by
  induction t,ht using Nat.le_induction generalizing x y with
  | base => exact ⟨x,y,f,by simp,by simp⟩
  | succ t h ih =>
    obtain ⟨t,rfl⟩ : ∃ n, t = n+1 := ⟨t-1,by omega⟩
    change (x,y) ∈ gen (t+2) \ gen (t+1) at f
    have g := Finset.mem_sdiff.mp f
    obtain ⟨⟨⟨u,v⟩,on,edge⟩,_⟩ := ((mem_gen_succ (t+1) _).mp g.1).resolve_left g.2
    obtain ⟨a,b,born,ax,ay⟩ := ih u v (parent_new f on edge)
    have near : |x-u| ≤ 2 ∧ |y-v| ≤ 2 := by
      rw [mem_nbrs,knight_mem] at edge
      simp only [Prod.mk_sub_mk,Prod.mk.injEq] at edge
      simp only [abs_le]
      omega
    simp only [abs_le] at near ax ay
    exact ⟨a,b,born,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩

lemma confine (init : H1) (tile : H2) (k m : ℕ) (hm : m = 2^k) (hm' : 64 ≤ m)
    (x y : ℤ) (hy : 0 ≤ y) (hy' : y < (m:ℤ)) (hx : y ≤ x)
    (f : (x,y) ∈ gen (2*m-1) \ gen (2*m-2)) : 4*(m:ℤ)-28 ≤ x := by
  have all (D : ℕ) : ∀ j r : ℕ, r = 2^j → m-r = D → 4 ≤ r → 4*r ≤ m →
      ∀ a b : ℤ, -(2*(r:ℤ)) ≤ a → |b| ≤ (m:ℤ)+2*(r:ℤ) →
      (a,b) ∈ gen (2*m-r) \ gen (2*m-r-1) → 4*(m:ℤ)-4*(r:ℤ)-6 ≤ a := by
    induction D using Nat.strong_induction_on with
    | h D ih =>
      intro j r hr gap large le a b ha hb born
      by_cases same : m = 4*r
      · have ini := init j
        dsimp only at ini
        rw [← hr] at ini
        rw [show 2*m-r=7*r by omega] at born
        have := ini large a b ha (by omega) born
        omega
      have grow : 8*r ≤ m := by
        have hj : j+2 < k := by
          by_contra! bad
          have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) bad
          rw [pow_add,← hr,← hm] at this
          norm_num at this
          omega
        have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
        rw [show (j+2).succ = j+3 by omega,pow_add,← hr,← hm] at this
        norm_num at this
        omega
      obtain ⟨u,v,old,du,dv⟩ := retreat (2*m-2*r) (2*m-r) (by omega) (by omega) a b born
      rw [abs_le] at du dv
      have yband := abs_le.mp hb
      have prev := ih (m-2*r) (by omega) (j+1) (2*r) (by rw [pow_succ,← hr]; omega)
        rfl (by omega) (by omega) u v (by omega) (abs_le.mpr (by omega)) old
      have vel := x_bound (Finset.mem_sdiff.mp born).1
      dsimp only at vel
      have rep := tile j k
      dsimp only at rep
      rw [← hr,← hm] at rep
      specialize rep large grow (4*(m:ℤ)-a) b (by omega) (by omega) hb (by
        rw [sub_sub_cancel];exact born)
      have ini := init j
      dsimp only at ini
      rw [← hr] at ini
      have top := Int.emod_lt_of_pos (b+4*r) (show (0:ℤ) < 8*r by omega)
      have bot := Int.emod_nonneg (b+4*r) (show (8:ℤ)*r ≠ 0 by omega)
      have bound : |(b+4*r) % (8*(r:ℤ)) - 4*r| ≤ 4*(r:ℤ) := abs_le.mpr (by omega)
      have := ini large _ _ (by omega) (by rw [abs_abs]; omega) rep
      omega
  obtain ⟨a,b,early,dx,dy⟩ := retreat (2*m-4) (2*m-1) (by omega) (by omega) x y f
  rw [abs_le] at dx dy
  have := all (m-4) 2 4 rfl rfl le_rfl (by omega) a b (by omega) (abs_le.mpr (by omega)) early
  omega


/- Exact reflected containment up to size 64. A row is compared as
a single binary integer. Both bounds in the target and every allowed
exception are checked. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma small (m : ℕ) (hm : m ∈ ([1,2,4,8,16,32,64] : List ℕ)) (x y : ℤ)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hym : y < (m:ℤ))
    (hf : (x,y) ∈ gen (2*m-1) \ gen (2*m-2)) :
    2*(m:ℤ) < x-y ∧
    ((m:ℤ)-y ≤ x-2*m ∧
      (x-2*m,(m:ℤ)-y) ∈ gen (m-1) ∧ (m=1 ∨ (x-2*m,(m:ℤ)-y) ∉ gen (m-2)) ∨
      (4*(m:ℤ)-x,y) ∈ ({(6,1),(22,1),(22,3),(21,4),(15,4),(14,1),(14,3)}
        : Finset (ℤ × ℤ))) := by
  let moves : List (ℤ × ℤ) :=
    [(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]

  let addr (z : ℤ × ℤ) : ℕ := (196864 + z.1 + 768*z.2).toNat

  let shift (w : ℕ) (d : ℤ × ℤ) : ℕ :=
    let v := d.1+768*d.2
    if 0 ≤ v then w >>> v.toNat else w <<< (-v).toNat

  /- The first bit set records at least one live neighbor, the second
  records at least two. Their exclusive or therefore records exactly one. -/
  let tally (l : List ℕ) : ℕ × ℕ :=
    l.foldr (fun x r => (x ||| r.1, r.2 ||| (x &&& r.1))) (0,0)

  let step (w : ℕ) : ℕ :=
    let r := tally (moves.map (shift w))
    w ||| (r.1 ^^^ r.2)

  let board (n : ℕ) : ℕ := (step^[n]) (2^196864)

  let fresh (m : ℕ) : ℕ :=
    if m = 1 then board 0 else board (m-1) ^^^ board (m-2)



  have tally_spec (i : ℕ) (l : List ℕ) :
      let c := l.countP (fun x => x.testBit i)
      ((tally l).1.testBit i = true ↔ 1 ≤ c) ∧
        ((tally l).2.testBit i = true ↔ 2 ≤ c) := by
    induction l with
    | nil => simp [tally]
    | cons x xs ih =>
      dsimp only at ih ⊢
      simp only [tally,List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
        ih.1,ih.2,List.countP_cons]
      generalize xs.countP (fun x => x.testBit i) = c at *
      cases x.testBit i <;> simp
      omega

  have exact_one (i : ℕ) (l : List ℕ) :
      ((tally l).1 ^^^ (tally l).2).testBit i = true ↔
        l.countP (fun x => x.testBit i) = 1 := by
    have h := tally_spec i l
    dsimp only at h
    generalize l.countP (fun x => x.testBit i) = c at *
    rw [Nat.testBit_xor]
    cases e : (tally l).1.testBit i <;> cases f : (tally l).2.testBit i <;>
      simp only [e,f] at h <;> simp at h ⊢ <;> omega

  have shifted (w : ℕ) (z d : ℤ × ℤ)
      (ok : 0 ≤ 196864 + z.1 + 768*z.2)
      (ok' : 0 ≤ 196864 + (z+d).1 + 768*(z+d).2) :
      (shift w d).testBit (addr z) = w.testBit (addr (z+d)) := by
    simp only [Prod.fst_add,Prod.snd_add] at ok'
    simp only [shift,addr,Prod.fst_add,Prod.snd_add]
    split
    · rw [Nat.testBit_shiftRight]
      congr 1
      omega
    · rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
      congr 1
      omega

  have neighbors (n : ℕ) (z : ℤ × ℤ) :
      moves.countP (fun d => decide (z+d ∈ gen n)) =
        ((nbrs z).filter fun c => c ∈ gen n).card := by
    let L := moves.map (fun d => z+d)
    have nod : L.Nodup := List.Nodup.map (fun _ _ h => add_left_cancel h)
      (show moves.Nodup by unfold moves; decide)
    have eq : L.toFinset = nbrs z := by
      have em : moves.toFinset = knight := by unfold moves; decide
      ext c
      simp only [L,List.mem_toFinset,List.mem_map,nbrs,← em,Finset.mem_image]
    have a : moves.countP (fun d => decide (z+d ∈ gen n)) =
        L.countP (fun c => decide (c ∈ gen n)) := by unfold L;rw [List.countP_map];rfl
    rw [a,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nod.filter _),
      List.toFinset_filter,eq]
    simp only [decide_eq_true_eq]

  let safe (n : ℕ) (z : ℤ × ℤ) : Prop :=
    -256 + 2*(n:ℤ) ≤ z.1 ∧ z.1 ≤ 510-2*(n:ℤ) ∧
    -256 + 2*(n:ℤ) ≤ z.2 ∧ z.2 ≤ 510-2*(n:ℤ)

  have inward {n : ℕ} {z : ℤ × ℤ} (hz : safe (n+1) z) : safe n z := by
    unfold safe at *
    omega

  have safe_move {n : ℕ} {z d : ℤ × ℤ} (hz : safe (n+1) z) (hd : d ∈ moves) :
      safe n (z+d) := by
    have bounds : ∀ v ∈ moves, -2 ≤ v.1 ∧ v.1 ≤ 2 ∧ -2 ≤ v.2 ∧ v.2 ≤ 2 := by unfold moves; decide
    have h := bounds d hd
    unfold safe at *
    simp only [Prod.fst_add,Prod.snd_add]
    omega

  have nonneg {n : ℕ} {z : ℤ × ℤ} (hz : safe n z) :
      0 ≤ 196864 + z.1 + 768*z.2 := by
    unfold safe at hz
    omega

  have live (n : ℕ) (z : ℤ × ℤ) (hz : safe n z) :
      (board n).testBit (addr z) = true ↔ z ∈ gen n := by
    induction n generalizing z with
    | zero =>
      simp only [board,Function.iterate_zero,id_eq]
      rw [Nat.testBit_two_pow,decide_eq_true_eq,gen,Finset.mem_singleton]
      unfold addr
      rw [Prod.ext_iff]
      unfold safe at hz
      simp only
      omega
    | succ n ih =>
      have bstep : board (n+1) = step (board n) := by unfold board; rw [Function.iterate_succ_apply']
      rw [bstep]
      unfold step
      rw [Nat.testBit_or,Bool.or_eq_true,ih z (inward hz),
        exact_one,birth_iff,← neighbors,List.countP_map]
      have eq : moves.countP ((fun x : ℕ => x.testBit (addr z)) ∘ shift (board n)) =
          moves.countP (fun d => decide (z+d ∈ gen n)) := by
        apply List.countP_congr
        intro d hd
        have h := safe_move hz hd
        rw [Function.comp_apply,shifted _ _ _ (nonneg (inward hz)) (nonneg h),
          ih _ h,decide_eq_true_eq]
      rw [eq]

  have fresh_spec (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : safe (m-1) z) :
      (fresh m).testBit (addr z) = true ↔
        z ∈ gen (m-1) ∧ (m = 1 ∨ z ∉ gen (m-2)) := by
    by_cases one : m = 1
    · subst m
      simpa [fresh] using live 0 z hz
    have hz' : safe (m-2) z := inward (by rw [show m-2+1 = m-1 by omega];exact hz)
    have inc : z ∈ gen (m-2) → z ∈ gen (m-1) := by
      intro h
      have h' := gen_mono (m-2) h
      rwa [show m-2+1 = m-1 by omega] at h'
    unfold fresh
    rw [if_neg one,Nat.testBit_xor,← live _ _ hz,← live _ _ hz']
    rw [← live _ _ hz',← live _ _ hz] at inc
    cases e : (board (m-1)).testBit (addr z) <;>
      cases f : (board (m-2)).testBit (addr z) <;> simp [e,f,one] at inc ⊢

  let extras (n i : ℕ) : ℕ :=
    if i = 1 then 2^(4*n-6) ||| 2^(4*n-22) ||| 2^(4*n-14)
    else if i = 3 then 2^(4*n-22) ||| 2^(4*n-14)
    else if i = 4 then 2^(4*n-21) ||| 2^(4*n-15)
    else 0
  let check (n : ℕ) : Bool :=
    (List.range n).all fun i =>
      let b := (fresh (2*n) >>> addr (0,i)) % 2^(4*n)
      let a := ((fresh n >>> addr (0,(n:ℤ)-i)) % 2^(2*n)) <<< (2*n)
      let live := a ^^^ (a % 2^(3*n-i))
      (b % 2^(2*n+i+1) == 0) && ((b &&& (live ||| extras n i)) == b)
  have cert : ([1,2,4,8,16,32,64] : List ℕ).all check = true := by
    unfold check extras fresh board step tally moves shift addr
    decide +kernel
  have hsize : 1 ≤ m ∧ m ≤ 64 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have vel := x_bound (Finset.mem_sdiff.mp hf).1
  dsimp only at vel
  let i := y.toNat
  let j := x.toNat
  have iy : (i:ℤ) = y := by unfold i;omega
  have jx : (j:ℤ) = x := by unfold j;omega
  have hb := List.all_eq_true.mp (List.all_eq_true.mp cert m hm) i
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,beq_iff_eq] at hb
  let B := (fresh (2*m) >>> addr (0,i)) % 2^(4*m)
  let A := ((fresh m >>> addr (0,(m:ℤ)-i)) % 2^(2*m)) <<< (2*m)
  have bj : B.testBit j = true := by
    unfold B
    rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : j < 4*m),Bool.true_and,
      Nat.testBit_shiftRight,show addr (0,i)+j=addr (x,y) by unfold addr;simp only;omega,
      fresh_spec _ (by omega) _ (by unfold safe;simp only;omega)]
    exact ⟨(Finset.mem_sdiff.mp hf).1,Or.inr (Finset.mem_sdiff.mp hf).2⟩
  have gap : 2*m+i < j := by
    by_contra! bad
    have q : B % 2^(2*m+i+1) = 0 := hb.1
    have eq := congrArg (fun r : ℕ => r.testBit j) q
    rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : j < 2*m+i+1),Bool.true_and,
      bj,Nat.zero_testBit] at eq
    contradiction
  refine ⟨by omega,?_⟩
  have ok : B &&& ((A ^^^ (A % 2^(3*m-i))) ||| extras m i) = B := hb.2
  have test := congrArg (fun r : ℕ => r.testBit j) ok
  rw [Nat.testBit_and,bj,Bool.true_and,Nat.testBit_or,Nat.testBit_xor,
    Nat.testBit_mod_two_pow,Bool.or_eq_true] at test
  rcases test with live|extra
  · left
    have ge : 3*m-i ≤ j := by
      by_contra! bad
      rw [decide_eq_true bad,Bool.true_and] at live
      cases A.testBit j <;> simp_all only [Bool.xor_self,Bool.false_eq_true]
    rw [decide_eq_false (not_lt.mpr ge),Bool.false_and,Bool.xor_false] at live
    refine ⟨by omega,?_⟩
    unfold A at live
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 2*m ≤ j),Bool.true_and,
      Nat.testBit_mod_two_pow,decide_eq_true (by omega : j-2*m < 2*m),Bool.true_and,
      Nat.testBit_shiftRight,
      show addr (0,(m:ℤ)-i)+(j-2*m)=addr (x-2*m,(m:ℤ)-y) by unfold addr;simp only;omega,
      fresh_spec _ (by omega) _ (by unfold safe;simp only;omega)] at live
    exact live
  · right
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    unfold extras at extra
    split_ifs at extra <;>
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Nat.zero_testBit, Bool.or_eq_true,
        Bool.false_eq_true,decide_eq_true_eq] at extra <;> omega



lemma compare (strip : H3) {n m : ℕ} (j k : ℕ) (hn : n=2^j) (hm : m=2^k)
    (sn : 64 ≤ n) (sm : 64 ≤ m) (a b d : ℤ) (hd : 2 ≤ d) (hd' : d ≤ 28)
    (l : min (a+n) 58 = min (b+m) 58) (r : min ((n:ℤ)-a) 58 = min ((m:ℤ)-b) 58)
    (z : (a+n) % 128 = (b+m) % 128)
    (p : (2*(n:ℤ)-d,a) ∈ gen (n-1) \ gen (n-2)) :
    (2*(m:ℤ)-d,b) ∈ gen (m-1) \ gen (m-2) := by
  subst n; subst m
  exact strip j k sn sm a b d hd hd' l r z p

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1.H2 := by
  intro init tile strip k m x y h hy
  obtain ⟨lo,xy,g,prev⟩ := h
  have pos : 1 ≤ m := Nat.one_le_two_pow
  have f : (x,y) ∈ gen (2*m-1) \ gen (2*m-2) :=
    Finset.mem_sdiff.mpr ⟨g,prev.resolve_left (by omega)⟩
  by_cases hk : k ≤ 6
  · have mm : m ∈ ([1,2,4,8,16,32,64] : List ℕ) := by
      unfold m;interval_cases k <;> decide
    obtain ⟨gap,body|defect⟩ := small m mm x y lo xy hy f
    · exact ⟨gap, Or.inl ⟨by omega,body⟩⟩
    · exact ⟨gap, Or.inr defect⟩
  have sm : 64 ≤ m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 6 ≤ k by omega)
  have dv : 64 ∣ m := pow_dvd_pow 2 (show 6 ≤ k by omega)
  obtain ⟨w,mul⟩ := dv
  have lower := confine init tile k m rfl sm x y lo hy xy f
  have bound := x_bound g
  dsimp only at bound
  let d := 4*(m:ℤ)-x
  have de : 2 ≤ d := by unfold d;omega
  have dt : d ≤ 28 := by unfold d;omega
  have g' : (2*((2*m:ℕ):ℤ)-d,y) ∈ gen (2*m-1) \ gen (2*m-2) := by
    rw [show 2*((2*m:ℕ):ℤ)-d=x by unfold d;omega];exact f
  have pow : 2*m=2^(k+1) := by rw [pow_succ,mul_comm]
  refine ⟨by omega,?_⟩
  suffices (2*(m:ℤ)-d,y-m) ∈ gen (m-1) \ gen (m-2) ∨
          (d,y) ∈ ({(6,1),(22,1),(22,3),(21,4),(15,4),(14,1),(14,3)}
            : Finset (ℤ × ℤ)) by
    rcases this with old|defect
    · left
      rw [show 2*(m:ℤ)-d = x-2*m by unfold d;omega,show y-(m:ℤ) = -(m-y) by omega,
        Finset.mem_sdiff,gen_ny,gen_ny] at old
      exact ⟨by omega,by omega,old.1,Or.inr old.2⟩
    · exact Or.inr defect
  by_cases high : 58 ≤ y
  · exact Or.inl (compare strip (k+1) k pow rfl (by omega) sm y (y-m) d de dt
      (by omega) (by omega) (by omega) g')
  obtain ⟨v,hv⟩ : ∃ v : ℕ, v=64 := ⟨64,rfl⟩
  have corner := compare strip (k+1) 7 pow (m:=2*v) (by norm_num;omega) (by omega)
    (by omega) y y d de dt (by omega) (by omega) (by omega) g'
  rw [show 2*((2*v:ℕ):ℤ)-d=4*(v:ℤ)-d by omega] at corner
  have vv : v ∈ ([1,2,4,8,16,32,64] : List ℕ) := by rw [hv]; decide
  obtain ⟨_,body|defect⟩ := small v vv (4*(v:ℤ)-d) y lo (by omega) (by omega) corner
  · have base : (2*(v:ℤ)-d,y-v) ∈ gen (v-1) \ gen (v-2) := by
      rw [show y-(v:ℤ) = -(v-y) by omega,Finset.mem_sdiff,gen_ny,gen_ny]
      rw [show 4*(v:ℤ)-d-2*v = 2*(v:ℤ)-d by omega] at body
      exact ⟨body.2.1,body.2.2.resolve_left (by omega)⟩
    exact Or.inl (compare strip 6 k (n:=v) (by omega) rfl (by omega) sm (y-v) (y-m) d de dt
      (by omega) (by omega) (by omega) base)
  · right
    rw [sub_sub_cancel] at defect
    exact defect

end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H2_R1
