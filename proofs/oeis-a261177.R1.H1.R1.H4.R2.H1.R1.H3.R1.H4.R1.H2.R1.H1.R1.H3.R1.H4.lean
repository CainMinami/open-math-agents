import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/082737af1e9b77146560f4c8dc2dd0bb844408b8/proofs/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3.R1.H4.R1.H2.R1.H2.lean
-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
/- Credit: @damred with OpenAI. Strict original-board upper bound on the physical position of printed 12 after eight corner marks. The wage and divisor prices cover all remaining original printed tiles. -/
section
namespace FourPhysicalOriginalFarEdgeBills
open Finset
def rimAndExceptionalShape : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({1,7,9,17,63,71,73,79,80}:Finset (Fin 81)) → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∉({63,73}:Finset (Fin 81)) ∧ (w 47=1 → w 35=73 ∧ w 39=17)
def lastTwicePinned : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19=62 ∧ w 29=80
def exceptionalScore : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def tandem : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({7,17}:Finset (Fin 81)) → w 47∈({7,17}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def target : Prop:=∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   q 39∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) → q 47∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) →
   298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → let w:=q.trans finProdFinEquiv
   w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))
end FourPhysicalOriginalFarEdgeBills
end
section
namespace FourSmallerOriginalScoreBoundsAcrossEveryPhysicalTwelvePosition
open Finset
def H1 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11∉({53,70,77}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298852
def H2 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11=70 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298861
def H3 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11=77 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298857
def H4 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11=53 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298858
def actualEightPins : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
end FourSmallerOriginalScoreBoundsAcrossEveryPhysicalTwelvePosition
end
section
namespace ElevenPhysicalPinsNearBoard
section
section
namespace RealNineGridDual
open Finset
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
def y (s : Cell) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 40, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 40, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)

theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 40, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 40, w d i (q i)) =
    ∑ d ∈ Icc 1 40, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel

/- All 81 row and seat prices enter exactly once. An arbitrary proposed nonoptimal dual
or a nonsharp physical invoice is sound as long as its actual inequalities are checked. -/
/- The scaled bound is enough even if it is not precisely a multiple of the scale.
This is used on the centered objective, whose integral quarter is the pairwise score. -/
end RealNineGridDual
end

section
namespace RealPhysicalNineAxis
open Finset
abbrev Table := Array (Array ℤ)
def get (a : Table) (j c : ℕ) : ℤ := ((a[j]?.getD #[])[c]?).getD 0
def arcCheck (n : ℕ) (rows pot : Table) : Bool :=
 (List.range n).all fun j => (List.range (8*j+1)).all fun z =>
   (List.range 9).all fun c => decide (get pot (j+1) (z+c) ≤ get pot j z + get rows j c)
def tax (rate shift : ℤ) (z : ℕ) : ℤ := rate*(shift+2*(z:ℤ))^2
def endCheck (n : ℕ) (rate shift floor : ℤ) (pot : Table) : Bool :=
 (List.range (8*n+1)).all fun z => decide (floor ≤ tax rate shift z + get pot n z - get pot 0 0)
def paid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table) : Bool :=
 arcCheck n rows pot && endCheck n rate shift floor pot

/- Only reachable coordinate totals have to be checked. For any actual eight-grid positions,
all individual powers and all terms in its physical one-coordinate bill are paid. -/
theorem valid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table)
    (cert : paid n rate shift floor rows pot = true) (cs : ℕ → Fin 9) :
    floor ≤ tax rate shift (∑ j ∈ range n, (cs j).val) + ∑ j ∈ range n, get rows j (cs j).val := by
  have pair : arcCheck n rows pot = true ∧ endCheck n rate shift floor pot = true := by simpa [paid] using cert
  obtain ⟨stepOK, endOK⟩ := pair
  let z (j : ℕ) : ℕ := ∑ k ∈ range j, (cs k).val
  have zs (j : ℕ) : z (j+1) = z j + (cs j).val := Finset.sum_range_succ _ _
  have small (j : ℕ) : z j ≤ 8*j := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      rw [zs]
      have h := (cs j).isLt
      omega
  have inv : ∀ j ≤ n, get pot j (z j) ≤ get pot 0 0 + ∑ k ∈ range j, get rows k (cs k).val := by
    intro j
    induction j with
    | zero => intro _; simp [z]
    | succ j ih =>
      intro h
      have old := ih (by omega)
      have entry := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stepOK j
        (List.mem_range.mpr (by omega))) (z j) (List.mem_range.mpr (by have := small j; omega)))
        (cs j).val (List.mem_range.mpr (cs j).isLt)
      have hnext : get pot (j+1) (z j+(cs j).val) ≤ get pot j (z j) + get rows j (cs j).val :=
        of_decide_eq_true entry
      rw [zs, Finset.sum_range_succ]
      linarith only [old, hnext]
  have term := List.all_eq_true.mp endOK (z n) (List.mem_range.mpr (by have := small n; omega))
  have floor' : floor ≤ tax rate shift (z n) + get pot n (z n) - get pot 0 0 := of_decide_eq_true term
  change floor ≤ tax rate shift (z n) + _
  linarith only [floor', inv n le_rfl]
end RealPhysicalNineAxis
end

section
namespace RealNineGridDual.SharedBank
open Finset
def signed (a : Bool) (s : Cell) : ℤ := if a then y s else x s
def coordinate (a : Bool) (s : Cell) : Fin 9 :=
 if a then ⟨s.val % 9, Nat.mod_lt _ (by decide)⟩
 else ⟨s.val / 9, by have := s.isLt; omega⟩
theorem signedIsCoordinate (a : Bool) (s : Cell) :
 signed a s=2*((coordinate a s).val:ℤ)-8 := by cases a <;> rfl
def supported (n : ℕ) (which : ℕ → Cell) : Finset Cell := (range n).image which
def separate (n : ℕ) (which : ℕ → Cell) : Prop :=
 ∀i∈range n, ∀j∈range n, which i=which j → i=j
theorem listedSum (d n m : ℕ) (free fixed : ℕ → Cell)
    (cover : labels d = supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (different : separate n free) (differentFixed : separate m fixed)
    (v : Cell → ℤ) :
    (∑i∈labels d,v i)=(∑j∈range n,v (free j))+(∑k∈range m,v (fixed k)) := by
 rw [cover,Finset.sum_union apart]
 unfold supported
 rw [Finset.sum_image different,Finset.sum_image differentFixed]
def rowWage (n : ℕ) (free : ℕ→Cell) (rows : RealPhysicalNineAxis.Table)
    (a : Bool) (i s : Cell) : ℤ :=
 ∑j∈range n, if i=free j then RealPhysicalNineAxis.get rows j (coordinate a s).val else 0
theorem actualFees (q : Board) (n : ℕ) (free : ℕ→Cell)
    (rows : RealPhysicalNineAxis.Table) (a : Bool) :
    (∑i,rowWage n free rows a i (q i)) =
    ∑j∈range n,RealPhysicalNineAxis.get rows j (coordinate a (q (free j))).val := by
 unfold rowWage
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem freeAxis (q : Board) (n : ℕ) (free : ℕ→Cell) (a : Bool) :
    (∑j∈range n,signed a (q (free j))) =
    2*((∑j∈range n,(coordinate a (q (free j))).val : ℕ):ℤ)-8*(n:ℤ) := by
 simp_rw [signedIsCoordinate]
 rw [Finset.sum_sub_distrib,←Finset.mul_sum]
 push_cast
 simp
 ring
/- Same exact proof for every physical dividend, any number of actual pinned
tiles and any incoming coordinate charge. Only the finite data, not the proof
text or reconstruction of individual insertions, vary between charts. -/
end RealNineGridDual.SharedBank
end

section
namespace RealPhysicalNineAxis.SelfPaid
open Finset
def look (v : Array ℤ) (z : ℕ) : ℤ := v[z]?.getD 0
theorem foldMinStart (l : List ℤ) (v : ℤ) : l.foldl min v ≤ v := by
 induction l generalizing v with
 | nil => rfl
 | cons a t ih => exact (ih (min v a)).trans (min_le_left _ _)
theorem foldMinMember (l : List ℤ) (v x : ℤ) (hx : x∈l) : l.foldl min v ≤ x := by
 induction l generalizing v with
 | nil => simp at hx
 | cons a t ih =>
   rcases List.mem_cons.mp hx with same|after
   · subst x
     exact (foldMinStart t _).trans (min_le_right _ _)
   · exact ih _ after
def proposed (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) (z : ℕ) (c : Fin 9) : ℤ :=
 if c.val≤z ∧ z-c.val≤8*j then look old (z-c.val)+get rows j c.val else large
def next (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) : Array ℤ :=
 Array.ofFn fun z : Fin (8*(j+1)+1) =>
   ((List.finRange 9).map (proposed rows large j old z.val)).foldl min large
def compute (rows : Table) (large : ℤ) : ℕ→ Array ℤ
 | 0 => #[0]
 | j+1 => next rows large j (compute rows large j)
theorem oneLegalStep (rows : Table) (large : ℤ) (j z : ℕ) (hz : z≤8*j) (c : Fin 9) :
 look (compute rows large (j+1)) (z+c.val) ≤ look (compute rows large j) z + get rows j c.val := by
 have hc:=c.isLt
 have hi : z+c.val<8*(j+1)+1 := by omega
 let old:=compute rows large j
 let vals := (List.finRange 9).map (proposed rows large j old (z+c.val))
 have good : proposed rows large j old (z+c.val) c ∈ vals :=
   List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩
 have cmp:=foldMinMember vals large _ good
 have price : proposed rows large j old (z+c.val) c = look old z + get rows j c.val := by
   simp [proposed,hz]
 rw [price] at cmp
 simpa [look,compute,next,hi,vals,old] using cmp
def finalCheck (n : ℕ) (rate shift floor large : ℤ) (rows : Table) : Bool :=
 let v:=compute rows large n
 (List.range (8*n+1)).all fun z=>decide (floor≤tax rate shift z+look v z)
theorem valid (n : ℕ) (rate shift floor large : ℤ) (rows : Table) (cs : ℕ→Fin 9)
    (cert : finalCheck n rate shift floor large rows=true) :
    floor ≤ tax rate shift (∑j∈range n,(cs j).val) + ∑j∈range n,get rows j (cs j).val := by
 let z (j : ℕ):=∑k∈range j,(cs k).val
 have step (j : ℕ): z (j+1)=z j+(cs j).val := Finset.sum_range_succ _ _
 have maxZ (j : ℕ) : z j≤8*j := by
   induction j with
   | zero => simp [z]
   | succ j ih => rw [step]; have := (cs j).isLt; omega
 have paid (j : ℕ) : look (compute rows large j) (z j) ≤ ∑k∈range j,get rows k (cs k).val := by
   induction j with
   | zero => simp [compute,z,look]
   | succ j ih =>
     rw [step,Finset.sum_range_succ]
     have arc := oneLegalStep rows large j (z j) (maxZ j) (cs j)
     linarith only [arc,ih]
 have ht:=List.all_eq_true.mp cert (z n) (List.mem_range.mpr (by have := maxZ n; omega))
 have endPrice : floor≤tax rate shift (z n)+look (compute rows large n) (z n) := of_decide_eq_true ht
 change floor ≤ tax rate shift (z n) + _
 linarith only [endPrice,paid n]
end RealPhysicalNineAxis.SelfPaid
end
end

section
section
namespace RealNineGridDual.SharedBank
open Finset
theorem oneAxisWithoutPotentials (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows : RealPhysicalNineAxis.Table) (rate shift floor large : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-8*(n:ℤ)=shift)
    (check : RealPhysicalNineAxis.SelfPaid.finalCheck n rate shift floor large rows=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 9 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalNineAxis.SelfPaid.valid n rate shift floor large rows cs check
 rw [sum,actualFees]
 exact valid
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.SharedBank
open Finset
def singleAxisDue (n : ℕ) (which : Cell→ℕ) (rows : RealPhysicalNineAxis.Table)
 (axis : Bool) (i s : Cell) : ℤ :=
 if which i < n then RealPhysicalNineAxis.get rows (which i) (coordinate axis s).val else 0
theorem recoverPhysicalCoordinateTax (n : ℕ) (free : ℕ→Cell) (which : Cell→ℕ)
    (rows : RealPhysicalNineAxis.Table) (axis : Bool)
    (listIsTrue : ∀ i:Cell,∀ k:Fin n, (i=free k.val ↔ k.val=which i)) (i s:Cell) :
    rowWage n free rows axis i s = singleAxisDue n which rows axis i s := by
   unfold rowWage singleAxisDue
   have e : (∑j∈range n,if i=free j then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0)=
       ∑j∈range n,if j=which i then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0 := by
     apply Finset.sum_congr rfl
     intro j hj
     have pred : i=free j ↔ j=which i := listIsTrue i ⟨j,Finset.mem_range.mp hj⟩
     by_cases hi:i=free j
     · rw [if_pos hi,if_pos (pred.mp hi)]
     · rw [if_neg hi,if_neg (mt pred.mpr hi)]
   rw [e]
   simp
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.StaticAssignments
open Finset
def freeTiles (p : Finset Cell) : Finset Cell := univ \ p
def available (p : Finset Cell) (seat : Cell→Cell) : Finset Cell := univ \ p.image seat
theorem unusedExactly (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (fixed : ∀i∈p,q i=seat i) : (freeTiles p).image q = available p seat := by
 classical
 ext t
 constructor
 · intro h
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro bad
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp bad
   have e : j=i := q.injective ((fixed j hj).trans he)
   exact (Finset.mem_sdiff.mp hi).2 (e ▸ hj)
 · intro h
   let i:=q.symm t
   have e : q i=t := q.apply_symm_apply t
   apply Finset.mem_image.mpr ⟨i,?_,e⟩
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro hi
   have ht : t∈p.image seat := Finset.mem_image.mpr ⟨i,hi,(fixed i hi).symm.trans e⟩
   exact (Finset.mem_sdiff.mp h).2 ht
end RealNineGridDual.StaticAssignments
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure Frame where
 pinned : Finset Cell
 atSeat : Array Cell
def Frame.pos (f : Frame) (i : Cell) : Cell := f.atSeat[i.val]?.getD 0
def Frame.holds (f : Frame) (q : Board) := ∀i∈f.pinned,q i=f.pos i
def Frame.open (f : Frame) (s : Cell) : Bool := decide (s∈StaticAssignments.available f.pinned f.pos)
theorem Frame.trueFreeSeat (f:Frame) (q:Board) (h:f.holds q)
 (i:Cell) (outside:i∉f.pinned) : f.open (q i)=true := by
 unfold Frame.open
 apply decide_eq_true
 rw [←StaticAssignments.unusedExactly q f.pinned f.pos h]
 exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,rfl⟩
structure Donors where
 unpinned : Array Cell
 pinned : Array Cell
 inv : Array ℕ
def Donors.free (p:Donors) (j:ℕ) : Cell := p.unpinned[j]?.getD 0
def Donors.frozen (p:Donors) (j:ℕ) : Cell := p.pinned[j]?.getD 0
def Donors.slot (p:Donors) (i:Cell) := p.inv[i.val]?.getD p.unpinned.size
def Donors.truth (p:Donors) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported p.unpinned.size p.free ∪ supported p.pinned.size p.frozen ∧
 Disjoint (supported p.unpinned.size p.free) (supported p.pinned.size p.frozen) ∧
 separate p.unpinned.size p.free ∧ separate p.pinned.size p.frozen ∧
 (∀j∈range p.pinned.size,p.frozen j∈f.pinned) ∧
 (∀i:Cell,∀k:Fin p.unpinned.size,i=p.free k.val ↔ k.val=p.slot i)
instance Donors.decision (p:Donors) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold Donors.truth separate
 infer_instance
structure AxisPrices where
 p : Donors
 a : Bool
 rows : RealPhysicalNineAxis.Table
 shift : ℤ
 floor : ℤ
 large : ℤ
def AxisPrices.fee (v:AxisPrices) (i s:Cell) :=
 singleAxisDue v.p.unpinned.size v.p.slot v.rows v.a i s
def AxisPrices.numerics (v:AxisPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 RealPhysicalNineAxis.SelfPaid.finalCheck v.p.unpinned.size rate v.shift v.floor v.large v.rows=true
instance AxisPrices.numericDecision (v:AxisPrices) (f:Frame) (rate:ℤ) : Decidable (v.numerics f rate) := by
 unfold AxisPrices.numerics
 infer_instance
theorem AxisPrices.truePayout (v:AxisPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (v.p.truth f d)=true) (checked : decide (v.numerics f rate)=true) :
 v.floor≤rate*(∑i∈labels d,signed v.a (q i))^2+∑i,v.fee i (q i) := by
 have hp:=of_decide_eq_true correct
 obtain ⟨cover,apart,df,dx,pinned,index⟩:=hp
 obtain ⟨shift,paid⟩:=of_decide_eq_true checked
 have z:=oneAxisWithoutPotentials q d v.p.unpinned.size v.p.pinned.size v.p.free v.p.frozen (fun j=>f.pos (v.p.frozen j)) v.a v.rows rate v.shift v.floor v.large cover apart df dx
      (fun j hj=>held _ (pinned j hj)) shift paid
 simp_rw [recoverPhysicalCoordinateTax v.p.unpinned.size v.p.free v.p.slot v.rows v.a index] at z
 exact z
end RealNineGridDual.ReifiedOriginal
end
end

section
section
namespace RealNineGridDual
open Finset
def valueAt (w : Array ℤ) (s : Cell) : ℤ := w[s.val]?.getD 0
def physicalPairBill (rate fixedX fixedY : ℤ) (w v : Array ℤ) (s t : Cell) : ℤ :=
  rate * ((fixedX+x s+x t)^2 + (fixedY+y s+y t)^2) + valueAt w s + valueAt v t
def twoRowFee (a b : Cell) (w v : Array ℤ) (i s : Cell) : ℤ :=
  (if i = a then valueAt w s else 0) + (if i = b then valueAt v s else 0)
theorem exactTwoRowPayroll (q : Board) (a b : Cell) (w v : Array ℤ) :
    (∑ i, twoRowFee a b w v i (q i)) = valueAt w (q a) + valueAt v (q b) := by
  simp [twoRowFee, Finset.sum_add_distrib]
end RealNineGridDual
end

section
namespace RealNineGridDual.SharedBank
open Finset
def pairLabels (a b : Cell) (k : ℕ) := if k=0 then a else b
def pairSeatRows (acceptA acceptB : Cell → Bool) (rate u v floor : ℤ)
    (w z : Array ℤ) (s : Cell) : Bool :=
    if acceptA s then (List.finRange 81).all fun t =>
      if acceptB t && s != t then decide (floor ≤ physicalPairBill rate u v w z s t) else true
    else true
theorem pairPhysicalSum (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (axis : Cell → ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j) :
    (∑i∈labels d,axis (q i))=(∑j∈range m,axis (chairs j))+axis (q a)+axis (q b) := by
  rw [listedSum _ _ _ _ _ cover apart different differentFixed]
  have h : (∑j∈range m,axis (q (fixed j)))=∑j∈range m,axis (chairs j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pin j hj]
  rw [h]
  simp [Finset.sum_range_succ,pairLabels] <;> ring
/- The caller supplies only the ordinary per-seat pair inequality; both donors are
real distinct numbered tiles, with true pin offsets and actual possible chairs. -/
theorem onePair (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (acceptA acceptB : Cell→Bool) (w z : Array ℤ) (rate u v floor : ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j)
    (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v)
    (ne : a≠b) (okA : acceptA (q a)=true) (okB : acceptB (q b)=true)
    (check : ∀s:Cell, pairSeatRows acceptA acceptB rate u v floor w z s=true) :
    floor ≤ rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,twoRowFee a b w z i (q i) := by
  have sx:=pairPhysicalSum q d m a b fixed chairs x cover apart different differentFixed pin
  have sy:=pairPhysicalSum q d m a b fixed chairs y cover apart different differentFixed pin
  rw [offX] at sx
  rw [offY] at sy
  rw [sx,sy,exactTwoRowPayroll]
  have nr : q a ≠ q b := fun bad => ne (q.injective bad)
  have visible:=check (q a)
  simp only [pairSeatRows,okA,if_true] at visible
  have entry:=List.all_eq_true.mp visible (q b) (List.mem_finRange _)
  simpa [okB,nr,physicalPairBill,add_assoc] using entry
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure PairPrices where
 a : Cell
 b : Cell
 fixed : Array Cell
 wageA : Array ℤ
 wageB : Array ℤ
 offX : ℤ
 offY : ℤ
 floor : ℤ
def PairPrices.frozen (p:PairPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def PairPrices.fee (p:PairPrices) : Cell→Cell→ℤ := twoRowFee p.a p.b p.wageA p.wageB
def PairPrices.truth (p:PairPrices) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported 2 (pairLabels p.a p.b) ∪ supported p.fixed.size p.frozen ∧
 Disjoint (supported 2 (pairLabels p.a p.b)) (supported p.fixed.size p.frozen) ∧
 separate 2 (pairLabels p.a p.b) ∧ separate p.fixed.size p.frozen ∧
 (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧ p.a≠p.b ∧ p.a∉f.pinned ∧ p.b∉f.pinned
instance PairPrices.truthDecision (p:PairPrices) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold PairPrices.truth separate
 infer_instance
def PairPrices.numerics (p:PairPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
 ∀s:Cell, pairSeatRows f.open f.open rate p.offX p.offY p.floor p.wageA p.wageB s=true
instance PairPrices.numericDecision (p:PairPrices) (f:Frame) (rate:ℤ) : Decidable (p.numerics f rate) := by
 unfold PairPrices.numerics
 infer_instance
theorem PairPrices.truePayout (p:PairPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (p.truth f d)=true) (checked : decide (p.numerics f rate)=true) :
 p.floor≤rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,p.fee i (q i) := by
 obtain ⟨cover,apart,df,dx,pinned,distinct,freeA,freeB⟩:=of_decide_eq_true correct
 obtain ⟨sx,sy,rows⟩:=of_decide_eq_true checked
 exact onePair q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) f.open f.open p.wageA p.wageB rate p.offX p.offY p.floor
   cover apart df dx (fun j hj=>held _ (pinned j hj)) sx sy distinct (f.trueFreeSeat q held p.a freeA) (f.trueFreeSeat q held p.b freeB) rows
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.SharedBank
open Finset
def singleFee (a : Cell) (rate u v : ℤ) (i s : Cell) : ℤ :=
 if i=a then -(rate*((u+x s)^2+(v+y s)^2)) else 0
theorem physicalFixedTotal (q : Board) (m:ℕ) (fixed chairs : ℕ→Cell)
    (pin : ∀j∈range m,q (fixed j)=chairs j) (coord : Cell→ℤ) :
    (∑j∈range m,coord (q (fixed j)))=∑j∈range m,coord (chairs j) := by
 apply sum_congr rfl
 intro j hj
 rw [pin j hj]
theorem singlePhysicalCoordinate (q : Board) (d m : ℕ) (a : Cell)
 (fixed chairs : ℕ→Cell) (coord : Cell→ℤ)
 (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=(∑j∈range m,coord (chairs j))+coord (q a) := by
 have one : separate 1 (fun _=>a) := by
   intro i hi j hj _
   simp at hi hj
   omega
 rw [listedSum _ _ _ _ _ cover apart one differentFixed,physicalFixedTotal q m fixed chairs pin coord]
 simp [add_comm]
theorem everySingleDonorIsExact (q : Board) (d m : ℕ) (a : Cell) (fixed chairs : ℕ→Cell)
 (rate u v : ℤ) (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j)
 (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v) :
 rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,singleFee a rate u v i (q i) = 0 := by
 have sx:=singlePhysicalCoordinate q d m a fixed chairs x cover apart differentFixed pin
 have sy:=singlePhysicalCoordinate q d m a fixed chairs y cover apart differentFixed pin
 rw [offX] at sx
 rw [offY] at sy
 rw [sx,sy]
 simp [singleFee]
theorem allFrozenPhysicalCoordinate (q : Board) (d m : ℕ) (fixed chairs : ℕ→Cell)
 (coord : Cell→ℤ) (cover:labels d=supported m fixed) (different : separate m fixed)
 (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=∑j∈range m,coord (chairs j) := by
 rw [cover]
 unfold supported
 rw [Finset.sum_image different,physicalFixedTotal q m fixed chairs pin coord]
end RealNineGridDual.SharedBank
end
end
end ElevenPhysicalPinsNearBoard
end
section
namespace ElevenPhysicalPinsNearBoard
section
section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure FrozenPrices where
 fixed : Array Cell
 offX : ℤ
 offY : ℤ
def FrozenPrices.frozen (p:FrozenPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def FrozenPrices.anchors (p:FrozenPrices) (f:Frame) : Prop :=
 separate p.fixed.size p.frozen ∧ (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY
instance FrozenPrices.anchorDecision (p:FrozenPrices) (f:Frame) : Decidable (p.anchors f) := by
 unfold FrozenPrices.anchors separate; infer_instance
def FrozenPrices.frozenOK (p:FrozenPrices) (f:Frame) (d:ℕ) : Bool :=
 decide (p.anchors f ∧ labels d=supported p.fixed.size p.frozen)
def FrozenPrices.onlyOne (p:FrozenPrices) (f:Frame) (d:ℕ) (a:Cell) : Bool :=
 decide (p.anchors f ∧ labels d=supported 1 (fun _=>a)∪supported p.fixed.size p.frozen ∧
  Disjoint (supported 1 (fun _=>a)) (supported p.fixed.size p.frozen))
def physicalSquare (d:ℕ) (q:Board) :=
 (∑i∈labels d,x (q i))^2 + (∑i∈labels d,y (q i))^2
theorem FrozenPrices.allFixed (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ)
  (held:f.holds q) (ok:p.frozenOK f d=true) :
  physicalSquare d q=p.offX^2+p.offY^2 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover⟩:=of_decide_eq_true ok
 unfold physicalSquare
 rw [allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) x cover df (fun j hj=>held _ (pinned j hj)),sx,
     allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) y cover df (fun j hj=>held _ (pinned j hj)),sy]
theorem FrozenPrices.oneFree (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ) (a:Cell) (rate:ℤ)
 (held:f.holds q) (ok:p.onlyOne f d a=true) :
 rate*physicalSquare d q+∑i,singleFee a rate p.offX p.offY i (q i)=0 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover,apart⟩:=of_decide_eq_true ok
 exact everySingleDonorIsExact q d p.fixed.size a p.frozen (fun j=>f.pos (p.frozen j))
    rate p.offX p.offY cover apart df (fun j hj=>held _ (pinned j hj)) sx sy
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual
open Finset
end RealNineGridDual
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
inductive Tariff where
 | parity
 | frozen (p:FrozenPrices)
 | one (p:FrozenPrices) (a:Cell)
 | two (p:PairPrices)
 | axes (ax ay:AxisPrices)
def Tariff.wage (t:Tariff) (rate:ℤ) (i s:Cell) : ℤ :=
 match t with
 | .parity | .frozen _ => 0
 | .one p a => singleFee a rate p.offX p.offY i s
 | .two p => p.fee i s
 | .axes ax ay => ax.fee i s+ay.fee i s
def Tariff.floor (t:Tariff) (d:ℕ) (rate:ℤ) : ℤ := match t with
 | .parity => 0
 | .frozen p => rate*(p.offX^2+p.offY^2)
 | .one _ _ => 0
 | .two p => p.floor
 | .axes ax ay => ax.floor+ay.floor
def Tariff.accept (t:Tariff) (f:Frame) (d:ℕ) (rate:ℤ) : Bool := match t with
 | .parity => true
 | .frozen p => p.frozenOK f d
 | .one p a => p.onlyOne f d a
 | .two p => decide (p.truth f d ∧ p.numerics f rate)
 | .axes ax ay => decide (ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate)
theorem Tariff.everyFeeIsGenuine (t:Tariff) (f:Frame) (q:Board) (d:ℕ) (rate:ℤ)
 (nonneg:0≤rate) (held:f.holds q) (ok:t.accept f d rate=true) :
 t.floor d rate≤rate*physicalSquare d q+∑i,t.wage rate i (q i) := by
 cases t with
 | parity =>
    have h:0≤rate*physicalSquare d q:=mul_nonneg nonneg (by unfold physicalSquare; positivity)
    simpa [Tariff.floor,Tariff.wage] using h
 | frozen p =>
    have e:=p.allFixed f q d held ok
    simp [Tariff.floor,Tariff.wage,e]
 | one p a =>
    exact le_of_eq (p.oneFree f q d a rate held ok).symm
 | two p =>
    have checks:p.truth f d ∧ p.numerics f rate:=of_decide_eq_true ok
    exact p.truePayout f d rate q held (decide_eq_true checks.1) (decide_eq_true checks.2)
 | axes ax ay =>
    have checks : ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate :=
      of_decide_eq_true ok
    obtain ⟨axisX,axisY,axp,axc,ayp,ayc⟩:=checks
    have px:=ax.truePayout f d rate q held (decide_eq_true axp) (decide_eq_true axc)
    have py:=ay.truePayout f d rate q held (decide_eq_true ayp) (decide_eq_true ayc)
    simp only [signed,axisX,Bool.false_eq_true,if_false] at px
    simp only [signed,axisY,if_true] at py
    simp only [Tariff.floor,Tariff.wage,physicalSquare,Finset.sum_add_distrib]
    linarith only [px,py]
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
def Tariff.pays (p:Tariff) (i:Cell) : Bool := match p with
 | .parity | .frozen _ => false
 | .one _ a => i==a
 | .two p => i==p.a || i==p.b
 | .axes ax ay => decide (ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size)
theorem Tariff.nothingFromOtherTiles (p:Tariff) (r:ℤ) (i s:Cell) (h:p.pays i=false) :
 p.wage r i s=0 := by
 cases p with
 | parity => rfl
 | frozen f => rfl
 | one f a =>
    have no:i≠a:=by simpa [Tariff.pays] using h
    simp [Tariff.wage,singleFee,no]
 | two p =>
    have no:i≠p.a ∧ i≠p.b := by simpa [Tariff.pays] using h
    simp [Tariff.wage,PairPrices.fee,twoRowFee,no.1,no.2]
 | axes ax ay =>
    have z:¬(ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size) := by simpa [Tariff.pays] using h
    have x:¬ax.p.slot i<ax.p.unpinned.size:=fun bad=>z (Or.inl bad)
    have y:¬ay.p.slot i<ay.p.unpinned.size:=fun bad=>z (Or.inr bad)
    simp [Tariff.wage,AxisPrices.fee,singleAxisDue,x,y]
structure Sheet where
 frame : Frame
 scale : ℤ
 rows : Array ℤ
 cols : Array ℤ
 banks : Array Tariff
 menu : Array (Array ℕ)
 allowedSeats : Array ℕ
def Sheet.row (c:Sheet) (i:Cell) := c.rows[i.val]?.getD 0
def Sheet.col (c:Sheet) (s:Cell) := c.cols[s.val]?.getD 0
def Sheet.purse (c:Sheet) (d:ℕ) := c.banks[d]?.getD .parity
def Sheet.contributors (c:Sheet) (i:Cell) : Finset ℕ := (c.menu[i.val]?.getD #[]).toList.toFinset
def smallTotients : Array ℤ := #[0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
def fastPhi (d:ℕ) : ℤ := smallTotients[d]?.getD 0
theorem trueTotients : ∀j:Fin 41,(j.val.totient:ℤ)=fastPhi j.val := by decide +kernel
def Sheet.rate (c:Sheet) (d:ℕ) := c.scale*fastPhi d
def Sheet.pay (c:Sheet) (d:ℕ) (i s:Cell) := (c.purse d).wage (c.rate d) i s
def smallMasses : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
def fastMass (i:Cell) := smallMasses[i.val]?.getD 0
theorem trueMass : ∀i:Cell,mass i=fastMass i := by decide +kernel
def Sheet.exactMenu (c:Sheet) : Prop := ∀i:Cell,c.contributors i=(Icc 1 40).filter (fun d=>(c.purse d).pays i=true)
instance Sheet.menuDecidable (c:Sheet) : Decidable c.exactMenu := by unfold Sheet.exactMenu; infer_instance
def Sheet.salary (c:Sheet) (i s:Cell) :=
 c.scale*fastMass i*(x s^2+y s^2)+∑d∈c.contributors i,c.pay d i s
theorem Sheet.trueSalary (c:Sheet) (i s:Cell) (ok:decide c.exactMenu=true) :
 prize c.scale c.pay i s=c.salary i s := by
 have menu:=of_decide_eq_true ok i
 unfold prize Sheet.salary moment
 rw [trueMass,menu]
 rw [←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd hn
 by_cases h:(c.purse d).pays i=true
 · exact (hn (Finset.mem_filter.mpr ⟨hd,h⟩)).elim
 · exact (c.purse d).nothingFromOtherTiles (c.rate d) i s (by cases hh:(c.purse d).pays i <;> simp_all)
end RealNineGridDual.ReifiedOriginal
end
end

section
section
open scoped BigOperators
open Finset
namespace OriginalNineGridArithmetic
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 9 : ℕ)
def row (s : Cell) : ℤ := (s.val / 9 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 81) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
  let y (s : Fin 81) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
  let labels (d : ℕ) : Finset (Fin 81) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 81, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
def original (q : Board) : ℤ :=
  ∑ d ∈ Icc 1 40, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
end OriginalNineGridArithmetic
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset
def Sheet.extra (c:Sheet) (i s:Cell) : Bool :=
 (c.allowedSeats[i.val]?.getD (2^81-1)).testBit s.val
def Sheet.allows (c:Sheet) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else c.frame.open s && c.extra i s
theorem Sheet.permitted (c:Sheet) (q:Board) (hf:c.frame.holds q)
 (hr:∀i,c.extra i (q i)=true) (i:Cell) : c.allows i (q i)=true := by
 by_cases h:i∈c.frame.pinned
 · simp [Sheet.allows,h,hf i h]
 · simp [Sheet.allows,h,c.frame.trueFreeSeat q hf i h,hr]
def Sheet.rowOK (c:Sheet) (i:Cell) : Bool :=
 decide (∀s:Cell,c.allows i s=true → c.salary i s≤c.row i+c.col s)
def Sheet.low (c:Sheet) (d:ℕ) := (c.purse d).floor d (c.rate d)
def Sheet.total (c:Sheet) := ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
def mb (m:ℕ) (s:Cell) := m.testBit s.val
def Frame.matches (f:Frame) (m:ℕ) : Prop := ∀s:Cell,f.open s=mb m s
instance Frame.matchDecision (f:Frame) (m:ℕ) : Decidable (f.matches m) := by unfold Frame.matches;infer_instance
def Sheet.quickAllow (c:Sheet) (m:ℕ) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else mb m s && c.extra i s
theorem Sheet.allowCorrect (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i s:Cell) :
 c.allows i s=c.quickAllow m i s := by simp [Sheet.allows,Sheet.quickAllow,ok s]
def Sheet.simpleRow (c:Sheet) (m:ℕ) (i:Cell) : Bool :=
 (List.finRange 81).all fun s=> if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
theorem Sheet.trueRow (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i:Cell) (h:c.simpleRow m i=true) : c.rowOK i=true := by
 apply decide_eq_true;intro s hs
 have allowed:c.quickAllow m i s=true:=(c.allowCorrect m ok i s).symm.trans hs
 have cell:=List.all_eq_true.mp h s (List.mem_finRange s)
 simpa [allowed] using cell
def Tariff.quickAccept (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) : Bool :=
 match p with
 | .two v => decide (v.truth f d ∧
   (∑j∈range v.fixed.size,x (f.pos (v.frozen j)))=v.offX ∧
   (∑j∈range v.fixed.size,y (f.pos (v.frozen j)))=v.offY ∧
   ∀s:Cell,pairSeatRows (mb m) (mb m) rate v.offX v.offY v.floor v.wageA v.wageB s=true)
 | _ => p.accept f d rate
theorem Tariff.quickCorrect (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) (ok:f.matches m) :
 p.accept f d rate=p.quickAccept f m d rate := by
 have ident:f.open=mb m:=funext ok
 cases p <;> try rfl
 simp only [Tariff.accept,Tariff.quickAccept,PairPrices.numerics,ident]
end RealNineGridDual.ReifiedOriginal
end
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def tile (j k:Fin 9):Cell:=⟨9*j.val+k.val,by omega⟩
def divisor (j:Fin 10)(k:Fin 4):Nat:=4*j.val+k.val+1
def paidOwnerPage (c:Sheet)(m:Nat)(j:Fin 9):Bool:=
 (List.finRange 9).all fun k=>c.simpleRow m (tile j k)
def paidDivisorPage (c:Sheet)(m:Nat)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d)
def allPayments (c:Sheet)(m:Nat):Prop:=
 (∀j:Fin 9,paidOwnerPage c m j=true) ∧ (∀j:Fin 10,paidDivisorPage c m j=true)
theorem everyRelevantBill (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (d:Nat)(hd:d∈Icc 1 40):
 (c.purse d).accept c.frame d (c.rate d)=true:=by
 obtain ⟨lo,hi⟩:=mem_Icc.mp hd
 let j:Fin 10:=⟨(d-1)/4,by omega⟩
 let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
 have bills:=all.2 j
 have fine:=List.all_eq_true.mp bills k (List.mem_finRange k)
 have eq:divisor j k=d:=by dsimp [divisor,j,k];omega
 dsimp only at fine
 rw [eq] at fine
 rw [Tariff.quickCorrect _ c.frame m _ _ seats];exact fine
theorem everyRelevantRow (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (i:Cell):c.rowOK i=true:=by
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have rows:=all.1 j
 have fine:=List.all_eq_true.mp rows k (List.mem_finRange k)
 have eq:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
 exact c.trueRow _ seats _ (eq ▸ fine)
theorem genuineBillForOneDivisor (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q) (seats:c.frame.matches m)(all:allPayments c m)
 (d:Nat)(hd:d∈Icc 1 40):c.low d≤bank c.scale c.pay q d:=by
 have interval:=Finset.mem_Icc.mp hd
 have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
 have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
 have nonneg : 0≤c.rate d:=by rw [rate];positivity
 have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held
   (everyRelevantBill c m seats all d hd)
 change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
 rw [←mul_assoc,←rate]
 exact p
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def naturalDivisors: Array (Array ℕ):=((List.finRange 81).map fun i=>
 (((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))).toArray).toArray
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard
end
section
namespace ElevenPhysicalPinsNearBoard
section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
def gap (c:Sheet)(i s:Cell):ℤ:=c.row i+c.col s-c.salary i s
/- Each reference placement is a true bijection. A potential may be chosen anew for
the seat being tested; its global charges then cancel between two permutations. -/
/- Any individually derived excess in the physical divisor bills can be combined with
the alternate assignment price. No interpolated layouts, optimizer or integrality relaxation. -/
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open Finset SharedBank
inductive Piece where
 | axis (which:Bool)(row:Array ℤ)
 | cell (w:Array ℤ)
 | one (r u v:ℤ)
def axisParts(v:AxisPrices)(i:Cell):List Piece:=
 let j:=v.p.slot i
 if j<v.p.unpinned.size then [.axis v.a (v.rows[j]?.getD #[])] else []
def pieces(t:Tariff)(r:ℤ)(i:Cell):List Piece:= match t with
 | .parity|.frozen _=>[]
 | .one z a=>if i=a then [.one r z.offX z.offY] else []
 | .two p=>(if i=p.a then [.cell p.wageA]else[])++(if i=p.b then [.cell p.wageB]else[])
 | .axes v w=>axisParts v i++axisParts w i
def price(s:Cell):Piece→ℤ
 | .axis a v=>v[(coordinate a s).val]?.getD 0
 | .cell w=>valueAt w s
 | .one r u v=> -(r*((u+x s)^2+(v+y s)^2))
def charges(c:Sheet)(i:Cell)(ds:List ℕ):List Piece:=ds.flatMap fun d=>pieces (c.purse d) (c.rate d) i
def divisorsAt(i:Cell):List ℕ:=((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open SharedBank
def signedIndex(k:Fin 9):ℤ:=2*(k.val:ℤ)-8
def axisValue (t:Bool)(k:Fin 9):Piece→ℤ
 | .axis a row=>if a=t then row[k.val]?.getD 0 else 0
 | .cell _=>0
 | .one r u v=> -(r*((if t then v else u)+signedIndex k)^2)
def wholeCell(s:Cell):Piece→ℤ
 | .cell w=>valueAt w s
 | _=>0
def cashOnly : Piece→Option (Array ℤ)
 | .cell w=>some w
 | _=>none
def totalAt(s:Cell)(ls:List (Array ℤ)):ℤ:=(ls.map (fun x=>valueAt x s)).sum
def nine (f:Fin 9→ℤ):Array ℤ:=((List.finRange 9).map f).toArray
structure PhysicalRows where
 rowTariff : Array ℤ
 colTariff : Array ℤ
 exceptionallyCoupled : List (Array ℤ)
def compileOwner(c:Sheet)(i:Cell):PhysicalRows:=
 let ls:=charges c i (divisorsAt i)
 let mass:=c.scale*fastMass i
 ⟨nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue false k)).sum),
  nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue true k)).sum),ls.filterMap cashOnly⟩
def atSeat(p:PhysicalRows)(s:Cell):ℤ:=
 (p.rowTariff[(coordinate false s).val]?.getD 0)+(p.colTariff[(coordinate true s).val]?.getD 0)+totalAt s p.exceptionallyCoupled
def ownerPaid(c:Sheet)(m:ℕ)(i:Cell):Bool:=
 let rates:=compileOwner c i
 (List.finRange 81).all fun s=>if c.quickAllow m i s then decide (atSeat rates s≤c.row i+c.col s) else true
def originalOwnerPage(c:Sheet)(m:ℕ)(j:Fin 9):Bool:=(List.finRange 9).all fun k=>ownerPaid c m (tile j k)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open SharedBank FactoredOwners
abbrev Id := Fin 9
def mr (s:Cell):Id:=coordinate false s
def mc (s:Cell):Id:=coordinate true s
theorem px (s:Cell):signedIndex (mr s)=x s:=(signedIsCoordinate false s).symm
theorem py (s:Cell):signedIndex (mc s)=y s:=(signedIsCoordinate true s).symm

def top:ℤ:=2^60
def columnCost (rate v:ℤ)(w:Array ℤ)(b p k:Id):ℤ:=
 rate*(v+signedIndex b+signedIndex k)^2+valueAt w (tile p k)
def entry (ok:Cell→Bool)(rate v:ℤ)(w:Array ℤ)(skip:Bool)(b p k:Id):ℤ:=
 if ok (tile p k) && !(skip && b==k) then columnCost rate v w b p k else top
def floorAt (ok:Cell→Bool)(r v:ℤ)(w:Array ℤ)(skip:Bool)(b p:Id):ℤ:=
 ((List.finRange 9).map (entry ok r v w skip b p)).foldl min top
def matrix (f:Id→Id→ℤ):Array (Array ℤ):=Array.ofFn fun b=>nine (f b)
def cell (a:Array (Array ℤ))(b p:Id):ℤ:=((a[b.val]?.getD #[])[p.val]?).getD 0
def trueBill (okA okB:Cell→Bool)(r u v lim:ℤ)(w z:Array ℤ):Bool:=
 let full:=matrix (floorAt okB r v z false)
 let apart:=matrix (floorAt okB r v z true)
 (List.finRange 81).all fun s=>if okA s then (List.finRange 9).all fun p=>
    decide (lim≤r*(u+x s+signedIndex p)^2 + valueAt w s +
     cell (if mr s=p then apart else full) (mc s) p) else true

end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard
end
section
namespace ElevenPhysicalPinsNearBoard
section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant
open Finset
theorem foldBound (b d:ℤ)(l:List ℤ)(v:ℤ)(start:b≤d*v)(other:∀x∈l,b≤d*x):
 b≤d*l.foldl min v:=by
 induction l generalizing v with
 | nil => exact start
 | cons a t ih =>
   change b≤d*t.foldl min (min v a)
   apply ih
   · rcases le_total v a with h|h
     · simpa [min_eq_left h] using start
     · simpa [min_eq_right h] using other a (by simp)
   · exact fun x hx=>other x (List.mem_cons_of_mem _ hx)
theorem computeDominates (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val):
 ∀j≤n,∀z≤8*j,p j z≤d*look (compute rows large j) z:=by
 intro j
 induction j with
 | zero =>
   intro _ z hz
   have e:z=0:=by omega
   subst z
   simpa [look,compute] using origin
 | succ j ih =>
   intro hj z hz
   have h: z<8*(j+1)+1:=by omega
   let old:=compute rows large j
   let vals:List ℤ:=(List.finRange 9).map (proposed rows large j old z)
   have lower:p (j+1) z≤d*vals.foldl min large:=by
     apply foldBound _ _ _ _ (infinity _ hj _ hz)
     intro t ht
     obtain ⟨c,_,rfl⟩:=List.mem_map.mp ht
     dsimp only [proposed]
     split
     next cond =>
       obtain ⟨left,small⟩:=cond
       have rest:=ih (by omega) (z-c.val) small
       have one:=arc j (by omega) (z-c.val) small c
       rw [Nat.sub_add_cancel left] at one
       dsimp only [old]
       rw [mul_add]
       linarith
     next no => exact infinity _ hj _ hz
   simpa [vals,old,look,compute,next,h] using lower
theorem ordinaryFinalCheckOfPotentials (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(rate shift floor:ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val)
 (last:∀z≤8*n,d*floor≤d*tax rate shift z+p n z):
 finalCheck n rate shift floor large rows=true:=by
 unfold finalCheck
 apply List.all_eq_true.mpr
 intro z hz
 have bound:z≤8*n:=by have:=List.mem_range.mp hz;omega
 have h:=computeDominates rows large d n p pos origin infinity arc n (by omega) z bound
 have t:=last z bound
 apply decide_eq_true
 by_contra! deny
 have neg:=mul_lt_mul_of_pos_left deny pos
 rw [mul_add] at neg
 linarith
/- Each row gives eight one-dimensional inequalities. There is no arc-by-arc recomputation
when a single slope lies below all actual numbered salaries. -/
def affine (a:ℤ)(g:Array ℤ)(j z:ℕ):ℤ:=a*(z:ℤ)+∑i∈range j,look g i
end RealPhysicalNineAxis.SelfPaid.RationalMinorant
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def bill (A s a u : ℤ) := A*(s+2*u)^2+a*u
theorem lowerAtCheckedSeat (A s a limit k z:ℤ) (hA:0≤A)(lim0:0≤z)(lim1:z≤limit)
 (left:k=0 ∨ 4*A*(s+2*k-1)+a≤0)
 (right:k=limit ∨ 0≤4*A*(s+2*k+1)+a) : bill A s a k≤bill A s a z := by
 have ident:bill A s a z-bill A s a k=(z-k)*(4*A*(s+z+k)+a):=by unfold bill;ring
 rw [←sub_nonneg,ident]
 rcases lt_trichotomy k z with lk|eq|rk
 · have one:0≤z-k-1:=by omega
   have rs:=right.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:0≤4*A*(s+z+k)+a:=by nlinarith only [rs,extra]
   exact mul_nonneg (by omega) q
 · simp [eq]
 · have one:0≤k-z-1:=by omega
   have ls:=left.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:4*A*(s+z+k)+a≤0:=by nlinarith only [ls,extra]
   exact mul_nonneg_of_nonpos_of_nonpos (by omega) q
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def least (W:Table)(j:ℕ)(a:ℤ):ℤ :=
 ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)).foldl min (840*get W j 0)
theorem least_le (W:Table)(j:ℕ)(a:ℤ)(c:Fin 9):least W j a≤840*get W j c.val-a*(c.val:ℤ):=by
 apply foldMinMember
 exact List.mem_map.mpr ⟨c.val,List.mem_range.mpr c.isLt,rfl⟩
def balance (W:Table)(a:ℤ):ℕ→ℤ
 | 0 => 0
 | j+1 => balance W a j+least W j a
def allowance (W:Table):ℕ→ℤ
 | 0 => 0
 | j+1 => allowance W j+max 0 (840*get W j 0)
theorem allowance_mono(W:Table):Monotone (allowance W):=by
 apply monotone_nat_of_le_succ
 intro j
 have h:=le_max_left (0:ℤ) (840*get W j 0)
 simp only [allowance]
 omega
theorem balance_le(W:Table)(a:ℤ)(j:ℕ):balance W a j≤allowance W j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  have h:=foldMinStart ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)) (840*get W j 0)
  have h':least W j a ≤ max 0 (840*get W j 0):=le_trans h (le_max_right _ _)
  exact add_le_add ih h'
def roof (W:Table)(a:ℤ)(j z:ℕ):ℤ:=balance W a j+a*(z:ℤ)
def onePoint (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Prop :=
 0≤r ∧ k≤8*n ∧ allowance W n + max 0 a * ((8*n:ℕ):ℤ)≤840*large ∧
 (k=0 ∨ 4*(840*r)*(s+2*(k:ℤ)-1)+a≤0) ∧
 (k=8*n ∨ 0≤4*(840*r)*(s+2*(k:ℤ)+1)+a) ∧
 840*f≤bill (840*r) s a (k:ℤ)+balance W a n
instance (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Decidable (onePoint W n a r s f large k):=by unfold onePoint;infer_instance
theorem certifiesAll (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ)
 (h:onePoint W n a r s f large k):finalCheck n r s f large W=true:=by
 obtain ⟨hr,_,hroof,left,right,paid⟩:=h
 apply ordinaryFinalCheckOfPotentials W large 840 n (roof W a) r s f (by decide)
 · simp [roof,balance]
 · intro j hj z hz
   have b:=le_trans (balance_le W a j) (allowance_mono W hj)
   have az: a*(z:ℤ) ≤ max 0 a*((8*n:ℕ):ℤ):=by
    calc a*(z:ℤ) ≤ max 0 a*(z:ℤ):=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
         _ ≤ max 0 a*((8*n:ℕ):ℤ):=mul_le_mul_of_nonneg_left (by exact_mod_cast (show z≤8*n by omega)) (le_max_left _ _)
   exact le_trans (add_le_add b az) hroof
 · intro j _ z _ c
   have step:=least_le W j a c
   simp only [roof,balance,Nat.cast_add,mul_add]
   linarith only [step]
 · intro z hz
   have zl:(0:ℤ)≤(z:ℤ):=by positivity
   have zu:(z:ℤ)≤((8*n:ℕ):ℤ):=by exact_mod_cast hz
   have h:=lowerAtCheckedSeat (840*r) s a ((8*n:ℕ):ℤ) (k:ℤ) (z:ℤ) (by positivity) zl zu
     (left.imp (fun e=>by exact_mod_cast e) id)
     (right.imp (fun e=>by exact_mod_cast e) id)
   unfold bill at paid h
   unfold tax roof
   nlinarith only [paid,h]
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix
/- Each prefix is provided explicitly, but both adjacent entries are checked against
each actual original eight-coordinate row; no cumulative prices are trusted. -/
def pot (offset:Array ℤ)(a:ℤ)(j z:ℕ):ℤ:=look offset j+a*(z:ℤ)
def test(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Prop:=
  0<d ∧ look v 0≤0 ∧
  (∀j:Fin (n+1),look v j.val+max 0 (a*((8*j.val:ℕ):ℤ))≤d*large) ∧
  (∀j:Fin n,∀c:Fin 9,look v (j.val+1)+a*(c.val:ℤ)≤look v j.val+d*get rows j.val c.val) ∧
  (∀z:Fin (8*n+1),d*floor≤d*tax rate shift z.val+pot v a n z.val)
instance(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Decidable (test rows n d a rate shift floor large v):=by unfold test;infer_instance
theorem sound (rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ)
 (ok:test rows n d a rate shift floor large v):finalCheck n rate shift floor large rows=true:=by
 obtain ⟨hd,h0,hmax,hstep,hend⟩:=ok
 apply ordinaryFinalCheckOfPotentials rows large d n (pot v a) rate shift floor hd
 · simpa only [pot,Nat.cast_zero,mul_zero,add_zero] using h0
 · intro j hj z hz
   have base:=hmax ⟨j,by omega⟩
   have bound:a*(z:ℤ) ≤ max 0 (a*((8*j:ℕ):ℤ)):=by
    rcases le_total 0 a with ha|ha
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hz) ha) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)) (le_max_left _ _)
   dsimp only at base
   unfold pot
   linarith only [base,bound]
 · intro j hj z _ c
   have step:=hstep ⟨j,hj⟩ c
   dsimp only at step
   simp only [pot,Nat.cast_add,mul_add]
   linarith
 · intro z hz
   exact hend ⟨z,by omega⟩
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix

namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
theorem axesPaidFromTwoOriginalPrefixes(t:Tariff)(x y:AxisPrices)(f:Frame)(m d:ℕ)(r:ℤ)(same:t=.axes x y)
 (hx:x.a=false)(hy:y.a=true)(xt:x.p.truth f d)(yt:y.p.truth f d)(xn:x.numerics f r)(yn:y.numerics f r):t.quickAccept f m d r=true:=by
 rw [same];exact decide_eq_true ⟨hx,hy,xt,xn,yt,yn⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
def minimumBill(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 PhysicalOneCoordinate.onePoint v.rows v.p.unpinned.size a r v.shift v.floor v.large k
instance(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Decidable (minimumBill v f r a k):=by unfold minimumBill;infer_instance
theorem enoughAtOneSeat(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ)(h:minimumBill v f r a k):v.numerics f r:=
 ⟨h.1,PhysicalOneCoordinate.certifiesAll _ _ _ _ _ _ _ _ h.2⟩
def exactPairAtMinimum(t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ):Bool:=
 match t with | .axes x y=>decide (x.a=false ∧ y.a=true ∧ x.p.truth f d ∧ y.p.truth f d ∧ minimumBill x f r a k ∧ minimumBill y f r b l) | _=>false
theorem acceptsTheOriginalBank (t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ)
 (h:exactPairAtMinimum t f m d r a b k l=true):t.quickAccept f m d r=true:=by
 cases t with
 | parity=>simp [exactPairAtMinimum] at h
 | frozen z=>simp [exactPairAtMinimum] at h
 | one z w=>simp [exactPairAtMinimum] at h
 | two z=>simp [exactPairAtMinimum] at h
 | axes x y=>
   obtain ⟨xa,ya,xt,yt,xr,yr⟩:=of_decide_eq_true h
   exact axesPaidFromTwoOriginalPrefixes _ x y f m d r rfl xa ya xt yt (enoughAtOneSeat x f r a k xr) (enoughAtOneSeat y f r b l yr)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualDonorsAtNineFrame(f:Frame)(d:ℕ):Donors:=
 let ary:List Cell:=(List.finRange 81).filter fun j=>decide (d ∣ j.val+1)
 let available:=ary.filter fun i=>decide (i ∉ f.pinned)
 let frozen:=ary.filter fun i=>decide (i ∈ f.pinned)
 ⟨available.toArray,frozen.toArray,((List.finRange 81).map fun i=>available.idxOf i).toArray⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualMinimumCostAtSlope(rows:RealPhysicalNineAxis.Table)(j:ℕ)(a:ℤ):ℤ:=
 (List.range 9).foldl (fun best c=>min best (840*RealPhysicalNineAxis.get rows j c-a*(c:ℤ))) (840*RealPhysicalNineAxis.get rows j 0)
def actualCumulativePrefixes(rows:RealPhysicalNineAxis.Table)(n:ℕ)(a:ℤ):Array ℤ:=
 (List.range n).foldl (fun (v:Array ℤ) j=>v.push (v.back!+actualMinimumCostAtSlope rows j a)) #[0]
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def seatEntry(l:List Cell)(i:ℕ):Cell:=l[i]?.getD 0
def physicalDonorsFromLists (u v:List Cell):Donors :=
 ⟨u.toArray,v.toArray,((List.finRange 81).map fun i=>u.idxOf i).toArray⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def trueAxis (f:Frame)(d:ℕ)(v:AxisPrices):AxisPrices := {v with p:=actualDonorsAtNineFrame f d}
def canonicalPurse (t:Tariff)(f:Frame)(d:ℕ):Tariff:= match t with
 | .axes x y=>.axes (trueAxis f d x) (trueAxis f d y)
 | t=>t
abbrev Contact := (ℤ×ℕ)×(ℤ×ℕ)
def numericalPayment(x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Prop :=
 match w with
 | some ((a,k),(b,l))=>minimumBill x f r a k ∧ minimumBill y f r b l
 | none=>x.numerics f r ∧ y.numerics f r
instance (x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Decidable (numericalPayment x y f r w):=by
 cases w with | none=>unfold numericalPayment;infer_instance | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;unfold numericalPayment;infer_instance
def originalBill (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:= match t with
 | .axes x y=>decide (x.a=false ∧ y.a=true ∧ numericalPayment (trueAxis f d x) (trueAxis f d y) f r w)
 | t=>t.quickAccept f m d r
def physicalContactsPage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;originalBill (c.purse d) c.frame m d (c.rate d) (w d)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open Finset SharedBank
def payInvoice (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:=
 match t with
 | .two p=>decide (p.truth f d ∧
  (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
  (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
  trueBill (mb m) (mb m) r p.offX p.offY p.floor p.wageA p.wageB=true)
 | _=>originalBill t f m d r w
def certificatePage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;payInvoice (c.purse d) c.frame m d (c.rate d) (w d)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard
end
section
namespace ElevenPhysicalPinsNearBoard
section
/- The centered coordinates are those of the reduction. Split the ordered
sum before taking its natural-number half, then expand the common divisor
and evaluate each resulting second moment. -/

namespace DelacorteNinePhysicalMomentProof
open Finset

private theorem double {N : ℕ} (f : Fin N → Fin N → ℕ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    2 * ((∑ i, ∑ j, f i j) / 2) = ∑ i, ∑ j, f i j := by
  let g (i j : Fin N) := if i < j then f i j else 0
  have he : ∀ i j, f i j = g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [g, h, h.not_gt]
    · simp [g, hz]
    · simp [g, h, h.not_gt, hf j i]
  have h : (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, g i j := by
    simp only [he, sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => g j i)]
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem divisors {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    (Nat.gcd (i.val+1) (j.val+1)).divisors =
      (Icc 1 (N/2)).filter (fun d => d ∣ i.val+1 ∧ d ∣ j.val+1) := by
  have hp := Nat.gcd_pos_of_pos_left (j.val+1) (Nat.succ_pos i.val)
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hi,hj⟩,_⟩
    have hd := Nat.pos_of_dvd_of_pos hi (Nat.succ_pos _)
    have hlim (x : Fin N) (hx : d ∣ x.val+1) (h : N/2 < d) : x.val+1 = d := by
      obtain ⟨k,hk⟩ := hx
      rcases k with _|(_|k)
      · simp at hk
      · simpa using hk
      · have := Nat.mul_le_mul_left d (show 2 ≤ k+1+1 by omega)
        omega
    refine ⟨⟨hd, ?_⟩, hi,hj⟩
    by_contra! h
    exact hne (Fin.ext (by have hi₁ := hlim i hi h; have hj₁ := hlim j hj h; omega))
  · exact fun h => ⟨h.2, hp.ne'⟩

private theorem moment {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
      2 * ((s.card : ℤ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i)^2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

end DelacorteNinePhysicalMomentProof

open Finset DelacorteNinePhysicalMomentProof OMA.S_oeis_a261177

/- Adapted from the accepted general normalization, upstream proof adeb4a8e. -/
theorem DelacorteNinePhysicalMomentProof.normalized :
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n × Fin n)),
    let g : Fin (n*n) → Fin n × Fin n := fun i => σ.symm (finProdFinEquiv.symm i)
    let x := fun i => 2 * ((g i).1.val : ℤ) - (n-1 : ℤ)
    let y := fun i => 2 * ((g i).2.val : ℤ) - (n-1 : ℤ)
    4 * (val n (fun p => (finProdFinEquiv (σ p)).val + 1) : ℤ) =
      ∑ d ∈ Icc 1 (n*n/2),
        let s := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, (x i ^ 2 + y i ^ 2)) -
          (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2) := by
  intro n σ
  let e : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm.trans σ.symm
  let X (i : Fin (n*n)) := ((e i).1.val : ℤ)
  let Y (i : Fin (n*n)) := ((e i).2.val : ℤ)
  let x i := 2 * X i - ((n:ℤ)-1)
  let y i := 2 * Y i - ((n:ℤ)-1)
  let F (i j : Fin (n*n)) := Nat.gcd (i.val+1) (j.val+1) *
    ((X i-X j)^2 + (Y i-Y j)^2).toNat
  let s (d : ℕ) := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
  let D := Icc 1 (n*n/2)
  let A (i j : Fin (n*n)) := (x i - x j)^2 + (y i - y j)^2
  have hz (i) : F i i = 0 := by simp [F]
  have hs (i j) : F i j = F j i := by
    unfold F
    rw [Nat.gcd_comm, show (X i-X j)^2 = (X j-X i)^2 by ring, show (Y i-Y j)^2 = (Y j-Y i)^2 by ring]
  have hv : OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (σ p)).val + 1) = (∑ i, ∑ j, F i j) / 2 := by
    unfold OMA.S_oeis_a261177.val
    congr 1
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    simp [F, X, Y, e, Nat.mod_add_div]
  have hpair (i j) : 4 * (F i j : ℤ) =
      ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 := by
    by_cases h : i = j
    · subst j; simp [hz, A]
    rw [← sum_filter, ← divisors i j h, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    unfold F A x y
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by positivity)]
    ring
  dsimp only
  rw [hv]
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  have he : 2 * (↑((∑ i, ∑ j, F i j) / 2) : ℤ) = ↑(∑ i, ∑ j, F i j) := by
    exact_mod_cast DelacorteNinePhysicalMomentProof.double F hs hz
  rw [mul_left_comm, he]
  conv_lhs => simp only [Nat.cast_sum, mul_sum, hpair]
  conv_rhs => rw [mul_sum]
  rw [show (∑ i, ∑ j, ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      ∑ d ∈ D, ∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 from by
    rw [sum_comm (s := D)]
    exact sum_congr rfl (fun _ _ => sum_comm)]
  apply sum_congr rfl
  intro d _
  have hsum : (∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      (d.totient : ℤ) * ∑ i ∈ s d, ∑ j ∈ s d, A i j := by
    simp only [s, sum_filter, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : d ∣ i.val+1 <;> simp [hi, mul_sum]
  rw [hsum]
  simp only [A, sum_add_distrib, moment]
  change _ = 2 * ((d.totient : ℤ) * ((↑(s d).card : ℤ) * ((∑ i ∈ s d, x i ^ 2) +
    ∑ i ∈ s d, y i ^ 2) - (∑ i ∈ s d, x i)^2 - (∑ i ∈ s d, y i)^2))
  ring
namespace DelacorteNinePhysical
open Finset OMA.S_oeis_a261177
abbrev Cell := Fin 81
abbrev Square := Fin 9 × Fin 9
abbrev Board := Equiv.Perm Cell
def grid (q : Board) : Cell ≃ Square := q.trans (finProdFinEquiv (m:=9) (n:=9)).symm
def X (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).1.val) : ℤ)) - 8
def Y (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).2.val) : ℤ)) - 8
def donors (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def charge (q : Board) (d : ℕ) : ℤ :=
 let s := donors d
 (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((X (q i)) ^ 2 + (Y (q i)) ^ 2)) -
  (∑ i ∈ s, X (q i)) ^ 2 - (∑ i ∈ s, Y (q i)) ^ 2)
def physical (q : Board) := val 9 (fun p => ((grid q).symm p).val + 1)
theorem fortyRealDivisors (q : Board) :
    4 * (physical q : ℤ) = ∑ d ∈ Icc 1 40, charge q d := by
  let σ : Equiv.Perm Square := (grid q).symm.trans (finProdFinEquiv (m:=9) (n:=9)).symm
  have v := DelacorteNinePhysicalMomentProof.normalized 9 σ
  simpa [physical,charge,donors,X,Y,σ,grid] using v
end DelacorteNinePhysical
end

section
open Finset
namespace DelacorteNinePhysical
theorem scorePaysTheRealSalary (q : Board) :
    4 * (physical q : ℤ) = RealNineGridDual.original q := by
  rw [fortyRealDivisors]
  have hx (s : Cell) : X s = RealNineGridDual.x s := by rfl
  have hy (s : Cell) : Y s = RealNineGridDual.y s := by rfl
  have hl (d : ℕ) : donors d = RealNineGridDual.labels d := by rfl
  unfold RealNineGridDual.original RealNineGridDual.moment RealNineGridDual.mass
  change _ = (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ OriginalNineGridArithmetic.labels d then
    (d.totient : ℤ) * ((OriginalNineGridArithmetic.labels d).card : ℤ) else 0) *
    ((RealNineGridDual.x (q i))^2 + (RealNineGridDual.y (q i))^2)) - _
  rw [OriginalNineGridArithmetic.interchange,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have sameLabels : OriginalNineGridArithmetic.labels d=RealNineGridDual.labels d := rfl
  simp only [charge,RealNineGridDual.scatter,hx,hy,hl,sameLabels]
  change (d.totient:ℤ) * (((RealNineGridDual.labels d).card:ℤ) * _ - _ - _) =
    (d.totient:ℤ) * ((RealNineGridDual.labels d).card:ℤ) * _ - (d.totient:ℤ) * (_ + _)
  ring
theorem unflatten (q : Cell ≃ Square) : physical (q.trans finProdFinEquiv) =
   OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := by
  simp [physical, grid]
end DelacorteNinePhysical
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
def frame : Frame := ⟨{11,19,29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1194754099472802556804860
def dn2 : Donors := ⟨#[1,3,5,7,9,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[11,19,29,35,39,47,59,71,79],#[31,0,31,1,31,2,31,3,31,4,31,31,31,5,31,6,31,7,31,31,31,8,31,9,31,10,31,11,31,31,31,12,31,13,31,31,31,14,31,31,31,15,31,16,31,17,31,31,31,18,31,19,31,20,31,21,31,22,31,31,31,23,31,24,31,25,31,26,31,27,31,31,31,28,31,29,31,30,31,31,31]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-248),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-236),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[11,29,35,47,59,71],#[21,21,0,21,21,1,21,21,2,21,21,21,21,21,3,21,21,4,21,21,5,21,21,6,21,21,7,21,21,21,21,21,8,21,21,21,21,21,9,21,21,10,21,21,11,21,21,21,21,21,12,21,21,13,21,21,14,21,21,21,21,21,15,21,21,16,21,21,17,21,21,21,21,21,18,21,21,19,21,21,20]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128]],(-174),846,2^60⟩ ⟨dn3,true,#[#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484]],(-164),(-1742),2^60⟩
def dn4 : Donors := ⟨#[3,7,15,23,27,31,43,51,55,63,67,75],#[11,19,35,39,47,59,71,79],#[12,12,12,0,12,12,12,1,12,12,12,12,12,12,12,2,12,12,12,12,12,12,12,3,12,12,12,4,12,12,12,5,12,12,12,12,12,12,12,12,12,12,12,6,12,12,12,12,12,12,12,7,12,12,12,8,12,12,12,12,12,12,12,9,12,12,12,10,12,12,12,12,12,12,12,11,12,12,12,12,12]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488]],(-104),1488,2^60⟩ ⟨dn4,true,#[#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636],#[(-5636),(-4227),(-2818),(-1409),0,1409,2818,4227,5636]],(-92),(-2818),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,69,74],#[19,29,39,59,79],#[11,11,11,11,0,11,11,11,11,1,11,11,11,11,2,11,11,11,11,11,11,11,11,11,3,11,11,11,11,11,11,11,11,11,4,11,11,11,11,11,11,11,11,11,5,11,11,11,11,6,11,11,11,11,7,11,11,11,11,11,11,11,11,11,8,11,11,11,11,9,11,11,11,11,10,11,11,11,11,11,11]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128]],(-82),(-846),2^60⟩ ⟨dn5,true,#[#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484]],(-80),(-3484),2^60⟩
def dn6 : Donors := ⟨#[5,17,23,41,53,65,77],#[11,29,35,47,59,71],#[7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[7748,5811,3874,1937,0,(-1937),(-3874),(-5811),(-7748)],#[7748,5811,3874,1937,0,(-1937),(-3874),(-5811),(-7748)],#[7748,5811,3874,1937,0,(-1937),(-3874),(-5811),(-7748)],#[7748,5811,3874,1937,0,(-1937),(-3874),(-5811),(-7748)],#[7748,5811,3874,1937,0,(-1937),(-3874),(-5811),(-7748)],#[7748,5811,3874,1937,0,(-1937),(-3874),(-5811),(-7748)],#[7748,5811,3874,1937,0,(-1937),(-3874),(-5811),(-7748)]],(-62),(-5811),2^60⟩ ⟨dn6,true,#[#[8568,6426,4284,2142,0,(-2142),(-4284),(-6426),(-8568)],#[8568,6426,4284,2142,0,(-2142),(-4284),(-6426),(-8568)],#[8568,6426,4284,2142,0,(-2142),(-4284),(-6426),(-8568)],#[8568,6426,4284,2142,0,(-2142),(-4284),(-6426),(-8568)],#[8568,6426,4284,2142,0,(-2142),(-4284),(-6426),(-8568)],#[8568,6426,4284,2142,0,(-2142),(-4284),(-6426),(-8568)],#[8568,6426,4284,2142,0,(-2142),(-4284),(-6426),(-8568)]],(-52),4190,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128],#[(-1128),(-846),(-564),(-282),0,282,564,846,1128]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484],#[(-3484),(-2613),(-1742),(-871),0,871,1742,2613,3484]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,21126,39959,14240,18336,14240,39805,22483,149166],#[0,94791,8192,4096,8192,14240,19999,22483,26579],#[0,1332964,1079123,1012080,910378,649862,349263,207721,26579],#[0,4096,10144,14240,18387,22483,26579,30675,26579],#[0,4096,10144,117603,18387,22483,26579,30675,26579],#[0,4096,10144,14240,18387,22483,26579,30675,26579]],(-62),102169,2^60⟩ ⟨dn8,true,#[#[0,(-4096),10876,(-12288),167,(-11623),10722,(-3304),158641],#[0,(-4096),134255,94267,(-16384),(-20480),(-20352),(-28672),(-32768)],#[0,19443,(-8192),63376,137375,73830,(-18314),6516,26299],#[0,(-4096),(-8192),(-12288),(-16384),(-20480),(-24576),(-28672),(-32768)],#[0,(-4096),(-8192),(-12288),139313,(-20480),(-24576),(-28672),(-32768)],#[0,(-4096),(-8192),(-12288),(-9192),(-20480),(-24576),(-28672),(-32768)]],(-46),(-94208),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-5476),(-4107),(-2738),(-1369),0,1369,2738,4107,5476],#[(-5476),(-4107),(-2738),(-1369),0,1369,2738,4107,5476],#[(-5476),(-4107),(-2738),(-1369),0,1369,2738,4107,5476],#[(-5476),(-4107),(-2738),(-1369),0,1369,2738,4107,5476],#[(-5476),(-4107),(-2738),(-1369),0,1369,2738,4107,5476],#[(-5476),(-4107),(-2738),(-1369),0,1369,2738,4107,5476],#[(-5476),(-4107),(-2738),(-1369),0,1369,2738,4107,5476]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-3120),(-2340),(-1560),(-780),0,780,1560,2340,3120],#[(-3120),(-2340),(-1560),(-780),0,780,1560,2340,3120],#[(-3120),(-2340),(-1560),(-780),0,780,1560,2340,3120],#[(-3120),(-2340),(-1560),(-780),0,780,1560,2340,3120],#[(-3120),(-2340),(-1560),(-780),0,780,1560,2340,3120],#[(-3120),(-2340),(-1560),(-780),0,780,1560,2340,3120],#[(-3120),(-2340),(-1560),(-780),0,780,1560,2340,3120]],(-54),(-780),2^60⟩
def dn10 : Donors := ⟨#[9,49,69],#[19,29,39,59,79],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-12288),(-14296),(-2475),(-14296),(-1707),(-12809),(-10392),5073],#[0,536,(-6104),(-18392),12934,(-19347),(-15251),(-17259),(-21355)],#[100000000,0,100000000,100000000,100000000,100000000,100000000,(-15251),100000000]],(-18),(-29547),2^60⟩ ⟨dn10,true,#[#[0,(-4096),(-3855),17010,43006,18751,7531,11627,91814],#[0,4096,8192,8404,3194,15482,19578,19819,15723],#[0,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000]],(-16),15723,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488],#[(-1488),(-1116),(-744),(-372),0,372,744,1116,1488]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-10484),(-7863),(-5242),(-2621),0,2621,5242,7863,10484],#[(-10484),(-7863),(-5242),(-2621),0,2621,5242,7863,10484],#[(-10484),(-7863),(-5242),(-2621),0,2621,5242,7863,10484],#[(-10484),(-7863),(-5242),(-2621),0,2621,5242,7863,10484],#[(-10484),(-7863),(-5242),(-2621),0,2621,5242,7863,10484],#[(-10484),(-7863),(-5242),(-2621),0,2621,5242,7863,10484],#[(-10484),(-7863),(-5242),(-2621),0,2621,5242,7863,10484]],(-56),0,2^60⟩
def bank12 : Tariff := .one ⟨#[11,35,47,59,71],(-14),(-4)⟩ 23
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,20849,743,3057,1487,3801,2230,24512,495555],#[0,372,743,1115,5127,33015,2230,2601,2973],#[0,372,43365,1115,1487,3768,55908,2601,2973],#[0,372,743,1115,24734,1858,2230,2601,2973],#[0,372,743,12564,37715,13332,2230,2601,14611],#[0,372,78679,286439,415528,289423,2230,2601,2973]],(-48),8918,2^60⟩ ⟨dn13,true,#[#[0,30762,9295,13992,11399,15733,14931,34424,537261],#[0,2607,6950,39662,11399,42987,14931,17538,33166],#[0,1717,6060,8680,11288,13116,15723,16648,20991],#[0,4343,6963,9571,12178,13103,15723,19274,21894],#[0,924,3545,24075,53528,25817,14931,16648,59862],#[0,2607,6950,275991,407266,301882,15723,17538,21881]],(-48),59611,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,196,2598,14419,39570,15187,4085,2426,14435],#[0,5876,(-3318),(-916),64338,26561,10745,2426,(-1088)],#[0,196,3670,146914,9055,168478,4085,2426,4828],#[0,4054,6457,10511,9055,122301,4085,6284,8686],#[100000000,0,100000000,100000000,100000000,100000000,100000000,3882,100000000]],(-40),10392,2^60⟩ ⟨dn14,true,#[#[0,1179,5830,26361,55813,28102,17216,16902,60117],#[0,(-314),(-6458),1018,7054,13198,17216,16902,10758],#[0,123583,5527,5242,11386,17530,17216,11072,15090],#[0,37781,13512,19656,23674,107406,17216,24584,30728],#[0,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000]],(-40),45190,2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,17190,25562,28463,36655,42579,25921,17729,2819],#[0,42089,14984,40683,104657,67592,25921,39411,13139],#[0,28465,31992,40586,91594,62127,23873,15681,13139]],(-24),49794,2^60⟩ ⟨dn15,true,#[#[0,9944,19976,34747,27271,41994,27879,20444,18663],#[0,9442,11183,42992,90032,48679,27879,19761,27953],#[0,17186,25378,40444,89605,35463,27344,19761,27953]],(-24),55223,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,11972,67392,28356,36548,147391,56713,85971,73097],#[0,8192,20164,28356,36548,44740,78358,64905,73097],#[0,8192,20164,28356,36548,44740,78358,64905,73097]],(-24),109644,2^60⟩ ⟨dn16,true,#[#[0,282418,114688,155648,261204,278307,278528,319488,360168],#[0,57344,98304,139264,187416,220904,261864,302824,360168],#[0,60952,98304,139264,180224,220904,261864,302824,360168]],(-38),794064,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,49589,768,820,1537,1563,1896,53251,581638],#[0,333,5522,10663,19712,1460,2178,2229,35983],#[0,51,3073,820,7539,1588,3277,1947,143055],#[0,6880,41236,1101,30570,1870,36406,2613,2664]],(-32),4943,2^60⟩ ⟨dn17,true,#[#[0,51996,2023,2843,3944,4584,5685,55659,615840],#[0,922,1741,2843,3765,4584,5685,6325,34027],#[0,1895,37274,2843,13788,4584,39273,6505,178744],#[0,4811,2023,2843,3944,4764,42444,6607,7427]],(-32),14853,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-1633),(-16446),(-12807),33998,(-188),3368,9004,15148],#[0,6144,11781,155583,239252,27955,31595,25451,15148]],(-16),15148,2^60⟩ ⟨dn18,true,#[#[0,(-6144),(-18660),(-11102),24615,610,10087,22250,33325],#[0,9476,15620,21189,28747,177675,28747,16231,10087]],(-14),16230,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,16806,(-2205),421,(-1436),1164,(-873),20468,491512],#[0,2600,4075,3369,9917,8213,1896,1728,2664],#[0,(-2037),8999,(-1473),13438,(-704),10485,(-141),83624],#[0,(-168),14651,396,22819,9445,1896,1728,(-309)]],(-32),(-619),2^60⟩ ⟨dn19,true,#[#[0,23413,2126,6823,5170,8564,7296,27075,529912],#[0,(-2187),2126,7580,4251,12524,7296,9062,19698],#[0,1766,15050,5195,24332,6936,26436,9062,123956],#[0,1766,9823,4811,8204,6936,21272,9062,13374]],(-32),20249,2^60⟩
def bank20 : Tariff := .frozen ⟨#[19,39,59,79],(-2),0⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,11654,41376,45077,53077,61049,41735,12193,2819],#[0,20312,33423,51109,297209,54023,57171,12193,13139],#[0,50961,30797,51109,113036,77262,41735,48284,13139]],(-24),66216,2^60⟩ ⟨dn21,true,#[#[0,4409,35790,53217,43693,60465,43693,14908,20519],#[0,11086,26997,206166,290944,205410,43693,14908,27196],#[0,12288,26997,52662,97654,58349,43693,22606,27196]],(-24),70889,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,19891,43910,54150,44499,21019,11931,27748],#[0,35434,85728,33042,60385,43601,101423,39894,1382],#[0,24019,53683,43910,54150,224934,59503,24274,12251]],(-24),55532,2^60⟩ ⟨dn22,true,#[#[0,7607,17847,48916,48145,47158,22234,12831,44541],#[0,18608,76532,29803,42567,32474,82761,19879,(-2840)],#[0,169783,30298,40538,48145,215813,47936,12831,7895]],(-24),45305,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,32852,768,(-2666),6776,(-2103),1896,36514,550565],#[0,(-8878),564,(-2846),(-4112),(-2103),1896,(-5291),222115],#[0,(-7187),25038,(-1180),7587,(-411),25243,(-5291),121481]],(-24),(-7395),2^60⟩ ⟨dn23,true,#[#[0,34618,1741,(-1105),8542,637,5224,38280,584125],#[0,(-7905),1741,(-1105),(-1577),2378,7223,(-2681),256444],#[0,(-7292),8219,(-1105),11888,637,10217,(-2681),155221]],(-24),(-2045),2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],(-16),2⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,36905,58664,45012,57875,45502,60150,38801,136902],#[0,13779,35797,45012,57875,57450,62485,38801,26428],#[0,20480,490,37395,57875,45502,25022,38801,26428]],(-24),84303,2^60⟩ ⟨dn25,true,#[#[0,4803,28811,12811,29900,14553,40197,9135,138366],#[0,15062,17701,23070,60587,24981,29615,19563,6707],#[0,14597,2125,22605,27408,34834,4501,27022,6242]],(-24),34115,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,10852,47716,80985,72292,61131,48843,12543,10814],#[0,8083,78682,50572,62860,61131,94377,12543,1382],#[0,12288,49152,61440,72292,61131,138210,12543,12251]],(-24),73674,2^60⟩ ⟨dn26,true,#[#[0,(-4903),30828,42599,54887,50004,37716,1113,(-3770)],#[0,53574,67764,45623,66592,50004,80151,55638,(-3770)],#[0,280388,107308,67175,54887,50004,125851,1113,10397]],(-24),51117,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,25831,53736,54381,67438,68178,49746,19846,(-5879)],#[0,13419,23280,49006,67438,189252,23280,(-6620),(-5879)],#[0,25831,53736,54381,67438,68178,49746,19846,(-5879)]],(-24),61558,2^60⟩ ⟨dn27,true,#[#[0,27106,57849,66054,62764,73482,66114,38148,21242],#[0,125283,17226,190633,274087,45859,32847,10524,21242],#[0,27106,57849,66054,62764,73482,66114,38148,21242]],(-24),84006,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,3725,13959,1671,(-10617),3663,15951,12174,24462],#[0,63843,8511,22791,217389,22791,10503,20737,24462]],(-16),24462,2^60⟩ ⟨dn28,true,#[#[0,12288,11223,(-1065),27893,(-7074),5214,6842,19130],#[0,12288,13916,93582,13916,20195,7907,6842,19130]],(-16),19130,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,80963,2535,(-25753),(-23258),(-25010),3662,84625,670356],#[0,80963,109635,146499,136555,147242,110967,84625,383636]],(-16),113297,2^60⟩ ⟨dn29,true,#[#[0,80963,0,(-27519),(-23258),(-25778),3662,84625,702151],#[0,80963,110403,147192,136555,150675,115885,84625,415431]],(-16),113297,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,60408,2459,(-27876),(-21285),(-27133),3587,64070,621129],#[0,60483,91203,121923,116075,122666,92535,64070,334484]],(-16),94790,2^60⟩ ⟨dn31,true,#[#[0,60483,0,(-29567),(-21210),(-27826),3662,64145,652999],#[0,60483,91971,122691,116075,126174,97453,64145,366279]],(-16),94865,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-9359),(-25743),(-72211),(-39494),(-23110),(-39494),(-85961),(-95320)],#[0,(-9359),(-25743),(-72211),(-39494),(-23110),(-39494),(-85961),(-95320)]],(-16),(-95321),2^60⟩ ⟨dn32,true,#[#[0,(-12776),(-46548),(-90657),(-107041),(-156193),(-172577),(-216686),(-246850)],#[0,(-16384),(-46548),(-90657),(-107041),(-156193),(-172577),(-216686),(-246850)]],(-16),(-246850),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-35962),(-81737),(-65635),(-63753),(-35962),(-15482),4998],#[0,20480,48271,253145,354195,86736,66256,25478,4998]],(-16),4998,2^60⟩ ⟨dn33,true,#[#[0,(-16269),(-32248),(-79283),(-82365),(-75536),(-31345),(-11768),8712],#[0,20480,63767,255238,344995,87995,67515,24981,8712]],(-16),8711,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-37035),(-25227),(-8843),(-14693),(-31077),(-14693),1691],#[0,16384,32768,16384,10534,26918,38726,22342,1691]],(-16),1691,2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-29828),(-9194),(-17640),(-7453),(-18903),(-5686),10698],#[0,16384,71713,18150,28337,24142,40526,27082,10698]],(-16),10697,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,24576,52868,(-24512),6016,221631,81223,30113,5537],#[100000000,0,100000000,100000000,100000000,100000000,100000000,5537,100000000]],(-16),30113,2^60⟩ ⟨dn35,true,#[#[0,1533288,1586559,1533255,1546259,1540503,1598642,1548288,1572864],#[0,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000]],(-16),1572864,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,2⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,2330,4644,(-12478),5388,3662,40526,511569],#[0,36864,73728,83428,89868,84172,75060,40526,224849]],(-16),77390,2^60⟩ ⟨dn37,true,#[#[0,36864,0,4697,(-12478),6438,5481,40526,543364],#[0,36864,71909,84122,89868,87604,77390,40526,256644]],(-16),77390,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36864),(-20840),(-32070),(-13638),(-32070),(-13638),4664],#[0,18303,36735,18303,36735,25504,66671,23096,4664]],(-16),4664,2^60⟩ ⟨dn38,true,#[#[0,(-18432),(-36864),(-18432),(-31077),(-12645),(-27166),(-8734),9698],#[0,18432,36864,22344,42527,28130,46562,28130,9698]],(-16),9698,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-49152),(-81412),(-56270),(-68730),(-44154),(-19578),4998],#[0,24576,49152,73728,61834,86410,61834,29574,4998]],(-16),4998,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-15648),(-83169),(-75997),(-78616),(-2011),(-19283),5293],#[0,24576,59333,83909,81290,88462,63886,29869,5293]],(-16),5293,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[2947845,3111685,3170935,3331561,3222135,3709845,3232375,3709922,3580442,3870453,3256265,4613120,3279624,3892622,4214039,4560445,3227181,4875672,3269352,5918720,4197693,3964162,3233474,5622562,3792568,4097928,4310720,4930756,3157625,11567104,3175982,4808584,4205245,3845045,6063426,9395200,3271762,3998356,4388228,9241600,2947845,6036944,2947845,4589065,5177333,3550265,2947845,9446400,3232375,4874268,3684305,4757827,2947845,6033099,3853616,5764427,3766489,3686078,2947845,14712832,2947845,3681982,5152187,4808584,3890512,6258466,2947845,4514730,3693599,6718856,2947845,14123008,2947845,3742748,5323570,4729787,3880240,6672400,2947845,13139968,4310720],#[0,0,821715,(-22776),(-273246),(-12045),848499,2518128,0,2514086,261411,(-1000478),(-1645367),(-1837328),(-1641884),(-985609),286861,0,824339,(-1003316),(-2016055),(-2481169),(-2616069),(-2479428),(-2010573),(-982367),872467,(-29395),(-1646136),(-2481759),(-2781957),(-2864901),(-2781957),(-2478275),(-1636889),4,(-268573),(-1837327),(-2616069),(-2864901),(-2947845),(-2864901),(-2616069),(-1833664),(-234120),(-17349),(-1645392),(-2481195),(-2781957),(-2864901),(-2781957),(-2477531),(-1635556),0,843008,(-1000701),(-2014723),(-2480042),(-2616069),(-2478300),(-2009087),(-979751),0,2511638,270332,(-996556),(-1641780),(-1833665),(-1638296),(-981686),295783,2539044,0,0,886673,(-15445),(-265915),(-4714),877104,2525113,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,9223372036854776320,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual
open Finset
/- Each overlapping divisor may make its own seat-dependent transfer at a printed label.
These transfers cancel against the same eighty-one physical owner accounts once, without
a disjointness assumption between the donor sets of different divisors. -/
end ElevenPhysicalPinsNearBoard.RealNineGridDual
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
structure PlaceBill where
 pos:ℤ×ℤ
 bill:ℤ
structure Book where
 loc:Finset (ℤ×ℤ)
 cap:ℤ×ℤ→ℤ
def Book.encloses(b:Book)(st:PlaceBill):Prop:=st.pos∈b.loc ∧ st.bill≤b.cap st.pos
def shift (x y:Cell→ℤ)(p:ℤ×ℤ)(s:Cell):ℤ×ℤ:=(p.1+x s,p.2+y s)
def takeChair (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(i s:Cell)(st:PlaceBill):PlaceBill:=
 ⟨shift x y st.pos s,st.bill+w i s⟩
def walk(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(q:Cell→Cell):(L:List Cell)→PlaceBill→PlaceBill
 | [],st=>st
 | i::xs,st=>walk x y w q xs (takeChair x y w i (q i) st)
def transfers(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell)(i:Cell)(u v:Book):Prop:=
 ∀p∈u.loc,∀s∈S i,shift x y p s∈v.loc ∧ u.cap p+w i s≤v.cap (shift x y p s)
inductive PrefixChain(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell): List Cell→Book→Book→Prop where
 | nil (u:Book):PrefixChain x y w S [] u u
 | cons {i xs u v z}:transfers x y w S i u v → PrefixChain x y w S xs v z → PrefixChain x y w S (i::xs) u z
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
structure Rectangle where
 left : ℤ
 bottom : ℤ
 width : ℕ
 height : ℕ
 vals : Array ℤ
def Rectangle.pos (r:Rectangle)(j:Fin r.width)(k:Fin r.height):ℤ×ℤ :=
 (r.left+(j.val:ℤ),r.bottom+(k.val:ℤ))
def Rectangle.salary (r:Rectangle)(p:ℤ×ℤ):ℤ :=
 r.vals[(p.1-r.left).toNat*r.height+(p.2-r.bottom).toNat]?.getD 0
noncomputable def Rectangle.book (r:Rectangle):Book where
 loc := (Icc r.left (r.left+(r.width:ℤ)-1)).product (Icc r.bottom (r.bottom+(r.height:ℤ)-1))
 cap := r.salary
def Rectangle.within (r:Rectangle)(p:ℤ×ℤ):Prop:=
 r.left≤p.1 ∧ p.1<r.left+(r.width:ℤ) ∧ r.bottom≤p.2 ∧ p.2<r.bottom+(r.height:ℤ)
instance (r:Rectangle)(p:ℤ×ℤ): Decidable (r.within p) := by unfold Rectangle.within; infer_instance
def atEdge (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(i:Cell)(u v:Rectangle)(j:Fin u.width)(k:Fin u.height)(s:Cell):Bool:=
 let p:=u.pos j k
 let next:=shift x y p s
 decide (v.within next ∧ u.salary p+w i s≤v.salary next)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
theorem sumOfListedOwners (L:List Cell)(good:L.Nodup)(f:Cell→ℤ):
 (∑i∈L.toFinset,f i)=(L.map f).sum:=by
 induction L with
 | nil=>simp
 | cons i xs ih=>
  have h:=List.nodup_cons.mp good
  simp [List.toFinset_cons,h.1,ih h.2]
theorem trueFixedAndFreeAxis(q:Board)(f:ReifiedOriginal.Frame)(held:f.holds q)
 (d:ℕ)(v:Cell→ℤ)(half:Cell→ℤ)(coord:∀s,v s=2*half s)
 (P L:List Cell)(physical:labels d=(P++L).toFinset)(distinct:(P++L).Nodup)
 (pinned:∀i∈P,i∈f.pinned)(off:ℤ)(numeric:(P.map (fun i=>half (f.pos i))).sum=off):
 (∑i∈labels d,v (q i))=2*(off+(L.map (fun i=>half (q i))).sum):=by
 have fix:(P.map (fun i=>half (q i)))=(P.map (fun i=>half (f.pos i))):=by
  apply List.map_congr_left
  intro i hi
  rw [held i (pinned i hi)]
 calc
  _ = (∑i∈labels d,2*half (q i)):=by apply Finset.sum_congr rfl; intro i _; exact coord _
  _ = 2*(∑i∈labels d,half (q i)):=by rw [Finset.mul_sum]
  _ = _:=by rw [physical,sumOfListedOwners (P++L) distinct, List.map_append,List.sum_append,fix,numeric]
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset TwoPhysicalCoordinates
/- The printed tiles 32 and 64 contribute to BOTH genuine banks on the same board.
Nothing in the original forty-bank identity requires their physical placements to decouple. -/
theorem exactFewOwnerBank (c:Sheet)(q:Board)(held:c.frame.holds q)(d:ℕ)
 (P L:List Cell)(X Y:Cell→ℤ)(coord:∀s,x s=2*X s ∧ y s=2*Y s)
 (sh:labels d=(P++L).toFinset)(nd:(P++L).Nodup)(ndL:L.Nodup)
 (pin:∀i∈P,i∈c.frame.pinned)(ox oy:ℤ)
 (px:(P.map (fun i=>X (c.frame.pos i))).sum=ox)(py:(P.map (fun i=>Y (c.frame.pos i))).sum=oy)
 (off:∀i∉L,(c.purse d).pays i=false):
 bank c.scale c.pay q d =
  4*c.scale*(d.totient:ℤ)*((ox+(L.map (fun i=>X (q i))).sum)^2+(oy+(L.map (fun i=>Y (q i))).sum)^2)
  +(L.map (fun i=>c.pay d i (q i))).sum:=by
 have sx:=trueFixedAndFreeAxis q c.frame held d x X (fun s=>(coord s).1) P L sh nd pin ox px
 have sy:=trueFixedAndFreeAxis q c.frame held d y Y (fun s=>(coord s).2) P L sh nd pin oy py
 have keep:(∑i∈L.toFinset,c.pay d i (q i))=∑i,c.pay d i (q i):=by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ nh
  exact (c.purse d).nothingFromOtherTiles (c.rate d) i (q i) (off i (by simpa using nh))
 unfold bank scatter
 rw [sx,sy,←keep,sumOfListedOwners L ndL]
 ring
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset TwoPhysicalCoordinates
theorem namedOwnersAndOneBank (c:Sheet)(q:Board)(m:ℕ)(owners:Finset Cell)(d0:ℕ)(inRange:d0∈Icc 1 40)
 (pos:0<c.scale)(frame:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (all:allPayments c m)(menu:decide c.exactMenu=true):
 c.scale*original q + (∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i))) + (bank c.scale c.pay q d0-c.low d0) ≤ c.total:=by
 have base(d:ℕ)(hd:d∈Icc 1 40):0 ≤ bank c.scale c.pay q d-c.low d :=
  sub_nonneg.mpr (genuineBillForOneDivisor c q m pos frame seats all d hd)
 have paid:(∑d∈({d0}:Finset ℕ),(bank c.scale c.pay q d-c.low d)) ≤
  ∑d∈Icc 1 40,(bank c.scale c.pay q d-c.low d):=by
   apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr inRange)
   intro d hd _;exact base d hd
 simp only [Finset.sum_singleton,Finset.sum_sub_distrib] at paid
 have nonneg(i:Cell):0≤c.row i+c.col (q i)-c.salary i (q i):=sub_nonneg.mpr (of_decide_eq_true (everyRelevantRow c m seats all i) (q i) (c.permitted q frame per i))
 have charged:(∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤∑i,(c.row i+c.col (q i)-c.salary i (q i)):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners) (fun i _ _=>nonneg i)
 have income:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>c.trueSalary j _ menu
 have wholeCost:(∑i,(c.row i+c.col (q i)-c.salary i (q i)))=(∑i,c.row i)+(∑s,c.col s)-∑i,c.salary i (q i):=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col]
 rw [wholeCost] at charged
 rw [exactPayroll,income]
 change _≤((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def chairs0:List Cell:=([2,3,4,5,6,7,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,74,75,76,77,78,79]:List Cell)
def X(s:Cell):ℤ:=((s.val/9:ℕ):ℤ)-4
def Y(s:Cell):ℤ:=((s.val%9:ℕ):ℤ)-4
theorem doubled(s:Cell):x s=2*X s ∧ y s=2*Y s:=by constructor <;> simp only [x,y,X,Y] <;> ring
def credit23(s:Cell):ℤ:=(#[0,0,1044629,651722,551780,662453,1071413,1988402,0,1984360,785381,276132,82827,41394,86310,291001,810831,0,1047253,273294,13195,(-335),15293,1406,18677,294243,1095381,645103,82058,(-925),150461,218045,150461,2559,91305,674502,556453,41395,15293,218045,285629,218045,15293,45058,590906,657149,82802,(-361),150461,218045,150461,3303,92638,0,1065922,275909,14527,792,15293,2534,20163,296859,0,1981912,794302,280054,86414,45057,89898,294924,819753,2009318,0,0,1109587,659053,559111,669784,1100018,1995387,0]:Array ℤ)[s.val]?.getD 0
def credit46(s:Cell):ℤ:=(#[0,0,542220,272193,213211,282924,569004,1281193,0,1277151,364892,60443,(-9982),(-10455),(-6499),75312,390342,0,544844,57605,2306,111656,168244,113397,7788,78554,592972,265574,(-10751),111066,385332,493876,385332,114550,(-1504),294973,217884,(-10454),168244,493876,602420,493876,168244,(-6791),252337,277620,(-10007),111630,385332,493876,385332,115294,(-171),0,563513,60220,3638,112783,168244,114525,9274,81170,0,1274703,373813,64365,(-6395),(-6792),(-2911),79235,399264,1302109,0,0,607178,279524,220542,290255,597609,1288178,0]:Array ℤ)[s.val]?.getD 0
def credit69(s:Cell):ℤ:=(#[0,0,401704,173814,128297,182803,425004,1064642,0,1066415,253637,19997,(-8291),4701,(-6550),31382,273861,0,405506,17748,33258,184745,254798,184744,35256,33471,446666,168962,(-7882),184744,501147,623156,499405,184744,(-3861),191393,135326,6469,255976,623745,745754,622003,252492,4906,162811,180444,(-7702),184744,500583,622592,498841,184924,(-3092),0,423047,19235,33462,184744,253670,184744,35614,34959,0,1062275,260866,22227,(-6396),6672,(-4654),33613,281091,1082713,0,0,464406,178889,133372,187878,451353,1069371,0]:Array ℤ)[s.val]?.getD 0
def pairBill(k:ℕ):ℤ:=(#[1000000000,1000000000,1000000000,1000000000,1586849,1193942,923915,823973,764991,834704,945377,1231457,1640417,2352606,3269595,1000000000,1000000000,1000000000,1000000000,2321780,1327601,818352,548325,355020,296038,254605,299521,369234,573925,860005,1379835,2092024,1000000000,1000000000,3261511,2062532,1150273,641024,336575,143270,72845,31412,30939,34895,79811,161622,366313,681343,1201173,2376574,1000000000,2324404,1330225,638186,333737,73638,3213,(-10317),(-10790),(-8576),(-9049),(-5093),12178,93989,369555,684585,1403803,1000000000,1592097,818138,330899,70800,15501,(-10907),(-11380),(-7424),20983,(-7423),(-7896),(-3940),26465,97231,372797,887215,1688353,1189947,538868,139663,2444,(-11086),4542,(-9345),7926,4865,5311,(-1839),8794,(-98),17173,169859,589216,1267474,910677,347632,71307,(-11676),(-10789),(-10343),(-10816),(-8192),17599,(-6679),(-7152),(-3196),(-5385),1055,89801,386278,969475,822027,299942,30644,(-11379),(-10342),4545,(-9190),(-9663),(-7448),(-7921),(-3965),13664,1235,(-4232),43554,340031,885879,774337,259279,30941,(-11112),16833,3098,17599,(-7448),22315,(-1865),23081,10322,27951,1799,38267,297395,843243,834073,300686,31388,(-10815),(-9959),4542,(-8217),(-7151),(-4989),(-7152),(-1505),13789,1030,(-3488),44887,344975,2397490,934769,360422,72795,(-10368),(-9662),(-7320),(-7920),(-6704),18931,(-3836),(-5999),(-352),(-4257),3132,92467,549196,1976611,1220662,553529,143022,4520,(-9215),5286,(-7473),10156,6941,8898,621,12382,2363,19992,173808,990170,1893015,1629435,839422,336129,74747,18165,(-6756),(-7153),(-3272),23801,(-3092),(-3489),392,29437,101333,378029,1394747,1000000000,2340625,1357815,649722,340274,78892,8132,(-5603),(-6000),(-3861),(-4258),(-377),17252,99398,376094,696123,1598968,1000000000,3256615,2069005,1168115,653867,344419,150779,80019,38662,38265,42146,86987,169133,374159,694188,1219017,2121862,3311427,1000000000,1000000000,2384290,1401480,887232,559578,365938,306956,265599,310440,380153,585179,892533,1417362,2107931,3297496,1000000000,1000000000,1000000000,1000000000,1000000000,1716765,1266231,938577,838635,779653,849366,960039,1267393,1697627,2388196,3283565,1000000000,1000000000]:Array ℤ)[k]?.getD 0
def kg(s t:Cell):ℕ:=(s.val/9+t.val/9)*17+(s.val%9+t.val%9)
def oneBill(s:Cell)(k:ℕ):ℤ:=22528*((X s+(k/17:ℕ)-8)^2+(Y s+(k%17:ℕ)-8)^2)+credit69 s-((-9440))+pairBill k
def correctPair(s t:Cell):Bool:= decide (pairBill (kg s t) ≤  credit23 s+credit46 t)
def correctThird(s:Cell)(k:ℕ):Bool:= decide ((7826:ℤ) ≤ oneBill s k)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
end
section
namespace OneIntegralCentroidOnRealNineGridChairs
abbrev Cell := Fin 81
def row (s:Cell) : ℤ := ((s.val/9:ℕ):ℤ)-4
def col (s:Cell) : ℤ := ((s.val%9:ℕ):ℤ)-4
def forced (u v:Cell) : Cell := ⟨((12-(u.val/9+v.val/9))*9+(12-(u.val%9+v.val%9)))%81,Nat.mod_lt _ (by decide)⟩
theorem oneSquare (z:ℤ)(nz:z≠0):1  ≤  z^2:=by
 by_cases pos:0<z
 · have zp:1 ≤ z:=by omega
   nlinarith only [sq_nonneg (z-1),zp]
 · have zn:z ≤ -1:=by omega
   nlinarith only [sq_nonneg (z+1),zn]
theorem integralMoment (x y:ℤ)(h:x≠0 ∨ y≠0):1  ≤  x^2 + y^2:=by
 rcases h with hx|hy
 · linarith only [oneSquare x hx,sq_nonneg y]
 · linarith only [oneSquare y hy,sq_nonneg x]
theorem zeroForcesThird(u v s:Cell)(hx:row u+row v+row s=0)(hy:col u+col v+col s=0):s=forced u v:=by
 unfold row at hx
 unfold col at hy
 have sr:s.val/9=12-(u.val/9+v.val/9):=by omega
 have sc:s.val%9=12-(u.val%9+v.val%9):=by omega
 apply Fin.ext
 change s.val=((12-(u.val/9+v.val/9))*9+(12-(u.val%9+v.val%9)))%81
 rw [← sr,← sc]
 have hb:=s.isLt
 omega
theorem allRealInvoices
 (eligible cheapU cheapV:List Cell)(a b c:Cell→ℤ)(minA minB minC highA highB rate base target:ℤ)
 (rateNonneg:0 ≤ rate)(nonzeroPays:target ≤ rate+minA+minB+minC+base)
 (expensiveUPays:target ≤ highA+minB+minC+base)(expensiveVPays:target ≤ minA+highB+minC+base)
 (prices:∀s∈eligible, minA ≤ a s ∧ minB ≤ b s ∧ minC ≤ c s ∧ (s∈cheapU ∨ highA ≤ a s) ∧ (s∈cheapV ∨ highB ≤ b s))
 (exactZero:∀u∈cheapU,∀v∈cheapV,let s:=forced u v; s∈eligible → row u+row v+row s=0 → col u+col v+col s=0 → target ≤ a u+b v+c s+base)
 (u v s:Cell)(hu:u∈eligible)(hv:v∈eligible)(hs:s∈eligible):
 target ≤ rate*((row u+row v+row s)^2+(col u+col v+col s)^2)+a u+b v+c s+base:=by
 have Fu:=prices u hu
 have Fv:=prices v hv
 have Fs:=prices s hs
 by_cases zero:row u+row v+row s=0 ∧ col u+col v+col s=0
 · obtain ⟨zx,zy⟩:=zero
   rw [zx,zy]
   simp only [zero_pow (by decide:2≠0),add_zero,mul_zero,zero_add]
   rcases Fu.2.2.2.1 with cu|au
   · rcases Fv.2.2.2.2 with cv|bv
     · have b0:=exactZero u cu v cv
       dsimp only at b0
       rw [← zeroForcesThird u v s zx zy] at b0
       exact b0 hs zx zy
     · linarith only [expensiveVPays,Fu.1,bv,Fs.2.2.1]
   · linarith only [expensiveUPays,au,Fv.2.1,Fs.2.2.1]
 · have nz:row u+row v+row s≠0 ∨ col u+col v+col s≠0:=by tauto
   have paid:=mul_le_mul_of_nonneg_left (integralMoment _ _ nz) rateNonneg
   linarith only [paid,nonzeroPays,Fu.1,Fv.2.1,Fs.2.2.1]
end OneIntegralCentroidOnRealNineGridChairs
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def cheap23:List Cell:=([20,21,22,23,29,33,38,42,47,51,56,57,58,59]:List Cell)
def cheap46:List Cell:=([12,13,14,20,28,34,37,43,46,52,56,66,67,68]:List Cell)
def actualFloors(s:Cell):Prop:=(-925) ≤ credit23 s ∧ (-10751) ≤ credit46 s ∧ (-8291) ≤ credit69 s ∧ (s∈cheap23 ∨ 17428 ≤ credit23 s) ∧ (s∈cheap46 ∨ 7602 ≤ credit46 s)
instance (s:Cell):Decidable (actualFloors s):=by unfold actualFloors; infer_instance
theorem everyFloor:chairs0.all (fun s=>decide (actualFloors s))=true:=by decide +kernel
def exceptionalPair(u v:Cell):Bool:=let s:=OneIntegralCentroidOnRealNineGridChairs.forced u v; decide (s∈chairs0 → X u+X v+X s=0 → Y u+Y v+Y s=0 → (7826:ℤ)  ≤  credit23 u+credit46 v+credit69 s+9440)
theorem everyZero:cheap23.all (fun u=>cheap46.all (exceptionalPair u))=true:=by decide +kernel
theorem algebraicPriced(u v s:Cell)(hu:u∈chairs0)(hv:v∈chairs0)(hs:s∈chairs0):(7826:ℤ)  ≤  22528*((X u+X v+X s)^2+(Y u+Y v+Y s)^2)+credit23 u+credit46 v+credit69 s-((-9440)):=by
 have H:=OneIntegralCentroidOnRealNineGridChairs.allRealInvoices chairs0 cheap23 cheap46 credit23 credit46 credit69 (-925) (-10751) (-8291) 17428 7602 22528 9440 7826 (by decide) (by decide) (by decide) (by decide) (fun t ht=>of_decide_eq_true (List.all_eq_true.mp everyFloor _ ht)) (fun u hu v hv=>of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp everyZero _ hu) _ hv)) u v s hu hv hs
 simpa only [X,Y,OneIntegralCentroidOnRealNineGridChairs.row,OneIntegralCentroidOnRealNineGridChairs.col,sub_neg_eq_add] using H

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem bank23(q:Board)(held:chart.frame.holds q): bank chart.scale chart.pay q 23-chart.low 23=22528*((X (q 22)+X (q 45)+X (q 68))^2+(Y (q 22)+Y (q 45)+Y (q 68))^2)+chart.pay 23 22 (q 22)+chart.pay 23 45 (q 45)+chart.pay 23 68 (q 68)-((-9440)):=by
 have off:∀i:Cell,i∉([22,45,68]:List Cell)→(chart.purse 23).pays i=false:=by decide +kernel
 have h:=exactFewOwnerBank chart q held 23 [] [22,45,68] X Y doubled (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 0 (by decide +kernel) (by decide +kernel) off
 have coeff:4*chart.scale*((23:ℕ).totient:ℤ)=22528:=by decide +kernel
 have bound:chart.low 23=(-9440):=by decide +kernel
 rw [h,coeff,bound]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 ring

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def original23(s:Cell):ℤ:=chart.pay 23 22 s+(chart.row 22+chart.col s-chart.salary 22 s)
theorem free23:∀s:Cell,chart.allows 22 s=true→s∈chairs0:=by decide +kernel
theorem credited23(s:Cell)(h:s∈chairs0):credit23 s=original23 s:=by
 have c23at0 : ([2,3,4,5,6,7]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at1 : ([9,10,11,12,13,14]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at2 : ([15,16,18,19,20,21]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at3 : ([22,23,24,25,26,27]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at4 : ([28,29,30,31,32,33]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at5 : ([34,35,36,37,38,39]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at6 : ([40,41,42,43,44,45]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at7 : ([46,47,48,49,50,51]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at8 : ([52,54,55,56,57,58]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at9 : ([59,60,61,63,64,65]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at10 : ([66,67,68,69,70,71]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at11 : ([74,75,76,77,78,79]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have all:chairs0.all (fun s=>decide (credit23 s=original23 s))=true:=by
  change (([2,3,4,5,6,7]:List Cell) ++ ([9,10,11,12,13,14]:List Cell) ++ ([15,16,18,19,20,21]:List Cell) ++ ([22,23,24,25,26,27]:List Cell) ++ ([28,29,30,31,32,33]:List Cell) ++ ([34,35,36,37,38,39]:List Cell) ++ ([40,41,42,43,44,45]:List Cell) ++ ([46,47,48,49,50,51]:List Cell) ++ ([52,54,55,56,57,58]:List Cell) ++ ([59,60,61,63,64,65]:List Cell) ++ ([66,67,68,69,70,71]:List Cell) ++ ([74,75,76,77,78,79]:List Cell)).all _=true
  simp only [List.all_append,c23at0,c23at1,c23at2,c23at3,c23at4,c23at5,c23at6,c23at7,c23at8,c23at9,c23at10,c23at11,Bool.and_true]
 exact of_decide_eq_true (List.all_eq_true.mp all s h)

def original46(s:Cell):ℤ:=chart.pay 23 45 s+(chart.row 45+chart.col s-chart.salary 45 s)
theorem free46:∀s:Cell,chart.allows 45 s=true→s∈chairs0:=by decide +kernel
theorem credited46(s:Cell)(h:s∈chairs0):credit46 s=original46 s:=by
 have c46at0 : ([2,3,4,5,6,7]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at1 : ([9,10,11,12,13,14]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at2 : ([15,16,18,19,20,21]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at3 : ([22,23,24,25,26,27]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at4 : ([28,29,30,31,32,33]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at5 : ([34,35,36,37,38,39]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at6 : ([40,41,42,43,44,45]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at7 : ([46,47,48,49,50,51]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at8 : ([52,54,55,56,57,58]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at9 : ([59,60,61,63,64,65]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at10 : ([66,67,68,69,70,71]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at11 : ([74,75,76,77,78,79]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have all:chairs0.all (fun s=>decide (credit46 s=original46 s))=true:=by
  change (([2,3,4,5,6,7]:List Cell) ++ ([9,10,11,12,13,14]:List Cell) ++ ([15,16,18,19,20,21]:List Cell) ++ ([22,23,24,25,26,27]:List Cell) ++ ([28,29,30,31,32,33]:List Cell) ++ ([34,35,36,37,38,39]:List Cell) ++ ([40,41,42,43,44,45]:List Cell) ++ ([46,47,48,49,50,51]:List Cell) ++ ([52,54,55,56,57,58]:List Cell) ++ ([59,60,61,63,64,65]:List Cell) ++ ([66,67,68,69,70,71]:List Cell) ++ ([74,75,76,77,78,79]:List Cell)).all _=true
  simp only [List.all_append,c46at0,c46at1,c46at2,c46at3,c46at4,c46at5,c46at6,c46at7,c46at8,c46at9,c46at10,c46at11,Bool.and_true]
 exact of_decide_eq_true (List.all_eq_true.mp all s h)

def original69(s:Cell):ℤ:=chart.pay 23 68 s+(chart.row 68+chart.col s-chart.salary 68 s)
theorem free69:∀s:Cell,chart.allows 68 s=true→s∈chairs0:=by decide +kernel
theorem credited69(s:Cell)(h:s∈chairs0):credit69 s=original69 s:=by
 have c69at0 : ([2,3,4,5,6,7]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at1 : ([9,10,11,12,13,14]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at2 : ([15,16,18,19,20,21]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at3 : ([22,23,24,25,26,27]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at4 : ([28,29,30,31,32,33]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at5 : ([34,35,36,37,38,39]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at6 : ([40,41,42,43,44,45]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at7 : ([46,47,48,49,50,51]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at8 : ([52,54,55,56,57,58]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at9 : ([59,60,61,63,64,65]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at10 : ([66,67,68,69,70,71]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at11 : ([74,75,76,77,78,79]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have all:chairs0.all (fun s=>decide (credit69 s=original69 s))=true:=by
  change (([2,3,4,5,6,7]:List Cell) ++ ([9,10,11,12,13,14]:List Cell) ++ ([15,16,18,19,20,21]:List Cell) ++ ([22,23,24,25,26,27]:List Cell) ++ ([28,29,30,31,32,33]:List Cell) ++ ([34,35,36,37,38,39]:List Cell) ++ ([40,41,42,43,44,45]:List Cell) ++ ([46,47,48,49,50,51]:List Cell) ++ ([52,54,55,56,57,58]:List Cell) ++ ([59,60,61,63,64,65]:List Cell) ++ ([66,67,68,69,70,71]:List Cell) ++ ([74,75,76,77,78,79]:List Cell)).all _=true
  simp only [List.all_append,c69at0,c69at1,c69at2,c69at3,c69at4,c69at5,c69at6,c69at7,c69at8,c69at9,c69at10,c69at11,Bool.and_true]
 exact of_decide_eq_true (List.all_eq_true.mp all s h)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306039441 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealR0 : (∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true)) ∧ (paidOwnerPage chart freeChairs 0=true) ∧ (∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true)) ∧ (paidOwnerPage chart freeChairs 1=true) ∧ (∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true)) ∧ (paidOwnerPage chart freeChairs 2=true) := by
 have menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
 have row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel
 have menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
 have row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel
 have menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
 have row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel
 exact ⟨menu0,row0,menu1,row1,menu2,row2⟩
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := joinedRealR0.1
theorem row0 : paidOwnerPage chart freeChairs 0=true := joinedRealR0.2.1
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := joinedRealR0.2.2.1
theorem row1 : paidOwnerPage chart freeChairs 1=true := joinedRealR0.2.2.2.1
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := joinedRealR0.2.2.2.2.1
theorem row2 : paidOwnerPage chart freeChairs 2=true := joinedRealR0.2.2.2.2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealR1 : (∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true)) ∧ (paidOwnerPage chart freeChairs 3=true) ∧ (∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true)) ∧ (paidOwnerPage chart freeChairs 4=true) ∧ (∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true)) ∧ (paidOwnerPage chart freeChairs 5=true) := by
 have menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
 have row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel
 have menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
 have row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel
 have menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
 have row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel
 exact ⟨menu3,row3,menu4,row4,menu5,row5⟩
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := joinedRealR1.1
theorem row3 : paidOwnerPage chart freeChairs 3=true := joinedRealR1.2.1
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := joinedRealR1.2.2.1
theorem row4 : paidOwnerPage chart freeChairs 4=true := joinedRealR1.2.2.2.1
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := joinedRealR1.2.2.2.2.1
theorem row5 : paidOwnerPage chart freeChairs 5=true := joinedRealR1.2.2.2.2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealR2 : (∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true)) ∧ (paidOwnerPage chart freeChairs 6=true) ∧ (∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true)) ∧ (paidOwnerPage chart freeChairs 7=true) ∧ (∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true)) ∧ (paidOwnerPage chart freeChairs 8=true) := by
 have menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
 have row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel
 have menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
 have row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel
 have menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
 have row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel
 exact ⟨menu6,row6,menu7,row7,menu8,row8⟩
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := joinedRealR2.1
theorem row6 : paidOwnerPage chart freeChairs 6=true := joinedRealR2.2.1
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := joinedRealR2.2.2.1
theorem row7 : paidOwnerPage chart freeChairs 7=true := joinedRealR2.2.2.2.1
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := joinedRealR2.2.2.2.2.1
theorem row8 : paidOwnerPage chart freeChairs 8=true := joinedRealR2.2.2.2.2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealD0 : (paidDivisorPage chart freeChairs 0=true) ∧ (paidDivisorPage chart freeChairs 1=true) := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 124 118 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 236880 731640 87 82 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 312480 1183560 52 46 (by decide +kernel)
 have band0 : paidDivisorPage chart freeChairs 0=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay1
  · exact pay2
  · exact pay3
  · exact pay4
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 236880 731640 41 40 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-1627080) (-1799280) 31 27 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 236880 731640 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
 have band1 : paidDivisorPage chart freeChairs 1=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay5
  · exact pay6
  · exact pay7
  · exact pay8
 exact ⟨band0,band1⟩
theorem band0 : paidDivisorPage chart freeChairs 0=true := joinedRealD0.1
theorem band1 : paidDivisorPage chart freeChairs 1=true := joinedRealD0.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealD1 : (paidDivisorPage chart freeChairs 2=true) ∧ (paidDivisorPage chart freeChairs 3=true) := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 1149960 655200 28 27 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 312480 2201640 28 28 (by decide +kernel)
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 have band2 : paidDivisorPage chart freeChairs 2=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay9
  · exact pay10
  · exact pay11
  · exact pay12
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := by decide +kernel
 have pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
 have pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
 have pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
 have band3 : paidDivisorPage chart freeChairs 3=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay13
  · exact pay14
  · exact pay15
  · exact pay16
 exact ⟨band2,band3⟩
theorem band2 : paidDivisorPage chart freeChairs 2=true := joinedRealD1.1
theorem band3 : paidDivisorPage chart freeChairs 3=true := joinedRealD1.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealD2 : (paidDivisorPage chart freeChairs 4=true) ∧ (paidDivisorPage chart freeChairs 5=true) := by
 have pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
 have pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
 have pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
 have pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
 have band4 : paidDivisorPage chart freeChairs 4=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay17
  · exact pay18
  · exact pay19
  · exact pay20
 have pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
 have pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
 have pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
 have pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
 have band5 : paidDivisorPage chart freeChairs 5=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay21
  · exact pay22
  · exact pay23
  · exact pay24
 exact ⟨band4,band5⟩
theorem band4 : paidDivisorPage chart freeChairs 4=true := joinedRealD2.1
theorem band5 : paidDivisorPage chart freeChairs 5=true := joinedRealD2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealD3 : (paidDivisorPage chart freeChairs 6=true) ∧ (paidDivisorPage chart freeChairs 7=true) := by
 have pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
 have pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
 have pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
 have pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
 have band6 : paidDivisorPage chart freeChairs 6=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay25
  · exact pay26
  · exact pay27
  · exact pay28
 have pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
 have pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
 have pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
 have pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
 have band7 : paidDivisorPage chart freeChairs 7=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay29
  · exact pay30
  · exact pay31
  · exact pay32
 exact ⟨band6,band7⟩
theorem band6 : paidDivisorPage chart freeChairs 6=true := joinedRealD3.1
theorem band7 : paidDivisorPage chart freeChairs 7=true := joinedRealD3.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem joinedRealD4 : (paidDivisorPage chart freeChairs 8=true) ∧ (paidDivisorPage chart freeChairs 9=true) := by
 have pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
 have pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
 have pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
 have pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
 have band8 : paidDivisorPage chart freeChairs 8=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay33
  · exact pay34
  · exact pay35
  · exact pay36
 have pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
 have pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
 have pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
 have pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
 have band9 : paidDivisorPage chart freeChairs 9=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay37
  · exact pay38
  · exact pay39
  · exact pay40
 exact ⟨band8,band9⟩
theorem band8 : paidDivisorPage chart freeChairs 8=true := joinedRealD4.1
theorem band9 : paidDivisorPage chart freeChairs 9=true := joinedRealD4.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
open Finset PublicNineGrid
theorem menus : decide chart.exactMenu=true := by
 apply decide_eq_true
 have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
  fin_cases j
  · exact menu0 k
  · exact menu1 k
  · exact menu2 k
  · exact menu3 k
  · exact menu4 k
  · exact menu5 k
  · exact menu6 k
  · exact menu7 k
  · exact menu8 k
 intro i
 let j:Fin 9 := ⟨i.val/9,by omega⟩
 let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
 exact e ▸ test j k
theorem allBills : allPayments chart freeChairs := by
 constructor
 · intro j
   fin_cases j
   · exact row0
   · exact row1
   · exact row2
   · exact row3
   · exact row4
   · exact row5
   · exact row6
   · exact row7
   · exact row8
 · intro j
   fin_cases j
   · exact band0
   · exact band1
   · exact band2
   · exact band3
   · exact band4
   · exact band5
   · exact band6
   · exact band7
   · exact band8
   · exact band9

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem compactCorrectBoard(q:Board)(held:chart.frame.holds q)(h70:q 69 ∈ ( {9,63}:Finset Cell)):DelacorteNinePhysical.physical q ≤ 298858:=by
 have ex:∀u v:Cell,(u=69 → v ∈ ({9,63}:Finset Cell)) → chart.extra u v=true:=by decide +kernel
 have per:∀j,chart.extra j (q j)=true:=by
  intro j
  apply ex
  intro e
  subst j
  exact h70
 have h23:=free23 _ (chart.permitted q held per 22)
 have h46:=free46 _ (chart.permitted q held per 45)
 have h69:=free69 _ (chart.permitted q held per 68)
 have bound:=algebraicPriced _ _ _ h23 h46 h69
 rw [credited23 _ h23,credited46 _ h46,credited69 _ h69] at bound
 unfold original23 original46 original69 at bound
 have pay:=namedOwnersAndOneBank chart q freeChairs ({22,45,68}:Finset Cell) 23 (by decide) (by decide) held per chairs allBills menus
 have sc:chart.scale=256:=rfl
 rw [bank23 q held,sc,total] at pay
 simp only [Finset.sum_insert (by decide:(22:Cell)∉({45,68}:Finset Cell)),Finset.sum_insert (by decide:(45:Cell)∉({68}:Finset Cell)),Finset.sum_singleton] at pay
 have corr:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
def frame : Frame := ⟨{11,19,29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1194754099472802556804860
def dn2 : Donors := ⟨#[1,3,5,7,9,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[11,19,29,35,39,47,59,71,79],#[31,0,31,1,31,2,31,3,31,4,31,31,31,5,31,6,31,7,31,31,31,8,31,9,31,10,31,11,31,31,31,12,31,13,31,31,31,14,31,31,31,15,31,16,31,17,31,31,31,18,31,19,31,20,31,21,31,22,31,31,31,23,31,24,31,25,31,26,31,27,31,31,31,28,31,29,31,30,31,31,31]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-248),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-236),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[11,29,35,47,59,71],#[21,21,0,21,21,1,21,21,2,21,21,21,21,21,3,21,21,4,21,21,5,21,21,6,21,21,7,21,21,21,21,21,8,21,21,21,21,21,9,21,21,10,21,21,11,21,21,21,21,21,12,21,21,13,21,21,14,21,21,21,21,21,15,21,21,16,21,21,17,21,21,21,21,21,18,21,21,19,21,21,20]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156],#[(-1156),(-867),(-578),(-289),0,289,578,867,1156]],(-174),867,2^60⟩ ⟨dn3,true,#[#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796],#[(-796),(-597),(-398),(-199),0,199,398,597,796]],(-164),(-398),2^60⟩
def dn4 : Donors := ⟨#[3,7,15,23,27,31,43,51,55,63,67,75],#[11,19,35,39,47,59,71,79],#[12,12,12,0,12,12,12,1,12,12,12,12,12,12,12,2,12,12,12,12,12,12,12,3,12,12,12,4,12,12,12,5,12,12,12,12,12,12,12,12,12,12,12,6,12,12,12,12,12,12,12,7,12,12,12,8,12,12,12,12,12,12,12,9,12,12,12,10,12,12,12,12,12,12,12,11,12,12,12,12,12]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300],#[(-1300),(-975),(-650),(-325),0,325,650,975,1300]],(-104),1300,2^60⟩ ⟨dn4,true,#[#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500],#[(-1500),(-1125),(-750),(-375),0,375,750,1125,1500]],(-92),(-750),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,69,74],#[19,29,39,59,79],#[11,11,11,11,0,11,11,11,11,1,11,11,11,11,2,11,11,11,11,11,11,11,11,11,3,11,11,11,11,11,11,11,11,11,4,11,11,11,11,11,11,11,11,11,5,11,11,11,11,6,11,11,11,11,7,11,11,11,11,11,11,11,11,11,8,11,11,11,11,9,11,11,11,11,10,11,11,11,11,11,11]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196]],(-82),(-897),2^60⟩ ⟨dn5,true,#[#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740]],(-80),(-1740),2^60⟩
def dn6 : Donors := ⟨#[5,17,23,41,53,65,77],#[11,29,35,47,59,71],#[7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[0,(-3555),4767,(-10665),(-12713),(-9815),4909,(-1807),134921],#[0,(-660),(-7110),(-9158),45109,2490,(-19823),(-23378),(-19194)],#[0,(-3555),1078469,(-9158),896165,(-16268),319055,(-23378),(-26933)],#[0,(-3555),(-5603),(-9158),(-12713),165449,(-19823),(-23378),(-26933)],#[0,(-3555),(-5603),126431,(-12713),(-16268),(-19823),(-23378),(-26933)],#[0,(-3555),(-5603),(-9158),(-12713),(-16268),(-19823),(-23378),(-26933)],#[0,(-3555),66499,(-9158),(-12713),(-16268),(-19823),(-23378),(-26933)]],(-62),(-105684),2^60⟩ ⟨dn6,true,#[#[0,14984,40634,8190,10238,9060,41339,17248,175906],#[0,29440,8189,12283,43268,16379,15200,17248,21343],#[0,2048,869,105697,9058,118813,15200,35060,19296],#[0,4094,6142,10237,14331,16379,18427,17248,19296],#[0,4094,8189,162520,14331,16379,18427,17248,21343],#[0,4094,8189,12283,14331,16379,18427,17248,21343],#[0,4094,8189,228349,16381,16379,18427,17248,21343]],(-52),60803,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196],#[(-1196),(-897),(-598),(-299),0,299,598,897,1196]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740],#[(-1740),(-1305),(-870),(-435),0,435,870,1305,1740]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,12311,20598,8581,19642,9360,20598,13845,141561],#[0,389,54386,4875,5264,113086,16324,13845,17941],#[0,1314218,8192,1038160,12677,670075,17163,198309,17941],#[0,4096,4485,8581,12677,13067,17163,17552,17941],#[0,4096,8192,8581,197994,13067,17163,17552,17941],#[0,4096,8192,8581,12677,13067,17163,17552,17941]],(-62),67668,2^60⟩ ⟨dn8,true,#[#[0,(-4096),24830,(-7790),3059,(-7273),24830,(-2888),142449],#[0,247132,155889,112820,71863,40549,(-13331),(-15178),(-19274)],#[0,78005,(-5943),(-7790),166647,(-11484),(-13331),(-15178),(-7789)],#[0,(-1847),(-3694),(-5541),(-7388),(-9235),(-10811),(-15178),(-17025)],#[0,92386,(-3694),(-5541),(-7388),(-9235),(-13331),(-15178),(-17025)],#[0,19643,(-3694),(-5541),(-7388),(-9235),(-10811),(-15178),(-17025)]],(-46),(-53726),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[0,12542,12210,9357,8166,10207,12248,14290,228057],#[0,2041,4083,30354,8166,10207,12248,14290,16331],#[0,2041,26377,6124,8166,10207,12248,14290,16331],#[0,2041,4083,23005,76379,10207,12248,14290,16331],#[0,2041,4083,6124,223517,10207,12248,14290,16331],#[0,2041,4083,6124,8166,10207,12248,14290,16331],#[0,16969,26377,6124,8166,10207,12248,14290,16331]],(-56),57157,2^60⟩ ⟨dn9,true,#[#[0,12659,26417,9790,8528,10660,27018,14923,246452],#[0,2132,4264,6396,8528,10660,12792,14923,17055],#[0,2132,4264,6396,8528,10660,12792,14923,17055],#[0,33540,4264,6396,8528,10660,12792,14923,17055],#[0,2132,4264,6396,8528,10660,12792,14923,17055],#[0,2132,4264,6396,59739,10660,12792,14923,17055],#[0,2132,4264,6396,8528,10660,12792,14923,17055]],(-54),57561,2^60⟩
def dn10 : Donors := ⟨#[9,49,69],#[19,29,39,59,79],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-12288),(-15658),224,(-1386),1054,(-13761),(-10599),46101],#[0,(-4096),(-12552),(-24840),(-7792),(-37215),(-27039),(-22943),(-26313)],#[0,10176,14272,10902,375844,(-1473),17575,(-17857),(-26313)]],(-18),(-38601),2^60⟩ ⟨dn10,true,#[#[0,(-14640),(-18736),(-2264),(-18736),(-1867),(-18067),(-14825),45879],#[0,(-4096),(-12904),(-31024),(-14528),(-48437),(-31379),(-48437),(-29902)],#[0,222823,0,(-4096),(-9221),(-21509),(-33797),(-48437),(-52533)]],(-16),(-63077),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,25880,598,916,1195,1494,1793,28125,514566],#[0,299,598,896,4187,2324,1793,2092,2391],#[0,299,598,896,1195,8604,1793,2092,2391],#[0,6108,598,896,1195,1494,54882,2092,2391],#[0,299,598,10336,36792,11166,2494,2092,29481],#[0,299,598,896,1195,193059,1793,2092,2391],#[0,299,598,16480,44482,17310,2494,2092,15145]],(-56),8366,2^60⟩ ⟨dn11,true,#[#[0,24492,(-854),(-627),(-192),242,658,26738,530849],#[0,(-427),2203,574,15,242,(-185),(-612),20603],#[0,(-427),(-628),(-420),55955,242,1869,(-612),15390],#[0,435,869,1097,670,242,70517,1112,1339],#[0,(-427),(-854),9370,34496,9767,(-185),(-612),44313],#[0,435,869,1097,173799,242,677,1112,1339],#[0,(-427),(-854),15514,42688,15911,(-185),(-612),30479]],(-56),(-2448),2^60⟩
def bank12 : Tariff := .one ⟨#[11,35,47,59,71],(-14),(-4)⟩ 23
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,19000,598,3816,1195,4394,1793,21246,493350],#[0,299,598,896,1195,1494,1793,2092,3222],#[0,299,598,896,1195,1494,20758,2092,2391],#[0,299,598,896,15749,1494,1793,2092,2391],#[0,299,598,16480,13184,17310,2494,2092,15145],#[0,299,598,272708,1195,301208,89898,2092,2391]],(-48),7170,2^60⟩ ⟨dn13,true,#[#[0,18475,(-1580),1547,670,2417,(-185),20720,510496],#[0,(-427),(-823),1823,1396,242,(-185),(-612),2065],#[0,(-427),(-854),1823,41083,61146,66061,(-612),16771],#[0,2677,36268,1823,18379,242,2920,2493,2065],#[0,(-427),(-854),15514,42688,15911,(-185),(-612),61777],#[0,288853,2250,1823,345212,264692,2920,2493,2065]],(-48),(-740),2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,520,1040,16922,15473,17752,2937,2313,15367],#[0,4291,4811,5331,66862,38872,13947,2367,918],#[0,(-189),9383,6475,6996,5600,24860,1542,2062],#[0,17747,2825,118493,6996,136270,2991,2367,(-1068)],#[0,6144,6664,7184,6996,263774,4976,2367,2771]],(-40),6845,2^60⟩ ⟨dn14,true,#[#[0,(-13710),(-13916),2453,29626,2850,(-13247),(-13895),46647],#[0,(-2237),(-2443),1067,861,(-5283),(-13247),(-19391),(-33101)],#[0,152663,3304,138825,216565,464,(-13247),(-19391),(-27354)],#[0,3510,3304,107896,188389,105240,(-13247),(-19391),(-27354)],#[0,(-206),34071,273564,410527,(-11010),80182,(-30864),(-27354)]],(-40),(-71068),2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,18158,25734,24270,30540,43819,26474,18216,1929],#[0,37518,16138,22348,30540,68757,11296,20189,(-7667)],#[0,6270,4806,22348,109898,77884,11577,3385,(-7667)]],(-24),22873,2^60⟩ ⟨dn15,true,#[#[0,28458,35398,42145,40011,51447,35274,27082,28890],#[0,13522,21714,64159,115189,69197,35274,27082,25897],#[0,69623,15305,31819,125267,60378,30634,22442,25897]],(-24),65908,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,110726,23471,31663,39855,55133,63325,98907,79709],#[0,8192,23471,31663,39855,48047,66618,71517,79709],#[0,8192,23471,31663,39855,48047,66618,71517,79709]],(-24),119564,2^60⟩ ⟨dn16,true,#[#[0,57344,114688,155648,196778,237738,284817,319829,357918],#[0,75128,98304,139434,190606,218484,259614,300574,357918],#[0,57344,98304,139434,190606,218484,259614,300574,357918]],(-38),789564,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,50226,552,874,1195,1471,1748,52472,581920],#[0,276,830,919,5602,1471,2305,2069,4943],#[0,321,1754,874,9922,1724,1793,2069,144156],#[0,5486,598,874,23487,1471,37940,2069,2345]],(-32),4689,2^60⟩ ⟨dn17,true,#[#[0,50795,895,1145,1764,2014,2426,53041,600160],#[0,412,758,1281,6600,1808,2426,2677,24019],#[0,276,36486,1145,10123,2014,37087,2541,162390],#[0,619,43782,1145,33346,10225,2426,11579,3160]],(-32),6112,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-6144),(-14173),(-32605),(-26461),(-13265),(-5107),1037,7181],#[0,6144,14302,27498,33642,39786,50754,15210,7181]],(-16),7181,2^60⟩ ⟨dn18,true,#[#[0,(-6144),(-23624),(-21111),(-14967),(-19300),(-15337),(-9193),(-15337)],#[0,168550,10106,5774,11918,14431,8287,(-9193),(-15337)]],(-14),(-9194),2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,20439,449,3771,1299,4349,1748,22685,494789],#[0,2221,449,3071,1299,6974,1748,4369,2597],#[0,(-1772),12472,(-1323),15917,(-473),14407,(-24),84719],#[0,2622,1477,3071,4459,3920,4060,4369,2597]],(-32),4794,2^60⟩ ⟨dn19,true,#[#[0,20640,733,3861,1499,4731,2232,22885,512661],#[0,3128,766,3861,1499,4627,2265,5360,5568],#[0,(-2362),12415,(-1597),15573,(-727),14029,(-97),102408],#[0,9057,766,3861,14274,4627,29799,5360,2998]],(-32),5995,2^60⟩
def bank20 : Tariff := .frozen ⟨#[19,39,59,79],(-2),0⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,16946,35707,52467,56689,72016,36447,17004,1929],#[0,11285,30046,195799,301360,44401,32113,4222,(-3732)],#[0,25885,27455,44401,101878,87765,36447,8556,(-3732)]],(-24),52957,2^60⟩ ⟨dn21,true,#[#[0,38490,56615,70342,66160,79645,56490,37113,28890],#[0,17849,30137,64714,77002,206235,56490,37113,39732],#[0,77619,46865,79231,77002,84270,56490,59771,39732]],(-24),105891,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,21213,49454,59694,49454,23110,12033,18438],#[0,26475,88973,47688,58590,49306,39066,27988,1644],#[0,28241,39214,206156,320403,49454,39066,27988,3410]],(-24),61338,2^60⟩ ⟨dn22,true,#[#[0,10240,18363,49083,59323,50681,23159,12919,13352],#[0,56415,94448,47488,68567,58161,47921,52232,11757],#[0,207376,43651,177092,84611,184022,47921,37681,13352]],(-24),71080,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,33679,1050,(-1902),7344,(-1323),2245,35924,551037],#[0,(-8667),578,(-2374),(-4249),(-946),1773,(-6422),221970],#[0,(-8170),2103,(-2173),8923,(-1323),2245,(-6422),121329]],(-24),(-7746),2^60⟩ ⟨dn23,true,#[#[0,33634,869,(-2173),7299,(-1304),2381,35879,568663],#[0,(-8603),869,(-2173),(-4048),(-907),2265,(-6222),239842],#[0,(-8486),28320,(-2173),8852,(-1304),29025,(-6222),139291]],(-24),(-7526),2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],(-16),2⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,10563,36694,16745,31928,17576,38591,12253,111322],#[0,15128,830,21310,31874,35952,19798,30629,30554],#[0,32824,14642,40664,20824,35952,28407,30629,16331]],(-24),48204,2^60⟩ ⟨dn25,true,#[#[0,26786,53225,32833,47718,33230,53854,27635,144240],#[0,14885,6758,27238,47718,54351,48115,55361,42520],#[0,6633,27113,73607,39465,54351,33871,48756,34268]],(-24),81985,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,4541,41301,63856,60175,83983,43197,6333,3410],#[0,66094,70577,53868,58409,55485,73758,60800,1644],#[0,6586,43346,55634,461207,55485,43197,6333,3410]],(-24),61818,2^60⟩ ⟨dn26,true,#[#[0,12288,49152,80940,69626,93089,50922,14895,31890],#[0,19348,40654,52942,65230,64341,97123,16027,11031],#[0,6765,51871,55917,68205,64341,52053,16027,14007]],(-24),79236,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,33360,27528,45960,54584,62024,43592,22963,(-12012)],#[0,8623,27055,36152,54584,188632,1177,(-19453),(-12012)],#[0,18432,27528,45960,54584,62024,43592,22963,(-12012)]],(-24),42571,2^60⟩ ⟨dn27,true,#[#[0,42489,58361,63971,64236,69879,51447,30928,15311],#[0,265,23307,45804,280273,189195,30186,9668,15311],#[0,42489,58361,63971,64236,69879,51447,30928,15311]],(-24),79546,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-2028),4847,(-7441),(-19729),(-7441),(-1108),(-5398),6890],#[0,12288,7998,14332,26620,14332,2044,8919,6890]],(-16),6890,2^60⟩ ⟨dn28,true,#[#[0,51316,17576,22175,63078,37475,49763,62356,74644],#[0,12593,24881,37169,40181,52469,57068,62356,74644]],(-16),74644,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,79319,1050,(-27024),(-22639),(-26427),2245,81564,668356],#[0,79319,107991,144855,132875,146283,109186,81564,381636]],(-16),110236,2^60⟩ ⟨dn29,true,#[#[0,79319,714,(-27431),(-22639),(-26562),2245,81564,686028],#[0,79319,108126,144990,132875,146257,109522,81564,399308]],(-16),110236,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,58839,1050,(-29072),(-20591),(-28475),2245,61084,619204],#[0,58839,89559,120279,112395,121707,90754,61084,332484]],(-16),91804,2^60⟩ ⟨dn31,true,#[#[0,58839,714,(-29479),(-20591),(-28610),2245,61084,636876],#[0,58839,89694,120414,112395,121681,91090,61084,350156]],(-16),91804,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-6667),(-23051),(-71384),(-42323),(-25939),(-42323),(-86949),(-93616)],#[0,(-6667),(-23051),(-67677),(-38616),(-22232),(-38616),(-86949),(-93616)]],(-16),(-93616),2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-51782),(-100934),(-117318),(-166470),(-182854),(-232006),(-263696)],#[0,(-16384),(-48075),(-97227),(-113611),(-162763),(-179147),(-228299),(-263696)]],(-16),(-263697),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-40960),(-98939),(-104386),(-104360),(-40220),(-25560),1929],#[0,20480,78800,99280,99305,93859,96492,15400,(-5080)]],(-16),(-5081),2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-40960),(-97201),(-149132),(-87692),(-41844),(-21364),(-884)],#[0,20480,66328,127768,148248,127768,75837,19596,(-884)]],(-16),(-884),2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-36949),(-19823),(-3439),(-18948),(-35332),(-14695),1689],#[0,20637,74187,20637,5129,22254,38638,25692,1689]],(-16),1689,2^60⟩ ⟨dn34,true,#[#[0,(-7639),(-27553),(-11169),5215,(-10429),(-26813),(-6447),9937],#[0,31892,36749,20365,4721,21105,79014,21105,9937]],(-16),9936,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-45695),(-93098),(-84218),(-91428),(-42410),(-29715),1851],#[0,24576,61714,330505,79079,87959,63383,19437,(-5139)]],(-16),(-5139),2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-40391),(-93762),(-75652),(-84931),(-19247),(-31049),9142],#[0,24576,53883,78459,69179,389276,62713,18103,(-6473)]],(-16),(-6473),2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,2⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,947,4269,(-14415),4847,2245,39109,511214],#[0,36864,73728,85984,90388,87412,75027,39109,224494]],(-16),75973,2^60⟩ ⟨dn37,true,#[#[0,36864,746,3874,(-14415),4743,2245,39109,528885],#[0,36864,73728,86119,90388,87386,75227,39109,242165]],(-16),75973,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36864),(-15600),(-35071),(-16639),(-35071),(-16995),4035],#[0,25118,36508,18076,36508,19869,38301,19869,1437]],(-16),1437,2^60⟩ ⟨dn38,true,#[#[0,(-8096),(-26528),(-16240),(-25619),(-6437),(-25619),(-7906),10526],#[0,18432,42966,17713,36145,26767,37054,18622,10526]],(-16),10526,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-38591),(-98272),(-93478),(-96583),(-54232),(-29656),1929],#[0,24576,66927,91503,88398,93191,68615,19496,(-5080)]],(-16),(-5081),2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-31111),(-98777),(-123353),(-147929),(-74201),(-26841),(-2265)],#[0,47360,121088,145664,121088,96512,133824,22311,(-2265)]],(-16),(-2265),2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[(-224347),(-60507),0,160305,50945,533810,61185,533413,428628,678198,82668,4613120,95082,695826,1054377,1410444,53675,1707750,97351,5918720,1047759,795340,61094,2461303,613266,923900,1153861,1772456,(-15364),11567104,3068,1638376,1020690,668085,1266356,9395200,97861,828758,1195437,9241600,(-224347),2862361,(-224347),1445105,2029555,376040,(-224347),9446400,61185,1671305,510162,1590548,(-224347),2870707,682042,2601014,587246,508790,(-224347),14712832,(-224347),504694,2013746,1642082,708666,3107718,(-224347),1348399,518832,3483661,(-224347),14123008,(-224347),571304,2168875,1557359,708666,3499760,(-224347),13139968,1153861],#[0,0,3993445,3145296,2899059,3155865,4018067,5696960,0,5665684,3453980,2177717,1528000,1334637,1529267,2180127,3452724,0,3987597,2178308,1157312,690423,556123,691293,1158708,2180733,4035619,3145145,1527864,690514,390235,307291,390235,692026,1531322,3161243,2889406,1334636,556123,307291,224347,307291,556123,1336883,2923365,3148009,1529292,691092,390235,307291,390235,692624,1532750,0,3993273,2181399,1158507,691618,556123,692488,1160007,2183825,0,5644056,3452427,2181303,1531482,1336883,1532749,2183713,3451172,5680801,0,0,4022196,3151929,2905692,3162498,4031435,5673062,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417842415857221494636031,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def chairs0:List Cell:=([2,3,4,5,6,7,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,74,75,76,77,78,79]:List Cell)
def X(s:Cell):ℤ:=((s.val/9:ℕ):ℤ)-4
def Y(s:Cell):ℤ:=((s.val%9:ℕ):ℤ)-4
theorem doubled(s:Cell):x s=2*X s ∧ y s=2*Y s:=by constructor <;> simp only [x,y,X,Y] <;> ring
def credit23(s:Cell):ℤ:=(#[0,0,1043979,647414,551705,657983,1068601,1994854,0,1963578,805570,281947,83814,40979,85081,284357,804314,0,1038131,282538,14182,(-1123),15105,(-253),15578,284963,1086153,647263,83678,(-1032),150273,217857,150273,480,87136,663361,542052,40978,15105,217857,285441,217857,15105,43225,576011,650127,85106,(-454),150273,217857,150273,1078,88564,0,1043807,285629,15377,72,15105,942,16877,288055,0,1941950,804017,285533,87296,43225,88563,287943,802762,1978695,0,0,1072730,654047,558338,664616,1081969,1970956,0]:Array ℤ)[s.val]?.getD 0
def credit46(s:Cell):ℤ:=(#[0,0,539725,266040,211291,276609,564347,1285800,0,1254524,383236,64413,(-10840),(-12715),(-9573),66823,381980,0,533877,65004,1448,109023,166211,109893,2844,67429,581899,265889,(-10976),109114,383299,491843,383299,110626,(-7518),281987,201638,(-12716),166211,491843,600387,491843,166211,(-10469),235597,268753,(-9548),109692,383299,491843,383299,111224,(-6090),0,539553,68095,2643,110218,166211,111088,4143,70521,0,1232896,381683,67999,(-7358),(-10469),(-6091),70409,380428,1269641,0,0,568476,272673,217924,283242,577715,1261902,0]:Array ℤ)[s.val]?.getD 0
def credit69(s:Cell):ℤ:=(#[0,0,397351,166475,125863,176646,421177,1070751,0,1040579,269444,22102,(-10342),1920,(-9473),23716,266994,0,391323,22603,30528,180912,252237,181384,31128,23834,437753,166054,(-10658),180913,497907,620588,497509,181629,(-8394),180560,115850,1649,252057,620498,743179,620100,251261,2702,148217,168340,(-9808),180913,497329,620010,496931,181649,(-7544),0,395843,24538,30567,180951,251081,181423,31271,25770,0,1017217,266157,23954,(-8594),2432,(-7725),25568,263708,1052370,0,0,423790,170796,130184,180967,432233,1044541,0]:Array ℤ)[s.val]?.getD 0
def pairBill(k:ℕ):ℤ:=(#[1000000000,1000000000,1000000000,1000000000,1583704,1187139,913454,817745,762996,828314,934592,1222330,1632948,2354401,3280654,1000000000,1000000000,1000000000,1000000000,2298503,1345295,821672,547987,349854,295105,252270,296372,361690,560966,848704,1368661,2090114,1000000000,1000000000,3218102,2060094,1188806,665183,346360,148227,72974,30139,28264,31406,75508,151904,351180,666337,1186294,2371953,1000000000,2292655,1339447,665774,346951,78595,3342,(-11963),(-13838),(-11093),(-12968),(-9826),6005,82401,351786,666943,1386213,1000000000,1572008,816415,347542,79186,15630,(-11872),(-13747),(-10605),17026,(-10360),(-12235),(-9093),18422,83007,352392,866862,1668052,1181140,548427,148682,3206,(-12099),4129,(-11229),4602,1812,4265,(-8641),5532,(-7771),8060,154565,566950,1245260,913152,349567,72702,(-12008),(-13839),(-11294),(-13169),(-10496),16553,(-9762),(-11637),(-8495),(-10722),(-7038),79618,369123,945348,807941,285316,30002,(-13748),(-10671),4537,(-10768),(-12643),(-9898),(-11773),(-8631),7304,(-6343),(-9989),35707,322733,857998,743690,242616,28262,(-11430),16825,1520,16553,(-9898),18221,(-7972),17949,3786,19721,(-6440),32756,278822,811608,810805,286744,31430,(-13170),(-10904),4129,(-10034),(-11638),(-7611),(-10923),(-7446),7587,(-6576),(-9391),37135,324161,2355794,918880,353859,75558,(-10002),(-12644),(-8390),(-11774),(-8470),17748,(-6878),(-10397),(-5611),(-9527),(-5012),82474,523652,1933002,1189680,554382,153201,5829,(-9476),5557,(-8606),7329,3689,7747,(-6018),9014,(-5148),10787,159085,956439,1845652,1583360,825182,353724,83472,18020,(-7812),(-10923),(-6545),19520,(-6280),(-9391),(-5013),21020,87398,358576,1358205,1000000000,2276703,1343570,667312,353628,83376,8019,(-7286),(-10397),(-6416),(-9527),(-5149),10786,87286,358464,668483,1557696,1000000000,3174846,2036913,1185700,667216,353532,155295,79938,35867,32756,37134,82472,158972,358352,668371,1183190,2072403,3248336,1000000000,1000000000,2305626,1372493,854009,558206,359969,305220,261149,306487,371805,571185,865658,1380477,2064664,3240597,1000000000,1000000000,1000000000,1000000000,1000000000,1641206,1222523,926720,831011,776262,841580,947858,1242331,1659684,2343871,3232858,1000000000,1000000000]:Array ℤ)[k]?.getD 0
def kg(s t:Cell):ℕ:=(s.val/9+t.val/9)*17+(s.val%9+t.val%9)
def oneBill(s:Cell)(k:ℕ):ℤ:=22528*((X s+(k/17:ℕ)-8)^2+(Y s+(k%17:ℕ)-8)^2)+credit69 s-((-15272))+pairBill k
def correctPair(s t:Cell):Bool:= decide (pairBill (kg s t) ≤  credit23 s+credit46 t)
def correctThird(s:Cell)(k:ℕ):Bool:= decide ((9945:ℤ) ≤ oneBill s k)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def cheap23:List Cell:=([20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60]:List Cell)
def cheap46:List Cell:=([12,13,14,20,24,28,34,37,43,46,52,56,60,66,67,68]:List Cell)
def actualFloors(s:Cell):Prop:=(-1123) ≤ credit23 s ∧ (-12716) ≤ credit46 s ∧ (-10658) ≤ credit69 s ∧ (s∈cheap23 ∨ 18047 ≤ credit23 s) ∧ (s∈cheap46 ∨ 6454 ≤ credit46 s)
instance (s:Cell):Decidable (actualFloors s):=by unfold actualFloors; infer_instance
theorem everyFloor:chairs0.all (fun s=>decide (actualFloors s))=true:=by decide +kernel
def exceptionalPair(u v:Cell):Bool:=let s:=OneIntegralCentroidOnRealNineGridChairs.forced u v; decide (s∈chairs0 → X u+X v+X s=0 → Y u+Y v+Y s=0 → (9945:ℤ)  ≤  credit23 u+credit46 v+credit69 s+15272)
theorem everyZero:cheap23.all (fun u=>cheap46.all (exceptionalPair u))=true:=by decide +kernel
theorem algebraicPriced(u v s:Cell)(hu:u∈chairs0)(hv:v∈chairs0)(hs:s∈chairs0):(9945:ℤ)  ≤  22528*((X u+X v+X s)^2+(Y u+Y v+Y s)^2)+credit23 u+credit46 v+credit69 s-((-15272)):=by
 have H:=OneIntegralCentroidOnRealNineGridChairs.allRealInvoices chairs0 cheap23 cheap46 credit23 credit46 credit69 (-1123) (-12716) (-10658) 18047 6454 22528 15272 9945 (by decide) (by decide) (by decide) (by decide) (fun t ht=>of_decide_eq_true (List.all_eq_true.mp everyFloor _ ht)) (fun u hu v hv=>of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp everyZero _ hu) _ hv)) u v s hu hv hs
 simpa only [X,Y,OneIntegralCentroidOnRealNineGridChairs.row,OneIntegralCentroidOnRealNineGridChairs.col,sub_neg_eq_add] using H

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem bank23(q:Board)(held:chart.frame.holds q): bank chart.scale chart.pay q 23-chart.low 23=22528*((X (q 22)+X (q 45)+X (q 68))^2+(Y (q 22)+Y (q 45)+Y (q 68))^2)+chart.pay 23 22 (q 22)+chart.pay 23 45 (q 45)+chart.pay 23 68 (q 68)-((-15272)):=by
 have off:∀i:Cell,i∉([22,45,68]:List Cell)→(chart.purse 23).pays i=false:=by decide +kernel
 have h:=exactFewOwnerBank chart q held 23 [] [22,45,68] X Y doubled (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 0 (by decide +kernel) (by decide +kernel) off
 have coeff:4*chart.scale*((23:ℕ).totient:ℤ)=22528:=by decide +kernel
 have bound:chart.low 23=(-15272):=by decide +kernel
 rw [h,coeff,bound]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 ring

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def original23(s:Cell):ℤ:=chart.pay 23 22 s+(chart.row 22+chart.col s-chart.salary 22 s)
theorem free23:∀s:Cell,chart.allows 22 s=true→s∈chairs0:=by decide +kernel
theorem credited23(s:Cell)(h:s∈chairs0):credit23 s=original23 s:=by
 have c23at0 : ([2,3,4,5,6,7]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at1 : ([9,10,11,12,13,14]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at2 : ([15,16,18,19,20,21]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at3 : ([22,23,24,25,26,27]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at4 : ([28,29,30,31,32,33]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at5 : ([34,35,36,37,38,39]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at6 : ([40,41,42,43,44,45]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at7 : ([46,47,48,49,50,51]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at8 : ([52,54,55,56,57,58]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at9 : ([59,60,61,63,64,65]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at10 : ([66,67,68,69,70,71]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have c23at11 : ([74,75,76,77,78,79]:List Cell).all (fun s=>decide (credit23 s=original23 s))=true:=by decide +kernel
 have all:chairs0.all (fun s=>decide (credit23 s=original23 s))=true:=by
  change (([2,3,4,5,6,7]:List Cell) ++ ([9,10,11,12,13,14]:List Cell) ++ ([15,16,18,19,20,21]:List Cell) ++ ([22,23,24,25,26,27]:List Cell) ++ ([28,29,30,31,32,33]:List Cell) ++ ([34,35,36,37,38,39]:List Cell) ++ ([40,41,42,43,44,45]:List Cell) ++ ([46,47,48,49,50,51]:List Cell) ++ ([52,54,55,56,57,58]:List Cell) ++ ([59,60,61,63,64,65]:List Cell) ++ ([66,67,68,69,70,71]:List Cell) ++ ([74,75,76,77,78,79]:List Cell)).all _=true
  simp only [List.all_append,c23at0,c23at1,c23at2,c23at3,c23at4,c23at5,c23at6,c23at7,c23at8,c23at9,c23at10,c23at11,Bool.and_true]
 exact of_decide_eq_true (List.all_eq_true.mp all s h)

def original46(s:Cell):ℤ:=chart.pay 23 45 s+(chart.row 45+chart.col s-chart.salary 45 s)
theorem free46:∀s:Cell,chart.allows 45 s=true→s∈chairs0:=by decide +kernel
theorem credited46(s:Cell)(h:s∈chairs0):credit46 s=original46 s:=by
 have c46at0 : ([2,3,4,5,6,7]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at1 : ([9,10,11,12,13,14]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at2 : ([15,16,18,19,20,21]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at3 : ([22,23,24,25,26,27]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at4 : ([28,29,30,31,32,33]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at5 : ([34,35,36,37,38,39]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at6 : ([40,41,42,43,44,45]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at7 : ([46,47,48,49,50,51]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at8 : ([52,54,55,56,57,58]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at9 : ([59,60,61,63,64,65]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at10 : ([66,67,68,69,70,71]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have c46at11 : ([74,75,76,77,78,79]:List Cell).all (fun s=>decide (credit46 s=original46 s))=true:=by decide +kernel
 have all:chairs0.all (fun s=>decide (credit46 s=original46 s))=true:=by
  change (([2,3,4,5,6,7]:List Cell) ++ ([9,10,11,12,13,14]:List Cell) ++ ([15,16,18,19,20,21]:List Cell) ++ ([22,23,24,25,26,27]:List Cell) ++ ([28,29,30,31,32,33]:List Cell) ++ ([34,35,36,37,38,39]:List Cell) ++ ([40,41,42,43,44,45]:List Cell) ++ ([46,47,48,49,50,51]:List Cell) ++ ([52,54,55,56,57,58]:List Cell) ++ ([59,60,61,63,64,65]:List Cell) ++ ([66,67,68,69,70,71]:List Cell) ++ ([74,75,76,77,78,79]:List Cell)).all _=true
  simp only [List.all_append,c46at0,c46at1,c46at2,c46at3,c46at4,c46at5,c46at6,c46at7,c46at8,c46at9,c46at10,c46at11,Bool.and_true]
 exact of_decide_eq_true (List.all_eq_true.mp all s h)

def original69(s:Cell):ℤ:=chart.pay 23 68 s+(chart.row 68+chart.col s-chart.salary 68 s)
theorem free69:∀s:Cell,chart.allows 68 s=true→s∈chairs0:=by decide +kernel
theorem credited69(s:Cell)(h:s∈chairs0):credit69 s=original69 s:=by
 have c69at0 : ([2,3,4,5,6,7]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at1 : ([9,10,11,12,13,14]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at2 : ([15,16,18,19,20,21]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at3 : ([22,23,24,25,26,27]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at4 : ([28,29,30,31,32,33]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at5 : ([34,35,36,37,38,39]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at6 : ([40,41,42,43,44,45]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at7 : ([46,47,48,49,50,51]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at8 : ([52,54,55,56,57,58]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at9 : ([59,60,61,63,64,65]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at10 : ([66,67,68,69,70,71]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have c69at11 : ([74,75,76,77,78,79]:List Cell).all (fun s=>decide (credit69 s=original69 s))=true:=by decide +kernel
 have all:chairs0.all (fun s=>decide (credit69 s=original69 s))=true:=by
  change (([2,3,4,5,6,7]:List Cell) ++ ([9,10,11,12,13,14]:List Cell) ++ ([15,16,18,19,20,21]:List Cell) ++ ([22,23,24,25,26,27]:List Cell) ++ ([28,29,30,31,32,33]:List Cell) ++ ([34,35,36,37,38,39]:List Cell) ++ ([40,41,42,43,44,45]:List Cell) ++ ([46,47,48,49,50,51]:List Cell) ++ ([52,54,55,56,57,58]:List Cell) ++ ([59,60,61,63,64,65]:List Cell) ++ ([66,67,68,69,70,71]:List Cell) ++ ([74,75,76,77,78,79]:List Cell)).all _=true
  simp only [List.all_append,c69at0,c69at1,c69at2,c69at3,c69at4,c69at5,c69at6,c69at7,c69at8,c69at9,c69at10,c69at11,Bool.and_true]
 exact of_decide_eq_true (List.all_eq_true.mp all s h)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306036440 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealR0 : (∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true)) ∧ (paidOwnerPage chart freeChairs 0=true) ∧ (∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true)) ∧ (paidOwnerPage chart freeChairs 1=true) ∧ (∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true)) ∧ (paidOwnerPage chart freeChairs 2=true) := by
 have menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
 have row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel
 have menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
 have row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel
 have menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
 have row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel
 exact ⟨menu0,row0,menu1,row1,menu2,row2⟩
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := joinedRealR0.1
theorem row0 : paidOwnerPage chart freeChairs 0=true := joinedRealR0.2.1
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := joinedRealR0.2.2.1
theorem row1 : paidOwnerPage chart freeChairs 1=true := joinedRealR0.2.2.2.1
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := joinedRealR0.2.2.2.2.1
theorem row2 : paidOwnerPage chart freeChairs 2=true := joinedRealR0.2.2.2.2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealR1 : (∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true)) ∧ (paidOwnerPage chart freeChairs 3=true) ∧ (∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true)) ∧ (paidOwnerPage chart freeChairs 4=true) ∧ (∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true)) ∧ (paidOwnerPage chart freeChairs 5=true) := by
 have menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
 have row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel
 have menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
 have row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel
 have menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
 have row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel
 exact ⟨menu3,row3,menu4,row4,menu5,row5⟩
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := joinedRealR1.1
theorem row3 : paidOwnerPage chart freeChairs 3=true := joinedRealR1.2.1
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := joinedRealR1.2.2.1
theorem row4 : paidOwnerPage chart freeChairs 4=true := joinedRealR1.2.2.2.1
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := joinedRealR1.2.2.2.2.1
theorem row5 : paidOwnerPage chart freeChairs 5=true := joinedRealR1.2.2.2.2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealR2 : (∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true)) ∧ (paidOwnerPage chart freeChairs 6=true) ∧ (∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true)) ∧ (paidOwnerPage chart freeChairs 7=true) ∧ (∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true)) ∧ (paidOwnerPage chart freeChairs 8=true) := by
 have menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
 have row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel
 have menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
 have row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel
 have menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
 have row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel
 exact ⟨menu6,row6,menu7,row7,menu8,row8⟩
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := joinedRealR2.1
theorem row6 : paidOwnerPage chart freeChairs 6=true := joinedRealR2.2.1
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := joinedRealR2.2.2.1
theorem row7 : paidOwnerPage chart freeChairs 7=true := joinedRealR2.2.2.2.1
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := joinedRealR2.2.2.2.2.1
theorem row8 : paidOwnerPage chart freeChairs 8=true := joinedRealR2.2.2.2.2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealD0 : (paidDivisorPage chart freeChairs 0=true) ∧ (paidDivisorPage chart freeChairs 1=true) := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 124 118 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 242760 167160 87 82 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 273000 315000 52 46 (by decide +kernel)
 have band0 : paidDivisorPage chart freeChairs 0=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay1
  · exact pay2
  · exact pay3
  · exact pay4
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 251160 365400 41 40 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := by decide +kernel
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 251160 365400 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
 have band1 : paidDivisorPage chart freeChairs 1=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay5
  · exact pay6
  · exact pay7
  · exact pay8
 exact ⟨band0,band1⟩
theorem band0 : paidDivisorPage chart freeChairs 0=true := joinedRealD0.1
theorem band1 : paidDivisorPage chart freeChairs 1=true := joinedRealD0.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealD1 : (paidDivisorPage chart freeChairs 2=true) ∧ (paidDivisorPage chart freeChairs 3=true) := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := by decide +kernel
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := by decide +kernel
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 have band2 : paidDivisorPage chart freeChairs 2=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay9
  · exact pay10
  · exact pay11
  · exact pay12
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := by decide +kernel
 have pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
 have pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
 have pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
 have band3 : paidDivisorPage chart freeChairs 3=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay13
  · exact pay14
  · exact pay15
  · exact pay16
 exact ⟨band2,band3⟩
theorem band2 : paidDivisorPage chart freeChairs 2=true := joinedRealD1.1
theorem band3 : paidDivisorPage chart freeChairs 3=true := joinedRealD1.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealD2 : (paidDivisorPage chart freeChairs 4=true) ∧ (paidDivisorPage chart freeChairs 5=true) := by
 have pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
 have pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
 have pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
 have pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
 have band4 : paidDivisorPage chart freeChairs 4=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay17
  · exact pay18
  · exact pay19
  · exact pay20
 have pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
 have pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
 have pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
 have pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
 have band5 : paidDivisorPage chart freeChairs 5=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay21
  · exact pay22
  · exact pay23
  · exact pay24
 exact ⟨band4,band5⟩
theorem band4 : paidDivisorPage chart freeChairs 4=true := joinedRealD2.1
theorem band5 : paidDivisorPage chart freeChairs 5=true := joinedRealD2.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealD3 : (paidDivisorPage chart freeChairs 6=true) ∧ (paidDivisorPage chart freeChairs 7=true) := by
 have pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
 have pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
 have pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
 have pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
 have band6 : paidDivisorPage chart freeChairs 6=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay25
  · exact pay26
  · exact pay27
  · exact pay28
 have pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
 have pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
 have pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
 have pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
 have band7 : paidDivisorPage chart freeChairs 7=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay29
  · exact pay30
  · exact pay31
  · exact pay32
 exact ⟨band6,band7⟩
theorem band6 : paidDivisorPage chart freeChairs 6=true := joinedRealD3.1
theorem band7 : paidDivisorPage chart freeChairs 7=true := joinedRealD3.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem joinedRealD4 : (paidDivisorPage chart freeChairs 8=true) ∧ (paidDivisorPage chart freeChairs 9=true) := by
 have pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
 have pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
 have pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
 have pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
 have band8 : paidDivisorPage chart freeChairs 8=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay33
  · exact pay34
  · exact pay35
  · exact pay36
 have pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
 have pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
 have pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
 have pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
 have band9 : paidDivisorPage chart freeChairs 9=true := by
  apply List.all_eq_true.mpr
  intro k _
  fin_cases k
  · exact pay37
  · exact pay38
  · exact pay39
  · exact pay40
 exact ⟨band8,band9⟩
theorem band8 : paidDivisorPage chart freeChairs 8=true := joinedRealD4.1
theorem band9 : paidDivisorPage chart freeChairs 9=true := joinedRealD4.2
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
open Finset PublicNineGrid
theorem menus : decide chart.exactMenu=true := by
 apply decide_eq_true
 have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
  fin_cases j
  · exact menu0 k
  · exact menu1 k
  · exact menu2 k
  · exact menu3 k
  · exact menu4 k
  · exact menu5 k
  · exact menu6 k
  · exact menu7 k
  · exact menu8 k
 intro i
 let j:Fin 9 := ⟨i.val/9,by omega⟩
 let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
 exact e ▸ test j k
theorem allBills : allPayments chart freeChairs := by
 constructor
 · intro j
   fin_cases j
   · exact row0
   · exact row1
   · exact row2
   · exact row3
   · exact row4
   · exact row5
   · exact row6
   · exact row7
   · exact row8
 · intro j
   fin_cases j
   · exact band0
   · exact band1
   · exact band2
   · exact band3
   · exact band4
   · exact band5
   · exact band6
   · exact band7
   · exact band8
   · exact band9

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem compactCorrectBoard(q:Board)(held:chart.frame.holds q)(h70:q 69 ∉ ( {9,63}:Finset Cell)):DelacorteNinePhysical.physical q ≤ 298853:=by
 have ex:∀u v:Cell,(u=69 → v ∉ ({9,63}:Finset Cell)) → chart.extra u v=true:=by decide +kernel
 have per:∀j,chart.extra j (q j)=true:=by
  intro j
  apply ex
  intro e
  subst j
  exact h70
 have h23:=free23 _ (chart.permitted q held per 22)
 have h46:=free46 _ (chart.permitted q held per 45)
 have h69:=free69 _ (chart.permitted q held per 68)
 have bound:=algebraicPriced _ _ _ h23 h46 h69
 rw [credited23 _ h23,credited46 _ h46,credited69 _ h69] at bound
 unfold original23 original46 original69 at bound
 have pay:=namedOwnersAndOneBank chart q freeChairs ({22,45,68}:Finset Cell) 23 (by decide) (by decide) held per chairs allBills menus
 have sc:chart.scale=256:=rfl
 rw [bank23 q held,sc,total] at pay
 simp only [Finset.sum_insert (by decide:(22:Cell)∉({45,68}:Finset Cell)),Finset.sum_insert (by decide:(45:Cell)∉({68}:Finset Cell)),Finset.sum_singleton] at pay
 have corr:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree
end
section
namespace FourSmallerOriginalScoreBoundsAcrossEveryPhysicalTwelvePosition
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal
theorem roof4:H4:=by
 intro q A B C f i36 i40 i48 i20 i30 twelve
 let w:=q.trans finProdFinEquiv
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [A];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [B];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [C];decide
 have real:physical w=OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1):=unflatten q
 have heldin:OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.chart.frame.holds w:=by
  intro i hi
  change i∈({11,19,29,35,39,47,59,71,79}:Finset (Fin 81)) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact twelve
  · exact i20
  · exact i30
  · exact i36
  · exact i40
  · exact i48
  · exact ra
  · exact rb
  · exact rc
 have heldout:OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.chart.frame.holds w:=by
  intro i hi
  change i∈({11,19,29,35,39,47,59,71,79}:Finset (Fin 81)) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact twelve
  · exact i20
  · exact i30
  · exact i36
  · exact i40
  · exact i48
  · exact ra
  · exact rb
  · exact rc
 by_cases h:w 69∈({9,63}:Finset (Fin 81))
 · exact real ▸ (OriginalNinePinTwelveFiftyThreeAndSeventyAtNineOrSixtyThree.PaidTwentyThree.compactCorrectBoard w heldin h)
 · exact real ▸ ((OriginalNinePinTwelveFiftyThreeBeyondTwoSeventySeats.PaidTwentyThree.compactCorrectBoard w heldout h).trans (by decide))
end FourSmallerOriginalScoreBoundsAcrossEveryPhysicalTwelvePosition
end

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := FourSmallerOriginalScoreBoundsAcrossEveryPhysicalTwelvePosition.roof4
