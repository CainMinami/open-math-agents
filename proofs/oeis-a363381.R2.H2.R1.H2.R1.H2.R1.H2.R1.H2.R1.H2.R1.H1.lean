import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Basic

namespace ParityChecker1910
open Finset
abbrev Cell := ℤ × ℤ
def mv (s a b:Bool)(z:Cell):Cell :=
  let w:=if s then (z.2,z.1) else z
  (if a then -w.1 else w.1, if b then -w.2 else w.2)
def board (p:ℕ):Finset Cell :=
  ((range p).product (range p)).image (fun z:ℕ×ℕ => ((z.1:ℤ),(z.2:ℤ)))
def copies (S:Finset Cell)(s a b:Bool)(v:Cell):Finset Cell :=
  S.image (fun z=>mv s a b z+v)
def sgn (x:ℤ):ℤ := if x % 2 = 0 then 1 else -1
def chk (z:Cell):ℤ := sgn (z.1 + z.2)
theorem sgn_add(x y:ℤ):sgn (x+y)=sgn x*sgn y:=by
  unfold sgn
  split <;> split <;> split <;> simp_all <;> omega
theorem chk_add(z w:Cell):chk (z+w)=chk z*chk w:=by
  unfold chk
  rw [show (z+w).1+(z+w).2=(z.1+z.2)+(w.1+w.2) by simp;ring,sgn_add]
theorem chk_mv(s a b:Bool)(z:Cell):chk (mv s a b z)=chk z:=by
  cases s <;> cases a <;> cases b <;>
    simp [chk,mv,sgn] <;> split <;> split <;> simp_all <;> omega
theorem mv_injective (s a b:Bool):Function.Injective (mv s a b):=by
  intro x y E
  cases s <;> cases a <;> cases b <;> simpa [mv,Prod.ext_iff,and_comm] using E
theorem mv_add_injective (s a b:Bool)(v:Cell):Function.Injective (fun z=>mv s a b z+v):=
  fun _a' _b' E=>mv_injective s a b (add_right_cancel E)
theorem copy_chk(S:Finset Cell)(s a b:Bool)(v:Cell):
    (∑z∈copies S s a b v,chk z)=(∑z∈S,chk z)*chk v:=by
  unfold copies
  rw [sum_image (fun _ _ _ _ E=>mv_add_injective s a b v E)]
  simp_rw [chk_add,chk_mv,←sum_mul]
theorem range_sgn(p:ℕ):(∑i∈range p,sgn (i:ℤ))=if p%2=0 then (0:ℤ) else 1:=by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,ih]
    unfold sgn
    split <;> split <;> split <;> simp_all <;> omega
theorem board_chk(p:ℕ)(odd:p%2=1):(∑z∈board p,chk z)=1:=by
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E)))]
  rw [product_eq_sprod,sum_product]
  simp only [chk,sgn_add,←mul_sum,←sum_mul,range_sgn,odd,one_ne_zero,if_false,one_mul]
theorem partition_sum {R:Type*}[AddCommMonoid R]{p:ℕ}
    (T:Fin p→Finset Cell)
    (F:∀i,T i⊆board p)(D:∀i j,i≠j→Disjoint (T i) (T j))
    (C:∀z∈board p,∃ i,z∈T i)(f:Cell→R):
    (∑z∈board p,f z)=∑i:Fin p,∑z∈T i,f z:=by
  have E:board p = univ.biUnion T:=by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩:=C z hz
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    · intro hz
      obtain ⟨i,_,hi⟩:=mem_biUnion.mp hz
      exact F i hi
  rw [E,sum_biUnion]
  exact fun i _ j _ ne=>D i j ne
/-- Checkerboard imbalance of any tile of an odd square is an integer unit. -/
theorem whole_checkerboard(p:ℕ)(odd:p%2=1)(S:Finset Cell)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):
    (∑z∈S,chk z)=1 ∨ (∑z∈S,chk z)= -1 :=by
  have H:=partition_sum (fun i=>copies S (s i) (a i) (b i) (v i)) F D C chk
  simp_rw [board_chk p odd,copy_chk,←mul_sum] at H
  exact Int.eq_one_or_neg_one_of_mul_eq_one H.symm
end ParityChecker1910

namespace TorusChecker1912
open Finset ParityChecker1910
noncomputable def bichar {K:Type*}[Field K](x y:K)(z:Cell):K:=x^z.1*y^z.2
theorem bichar_add {K:Type*}[Field K](x y:K)(X:x≠0)(Y:y≠0)(z w:Cell):
    bichar x y (z+w)=bichar x y z*bichar x y w:=by
  simp only [bichar,Prod.fst_add,Prod.snd_add,zpow_add₀ X,zpow_add₀ Y]
  ring
theorem board_bichar {K:Type*}[Field K](p:ℕ)(x y:K):
    (∑z∈board p,bichar x y z)=(∑i∈range p,x^i)*(∑i∈range p,y^i):=by
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E))),product_eq_sprod,sum_product]
  simp only [bichar,zpow_natCast]
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
/-- Complete D4 orbit cannot vanish on a two-dimensional torus character with nonzero board character. -/
theorem whole_torus_excludes {K:Type*}[Field K]
    (p:ℕ)(x y:K)(X:x≠0)(Y:y≠0)
    (geomX:(∑i∈range p,x^i)≠0)(geomY:(∑i∈range p,y^i)≠0)
    (S:Finset Cell)(roots:∀s a b:Bool,(∑z∈S,bichar x y (mv s a b z))=0)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):False:=by
  have E(i:Fin p):(∑z∈copies S (s i) (a i) (b i) (v i),bichar x y z)=0:=by
    unfold copies
    rw [sum_image (fun _ _ _ _ H=>mv_add_injective (s i) (a i) (b i) (v i) H)]
    simp_rw [bichar_add x y X Y,←sum_mul,roots,zero_mul]
  have H:=partition_sum (fun i=>copies S (s i) (a i) (b i) (v i)) F D C (bichar x y)
  simp_rw [board_bichar p x y,E,sum_const,nsmul_zero] at H
  exact mul_ne_zero geomX geomY H
end TorusChecker1912

namespace ParityCheckerExact1911
open Finset ParityChecker1910 TorusChecker1912
abbrev OMotion:=OMA.S_oeis_a363381.Motion
/-- Exact official OMA statement bridge for every odd board. -/
theorem exact_OMA_checkerboard(p:ℕ)(odd:p%2=1)(P:Finset Cell)
    (m:Fin p→OMotion)(v:Fin p→Cell)
    (F:∀i,OMA.S_oeis_a363381.copy P (m i) (v i)⊆OMA.S_oeis_a363381.board p)
    (D:∀i j,i≠j→OMA.S_oeis_a363381.copy P (m i) (v i)∩OMA.S_oeis_a363381.copy P (m j) (v j)=∅)
    (C:∀z,z∈OMA.S_oeis_a363381.board p→∃i,z∈OMA.S_oeis_a363381.copy P (m i) (v i)):
    ∀ c:Cell, (∑z∈P.image (fun z=>z-c),chk z)=1 ∨ (∑z∈P.image (fun z=>z-c),chk z)= -1 :=by
  have H:=whole_checkerboard p odd P (fun i=>(m i).swap) (fun i=>(m i).negx) (fun i=>(m i).negy) v F
    (fun i j ne=>disjoint_iff_inter_eq_empty.mpr (D i j ne)) C
  intro c
  rw [sum_image (fun _ _ _ _ E=>add_right_cancel (by simpa only [sub_eq_add_neg] using E))]
  simp_rw [sub_eq_add_neg,chk_add,←sum_mul]
  rcases H with H|H <;> rw [H] <;> unfold chk sgn <;> split <;> simp
/-- Exact whole tiling torus gate on original prototype, arbitrary field. -/
theorem exact_OMA_torus(p:ℕ)(P:Finset Cell)
    (m:Fin p→OMotion)(v:Fin p→Cell)
    (F:∀i,OMA.S_oeis_a363381.copy P (m i) (v i)⊆OMA.S_oeis_a363381.board p)
    (D:∀i j,i≠j→OMA.S_oeis_a363381.copy P (m i) (v i)∩OMA.S_oeis_a363381.copy P (m j) (v j)=∅)
    (C:∀z,z∈OMA.S_oeis_a363381.board p→∃i,z∈OMA.S_oeis_a363381.copy P (m i) (v i))
    (K:Type*)[Field K](x y:K)(X:x≠0)(Y:y≠0)
    (GX:(∑i∈range p,x^i)≠0)(GY:(∑i∈range p,y^i)≠0):
    ∃s a b:Bool,(∑z∈P,bichar x y (mv s a b z))≠0:=by
  by_contra! H
  exact whole_torus_excludes p x y X Y GX GY P H
    (fun i=>(m i).swap) (fun i=>(m i).negx) (fun i=>(m i).negy) v F
    (fun i j ne=>disjoint_iff_inter_eq_empty.mpr (D i j ne)) C
end ParityCheckerExact1911

open Finset ParityChecker1910 TorusChecker1912 ParityCheckerExact1911
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem OMA.solution : OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hp2 P m v F D C
  have odd:p%2=1:=hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨?_,?_⟩
  · have H:=exact_OMA_checkerboard p odd P m v F D C 0
    simpa [chk,sgn] using H
  · intro K _ x y X Y GX GY
    simpa [bichar,mv,OMA.S_oeis_a363381.Motion.move] using exact_OMA_torus p P m v F D C K x y X Y GX GY
