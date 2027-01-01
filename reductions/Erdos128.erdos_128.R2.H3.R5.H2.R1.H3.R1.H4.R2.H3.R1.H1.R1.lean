import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1
import Mathlib
/-
Exact proper-support deletion reduction for both fourteen-site spectral
profiles. Every one of the 28 single-site deletions has an explicit
edgewise verified map to one of six small triangle-free templates.
25 of the deletions map into just four already conventionally resolved
hosts: the 15-site paired cube, H9, H10 and Ht5. No blanket all-twelve-site
assumption is needed. The remaining three deletions of the 3-colorable
fourteen-site graph map into d39 (twice) or d313, two distinct thirteen-site
matrices. Those two classes have independently replayed conventional
certificate charts (6197 and 1582 leaves respectively); they remain
explicit proof obligations here. Every target is padded by isolated
zero-degree sites to 15 labels, real capacities unrestricted. The actual
weighted transfer checks only nonzero source capacities, so a deleted
zero site is ignored mathematically even if its label is arbitrary.
Credit Javier Núñez Gallego-Albertos for the spectral class, @damred for
prior conventional certificates and the independently checked 28 maps,
and prior merged formal target contributors @planet-poler-egion and
@huurou. No imported pending proof, no full spectral or #128 claim.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1
namespace H14Moment
open Finset
private abbrev Mat(n:ℕ):=Fin n→ Fin n→ℤ
private abbrev Wt(n:ℕ):=Fin n→ℝ
variable {n:ℕ}
private abbrev totalW(w:Wt n):ℝ:=∑i,w i
private def qval(A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
end H14Moment
namespace ErdosPhysicalShrink25
open H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2
end ErdosPhysicalShrink25
/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/
namespace ErdosWeightedHom
open Finset H14Moment
private abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
private def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
private def push(f:Fin n→ Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
theorem total(f:Fin n→ Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
theorem positive(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
theorem gather(f:Fin n→ Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
theorem times(f:Fin n→ Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=> w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
theorem qpull(f:Fin n→ Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=> B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
theorem transfer(A:Mat n)(B:Mat m)(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→ w j≠0→ A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=> if u j=0 then 0 else y j/u j
 have b(j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=> w i*r (f i)
 have xc(i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
 have grouped:push f x=y:=by
   funext j;change push f (fun i=> w i*r (f i)) j=y j;rw[times]
   change u j*r j=y j
   by_cases z:u j=0
   · have yz:y j=0:=le_antisymm ((cap j).2.trans_eq z) (cap j).1
     simp[z,yz]
   · simp only[r,if_neg z];field_simp
 have sq:qval A x≤ qval (fun i j=> B (f i) (f j)) x:=by
  unfold qval;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  by_cases h:w i=0
  · simp[x,h]
  by_cases k:w j=0
  · simp[x,k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast morph i j h k) (xc i).1) (xc j).1
 rw[qpull f B x,grouped]at sq;rw[total]at sz cost
 refine ⟨x,xc,?_,by linarith⟩
 rw[←total f x,grouped,sz]
end ErdosWeightedHom
namespace FourteenProfile41
open Finset H14Moment ErdosWeightedHom
private abbrev Site:=Fin 14
private abbrev W:=Wt 14
private def rows (g:Bool):Array Nat:=if g then #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63] else #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
private def adj(g:Bool)(i j:Site):Bool:=((rows g)[i.val]?.getD 0).testBit j.val
private def mat(g:Bool)(i j:Site):Int:=if adj g i j then 1 else 0
end FourteenProfile41
namespace FourteenProperMaps42
open H14Moment ErdosWeightedHom FourteenProfile41
private abbrev W:=Wt 14
private abbrev Site:=Fin 14
private abbrev Dest:=Fin 15
/- Four actually known all-weight targets suffice for 25 of the 28
single-site deletions; the other three deletions have two explicit
13-site adjacency matrices. Equal and zero fibres are allowed. The
old independent d39/d313 certificate data are retained separately. -/
private def matrices:Array (Array Nat):=#[#[5442, 10881, 3272, 13060, 992, 15376, 16405, 16406, 16409, 16410, 16421, 16422, 16425, 16426, 16320], #[7680, 7424, 6784, 5696, 6528, 5440, 2216, 1108, 562, 269, 171, 87, 63, 0, 0], #[6528, 6432, 1856, 1808, 4296, 1218, 2100, 561, 15, 6284, 6188, 1603, 1555, 0, 0], #[7680, 7424, 6784, 5168, 2632, 2376, 4272, 1348, 674, 277, 139, 55, 79, 0, 0], #[5632, 448, 5280, 4688, 3336, 2820, 3082, 2566, 4146, 169, 85, 4336, 2317, 0, 0], #[5376, 3200, 4864, 2688, 7232, 6720, 432, 4170, 2117, 1068, 531, 314, 181, 0, 0]]
private def which0:Array Nat:=#[2, 2, 2, 2, 0, 0, 0, 0, 0, 4, 4, 1, 1, 5]
private def which1:Array Nat:=#[3, 3, 3, 3, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1]
private def maps0:Array (Array Nat):=#[#[0, 0, 6, 1, 3, 5, 7, 8, 4, 9, 10, 12, 2, 11], #[0, 0, 1, 6, 3, 5, 7, 4, 8, 9, 10, 2, 12, 11], #[4, 0, 0, 1, 2, 5, 7, 8, 6, 9, 10, 11, 3, 12], #[0, 4, 1, 0, 2, 5, 7, 6, 8, 9, 10, 3, 11, 12], #[6, 11, 8, 13, 0, 3, 2, 1, 4, 10, 12, 5, 0, 14], #[2, 4, 2, 4, 12, 0, 6, 5, 3, 0, 0, 8, 10, 6], #[2, 4, 2, 4, 12, 6, 0, 5, 3, 0, 0, 8, 10, 6], #[8, 6, 12, 10, 2, 5, 4, 0, 3, 6, 10, 2, 0, 0], #[6, 8, 10, 12, 2, 5, 4, 3, 0, 6, 10, 0, 2, 0], #[6, 7, 4, 5, 0, 8, 1, 9, 10, 0, 12, 2, 3, 11], #[4, 5, 6, 7, 0, 1, 8, 9, 10, 12, 0, 2, 3, 11], #[0, 2, 1, 4, 6, 8, 9, 7, 11, 3, 5, 0, 10, 12], #[2, 0, 4, 1, 6, 8, 9, 11, 7, 3, 5, 10, 0, 12], #[0, 1, 2, 3, 6, 9, 10, 7, 8, 4, 5, 11, 12, 0]]
private def maps1:Array (Array Nat):=#[#[0, 2, 1, 0, 6, 3, 5, 4, 9, 8, 10, 7, 11, 12], #[2, 0, 0, 1, 6, 3, 4, 5, 8, 9, 10, 7, 11, 12], #[1, 0, 0, 2, 3, 6, 5, 4, 9, 8, 7, 10, 11, 12], #[0, 1, 2, 0, 3, 6, 4, 5, 8, 9, 7, 10, 11, 12], #[0, 1, 3, 5, 0, 7, 2, 4, 8, 9, 6, 11, 12, 10], #[2, 4, 0, 1, 6, 0, 3, 5, 8, 9, 10, 7, 12, 11], #[0, 3, 1, 5, 2, 4, 0, 7, 6, 11, 8, 9, 10, 12], #[2, 0, 4, 1, 3, 5, 6, 0, 10, 7, 8, 9, 11, 12], #[6, 6, 10, 10, 7, 11, 1, 1, 0, 0, 5, 4, 0, 2], #[6, 6, 10, 10, 7, 11, 1, 1, 0, 0, 5, 4, 0, 2], #[6, 10, 6, 10, 3, 3, 8, 12, 5, 4, 0, 2, 0, 2], #[6, 10, 6, 10, 3, 3, 8, 12, 5, 4, 2, 0, 0, 2], #[2, 3, 4, 5, 0, 1, 10, 11, 6, 7, 8, 9, 0, 12], #[2, 4, 3, 5, 10, 11, 0, 1, 8, 9, 6, 7, 12, 0]]
private def matrix(k:Fin 6)(i j:Dest):ℤ:=if ((matrices[k.val]?.getD #[])[i.val]?.getD 0).testBit j.val then 1 else 0
private def kind(g:Bool)(z:Site):Fin 6:=⟨((if g then which1 else which0)[z.val]?.getD 0)%6,Nat.mod_lt _ (by decide)⟩
private def label(g:Bool)(z i:Site):Dest:=⟨((((if g then maps1 else maps0)[z.val]?.getD #[])[i.val]?.getD 0)%15),Nat.mod_lt _ (by decide)⟩
lemma morph:∀g:Bool,∀z i j:Site,i≠z→ j≠z→ mat g i j≤ matrix (kind g z) (label g z i) (label g z j):=by decide +kernel
private def All(k:Fin 6):Prop:=ErdosWeightedHom.All (matrix k)
private def Known1:Prop:=All 0∧All 1
private def Known2:Prop:=All 2∧All 3
private def D39:Prop:=All 4
private def D313:Prop:=All 5
/- Independent literal map verification and proportional occupancy transfer
 cover every proper support of both exact fourteen-site matrices, under
 only the six named weighted target statements. -/
theorem proper(h1:Known1)(h2:Known2)(h3:D39)(h4:D313)(g:Bool)(w:W)(nn:∀i,0≤ w i)(z:Site)(zero:w z=0):ErdosPhysicalShrink25.Sol (mat g) w:=by
 have all(k:Fin 6):All k:=by
  fin_cases k
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2
  · exact h3
  · exact h4
 apply transfer (mat g) (matrix (kind g z)) (label g z) w nn
 · intro i j wi wj;apply morph
   · intro e;exact wi (e.symm ▸ zero)
   · intro e;exact wj (e.symm ▸ zero)
 · exact all (kind g z) (push (label g z) w) (positive _ _ nn)
end FourteenProperMaps42

open Finset H14Moment FourteenProperMaps42

def H1 : Prop := FourteenProperMaps42.Known1
def H2 : Prop := FourteenProperMaps42.Known2
def H3 : Prop := FourteenProperMaps42.D39
def H4 : Prop := FourteenProperMaps42.D313

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1.H1:=by
 intro h1 h2 h3 h4 g w prof hz
 obtain ⟨z,e⟩:=hz
 exact FourteenProperMaps42.proper h1 h2 h3 h4 g w prof.1 z e
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1
