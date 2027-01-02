import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H3
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Vec (n:ℕ):=Fin n→ℤ
private abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
private def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
private def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
private def out (a b:Vec n):Mat n:=fun i j=> a i*b j
private def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=> out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
private def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=> g k i)).sum
private def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=> qval (g k) w).sum:=by
 induction t with
 | nil => simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=> g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=> lval (g k) w).sum:=by
 induction t with
 | nil => simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
theorem capProof (D:ℕ)(d0:0< D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=> pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment

namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Wt (n:ℕ):=Fin n→ℝ
private def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
private def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
private def spike (k:Fin n)(t:ℝ):Wt n:=fun i=> if i=k then t else 0
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=> x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=> y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=> x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=> x i+spike k t i) (fun i=> x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
private def indicator (S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
private def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=> if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
private def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=> if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
private def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=> if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
private def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
private noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=> restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
theorem capsFill (k:Fin n)(S:Finset (Fin n))(notin:k∉S)(w:Wt n)(w0:∀i,0≤ w i)
 (lo:2*lval (indicator S) w≤∑i,w i)(hi:(∑i,w i)≤2*(lval (indicator S) w+w k)):
 (∀i,0≤ fillWeight k S w i ∧ fillWeight k S w i≤ w i) ∧ (∑i,fillWeight k S w i)=(∑i,w i)/2:=by
 constructor
 · intro i;by_cases e:i=k
   · subst i;simp [fillWeight,restrict,spike,notin];constructor <;> linarith
   · by_cases s:i∈S <;> simp [fillWeight,restrict,spike,e,s,w0]
 · simp only[fillWeight,sum_add_distrib,spike,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[←indicatorL];ring
end H14Moment

namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev totalW (w:Wt n):ℝ:=∑i,w i
private def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0< lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
private structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
private def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
private def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=> qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
lemma sumBelow (F:Pivot n→ℝ)(l:List (Pivot n))(t:ℝ)
 (ne:l≠[])(mp:∀p∈l,0< p.m)(hs:∀p∈l,t< F p):
 ((l.map Pivot.m).sum:ℝ)*t < (l.map (fun p=>(p.m:ℝ)*F p)).sum:=by
 induction l with
 | nil => exact False.elim (ne rfl)
 | cons p l ih =>
  have hp:(p.m:ℝ)*t< p.m*F p:=mul_lt_mul_of_pos_left (hs p (by simp)) (by exact_mod_cast mp p (by simp))
  cases l with
  | nil => simpa using hp
  | cons q l =>
    have tail:=ih (by simp) (fun x mem=> mp x (List.mem_cons_of_mem _ mem)) (fun x mem=> hs x (List.mem_cons_of_mem _ mem))
    simp only[List.map_cons,List.sum_cons,Nat.cast_add]at *;nlinarith
theorem leafSound (A:Mat n)(symm:∀i j,A i j=A j i)(loop:∀i,A i i=0)(w:Wt n)(hw:∀i,0≤ w i)
 (l:List (Pivot n))(P:Mat n)(ok:∀p∈l,feasible w p)(Ppos:0≤ qval P w)(ne:l≠[])(mp:∀p∈l,0< p.m)
 (lim:∀i j,25*folded A l P i j ≤ (2*((l.map Pivot.m).sum:ℤ))*normMat n i j):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2:=by
 have cert:=valMono (fun i j=>25*folded A l P i j) (fun i j=>(2*((l.map Pivot.m).sum:ℤ))*normMat n i j) w lim hw
 rw[valScale,valScale,valNorm]at cert;unfold folded at cert;rw[valAdd,pivSum]at cert
 by_contra! h
 have bad (p)(mem:p∈l): (totalW w)^2/25*2< qval (cand A p.k p.s) w:=by
   obtain ⟨ni,lo,hi⟩:=ok p mem
   obtain ⟨caps,sz⟩:=capsFill p.k p.s ni w hw lo hi
   have u:=h _ caps sz
   rw[costFill A symm _ (loop _)];linarith
 have u:=sumBelow (fun p=> qval (cand A p.k p.s) w) l ((totalW w)^2/25*2) ne mp bad
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at cert
 nlinarith only [cert,u,Ppos]
end H14Moment

namespace H14Packet
open Finset H14Moment
private abbrev Desc:=ℤ×ℕ×ℤ×ℕ
private abbrev Rows:=Array Desc
private def bits(m:ℕ)(i:Fin 14):ℤ:=if m.testBit i.val then 1 else 0
private def sites(m:ℕ):Finset (Fin 14):=univ.filter fun i=> m.testBit i.val
private def vec(d:Desc):Vec 14:=fun i=> d.1*bits d.2.1 i+d.2.2.1*bits d.2.2.2 i
private def flip(d:Desc):Desc:=(-d.1,d.2.1,-d.2.2.1,d.2.2.2)
private def row(L:Rows)(k:ℕ):Vec 14:=vec (L[k]?.getD (0,0,0,0))
private def Zone(L:Rows)(w:Wt 14):Prop:=∀d∈L,0≤ lval (vec d) w
theorem rowPos {L:Rows}{w:Wt 14}(h:Zone L w)(k:ℕ):0≤ lval (row L k) w:=by
 cases a:L[k]? with
 | none=> simp [row,a,lval,vec]
 | some d=> simpa [row,a] using h d (Array.mem_of_getElem? a)
theorem flipVal(d:Desc)(w:Wt 14):lval (vec (flip d)) w= -lval (vec d) w:=by
 unfold lval;rw[←sum_neg_distrib];apply sum_congr rfl;intro i _
 simp only[vec,flip,Int.cast_add,Int.cast_mul,Int.cast_neg];ring
theorem zonePush {L:Rows}{w:Wt 14}(h:Zone L w)(d:Desc)(ok:0≤ lval (vec d) w):Zone (L.push d) w:=by
 intro e he;rcases Array.mem_push.mp he with h'|rfl
 · exact h e h'
 · exact ok
private def graph :Mat 14:=fun i j=> if i.val=j.val then 0 else
 let v:=max i.val j.val; if Nat.testBit 468884201944595128743211008 (v*(v-1)/2+min i.val j.val) then 1 else 0
private structure Choice where
 s:ℕ
 k:Fin 14
 m:ℕ
 lo:ℕ
 D:ℕ
 hi:ℕ
 E:ℕ
private def asP(e:Choice):Pivot 14:=⟨sites e.s,e.k,e.m⟩

private abbrev Mult:=ℕ×ℕ×ℕ
private structure Data where
 entries:List Choice
 mult:List Mult
private def combination(L:Rows)(mult:List Mult):Mat 14:=qsum mult (fun t i j=>(2*(t.2.2:ℤ))*sym (row L t.1) (row L t.2.1) i j)
private def capOK(L:Rows)(e:Choice):Prop:=e.k∉(asP e).s ∧ 0< e.m ∧ 0< e.D ∧ 0< e.E ∧
 (∀i,2*((e.D:ℤ)*indicator (asP e).s i+row L e.lo i)≤ e.D) ∧
 (∀i,2*((e.E:ℤ)*indicator (insert e.k (asP e).s)ᶜ i+row L e.hi i)≤ e.E)
private instance (L:Rows)(e:Choice):Decidable (capOK L e):=by unfold capOK;infer_instance
theorem symmetric:∀i j,graph i j=graph j i:=by decide +kernel
theorem noLoops:∀i,graph i i=0:=by decide +kernel
theorem capsBoth (L:Rows)(w:Wt 14)(hw:∀i,0≤ w i)(zone:∀j,0≤ lval (row L j) w)(e:Choice)(h:capOK L e):feasible w (asP e):=by
 obtain ⟨out,_,dl,dh,gl,gh⟩:=h
 have a:=capProof e.D dl (indicator (asP e).s) (row L e.lo) w hw (zone _) gl
 have b:=capProof e.E dh (indicator (insert e.k (asP e).s)ᶜ) (row L e.hi) w hw (zone _) gh
 have poles(i:Fin 14):((indicator (asP e).s i:ℤ):ℝ)*w i+((indicator (insert e.k (asP e).s)ᶜ i:ℤ):ℝ)*w i+(if i=e.k then w i else 0)=w i:=by
   by_cases eq:i=e.k
   · subst i;simp[indicator,out]
   · by_cases inside:i∈(asP e).s <;> simp[indicator,eq,inside]
 have sumPoles:=sum_congr (s₁:=univ) rfl (fun i _=> poles i)
 simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at sumPoles
 change lval (indicator (asP e).s) w+lval (indicator (insert e.k (asP e).s)ᶜ) w+w e.k=totalW w at sumPoles
 exact ⟨out,a,by change totalW w≤2*(lval (indicator (asP e).s) w+w e.k);linarith only[b,sumPoles]⟩

private def Valid(L:Rows)(d:Data):Prop:=
 d.entries.all (fun e=> decide (capOK L e))=true ∧ 0< d.entries.length ∧
 ∀i j,25*folded graph (d.entries.map asP) (combination L d.mult) i j≤
  (2*(((d.entries.map asP).map Pivot.m).sum:ℤ))*normMat 14 i j
private instance (L:Rows)(d:Data):Decidable (Valid L d):=by unfold Valid;infer_instance
private def Conclusion(w:Wt 14):Prop:= ∃x:Wt 14,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval graph x≤(totalW w)^2
theorem dataSound(L:Rows)(d:Data)(v:Valid L d)(w:Wt 14)(hw:∀i,0≤ w i)(zone:Zone L w):Conclusion w:=by
 obtain ⟨capData,ne,concreteMatrix⟩:=v
 have rpos:=rowPos zone
 have good(e:Choice)(mem:e∈d.entries):capOK L e:=of_decide_eq_true ((List.all_eq_true.mp capData) e mem)
 have ok(p:Pivot 14)(mem:p∈d.entries.map asP):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact capsBoth L w hw rpos e (good e he)
 have mp(p:Pivot 14)(mem:p∈d.entries.map asP):0< p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (good e he).2.1
 have pos:0≤ qval (combination L d.mult) w:=by
   unfold combination;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
   rw[valScale,valSym];exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (rpos t.1)) (rpos t.2.1))
 have nn:d.entries.map asP≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok pos nn mp concreteMatrix
private inductive Tree where
 | leaf(d:Data)
 | cut(s:Desc)(left right:Tree)
private def Check(L:Rows):Tree→ Bool
 | .leaf d=> decide (Valid L d)
 | .cut s l r=> Check (L.push s) l && Check (L.push (flip s)) r
theorem treeSound(t:Tree)(L:Rows)(test:Check L t=true)(w:Wt 14)(hw:∀i,0≤ w i)(hz:Zone L w):Conclusion w:=by
 induction t generalizing L with
 | leaf d=> exact dataSound L d (of_decide_eq_true test) w hw hz
 | cut s l r il ir=>
   obtain ⟨pl,pr⟩:=Bool.and_eq_true_iff.mp test
   by_cases h:0≤ lval (vec s) w
   · exact il _ pl (zonePush hz s h)
   · exact ir _ pr (zonePush hz (flip s) (by rw[flipVal];linarith))
end H14Packet

/- An exact packed-coefficient comparison for the sparse-half quadratic matrices.
A bounded signed coefficient occupies a single digit after adding a common positive offset. -/
namespace H14Pack
private def pack (b:ℤ):List ℤ→ℤ
 | []=>0
 | x::xs=> x+b*pack b xs
private def geo (b:ℤ):ℕ→ℤ
 | 0=>0
 | n+1=>1+b*geo b n
private def digitCheck (k:ℤ):ℕ→ℤ→ Bool
 | 0,_=> true
 | n+1,z=> decide (k≤ z%(2*k)) && digitCheck k n (z/(2*k))
theorem shifted (k:ℤ)(l:List ℤ):
 pack (2*k) l+k*geo (2*k) l.length=pack (2*k) (l.map (fun v=> v+k)):=by
 induction l with
 | nil => simp [pack,geo]
 | cons x t ih =>
   simp only[List.length_cons,geo,List.map_cons,pack]
   rw[←ih];ring
theorem sound (k:ℤ)(h:0< k)(l:List ℤ)(bounds:∀x∈l,-k≤ x ∧ x< k)
 (pass:digitCheck k l.length (pack (2*k) l+k*geo (2*k) l.length)=true):
 ∀x∈l,0≤ x:=by
 rw[shifted] at pass
 induction l with
 | nil => simp
 | cons a t ih =>
   have ha:=bounds a (by simp)
   have az:0≤ a+k:=by omega
   have lt:a+k<2*k:=by omega
   have den:2*k≠0:=by omega
   simp only [List.length_cons,List.map_cons,pack,digitCheck,Bool.and_eq_true,decide_eq_true_eq,
     Int.add_mul_emod_self_left,Int.emod_eq_of_lt az lt,Int.add_mul_ediv_left _ _ den,
     Int.ediv_eq_zero_of_lt az lt,zero_add] at pass
   intro x hx;rcases List.mem_cons.mp hx with hx|hx
   · subst x;omega
   · apply ih (fun v hv=> bounds v (by simp[hv])) pass.2 x hx
theorem packAdd (a b:List ℤ)(len:a.length=b.length)(D:ℤ):
 pack D (List.zipWith (·+·) a b)=pack D a+pack D b:=by
 induction a generalizing b with
 | nil => cases b <;> simp_all [pack]
 | cons h t ih =>
  cases b with
  | nil => simp at len
  | cons k v => simp only[List.length_cons,Nat.succ.injEq]at len;simp only[List.zipWith_cons_cons,pack,ih v len];ring
theorem packScale (c D:ℤ)(a:List ℤ):pack D (a.map (fun x=> c*x))=c*pack D a:=by
 induction a with
 | nil => simp [pack]
 | cons h t ih=> simp only[List.map_cons,pack,ih];ring
end H14Pack

namespace H14Packing
open Finset H14Moment
variable {n:ℕ}
private def vecCode (D:ℤ)(v:Vec n):ℤ:=∑i,D^i.val*v i
private def matCode (D:ℤ)(A:Mat n):ℤ:=∑i,∑j,D^(n*i.val+j.val)*A i j
theorem outerCode (D:ℤ)(u v:Vec n):matCode D (out u v)=vecCode (D^n) u*vecCode D v:=by
  unfold matCode vecCode out
  rw[Finset.sum_mul];apply sum_congr rfl;intro i _
  rw[Finset.mul_sum];apply sum_congr rfl;intro j _
  rw[pow_add,pow_mul];ring
theorem matAdd (D:ℤ)(A B:Mat n):matCode D (fun i j=> A i j+B i j)=matCode D A+matCode D B:=by
  simp[matCode,mul_add,sum_add_distrib]
theorem matScale (D c:ℤ)(A:Mat n):matCode D (fun i j=> c*A i j)=c*matCode D A:=by
  unfold matCode;simp only[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem symCode (D:ℤ)(u v:Vec n):matCode D (sym u v)=vecCode (D^n) u*vecCode D v+vecCode (D^n) v*vecCode D u:=by
  have eq:sym u v=fun i j=> out u v i j+out v u i j:=by funext i j;simp [sym,out,mul_comm]
  rw[eq,matAdd,outerCode,outerCode]
theorem sumCode {K:Type}(D:ℤ)(l:List K)(g:K→ Mat n):
    matCode D (qsum l g)=(l.map fun k=> matCode D (g k)).sum:=by
  induction l with
  | nil=> simp [qsum,matCode]
  | cons k t ih=>
    have h:qsum (k::t) g=fun i j=> g k i j+qsum t g i j:=by rfl
    rw[h,matAdd,ih];rfl
end H14Packing

namespace H14Packing
open Finset H14Moment H14Pack
theorem packAppend (D:ℤ)(l r:List ℤ):pack D (l++r)=pack D l+D^l.length*pack D r:=by
 induction l with
 | nil=> simp [pack]
 | cons x t ih=> simp only[List.cons_append,pack,List.length_cons,pow_succ,ih];ring
theorem packFn {n:ℕ}(D:ℤ)(v:Vec n):pack D (List.ofFn v)=vecCode D v:=by
 induction n with
 | zero=> simp [pack,vecCode]
 | succ n ih=>
   rw[List.ofFn_succ,pack,ih];unfold vecCode
   rw[Fin.sum_univ_succ];simp only[Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_sum]
   congr 1;apply sum_congr rfl;intro i _;ring
theorem packRows {m n:ℕ}(D:ℤ)(v:Fin m→ Fin n→ℤ):
 pack D (List.ofFn (fun i=> List.ofFn (v i))).flatten=vecCode (D^n) (fun i=> vecCode D (v i)):=by
 induction m with
 | zero=> simp [pack,vecCode]
 | succ m ih=>
   rw[List.ofFn_succ,List.flatten_cons,packAppend,packFn,List.length_ofFn,ih]
   unfold vecCode;rw[Fin.sum_univ_succ];simp only[Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_sum]
   congr 1;apply sum_congr rfl;intro i _;ring
theorem packMatrix {n:ℕ}(D:ℤ)(A:Mat n):
 pack D (List.ofFn (fun i=> List.ofFn (A i))).flatten=matCode D A:=by
 rw[packRows];unfold vecCode matCode;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;rw[pow_add,pow_mul];ring
theorem matrixSound {n:ℕ}(K:ℤ)(kp:0< K)(A:Mat n)(bnd:∀i j,-K≤ A i j ∧ A i j< K)
 (pass:digitCheck K (n*n) (matCode (2*K) A+K*geo (2*K) (n*n))=true):∀i j,0≤ A i j:=by
 let L:List ℤ:=(List.ofFn (fun i=> List.ofFn (A i))).flatten
 have mem(i j:Fin n):A i j∈L:=by
   exact List.mem_flatten.mpr ⟨List.ofFn (A i),List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
 have inv(z:ℤ)(h:z∈L):∃i j,z=A i j:=by
   obtain ⟨l,hl,hz⟩:=List.mem_flatten.mp h
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hz
   exact ⟨i,j,rfl⟩
 have len:L.length=n*n:=by simp[L,List.length_flatten,Function.comp_def,List.ofFn_const]
 have ok:=sound K kp L (fun z hz=> by obtain ⟨i,j,rfl⟩:=inv z hz;exact bnd i j) (by rwa[len,show pack (2*K) L=matCode (2*K) A by exact packMatrix ..])
 exact fun i j=> ok _ (mem i j)
end H14Packing

namespace H14Fast
open Finset H14Packet H14Moment H14Packing
private def rowsOK(L:Rows):Bool:=L.all fun d=> decide (|d.1|+|d.2.2.1|≤64)
theorem boundRow(L:Rows)(h:rowsOK L=true)(k:ℕ)(i:Fin 14):|row L k i|≤64:=by
 cases a:L[k]? with
 | none=> simp [row,a,vec]
 | some d=>
   have hd:|d.1|+|d.2.2.1|≤64:=of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h d (Array.mem_of_getElem? a))
   change |vec (L[k]?.getD _) i|≤64
   rw[a];simp only[Option.getD_some,vec]
   calc
    _ ≤ |d.1 * bits d.2.1 i|+|d.2.2.1 * bits d.2.2.2 i|:=abs_add_le .. 
    _ ≤ |d.1|+|d.2.2.1|:=by
      unfold bits;split <;> split <;> simp
      positivity
    _ ≤ _:=hd
theorem boundSym(L:Rows)(h:rowsOK L=true)(u v:ℕ)(i j:Fin 14):|sym (row L u) (row L v) i j|≤8192:=by
 have b (x y:ℕ)(i j:Fin 14):|row L x i * row L y j|≤4096:=by
   rw[abs_mul]
   exact (mul_le_mul (boundRow L h x i) (boundRow L h y j) (abs_nonneg _) (by norm_num : (0:ℤ)≤64))
 unfold sym
 exact le_trans (abs_add_le ..) (add_le_add (b u v i j) (b u v j i))
theorem graph01:∀i j,graph i j=0 ∨ graph i j=1:=by decide +kernel
theorem boundCand(p:Pivot 14)(i j:Fin 14):|cand graph p.k p.s i j|≤8:=by
 by_cases bi:i∈p.s <;> by_cases bj:j∈p.s <;>
 rcases graph01 i j with gij|gij <;> rcases graph01 p.k i with gki|gki <;> rcases graph01 p.k j with gkj|gkj <;>
 simp only[cand,masked,sym,indicator,nbrMask,bi,bj,gij,gki,gkj,if_true,if_false,and_true,and_false] <;> norm_num
theorem sumBound {X:Type}(l:List X)(w:X→ℕ)(g:X→ℤ)(c:ℤ)(hh:∀z∈l,|g z|≤ c*(w z:ℤ)):
 |(l.map g).sum|≤ c*((l.map w).sum:ℤ):=by
 induction l with
 | nil=> simp
 | cons z l ih=>
   have a:=hh z (List.mem_cons_self ..)
   have b:=ih fun x hx=> hh x (List.mem_cons_of_mem _ hx)
   simp only[List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
   exact le_trans (abs_add_le ..) (add_le_add a b)
private def mass(d:Data):ℕ:=((d.entries.map asP).map Pivot.m).sum
private def num(d:Data):ℕ:=(d.mult.map fun t=> t.2.2).sum
private def residual(L:Rows)(d:Data):Mat 14:=fun i j=>2*(mass d:ℤ)*normMat 14 i j+(-25)*folded graph (d.entries.map asP) (combination L d.mult) i j
private def rad(d:Data):ℤ:=1+202*(mass d:ℤ)+409600*(num d:ℤ)
theorem radPos(d:Data):0< rad d:=by unfold rad;positivity
theorem residualBound(L:Rows)(d:Data)(h:rowsOK L=true)(i j:Fin 14):
 -rad d≤ residual L d i j ∧ residual L d i j< rad d:=by
 have ci(p:Pivot 14)(_ : p∈d.entries.map asP):|(p.m:ℤ)*cand graph p.k p.s i j|≤8*(p.m:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤(p.m:ℤ)),mul_comm 8]
   exact mul_le_mul_of_nonneg_left (boundCand p i j) (by positivity)
 have si(t:Mult)(_ : t∈d.mult):|(2*(t.2.2:ℤ))*sym (row L t.1) (row L t.2.1) i j|≤16384*(t.2.2:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤2*(t.2.2:ℤ))]
   calc
    _ ≤ (2*(t.2.2:ℤ))*8192:=mul_le_mul_of_nonneg_left (boundSym L h ..) (by positivity)
    _ = _:=by ring
 have cb:=sumBound (d.entries.map asP) Pivot.m _ 8 ci
 have sb:=sumBound d.mult (fun t=> t.2.2) _ 16384 si
 have fb:|folded graph (d.entries.map asP) (combination L d.mult) i j|≤8*(mass d:ℤ)+16384*(num d:ℤ):=le_trans (abs_add_le ..) (add_le_add cb sb)
 obtain ⟨fl,fu⟩:=abs_le.mp fb
 unfold residual normMat rad
 constructor <;> omega
end H14Fast

namespace H14Fast
open Finset H14Packet H14Moment H14Packing H14Pack
private def cross(D:ℤ)(u v:Vec 14):ℤ:=vecCode (D^14) u*vecCode D v+vecCode (D^14) v*vecCode D u
private def candCode(D:ℤ)(p:Pivot 14):ℤ:=2*matCode D (masked graph p.s)+cross D (fun _=>1) (nbrMask graph p.k p.s)+(-2)*cross D (indicator p.s) (nbrMask graph p.k p.s)
theorem candEq(D:ℤ)(p:Pivot 14):matCode D (cand graph p.k p.s)=candCode D p:=by
 unfold cand candCode;rw[matAdd,matAdd,matScale,matScale,symCode,symCode];rfl
private def pivotCode(D:ℤ)(d:Data):ℤ:=((d.entries.map asP).map fun p=>(p.m:ℤ)*candCode D p).sum
private def multiplierCode(D:ℤ)(L:Rows)(d:Data):ℤ:=(d.mult.map fun t=>(2*(t.2.2:ℤ))*cross D (row L t.1) (row L t.2.1)).sum
theorem foldedEq(D:ℤ)(L:Rows)(d:Data):matCode D (folded graph (d.entries.map asP) (combination L d.mult))=pivotCode D d+multiplierCode D L d:=by
 unfold folded combination pivotCode multiplierCode
 rw[matAdd,sumCode,sumCode]
 congr 1
 · congr 1;apply List.map_congr_left;intro p _;rw[matScale,candEq]
 · congr 1;apply List.map_congr_left;intro t _;rw[matScale,symCode];rfl
theorem normCode(D:ℤ):matCode D (normMat 14)=vecCode (D^14) (fun _ : Fin 14=>1)*vecCode D (fun _ : Fin 14=>1):=by
 have eq:normMat 14=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,outerCode]
private def residualCode(D:ℤ)(L:Rows)(d:Data):ℤ:=2*(mass d:ℤ)*(vecCode (D^14) (fun _:Fin 14=>1)*vecCode D (fun _:Fin 14=>1))+(-25)*(pivotCode D d+multiplierCode D L d)
theorem residualEq(D:ℤ)(L:Rows)(d:Data):matCode D (residual L d)=residualCode D L d:=by
 unfold residualCode residual
 rw[matAdd,matScale,matScale,normCode,foldedEq]
private def cheap(L:Rows)(d:Data):Bool:=
 let K:=rad d;let D:=2*K
 digitCheck K 196 (residualCode D L d+K*geo D 196)
theorem cheapSound(L:Rows)(d:Data)(r:rowsOK L=true)(v:cheap L d=true):
 ∀i j,25*folded graph (d.entries.map asP) (combination L d.mult) i j≤
  (2*(((d.entries.map asP).map Pivot.m).sum:ℤ))*normMat 14 i j:=by
 have hr:∀i j,0≤ residual L d i j:=matrixSound (rad d) (radPos d) _ (residualBound L d r) (by rwa[residualEq])
 intro i j
 have b:=hr i j
 unfold residual at b
 change 25*folded graph (d.entries.map asP) (combination L d.mult) i j≤(2*(mass d:ℤ))*normMat 14 i j
 linarith
private def packedValid(L:Rows)(d:Data):Bool:=
 rowsOK L && d.entries.all (fun e=> decide (capOK L e)) && decide (0< d.entries.length) && cheap L d
theorem unpack(L:Rows)(d:Data)(h:packedValid L d=true):Valid L d:=by
 simp only[packedValid,Bool.and_eq_true,decide_eq_true_eq] at h
 exact ⟨h.1.1.2,h.1.2,cheapSound L d h.1.1.1 h.2⟩
private def packedCheck(L:Rows):Tree→ Bool
 | .leaf d=> packedValid L d
 | .cut s l r=> packedCheck (L.push s) l && packedCheck (L.push (flip s)) r
theorem packedImp(t:Tree)(L:Rows)(pass:packedCheck L t=true):Check L t=true:=by
 induction t generalizing L with
 | leaf d=> exact decide_eq_true (unpack _ _ pass)
 | cut s l r il ir=>
   obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp pass
   exact Bool.and_eq_true_iff.mpr ⟨il _ u,ir _ v⟩
end H14Fast

namespace H14Bits
open Finset H14Moment H14Packet H14Packing H14Pack H14Fast
private def word(D:ℤ):ℕ→ℕ→ℤ
 | 0,_=>0
 | n+1,s=>(if s.testBit 0 then 1 else 0)+D*word D n (s/2)
private def indicatorMask(m:ℕ){n:ℕ}(i:Fin n):ℤ:=if m.testBit i.val then 1 else 0
theorem wordEq(D:ℤ)(n s:ℕ):vecCode D (indicatorMask (n:=n) s)=word D n s:=by
 induction n generalizing s with
 | zero=> simp[word,vecCode]
 | succ n ih=>
   rw[word,←ih]
   unfold vecCode;rw[Fin.sum_univ_succ];simp only[Fin.val_zero,pow_zero,one_mul,indicatorMask,Fin.val_succ,Nat.testBit_succ]
   rw[mul_sum];congr 1;apply sum_congr rfl;intro i _;rw[pow_succ];ring
theorem addCode{n:ℕ}(D:ℤ)(a b:Vec n):vecCode D (fun i=> a i+b i)=vecCode D a+vecCode D b:=by simp[vecCode,mul_add,sum_add_distrib]
theorem scaleCode{n:ℕ}(D t:ℤ)(a:Vec n):vecCode D (fun i=> t*a i)=t*vecCode D a:=by
 unfold vecCode;rw[mul_sum];apply sum_congr rfl;intro i _;ring
private def descCode(D:ℤ)(d:Desc):ℤ:=d.1*word D 14 d.2.1+d.2.2.1*word D 14 d.2.2.2
theorem descEq(D:ℤ)(d:Desc):vecCode D (vec d)=descCode D d:=by
 unfold vec descCode;rw[addCode,scaleCode,scaleCode,←wordEq,←wordEq];rfl
private abbrev Pair:=ℤ×ℤ
private def rowPair(D:ℤ)(d:Desc):Pair:=(descCode (D^14) d,descCode D d)
private def bank(D:ℤ)(L:Rows):Array Pair:=L.map (rowPair D)
private def bi(d e:Pair):ℤ:=d.1*e.2+e.1*d.2
private def cell(T:Array Pair)(k:ℕ):Pair:=T[k]?.getD (0,0)
theorem cellEq(D:ℤ)(L:Rows)(k:ℕ):cell (bank D L) k=(vecCode (D^14) (row L k),vecCode D (row L k)):=by
 cases a:L[k]? with
 | none=> simp [cell,bank,Array.getElem?_map,a,row,vecCode,vec]
 | some d=> simp [cell,bank,Array.getElem?_map,a,row,rowPair,descEq]
private def cheapProducts(D:ℤ)(L:Rows)(d:Data):ℤ:=
 let T:=bank D L
 (d.mult.map fun t=>(2*(t.2.2:ℤ))*bi (cell T t.1) (cell T t.2.1)).sum
theorem productsEq(D:ℤ)(L:Rows)(d:Data):multiplierCode D L d=cheapProducts D L d:=by
 unfold multiplierCode cheapProducts
 congr 1;apply List.map_congr_left;intro t _;rw[cellEq,cellEq];rfl
private def maskPair(D:ℤ)(s:ℕ):Pair:=(word (D^14) 14 s,word D 14 s)
private def rowMask(k:Fin 14):ℕ:=(#[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]:Array ℕ)[k.val]?.getD 0
theorem adjBits:∀i j,graph i j=bits (rowMask i) j:=by decide +kernel
theorem indExact(s:ℕ):indicator (sites s)=bits s:=by funext i;simp [indicator,sites,bits]
theorem nbrExact(s:ℕ)(i:Fin 14):nbrMask graph i (sites s)=bits (s &&& rowMask i):=by
 funext j;unfold nbrMask;rw[adjBits];simp only[sites,mem_filter,mem_univ,true_and,bits,Nat.testBit_and]
 cases s.testBit j.val <;> simp
theorem maskRows(D:ℤ)(s:ℕ):matCode D (masked graph (sites s))=vecCode (D^14) (fun i=> if s.testBit i.val then word D 14 (s &&& rowMask i) else 0):=by
 rw[←packMatrix,packRows]
 apply congrArg;funext i
 by_cases bi:s.testBit i.val=true
 · have inc:i∈sites s:=by simp[sites,bi]
   have eq:masked graph (sites s) i=nbrMask graph i (sites s):=by funext j;simp [masked,inc,nbrMask]
   rw[eq,nbrExact,if_pos bi];exact wordEq D 14 _
 · have exc:i∉sites s:=by simp[sites,bi]
   have eq:masked graph (sites s) i=fun _=>0:=by funext j;simp [masked,exc]
   rw[eq,if_neg bi];simp[vecCode]
private def edgeCode(D:ℤ)(s:ℕ):ℤ:=vecCode (D^14) (fun i=> if s.testBit i.val then word D 14 (s &&& rowMask i) else 0)
private def fastPivot(D:ℤ)(e:Choice):ℤ:=
 let N:=maskPair D (e.s &&& rowMask e.k)
 2*edgeCode D e.s+bi (maskPair D 16383) N+(-2)*bi (maskPair D e.s) N
theorem bitFull:bits 16383=fun _=>1:=by funext i;decide +revert
theorem pivotEq(D:ℤ)(e:Choice):candCode D (asP e)=fastPivot D e:=by
 unfold candCode fastPivot
 change 2*matCode D (masked graph (sites e.s))+cross D (fun _=>1) (nbrMask graph e.k (sites e.s))+(-2)*cross D (indicator (sites e.s)) (nbrMask graph e.k (sites e.s))=_
 rw[maskRows,nbrExact,indExact,←bitFull];unfold cross bi maskPair
 simp only[show ∀(D:ℤ)(s:ℕ),vecCode D (bits s)=word D 14 s by intro D s;exact wordEq D 14 s]
 rfl
private def betterPivot(D:ℤ)(d:Data):ℤ:=(d.entries.map fun e=>(e.m:ℤ)*fastPivot D e).sum
theorem betterEq(D:ℤ)(d:Data):pivotCode D d=betterPivot D d:=by
 unfold pivotCode betterPivot
 rw[List.map_map];congr 1;apply List.map_congr_left;intro e _
 change (e.m:ℤ)*candCode D (asP e)=_
 rw[pivotEq]
private def betterResidual(D:ℤ)(L:Rows)(d:Data):ℤ:=2*(mass d:ℤ)*(maskPair D 16383).1*(maskPair D 16383).2+(-25)*(betterPivot D d+cheapProducts D L d)
theorem betterResEq(D:ℤ)(L:Rows)(d:Data):residualCode D L d=betterResidual D L d:=by
 unfold residualCode betterResidual;rw[betterEq,productsEq,←bitFull]
 unfold maskPair;rw[←wordEq,←wordEq];change _=2*(mass d:ℤ)*vecCode (D^14) (bits 16383)*vecCode D (bits 16383)+_;ring
end H14Bits

namespace H14Signs
open H14Pack
private def marker(s:ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>2^s+2^(s+1)*marker s n
theorem bitlt(s:ℕ):(2:ℕ)^s<2^(s+1):=by
 rw[pow_succ]
 have p:0<(2:ℕ)^s:=by positivity
 omega
theorem low(s n:ℕ):marker s (n+1)%2^(s+1)=2^s:=by rw[marker,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bitlt s)]
theorem high(s n:ℕ):marker s (n+1)/2^(s+1)=marker s n:=by
 rw[marker,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (bitlt s),Nat.zero_add]
theorem natSound(s n z:ℕ)(pass:(z &&& marker s n)=marker s n):digitCheck (((2:ℕ)^s:ℕ):ℤ) n (z:ℤ)=true:=by
 induction n generalizing z with
 | zero=> rfl
 | succ n ih=>
   have a:=congrArg (fun x:ℕ=> x%2^(s+1)) pass
   change (z &&& marker s (n+1))%2^(s+1)=marker s (n+1)%2^(s+1)at a
   rw[Nat.and_mod_two_pow,low]at a
   have b:=congrArg (fun x:ℕ=> x/2^(s+1)) pass
   change (z &&& marker s (n+1))/2^(s+1)=marker s (n+1)/2^(s+1)at b
   rw[Nat.and_div_two_pow,high]at b
   have k:2^s≤ z%2^(s+1):=by rw[←a];exact Nat.and_le_left
   have q:2*(((2:ℕ)^s:ℕ):ℤ)=((2^(s+1):ℕ):ℤ):=by push_cast;ring
   simp only[digitCheck,Bool.and_eq_true,decide_eq_true_eq,q]
   exact ⟨by exact_mod_cast k,by exact_mod_cast ih (z/2^(s+1)) b⟩
private def test(s n:ℕ)(z:ℤ):Bool:=decide (0≤ z ∧ (z.toNat &&& marker s n)=marker s n)
theorem sound(s n:ℕ)(z:ℤ)(h:test s n z=true):digitCheck (((2:ℕ)^s:ℕ):ℤ) n z=true:=by
 obtain ⟨hz,chk⟩:=of_decide_eq_true h
 have res:=natSound s n z.toNat chk
 rwa[Int.toNat_of_nonneg hz]at res
end H14Signs

namespace H14Detailed
open Finset H14Moment H14Packet
private abbrev Term:=ℕ×ℕ
private structure Cap where
 D:ℕ
 v:List Term
private structure Choice where
 s:ℕ
 k:Fin 14
 m:ℕ
 lo:Cap
 hi:Cap
private def pivot(e:Choice):Pivot 14:=⟨sites e.s,e.k,e.m⟩
private def dualVec(R:ℕ→ Vec 14)(v:List Term):Vec 14:=lsum v fun t i=>(t.2:ℤ)*R t.1 i
theorem lscale (a:ℤ)(v:Vec 14)(w:Wt 14):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by
 simp[lval,mul_sum,mul_assoc]
theorem dualNonneg(R:ℕ→ Vec 14)(v:List Term)(w:Wt 14)(h:∀j,0≤ lval (R j) w):0≤ lval (dualVec R v) w:=by
 unfold dualVec;rw[lsumEval];apply List.sum_nonneg;intro a ha
 obtain ⟨t,_,rfl⟩:=List.mem_map.mp ha;rw[lscale];exact mul_nonneg (by positivity) (h t.1)
private def capOK(R:ℕ→ Vec 14)(S:Finset (Fin 14))(e:Cap):Prop:=0< e.D ∧ ∀i,2*((e.D:ℤ)*indicator S i+dualVec R e.v i)≤ e.D
instance(R:ℕ→ Vec 14)(S:Finset (Fin 14))(e:Cap):Decidable (capOK R S e):=by unfold capOK;infer_instance
private def feasibleOK(R:ℕ→ Vec 14)(e:Choice):Prop:=e.k∉(pivot e).s ∧ 0< e.m ∧ capOK R (pivot e).s e.lo ∧ capOK R (insert e.k (pivot e).s)ᶜ e.hi
instance(R:ℕ→ Vec 14)(e:Choice):Decidable (feasibleOK R e):=by unfold feasibleOK;infer_instance
theorem ofCap(R:ℕ→ Vec 14)(S:Finset (Fin 14))(c:Cap)(w:Wt 14)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:capOK R S c):
 2*lval (indicator S) w≤ totalW w:=capProof c.D hc.1 _ _ w hw (dualNonneg R c.v w h) hc.2
theorem ofFeasible(R:ℕ→ Vec 14)(e:Choice)(w:Wt 14)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:feasibleOK R e):feasible w (pivot e):=by
 obtain ⟨out,_,lo,hi⟩:=hc
 have a:=ofCap R _ e.lo w hw h lo
 have b:=ofCap R _ e.hi w hw h hi
 have poles(i:Fin 14):((indicator (pivot e).s i:ℤ):ℝ)*w i+((indicator (insert e.k (pivot e).s)ᶜ i:ℤ):ℝ)*w i+(if i=e.k then w i else 0)=w i:=by
   by_cases eq:i=e.k
   · subst i;simp[indicator,out]
   · by_cases inside:i∈(pivot e).s <;> simp[indicator,eq,inside]
 have sumPoles:=sum_congr (s₁:=univ) rfl (fun i _=> poles i)
 simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at sumPoles
 change lval (indicator (pivot e).s) w+lval (indicator (insert e.k (pivot e).s)ᶜ) w+w e.k=totalW w at sumPoles
 exact ⟨out,a,by change totalW w≤2*(lval (indicator (pivot e).s) w+w e.k);linarith only[b,sumPoles]⟩
private def role(s:ℕ)(i:Fin 14):ℕ:=(s/5^i.val)%5
private def defect(s:ℕ):Mat 14:=fun i j=> if (role s i+1)%5=role s j ∨ (role s j+1)%5=role s i then 0 else graph i j
private def pen(s:ℕ):Mat 14:=fun i j=>40000*defect s i j+(-2)*normMat 14 i j
private def sepVec(s:Array ℤ):Vec 14:=fun i=> s[i.val]?.getD 0
private inductive Atom where
 | product (i j:ℕ)
 | square (s:Array ℤ)
 | five (roles:ℕ)
private def source(R:ℕ→ Vec 14):Atom→ Mat 14
 | .product i j=> sym (R i) (R j)
 | .square s=> sym (sepVec s) (sepVec s)
 | .five s=> pen s
private def Far(w:Wt 14):Prop:=∀s:ℕ,0≤ qval (pen s) w
theorem sourceNonneg(R:ℕ→ Vec 14)(w:Wt 14)(h:∀i,0≤ lval (R i) w)(f:Far w)(a:Atom):0≤ qval (source R a) w:=by
 cases a with
 | product i j=> rw[source,valSym];exact mul_nonneg (mul_nonneg (by norm_num) (h i)) (h j)
 | square s=> rw[source,valSym];nlinarith only[sq_nonneg (lval (sepVec s) w)]
 | five s=> exact f s
private structure Data where
 h:List Choice
 r:List (Atom×ℕ)
private def combo(R:ℕ→ Vec 14)(v:List (Atom×ℕ)):Mat 14:=qsum v fun t i j=>(2*(t.2:ℤ))*source R t.1 i j
private def Valid(R:ℕ→ Vec 14)(d:Data):Prop:=
 d.h.all (fun e=> decide (feasibleOK R e))=true ∧ 0< d.h.length ∧
 ∀i j,25*folded graph (d.h.map pivot) (combo R d.r) i j≤(2*(((d.h.map pivot).map Pivot.m).sum:ℤ))*normMat 14 i j
instance(R:ℕ→ Vec 14)(d:Data):Decidable (Valid R d):=by unfold Valid;infer_instance
theorem normalSound(R:ℕ→ Vec 14)(d:Data)(v:Valid R d)(w:Wt 14)(hw:∀i,0≤ w i)(pos:∀j,0≤ lval (R j) w)(f:Far w):Conclusion w:=by
 obtain ⟨caps,nz,mat⟩:=v
 have allcap(e:Choice)(mem:e∈d.h):feasibleOK R e:=of_decide_eq_true ((List.all_eq_true.mp caps) e mem)
 have ok(p:Pivot 14)(mem:p∈d.h.map pivot):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact ofFeasible R e w hw pos (allcap e he)
 have mp(p:Pivot 14)(mem:p∈d.h.map pivot):0< p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (allcap e he).2.1
 have zp:0≤ qval (combo R d.r) w:=by
   unfold combo;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
   rw[valScale];exact mul_nonneg (by positivity) (sourceNonneg R w pos f t.1)
 have ne:d.h.map pivot≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok zp ne mp mat
private def Strict(L:Rows)(w:Wt 14):Prop:=∀e∈L,0< lval (vec e) w
theorem weaken{L:Rows}{w:Wt 14}(h:Strict L w):Zone L w:=fun e he=>(h e he).le
theorem rowStrict(L:Rows)(w:Wt 14)(h:Strict L w)(k:ℕ)(hk:k< L.size):0< lval (row L k) w:=by
 have e:L[k]?=some L[k]:=getElem?_pos .. 
 simpa only[row,e,Option.getD_some] using h L[k] (Array.mem_of_getElem? e)
private def Void(L:Rows)(v:List Term):Prop:=0< v.length ∧ v.all (fun t=> decide (t.1< L.size ∧ 0< t.2))=true ∧ ∀i,dualVec (row L) v i≤0
instance(L:Rows)(v:List Term):Decidable (Void L v):=by unfold Void;infer_instance
theorem voidSound(L:Rows)(v:List Term)(t:Void L v)(w:Wt 14)(hw:∀i,0≤ w i)(h:Strict L w):False:=by
 obtain ⟨ne,good,neg⟩:=t
 have pos:0< lval (dualVec (row L) v) w:=by
   cases v with
   | nil=> simp at ne
   | cons x v=>
     have g:=of_decide_eq_true ((List.all_eq_true.mp good) x (List.mem_cons_self ..))
     have tail:=dualNonneg (row L) v w (rowPos (weaken h))
     have eq:dualVec (row L) (x::v)=fun i=>(x.2:ℤ)*row L x.1 i+dualVec (row L) v i:=by funext i;rfl
     rw[eq];have add (a b:Vec 14):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
     rw[add,lscale];exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast g.2) (rowStrict L w h x.1 g.1)) tail
 exact cubeContradiction w hw pos neg
private abbrev Mask:=Fin 16384
private def cutRow(s:Mask):Desc:=(1,16383,-2,s.val)
private def NoTies(w:Wt 14):Prop:=∀s:Mask,lval (vec (cutRow s)) w≠0
theorem pushStrict {L:Rows}{w:Wt 14}(h:Strict L w)(d:Desc)(ok:0< lval (vec d) w):Strict (L.push d) w:=by
 intro e he;rcases Array.mem_push.mp he with h'|rfl
 · exact h e h'
 · exact ok
private inductive Chart where
 | normal(d:Data)
 | void(v:List Term)
 | cut(s:Mask)(l r:Chart)
private def pass(L:Rows):Chart→ Bool
 | .normal d=> decide (Valid (row L) d)
 | .void v=> decide (Void L v)
 | .cut s l r=> pass (L.push (cutRow s)) l && pass (L.push (flip (cutRow s))) r
theorem chartSound(t:Chart)(L:Rows)(test:pass L t=true)(w:Wt 14)(hw:∀i,0≤ w i)(hz:Strict L w)(noTie:NoTies w)(g:Far w):Conclusion w:=by
 induction t generalizing L with
 | normal d=> exact normalSound (row L) d (of_decide_eq_true test) w hw (rowPos (weaken hz)) g
 | void v=> exact (voidSound L v (of_decide_eq_true test) w hw hz).elim
 | cut s l r il ir=>
   obtain ⟨gl,gr⟩:=Bool.and_eq_true_iff.mp test
   by_cases h:0< lval (vec (cutRow s)) w
   · exact il _ gl (pushStrict hz _ h)
   · exact ir _ gr (pushStrict hz _ (by rw[flipVal];exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (noTie s))))
end H14Detailed

namespace H14Rich
open H14Moment H14Packet H14Fast
private abbrev A:=H14Detailed.Atom
private abbrev C:=H14Detailed.Choice
private abbrev Info:=H14Detailed.Data
private def atomOK:A→ Bool
 | .product ..=> true
 | .five _=> true
 | .square s=> s.all fun z=> decide (|z|≤128)
theorem boundSep(s:Array ℤ)(h:atomOK (.square s)=true)(i:Fin 14):|H14Detailed.sepVec s i|≤128:=by
 cases a:s[i.val]? with
 | none=> simp[H14Detailed.sepVec,a]
 | some z=>
   have v:=of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h z (Array.mem_of_getElem? a))
   simpa [H14Detailed.sepVec,a] using v
theorem boundSource(L:Rows)(hr:rowsOK L=true)(a:A)(ok:atomOK a=true)(i j:Fin 14):
 |H14Detailed.source (row L) a i j|≤40002:=by
 cases a with
 | product x y=>
   have v:=boundSym L hr x y i j;exact v.trans (by norm_num)
 | square s=>
   have u(k l:Fin 14):|H14Detailed.sepVec s k*H14Detailed.sepVec s l|≤16384:=by
    rw[abs_mul];exact mul_le_mul (boundSep s ok k) (boundSep s ok l) (abs_nonneg _) (by norm_num)
   change |H14Detailed.sepVec s i*H14Detailed.sepVec s j+H14Detailed.sepVec s j*H14Detailed.sepVec s i|≤_
   exact (abs_add_le ..).trans ((add_le_add (u i j) (u j i)).trans (by norm_num))
 | five s=>
   simp only [H14Detailed.source,H14Detailed.pen,H14Detailed.defect,normMat]
   rcases graph01 i j with g|g <;> split <;> norm_num[g]
private def mass(d:Info):ℕ:=((d.h.map H14Detailed.pivot).map Pivot.m).sum
private def num(d:Info):ℕ:=(d.r.map Prod.snd).sum
private def delta(L:Rows)(d:Info):Mat 14:=fun i j=>2*(mass d:ℤ)*normMat 14 i j+(-25)*folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j
private def rad(d:Info):ℤ:=1+202*(mass d:ℤ)+2000100*(num d:ℤ)
theorem bnd(L:Rows)(d:Info)(h:rowsOK L=true)(s:d.r.all (fun t=> atomOK t.1)=true)(i j:Fin 14):
 -rad d≤ delta L d i j ∧ delta L d i j< rad d:=by
 have ci(p:Pivot 14)(_ : p∈d.h.map H14Detailed.pivot):|(p.m:ℤ)*cand graph p.k p.s i j|≤8*(p.m:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤(p.m:ℤ)),mul_comm 8]
   exact mul_le_mul_of_nonneg_left (boundCand p i j) (by positivity)
 have si(t:A×ℕ)(hm:t∈d.r):|(2*(t.2:ℤ))*H14Detailed.source (row L) t.1 i j|≤80004*(t.2:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤2*(t.2:ℤ))]
   calc
    _ ≤ (2*(t.2:ℤ))*40002:=mul_le_mul_of_nonneg_left (boundSource L h _ ((List.all_eq_true.mp s) _ hm) i j) (by positivity)
    _ = _:=by ring
 have cb:=sumBound (d.h.map H14Detailed.pivot) Pivot.m _ 8 ci
 have sb:=sumBound d.r Prod.snd _ 80004 si
 have fb:|folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j|≤8*(mass d:ℤ)+80004*(num d:ℤ):=le_trans (abs_add_le ..) (add_le_add cb sb)
 obtain ⟨fl,fu⟩:=abs_le.mp fb
 unfold delta normMat rad
 constructor <;> omega
end H14Rich

namespace H14Rich
open H14Moment H14Packet H14Bits H14Packing H14Pack
private def proto(e:C):H14Packet.Choice:=⟨e.s,e.k,e.m,0,0,0,0⟩
private def pivots(D:ℤ)(d:Info):ℤ:=(d.h.map fun e=>(e.m:ℤ)*fastPivot D (proto e)).sum
private def entriesCode(D:ℤ)(v:Vec 14):Pair:=(pack (D^14) (List.ofFn v),pack D (List.ofFn v))
theorem entEq(D:ℤ)(v:Vec 14):entriesCode D v=(vecCode (D^14) v,vecCode D v):=by unfold entriesCode;rw[packFn,packFn]
private def defCode(D:ℤ)(s:ℕ):ℤ:=pack D (List.ofFn (fun i=> List.ofFn (H14Detailed.defect s i))).flatten
private def allCode(D:ℤ):ℤ:=(maskPair D 16383).1*(maskPair D 16383).2
theorem allEq(D:ℤ):matCode D (normMat 14)=allCode D:=by
 rw[H14Fast.normCode,←bitFull];unfold allCode maskPair;rw[←wordEq,←wordEq];rfl
private def acode(D:ℤ)(T:Array Pair):A→ℤ
 | .product i j=> bi (cell T i) (cell T j)
 | .square s=> let p:=entriesCode D (H14Detailed.sepVec s);bi p p
 | .five s=>40000*defCode D s+(-2)*allCode D
theorem aeq(D:ℤ)(L:Rows)(a:A):matCode D (H14Detailed.source (row L) a)=acode D (bank D L) a:=by
 cases a with
 | product i j=> change matCode D (sym (row L i) (row L j))=_;rw[symCode,acode,cellEq,cellEq];rfl
 | square v=> change matCode D (sym (H14Detailed.sepVec v) (H14Detailed.sepVec v))=_;rw[symCode,acode,entEq];rfl
 | five s=>
   change matCode D (fun i j=>40000*H14Detailed.defect s i j+(-2)*normMat 14 i j)=_
   rw[matAdd,matScale,matScale,allEq];simp only[acode,defCode,packMatrix]
private def costCode(D:ℤ)(L:Rows)(d:Info):ℤ:=
 let T:=bank D L
 pivots D d+(d.r.map fun t=>(2*(t.2:ℤ))*acode D T t.1).sum
theorem costsEq(D:ℤ)(L:Rows)(d:Info):matCode D (folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r))=costCode D L d:=by
 unfold folded H14Detailed.combo costCode pivots
 rw[matAdd,sumCode,sumCode,List.map_map]
 congr 1
 · congr 1;apply List.map_congr_left;intro e _
   change matCode D (fun i j=>(e.m:ℤ)*cand graph e.k (sites e.s) i j)=_
   rw[matScale];congr 1;exact (H14Fast.candEq D (asP (proto e))).trans (pivotEq D (proto e))
 · congr 1;apply List.map_congr_left;intro t _;rw[matScale,aeq]
private def encoded(D:ℤ)(L:Rows)(d:Info):ℤ:=2*(mass d:ℤ)*allCode D+(-25)*costCode D L d
theorem encodedEq(D:ℤ)(L:Rows)(d:Info):matCode D (delta L d)=encoded D L d:=by
 unfold delta encoded;rw[matAdd,matScale,matScale,allEq,costsEq]
private def test(s:ℕ)(L:Rows)(d:Info):Bool:=
 let K:ℤ:=((2^s:ℕ):ℤ);let D:=2*K
 H14Signs.test s 196 (encoded D L d+K*geo D 196)
theorem kernelOK(s:ℕ)(L:Rows)(d:Info)(r:H14Fast.rowsOK L=true)(sq:d.r.all (fun t=> atomOK t.1)=true)(lim:rad d≤((2^s:ℕ):ℤ))(ok:test s L d=true):
 ∀i j,25*folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j≤
  (2*(((d.h.map H14Detailed.pivot).map Pivot.m).sum:ℤ))*normMat 14 i j:=by
 let K:ℤ:=((2^s:ℕ):ℤ)
 have kp:0< K:=by dsimp[K];positivity
 have bn(i j:Fin 14):-K≤ delta L d i j ∧ delta L d i j< K:=by
   obtain ⟨hl,hu⟩:=bnd L d r sq i j;exact ⟨(neg_le_neg lim).trans hl,hu.trans_le lim⟩
 have digits:=H14Signs.sound s 196 _ ok
 have m:=matrixSound K kp (delta L d) bn (by rwa[encodedEq])
 intro i j
 have b:=m i j;unfold delta at b
 change 25*folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j≤(2*(mass d:ℤ))*normMat 14 i j
 linarith
private def valid(s:ℕ)(L:Rows)(d:Info):Bool:=
 H14Fast.rowsOK L && d.r.all (fun t=> atomOK t.1) && decide (rad d≤((2^s:ℕ):ℤ)) && d.h.all (fun e=> decide (H14Detailed.feasibleOK (row L) e)) && decide (0< d.h.length) && test s L d
theorem validSound(s:ℕ)(L:Rows)(d:Info)(v:valid s L d=true):H14Detailed.Valid (row L) d:=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq]at v
 exact ⟨v.1.1.2,v.1.2,kernelOK s L d v.1.1.1.1.1 v.1.1.1.1.2 v.1.1.1.2 v.2⟩
private def fast(s:ℕ)(L:Rows):H14Detailed.Chart→ Bool
 | .normal d=> valid s L d
 | .void v=> decide (H14Detailed.Void L v)
 | .cut e l r=> fast s (L.push (H14Detailed.cutRow e)) l && fast s (L.push (flip (H14Detailed.cutRow e))) r
theorem fastSound(s:ℕ)(t:H14Detailed.Chart)(L:Rows)(pass:fast s L t=true):H14Detailed.pass L t=true:=by
 induction t generalizing L with
 | normal d=> exact decide_eq_true (validSound _ _ _ pass)
 | void v=> exact pass
 | cut d l r il ir=> obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp pass;exact Bool.and_eq_true_iff.mpr ⟨il _ u,ir _ v⟩
end H14Rich

namespace ErdosPhysicalShrink25
open H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2
end ErdosPhysicalShrink25
namespace HostPhysical29
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
private abbrev W := Wt n
private def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=> s.testBit i.val)
private def vmask(s:ℕ):Vec n:=indicator (sites s)
private def one : Vec n:=fun _=>1
private def getrow(a:Array ℤ):Vec n:=fun i=> a[i.val]?.getD 0
private def mass(s:ℕ)(w:Wt n):ℝ:=lval (vmask s) w
theorem massEq(s:ℕ)(w:Wt n):mass s w=∑i∈sites s,w i:=by
 unfold mass vmask lval indicator
 simp only[ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,zero_mul,←sum_filter]
 congr 1;ext i;simp
theorem lvalOne(w:Wt n):lval one w=totalW w:=by simp[lval,one,totalW]
theorem maskNonneg(s:ℕ)(w:Wt n)(nn:∀i,0≤ w i):0≤ mass s w:=by
 rw[massEq];exact sum_nonneg fun i _=> nn i
theorem subsetMass(s t:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(sub:(sites s:Finset (Fin n))⊆sites t):mass s w≤ mass t w:=by
 rw[massEq,massEq];exact sum_le_sum_of_subset_of_nonneg sub fun i _ _=> nn i
theorem lvale (v:Vec n)(w:Wt n):lval v w=∑i,(v i:ℝ)*w i:=rfl
theorem lAdd (a b:Vec n)(w:Wt n):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
theorem lScale (a:ℤ)(v:Vec n)(w:Wt n):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by simp[lval,mul_sum,mul_assoc]
end HostPhysical29

/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/namespace FourteenProfile41
open Finset H14Moment
private abbrev Site:=Fin 14
private abbrev W:=Wt 14
private def rows (g:Bool):Array Nat:=if g then #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63] else #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
private def adj(g:Bool)(i j:Site):Bool:=((rows g)[i.val]?.getD 0).testBit j.val
private def mat(g:Bool)(i j:Site):Int:=if adj g i j then 1 else 0
private def Indep(g:Bool)(I:Finset Site):Prop:=∀i∈I,∀j∈I,adj g i j=false
private def nbr(g:Bool)(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,adj g i j=true)
private def cutMat(g:Bool)(I:Finset Site)(i j:Site):Int:=if adj g i j=true∧(i∈I↔j∈I) then 1 else 0
private def defectMat(g:Bool)(C:Site→ Fin 5)(i j:Site):Int:=if adj g i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then 1 else 0
private def Profile(g:Bool)(w:W):Prop:=
 (∀i,0≤ w i)∧0< totalW w∧(∀i,5*w i< totalW w)∧
 (∀I:Finset Site,Indep g I→5*(∑i∈I,w i)<2*totalW w)∧
 (∀I:Finset Site,Indep g I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈nbr g I,w j))∧
 (∀I:Finset Site,3*(totalW w)^2<50*qval (cutMat g I) w)∧
 (∀C:Site→ Fin 5,(totalW w)^2<1000*qval (defectMat g C) w)∧
 (∀e:Fin 5→ Site,(∀i j,adj g (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w)
private def High:Prop:=∀w:W,Profile false w→(∀i,0< w i)→(∃I:Finset Site,Indep false I∧9*totalW w<25*(∑i∈I,w i))→ ErdosPhysicalShrink25.Sol (mat false) w
end FourteenProfile41

namespace Low36Certificate42
open Finset H14Moment HostPhysical29 FourteenProfile41
private def indepMasks:List Nat:=[31, 51, 92, 547, 673, 802, 928, 1100, 1220, 1352, 1472, 1551, 1669, 1802, 1920, 2069, 2097, 2132, 2181, 2209, 2244, 4122, 4146, 4184, 4362, 4386, 4424, 8608, 8640, 10400, 10432, 12576, 12608, 14384, 14416]
-- The complete mask list is filled with all 35 independent maximal masks,
-- not merely the 15 representatives used by the high-independent chart.

instance(g:Bool)(I:Finset (Fin 14)):Decidable (Indep g I):=by unfold Indep;infer_instance
lemma masksOK:∀m∈indepMasks,Indep false (sites m):=by decide +kernel
end Low36Certificate42
namespace FourteenOrbitCore42
open H14Moment HostPhysical29 FourteenProfile41
private abbrev W:=Wt 14
private abbrev M:=Low36Certificate42.indepMasks
private def NoHalf(w:W):Prop:=∀m:Fin 16384,2*mass m.val w≠totalW w
private def Region(m:Nat)(w:W):Prop:=Profile false w∧(∀i,0< w i)∧NoHalf w∧9*totalW w<25*mass m w∧∀j∈M,j≠m→ mass j w< mass m w
end FourteenOrbitCore42
open H14Moment HostPhysical29 FourteenProfile41 FourteenOrbitCore42
private def side(s:Nat)(p:Bool)(w:Wt 14):Prop:=if p then 2*mass s w< totalW w else totalW w<2*mass s w
private def Case(a b:Nat)(p q:Bool):Prop:=∀w:Wt 14,Region 10400 w→ side a p w→ side b q w→ ErdosPhysicalShrink25.Sol (mat false) w

namespace H14ProfileBridge42
open Finset H14Moment HostPhysical29 FourteenProfile41 FourteenOrbitCore42
open H14Packet (Desc Rows vec)
open H14Detailed (Strict NoTies Far cutRow)
private abbrev Site:=Fin 14
private abbrev W:=Wt 14
private abbrev M:=Low36Certificate42.indepMasks
private def baseList(m:Nat):List Desc:=
 (List.finRange 14).map (fun i=>(1,2^i.val,0,0))++
 M.map (fun j=>(2,16383,-5,j))++[(25,m,-9,16383)]++
 (M.filter (fun j=> j != m)).map (fun j=>(1,m,-1,j))
private def baseOf(m:Nat):Rows:=(baseList m).toArray
lemma valDesc(a b:ℤ)(s t:Nat)(w:W):lval (vec (a,s,b,t)) w=a*mass s w+b*mass t w:=by
 have e:vec (a,s,b,t)=fun i=> a*vmask s i+b*vmask t i:=by
  funext i;unfold vec H14Packet.bits vmask H14Moment.indicator HostPhysical29.sites;by_cases x:s.testBit i.val=true <;> by_cases y:t.testBit i.val=true <;> simp[x,y]
 rw[e,lAdd,lScale,lScale];rfl
lemma massAll(w:W):mass 16383 w=totalW w:=by
 have e:(HostPhysical29.sites 16383:Finset Site)=univ:=by decide +kernel
 rw[massEq,e]
lemma massSingle(i:Site)(w:W):mass (2^i.val) w=w i:=by
 have e:(HostPhysical29.sites (2^i.val):Finset Site)={i}:=by ext j;simp [HostPhysical29.sites,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
 rw[massEq,e,sum_singleton]
lemma strictBase(m:Nat)(w:W)(h:Region m w):Strict (baseOf m) w:=by
 intro d hd
 have p:d∈baseList m:=by simpa [baseOf] using hd
 simp only[baseList,List.mem_append,List.mem_map,List.mem_singleton,List.mem_filter]at p
 rcases p with ((a|b)|c)|d0
 · obtain ⟨i,_,rfl⟩:=a;rw[valDesc,massSingle];norm_num;exact h.2.1 i
 · obtain ⟨j,hj,rfl⟩:=b;rw[valDesc,massAll];have q:=h.1.2.2.2.1 (HostPhysical29.sites j) (Low36Certificate42.masksOK j hj);rw[←massEq]at q;norm_num;linarith only[q]
 · subst d;rw[valDesc,massAll];norm_num;linarith only[h.2.2.2.1]
 · obtain ⟨j,⟨hj,ne⟩,rfl⟩:=d0
   rw[valDesc]
   have n:j≠m:=by simpa using ne
   have q:=h.2.2.2.2 j hj n
   norm_num
   linarith only[q]
lemma noHalf(m:Nat)(w:W)(h:Region m w):NoTies w:=by
 intro s e
 change lval (vec (1,16383,-2,s.val)) w=0 at e
 rw[valDesc,massAll]at e
 have z:2*mass s.val w=totalW w:=by norm_num at e;linarith only[e]
 exact h.2.2.1 s z
lemma graphEq:∀i j:Site,H14Packet.graph i j=mat false i j:=by decide +kernel
lemma matrixEq:H14Packet.graph=mat false:=funext fun i=> funext (graphEq i)
private def color(s:Nat)(i:Site):Fin 5:=⟨H14Detailed.role s i,Nat.mod_lt _ (by decide)⟩
lemma defectEq(s:Nat):H14Detailed.defect s=defectMat false (color s):=by
 funext i j;unfold H14Detailed.defect defectMat color
 rw[graphEq];unfold mat
 by_cases e:adj false i j=true
 · by_cases a:(H14Detailed.role s i+1)%5=H14Detailed.role s j
   · simp [e,a]
   · by_cases b:(H14Detailed.role s j+1)%5=H14Detailed.role s i
     · simp[e,a,b]
     · simp[e,a,b]
 · simp [Bool.eq_false_of_not_eq_true e]
lemma far(m:Nat)(w:W)(h:Region m w):Far w:=by
 intro s
 have q:=h.1.2.2.2.2.2.2.1 (color s)
 unfold H14Detailed.pen
 rw[valAdd,valScale,valScale,valNorm,defectEq];norm_num;linarith only[q,sq_nonneg (totalW w)]
lemma convert(w:W)(h:H14Packet.Conclusion w):ErdosPhysicalShrink25.Sol (mat false) w:=by
 obtain ⟨x,bd,sz,pay⟩:=h;rw[matrixEq]at pay;exact ⟨x,bd,sz,pay⟩
end H14ProfileBridge42


namespace Cert
open H14Moment H14Packet H14Detailed
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(-1,16383,2,11184),(1,16383,-2,11168)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1823,5,3625954,⟨2,[(84,1)]⟩,⟨2,[(79,2),(90,1)]⟩⟩,⟨1823,6,7595420,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4899,3,3206107,⟨20,[(53,10),(75,10),(88,5),(90,5)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,10544912,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,8882569,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,4045802,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,9,29187912,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,6,2495947,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,12,5033698,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨11476,3,10687023,⟨2,[(89,1)]⟩,⟨20,[(53,10),(75,10),(88,5),(90,5)]⟩⟩,⟨14496,6,7595420,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,9,7099237,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 4 64),3386385),((.product 4 89),2876399),((.product 7 90),76336),((.product 8 55),610687),((.product 8 59),10763359),((.product 8 67),11183206),((.product 8 69),19465649),((.product 8 70),114504),((.product 11 55),6946565),((.product 13 53),5419847),((.product 14 82),411618),((.product 17 82),1227167),((.product 18 82),880299),((.product 19 61),106870),((.product 20 87),173460),((.product 21 82),95556),((.product 21 90),307942),((.product 24 87),208219),((.product 25 25),430534),((.product 25 47),140458),((.product 25 88),464362),((.product 29 88),284884),((.product 33 61),2137405),((.product 33 82),1288560),((.product 38 82),1211576),((.product 38 88),60823),((.product 40 82),383520),((.product 41 88),198459),((.product 43 47),456001),((.product 44 86),1011450),((.product 45 82),1288560),((.product 47 47),26441),((.product 47 90),455417),((.product 50 86),2519084),((.product 50 88),601354),((.product 53 69),1526718),((.product 53 84),1545802),((.product 54 88),4003065),((.product 56 57),6946565),((.product 56 87),138868),((.product 57 84),1431298),((.product 57 85),4045802),((.product 57 90),3269450),((.product 61 84),1717557),((.product 61 85),4312977),((.product 63 77),10687023),((.product 63 88),547786),((.product 73 83),3206107),((.product 73 86),2824427),((.product 73 88),2107415),((.product 76 88),1289531),((.product 79 89),326728),((.product 80 85),5777162),((.product 81 88),6209290),((.product 82 84),228328),((.product 83 83),3740458),((.product 83 84),4318258),((.product 83 86),3167939),((.product 83 89),1276325),((.product 83 90),763359),((.product 85 88),422844),((.product 87 90),1953467),((.product 88 90),88518),((.five 2554750168),13)]⟩
private def z0:Rows:=((base).push (cutRow 11476)).push (cutRow 14753)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 63 z0 d0=true:=by decide +kernel
private theorem p0:pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 63 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1823,5,37790904,⟨2,[(84,1)]⟩,⟨2,[(79,2),(91,1)]⟩⟩,⟨1823,6,81145895,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4899,3,99610159,⟨2,[(53,2),(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,178074424,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,73597165,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,63354991,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,266296515,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11476,3,32250443,⟨2,[(89,1)]⟩,⟨2,[(53,2),(91,1)]⟩⟩,⟨14528,5,26414649,⟨2,[(79,2),(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,0,141464855,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 4 90),2846279),((.product 7 43),3525842),((.product 7 90),9537803),((.product 8 66),56455995),((.product 8 67),105162434),((.product 8 69),119539279),((.product 8 88),31618429),((.product 10 86),8103957),((.product 11 59),30549321),((.product 12 37),4514176),((.product 14 82),2409628),((.product 18 69),5935027),((.product 18 82),11938571),((.product 18 86),3329002),((.product 18 88),3531453),((.product 20 87),3643237),((.product 22 88),666273),((.product 23 83),8919079),((.product 23 87),1802717),((.product 23 88),1617690),((.product 24 87),10960425),((.product 24 88),9117100),((.product 25 61),12900177),((.product 25 82),26411991),((.product 27 57),1469581),((.product 28 88),1142351),((.product 33 61),16337862),((.product 33 82),4898848),((.product 33 86),4217366),((.product 34 79),453337),((.product 34 83),4012109),((.product 35 82),1879947),((.product 37 86),3377880),((.product 39 82),20272741),((.product 40 82),2160514),((.product 41 69),4559953),((.product 41 88),11994093),((.product 43 57),13935027),((.product 43 61),12250443),((.product 43 69),6047401),((.product 44 83),6178382),((.product 44 86),2265800),((.product 47 69),1059510),((.product 47 82),4176462),((.product 47 86),1260115),((.product 47 87),165018),((.product 48 82),11797549),((.product 48 88),2970319),((.product 52 83),46343768),((.product 53 55),7347903),((.product 53 59),7347903),((.product 53 69),17601890),((.product 54 59),35629061),((.product 54 67),42976964),((.product 55 77),45126994),((.product 57 84),32155936),((.product 57 91),49852333),((.product 59 78),6426462),((.product 59 83),17649144),((.product 59 90),9013585),((.product 61 84),28493798),((.product 61 90),32043709),((.product 69 87),206734),((.product 69 90),37164796),((.product 70 90),12687537),((.product 77 77),22799764),((.product 77 88),90572947),((.product 78 84),32043709),((.product 82 91),77198760),((.product 83 84),9580626),((.product 83 89),23171884),((.product 84 87),2847017),((.product 85 87),219654),((.product 86 89),10076787),((.product 86 90),2502215),((.product 87 89),2333136),((.product 87 91),15379873),((.product 88 88),5526432),((.product 88 91),16659037),((.product 90 90),11163615),((.five 3140687653),118)]⟩
private def z1:Rows:=(((base).push (cutRow 11476)).push (flip (cutRow 14753))).push (cutRow 14752)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
private theorem p1:pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1103,7,3090,⟨2,[(86,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨1615,7,3900,⟨2,[(91,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨1631,12,2153,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5214,0,1266,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5899,5,6612,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,28638,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,5,8300,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,2110,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10452,5,1390,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,12,13053,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10912,6,4046,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,8515,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14624,7,12839,⟨2,[(82,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14640,7,4088,⟨2,[(82,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 2 59),5175),((.product 2 88),1858),((.product 4 84),2329),((.product 4 87),3048),((.product 7 54),454),((.product 8 59),5106),((.product 8 69),16552),((.product 8 75),5895),((.product 8 82),4004),((.product 8 91),740),((.product 9 54),8925),((.product 9 60),4787),((.product 9 77),1970),((.product 10 75),2702),((.product 10 87),492),((.product 11 59),2173),((.product 11 69),774),((.product 11 75),3916),((.product 12 54),5799),((.product 13 87),5130),((.product 17 82),148),((.product 19 47),52),((.product 20 70),865),((.product 20 82),558),((.product 20 88),1087),((.product 24 88),431),((.product 25 91),1064),((.product 26 82),553),((.product 27 91),131),((.product 28 82),522),((.product 33 91),230),((.product 34 34),113),((.product 34 47),364),((.product 34 82),280),((.product 34 91),557),((.product 35 82),840),((.product 35 91),87),((.product 36 75),253),((.product 36 91),259),((.product 37 82),235),((.product 39 43),565),((.product 42 70),1287),((.product 42 75),169),((.product 43 43),9),((.product 44 91),834),((.product 46 82),1122),((.product 47 47),274),((.product 47 91),414),((.product 48 70),599),((.product 48 75),345),((.product 48 82),499),((.product 54 66),2817),((.product 54 67),19),((.product 54 88),10207),((.product 55 84),2705),((.product 55 85),1370),((.product 56 67),2270),((.product 57 79),37),((.product 59 72),1266),((.product 59 79),1381),((.product 59 84),1151),((.product 59 85),709),((.product 69 72),2588),((.product 69 79),1399),((.product 69 84),3050),((.product 69 85),2118),((.product 70 87),1187),((.product 75 84),2272),((.product 75 89),1351),((.product 76 87),1294),((.product 77 77),37),((.product 77 78),4346),((.product 77 88),2609),((.product 81 84),200),((.product 84 84),1639),((.product 84 87),788),((.product 85 88),2416),((.product 87 88),1705),((.product 89 91),977),((.product 90 91),506)]⟩
private def z2:Rows:=(((base).push (cutRow 11476)).push (flip (cutRow 14753))).push (flip (cutRow 14752))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
private theorem p2:pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1823,5,870283,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1996,1,831178,⟨2,[(92,1)]⟩,⟨30,[(18,2),(47,6),(48,2),(61,10),(87,5),(93,10)]⟩⟩,⟨5964,1,277567,⟨2,[(82,2),(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10400,6,1458773,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,417796,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,1936069,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,9,1531091,⟨2,[(93,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,0,1527087,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,4,296991,⟨2,[(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14528,5,853164,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 2 87),92319),((.product 3 87),14426),((.product 8 59),170846),((.product 8 61),816511),((.product 8 66),1875976),((.product 8 69),54169),((.product 8 70),2120633),((.product 8 88),672665),((.product 8 90),219489),((.product 11 55),376968),((.product 14 82),5829),((.product 15 82),199930),((.product 24 87),1025),((.product 25 61),87712),((.product 27 82),83323),((.product 31 82),52761),((.product 33 53),248092),((.product 36 87),7643),((.product 38 82),159548),((.product 39 82),10091),((.product 41 55),59811),((.product 41 82),31277),((.product 41 88),110643),((.product 42 55),76768),((.product 43 82),563431),((.product 43 86),154384),((.product 43 87),18483),((.product 44 86),14393),((.product 45 82),21484),((.product 47 53),55790),((.product 47 61),35735),((.product 47 82),86678),((.product 48 87),86874),((.product 49 92),22175),((.product 53 63),645247),((.product 53 84),324189),((.product 53 85),365897),((.product 53 90),322623),((.product 54 83),384646),((.product 55 78),180599),((.product 60 92),145184),((.product 61 84),242443),((.product 61 85),68289),((.product 75 83),446131),((.product 75 92),99589),((.product 77 88),355646),((.product 78 85),145315),((.product 82 84),619029),((.product 82 89),2147),((.product 82 90),61832),((.product 83 83),800000),((.product 83 92),307266),((.product 83 93),389987),((.product 84 86),205610),((.product 84 92),76062),((.product 85 86),135381),((.product 85 87),129028),((.product 85 92),209268),((.product 86 89),138403),((.product 86 93),169526),((.product 87 90),48723),((.product 87 93),79846),((.product 88 89),128627),((.product 89 92),72592),((.product 90 92),72592),((.product 92 92),49794),((.product 92 93),224918),((.five 2555140793),10)]⟩
private def z3:Rows:=(((((base).push (flip (cutRow 11476))).push (cutRow 14788)).push (cutRow 1484)).push (cutRow 1996)).push (cutRow 10673)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 63 z3 d3=true:=by decide +kernel
private theorem p3:pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 63 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1807,5,991044,⟨2,[(84,1)]⟩,⟨2,[(79,2),(94,1)]⟩⟩,⟨1822,6,438846,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1823,5,168743,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1823,6,219975,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1996,1,827564,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10416,6,794475,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10417,8,633954,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10448,5,278002,⟨2,[(79,2),(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,2227196,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10688,5,109623,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,860306,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,12,555752,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14513,1,937015,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14513,6,957505,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 0 82),2535),((.product 7 85),614397),((.product 7 94),1053252),((.product 10 86),204912),((.product 12 48),86005),((.product 12 52),39236),((.product 12 84),768596),((.product 12 92),237042),((.product 13 79),14217),((.product 14 82),95861),((.product 14 88),29101),((.product 17 70),285978),((.product 18 79),65220),((.product 19 82),169507),((.product 19 88),35198),((.product 19 92),14277),((.product 23 53),10041),((.product 25 61),115550),((.product 25 70),25427),((.product 27 53),178167),((.product 30 61),21988),((.product 33 53),75603),((.product 34 61),72343),((.product 34 86),73055),((.product 36 79),21704),((.product 37 88),22404),((.product 38 82),2896),((.product 40 82),966),((.product 41 55),295896),((.product 43 55),14849),((.product 43 67),77768),((.product 44 67),97770),((.product 44 92),43346),((.product 45 88),55199),((.product 47 61),54783),((.product 47 70),1909),((.product 47 83),5187),((.product 47 88),19034),((.product 48 55),104925),((.product 48 83),84160),((.product 49 82),363),((.product 52 88),38869),((.product 54 66),160427),((.product 55 92),160785),((.product 59 78),61945),((.product 59 92),257273),((.product 61 69),383583),((.product 61 84),243458),((.product 61 94),3206),((.product 63 78),493525),((.product 66 83),541252),((.product 69 92),195185),((.product 69 94),776252),((.product 70 87),64281),((.product 70 93),261754),((.product 71 82),328946),((.product 78 90),277735),((.product 82 84),265414),((.product 83 85),549308),((.product 83 93),7622),((.product 84 93),577989),((.product 85 87),735567),((.product 85 88),320730),((.product 85 93),79343),((.product 86 89),94626),((.product 86 93),42934),((.product 86 94),91994),((.product 87 88),203148),((.product 87 94),7616),((.product 88 89),48886),((.product 88 90),102836),((.product 88 93),666458),((.product 88 94),295333),((.product 90 92),250849),((.product 90 93),286240),((.product 90 94),417117),((.five 2554750153),8)]⟩
private def z4:Rows:=((((((base).push (flip (cutRow 11476))).push (cutRow 14788)).push (cutRow 1484)).push (cutRow 1996)).push (flip (cutRow 10673))).push (cutRow 14513)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
private theorem p4:pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨2977,13,1299270,⟨2,[(69,2),(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10400,6,3804665,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,272250,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,2383565,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,12,944902,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14528,5,1027452,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14784,5,267896,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 2 53),467153),((.product 4 87),292122),((.product 7 87),102039),((.product 8 66),390828),((.product 8 69),3019006),((.product 8 86),268576),((.product 8 94),511050),((.product 9 86),71302),((.product 12 25),38015),((.product 12 42),8954),((.product 12 87),104982),((.product 15 82),124497),((.product 17 66),46429),((.product 17 88),76127),((.product 18 69),157113),((.product 21 66),8902),((.product 21 82),60615),((.product 22 82),93713),((.product 25 69),2347),((.product 26 94),62985),((.product 28 82),126889),((.product 29 82),126889),((.product 33 86),53000),((.product 35 94),54270),((.product 36 82),4922),((.product 37 82),44396),((.product 38 82),176207),((.product 38 94),8714),((.product 39 86),12263),((.product 41 94),98086),((.product 43 94),131468),((.product 44 83),66991),((.product 44 86),38991),((.product 44 94),55669),((.product 45 82),48295),((.product 45 83),24099),((.product 47 47),11679),((.product 48 53),14599),((.product 48 86),6025),((.product 49 78),14599),((.product 49 79),38599),((.product 51 78),233577),((.product 53 84),160584),((.product 53 85),240876),((.product 53 86),78442),((.product 53 90),233577),((.product 54 83),141463),((.product 54 88),999455),((.product 56 61),145985),((.product 58 79),172074),((.product 61 69),757801),((.product 61 72),569343),((.product 61 84),394161),((.product 61 88),453636),((.product 61 92),43796),((.product 66 87),125824),((.product 69 77),29675),((.product 69 78),437478),((.product 69 92),86519),((.product 76 79),172074),((.product 77 77),467153),((.product 77 84),226277),((.product 77 88),1287561),((.product 78 92),109489),((.product 82 93),261184),((.product 83 87),56540),((.product 83 92),184036),((.product 84 86),357033),((.product 84 92),72993),((.product 84 94),11111),((.product 85 94),128427),((.product 86 88),4993),((.product 87 94),63372),((.product 92 94),116788),((.five 2554750158),12)]⟩
private def z5:Rows:=((((((base).push (flip (cutRow 11476))).push (cutRow 14788)).push (cutRow 1484)).push (cutRow 1996)).push (flip (cutRow 10673))).push (flip (cutRow 14513))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 63 z5 d5=true:=by decide +kernel
private theorem p5:pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 63 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨1484,9,1660589060,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1823,5,1108695652,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10400,6,741234222,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,430575035,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,4119214586,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14387,7,288920056,⟨2,[(92,1)]⟩,⟨2,[(57,2),(88,1)]⟩⟩,⟨14528,5,1650771388,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 1 57),223001403),((.product 1 88),42046517),((.product 2 53),399018233),((.product 4 59),223702665),((.product 8 55),409537167),((.product 8 59),262272090),((.product 8 69),1287517532),((.product 8 70),3031556802),((.product 8 82),1327255727),((.product 8 88),460729313),((.product 8 92),199509116),((.product 12 84),1063464236),((.product 21 25),757363),((.product 21 57),61430575),((.product 22 79),51332398),((.product 23 79),114025245),((.product 24 83),46049556),((.product 25 43),6236559),((.product 25 47),32856475),((.product 25 61),100140252),((.product 25 86),23352034),((.product 27 82),114025245),((.product 34 83),30014025),((.product 36 83),20453483),((.product 37 82),193034128),((.product 37 83),5797101),((.product 37 86),110869565),((.product 37 88),74339645),((.product 37 92),24123422),((.product 41 83),108251519),((.product 41 88),341222534),((.product 43 47),92482468),((.product 43 61),641701730),((.product 43 86),149696120),((.product 43 88),12762973),((.product 43 92),165965404),((.product 44 48),13389434),((.product 44 82),120944367),((.product 44 86),70920991),((.product 44 88),71102151),((.product 46 88),70698925),((.product 47 82),117297803),((.product 47 92),25198691),((.product 53 54),365357644),((.product 53 69),288920056),((.product 53 84),570476858),((.product 53 85),327138850),((.product 53 90),199509116),((.product 55 78),288920056),((.product 57 88),261220196),((.product 57 89),219378214),((.product 61 84),547335203),((.product 61 91),102384292),((.product 69 83),391187471),((.product 82 84),1176951847),((.product 82 87),172510519),((.product 83 89),228962132),((.product 83 90),325151940),((.product 83 91),33485273),((.product 84 88),58380084),((.product 85 87),34727092),((.product 85 92),16479663),((.product 86 89),28284245),((.product 87 89),28284245),((.product 88 89),257582398),((.product 89 92),49380552),((.five 2554750168),1455)]⟩
private def z6:Rows:=((((base).push (flip (cutRow 11476))).push (cutRow 14788)).push (cutRow 1484)).push (flip (cutRow 1996))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 63 z6 d6=true:=by decide +kernel
private theorem p6:pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 63 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨1119,7,108,⟨2,[(86,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨1356,7,920,⟨2,[(57,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1868,7,722,⟨2,[(57,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1988,3,726,⟨2,[(58,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨2977,13,482,⟨2,[(69,2),(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨5214,0,1639,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10400,6,342,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,5,1113,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,1105,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,2551,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14528,5,291,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 1 59),386),((.product 1 70),261),((.product 1 86),170),((.product 2 55),29),((.product 2 56),38),((.product 2 60),116),((.product 2 75),322),((.product 2 77),53),((.product 2 90),137),((.product 5 91),167),((.product 8 69),356),((.product 8 70),1885),((.product 9 91),140),((.product 11 69),374),((.product 12 61),120),((.product 12 84),43),((.product 12 86),274),((.product 15 91),7),((.product 16 82),99),((.product 16 88),20),((.product 21 59),92),((.product 21 84),16),((.product 23 61),128),((.product 23 91),17),((.product 25 61),6),((.product 25 86),20),((.product 25 88),42),((.product 25 91),76),((.product 26 91),19),((.product 27 87),44),((.product 28 91),55),((.product 29 91),30),((.product 33 86),11),((.product 33 87),27),((.product 33 91),52),((.product 34 61),9),((.product 36 91),62),((.product 37 59),51),((.product 37 82),4),((.product 37 88),26),((.product 41 88),256),((.product 42 88),47),((.product 42 90),10),((.product 43 57),493),((.product 43 59),100),((.product 43 61),135),((.product 43 69),188),((.product 43 87),53),((.product 43 88),242),((.product 43 91),153),((.product 44 55),40),((.product 44 59),109),((.product 44 69),73),((.product 44 90),51),((.product 44 91),6),((.product 45 91),55),((.product 47 89),29),((.product 48 91),44),((.product 52 52),29),((.product 52 84),29),((.product 53 84),424),((.product 54 63),152),((.product 54 70),687),((.product 54 84),35),((.product 55 79),133),((.product 56 56),175),((.product 56 79),420),((.product 56 84),331),((.product 56 89),79),((.product 57 84),18),((.product 57 89),202),((.product 58 89),79),((.product 59 89),90),((.product 60 60),130),((.product 60 77),52),((.product 61 84),484),((.product 69 85),46),((.product 70 84),109),((.product 77 77),374),((.product 77 89),26),((.product 79 82),769),((.product 79 90),59),((.product 82 85),82),((.product 82 89),365),((.product 83 90),27),((.product 84 88),407),((.product 84 90),23),((.product 85 85),182),((.product 85 87),35),((.product 85 90),190),((.product 86 88),28),((.product 86 90),131),((.product 87 90),13)]⟩
private def z7:Rows:=(((base).push (flip (cutRow 11476))).push (cutRow 14788)).push (flip (cutRow 1484))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 63 z7 d7=true:=by decide +kernel
private theorem p7:pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 63 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d8:H14Detailed.Data:=⟨[⟨811,10,49313300,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,5,12390629,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,6,6422177,⟨2,[(84,1)]⟩,⟨2,[(90,1),(91,1),(93,1)]⟩⟩,⟨1823,5,45384725,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1868,1,130367946,⟨2,[(57,2),(88,1)]⟩,⟨2,[(90,1),(91,1),(93,1)]⟩⟩,⟨4907,10,6985421,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10400,6,76545634,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10452,10,38193704,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,6,12528971,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,9,292104826,⟨2,[(93,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14512,6,195705663,⟨2,[(90,1),(91,1),(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,5,29725223,⟨2,[(91,1)]⟩,⟨170,[(25,14),(27,14),(49,4),(93,35)]⟩⟩,⟨14548,10,76526729,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14752,6,27805051,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 0 87),50786720),((.product 4 89),11706103),((.product 7 91),100463113),((.product 8 55),6419753),((.product 11 55),80000000),((.product 13 53),94320988),((.product 17 82),11011294),((.product 17 93),9969736),((.product 18 82),1042568),((.product 19 61),2815542),((.product 20 90),1057610),((.product 21 69),8592593),((.product 21 93),4661700),((.product 23 79),2718556),((.product 23 83),5282899),((.product 24 88),5619551),((.product 25 61),14567659),((.product 25 69),5728395),((.product 25 83),643187),((.product 25 93),217498),((.product 27 82),1223965),((.product 27 83),1779232),((.product 28 88),2321322),((.product 31 90),13643782),((.product 33 61),14568144),((.product 33 88),4622959),((.product 33 90),1387598),((.product 39 88),6895920),((.product 41 79),8592593),((.product 41 88),6317951),((.product 43 93),589757),((.product 44 61),29153907),((.product 44 79),4007193),((.product 47 82),8081940),((.product 47 88),2057801),((.product 47 90),5140965),((.product 47 93),10294650),((.product 48 61),2846578),((.product 48 83),3399730),((.product 48 88),2184637),((.product 48 90),349545),((.product 48 93),11896147),((.product 49 88),3738831),((.product 51 87),12443631),((.product 51 88),556017),((.product 53 84),4319170),((.product 53 85),5058698),((.product 54 88),29704635),((.product 56 57),35066577),((.product 56 82),52195505),((.product 57 60),16291448),((.product 57 89),8145724),((.product 60 86),3492710),((.product 60 87),34398466),((.product 61 84),35556768),((.product 61 90),36442111),((.product 63 80),66676363),((.product 63 81),20485343),((.product 63 86),9571479),((.product 66 90),15085772),((.product 67 91),83081521),((.product 69 87),68317584),((.product 69 91),13878038),((.product 71 88),1813192),((.product 72 90),8145724),((.product 80 85),76792548),((.product 80 90),21925088),((.product 83 87),1129767),((.product 87 88),8453034),((.product 87 90),25436063),((.product 87 91),30744043),((.product 87 93),6409811),((.product 88 93),2126186),((.five 2457093918),716)]⟩
private def z8:Rows:=(((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (cutRow 14548)).push (cutRow 334)).push (cutRow 14753)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t8:H14Rich.valid 63 z8 d8=true:=by decide +kernel
private theorem p8:pass z8 (.normal d8)=true:=decide_eq_true (H14Rich.validSound 63 z8 d8 t8)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d9:H14Detailed.Data:=⟨[⟨1103,7,1424884,⟨2,[(87,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨1807,5,10808243,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4907,10,5236462,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10400,6,16683418,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,6591389,⟨2,[(88,1),(90,1),(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10452,10,5066683,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10656,6,5532936,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,35112698,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14528,5,3855473,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14548,10,9687814,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 0 87),1784534),((.product 1 83),2659476),((.product 1 88),2582816),((.product 4 20),578919),((.product 4 85),6918025),((.product 4 89),3259812),((.product 7 84),3041619),((.product 7 91),499112),((.product 9 93),130187),((.product 12 90),293131),((.product 16 82),1905344),((.product 18 69),1024086),((.product 20 87),249444),((.product 21 61),1754603),((.product 21 69),133816),((.product 21 82),118696),((.product 21 86),10431),((.product 22 86),312442),((.product 22 88),685195),((.product 23 61),1356723),((.product 24 82),1832497),((.product 24 87),433382),((.product 25 67),35899),((.product 25 69),589997),((.product 25 86),192521),((.product 26 82),311502),((.product 26 87),7376),((.product 26 88),17315),((.product 27 57),970540),((.product 30 61),36733),((.product 33 57),1792998),((.product 33 82),382521),((.product 33 87),1211580),((.product 33 88),1405677),((.product 34 61),187314),((.product 35 88),2877),((.product 36 82),2093166),((.product 36 87),37846),((.product 37 82),376087),((.product 41 59),1047031),((.product 41 61),337899),((.product 41 88),3283203),((.product 42 59),383714),((.product 43 67),134854),((.product 43 82),6040854),((.product 43 86),3088829),((.product 43 88),83057),((.product 47 61),343313),((.product 47 66),153901),((.product 47 67),487663),((.product 47 87),777802),((.product 47 88),1001825),((.product 53 84),1141192),((.product 54 55),5439786),((.product 55 77),2560214),((.product 55 90),1666272),((.product 59 77),5040559),((.product 59 90),1754092),((.product 59 91),2514169),((.product 60 88),980282),((.product 61 84),6008293),((.product 61 91),2634567),((.product 63 90),186956),((.product 63 93),378838),((.product 66 90),620281),((.product 69 87),4671032),((.product 69 90),6268331),((.product 69 91),7948499),((.product 69 93),548368),((.product 70 91),220220),((.product 70 93),3291954),((.product 75 93),329208),((.product 82 84),2921006),((.product 83 83),7512174),((.product 84 93),290333),((.product 85 88),423847),((.product 86 90),292788),((.product 86 91),886102),((.product 86 93),184540),((.product 90 90),176450),((.five 2555610783),17)]⟩
private def z9:Rows:=(((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (cutRow 14548)).push (cutRow 334)).push (flip (cutRow 14753))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t9:H14Rich.valid 63 z9 d9=true:=by decide +kernel
private theorem p9:pass z9 (.normal d9)=true:=decide_eq_true (H14Rich.validSound 63 z9 d9 t9)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d10:H14Detailed.Data:=⟨[⟨811,6,4418249,⟨2,[(89,1)]⟩,⟨2,[(84,1),(91,1),(92,1)]⟩⟩,⟨811,11,668730,⟨2,[(89,1)]⟩,⟨2,[(77,2),(86,1),(91,1),(92,1)]⟩⟩,⟨1356,1,164853161,⟨2,[(57,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1843,3,72199840,⟨2,[(55,2),(92,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨4907,10,20042927,⟨2,[(89,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10448,5,148586954,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10452,5,45274980,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,1,37303118,⟨2,[(88,1)]⟩,⟨2,[(57,2),(92,1)]⟩⟩,⟨10656,6,135076169,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10913,8,44842406,⟨2,[(92,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10928,8,510830,⟨2,[(92,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11168,0,37852754,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,4,84692537,⟨2,[(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14497,6,60510700,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,5,61692263,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15008,6,55698604,⟨2,[(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨15008,8,25775778,⟨2,[(92,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 4 34),25156601),((.product 4 50),43191412),((.product 4 63),4264773),((.product 4 89),7498658),((.product 7 36),16093487),((.product 7 84),14332876),((.product 7 85),21847191),((.product 9 17),7136179),((.product 10 82),4309932),((.product 11 75),13228622),((.product 11 80),1169),((.product 11 88),15727434),((.product 12 37),10433442),((.product 12 57),5937438),((.product 16 55),715791),((.product 16 67),8618432),((.product 16 69),2180433),((.product 16 70),5087457),((.product 16 84),2755329),((.product 16 88),156296),((.product 17 67),18976864),((.product 17 70),3803996),((.product 17 92),1142606),((.product 19 84),11369514),((.product 19 86),2322431),((.product 20 55),9315677),((.product 20 88),14916743),((.product 20 92),1620734),((.product 21 70),9628806),((.product 21 83),5343919),((.product 22 77),234),((.product 22 88),1923610),((.product 23 83),6882005),((.product 25 70),1911151),((.product 25 89),4411169),((.product 25 92),6725722),((.product 26 89),3196978),((.product 27 61),9986985),((.product 27 87),320850),((.product 27 92),3794240),((.product 28 61),6933465),((.product 28 87),4602487),((.product 29 77),234),((.product 29 86),1989905),((.product 29 87),1003622),((.product 30 89),5733642),((.product 30 92),2821755),((.product 32 86),5051448),((.product 32 92),3321845),((.product 33 61),8978167),((.product 33 92),6153920),((.product 36 88),2373875),((.product 38 82),15985033),((.product 41 55),9245584),((.product 41 89),481694),((.product 42 59),10504365),((.product 43 69),4238748),((.product 43 89),2484846),((.product 44 55),12267559),((.product 45 82),2023149),((.product 45 92),6427632),((.product 47 87),3618740),((.product 47 92),4200847),((.product 48 59),2421811),((.product 49 92),1556920),((.product 55 57),16217465),((.product 55 60),5507815),((.product 57 59),19796421),((.product 61 84),24773025),((.product 61 90),14061519),((.product 61 91),21901469),((.product 63 79),6111195),((.product 67 91),47237231),((.product 67 92),36626697),((.product 69 82),10115747),((.product 70 91),6246390),((.product 75 85),11996319),((.product 75 86),477359),((.product 75 89),10722744),((.product 75 92),1836162),((.product 84 85),13673311),((.product 84 89),7877060),((.product 84 91),6784221),((.product 87 88),709011),((.product 88 92),6585255),((.product 89 89),8159628),((.five 2447328290),515)]⟩
private def z10:Rows:=((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (cutRow 14548)).push (flip (cutRow 334))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t10:H14Rich.valid 63 z10 d10=true:=by decide +kernel
private theorem p10:pass z10 (.normal d10)=true:=decide_eq_true (H14Rich.validSound 63 z10 d10 t10)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d11:H14Detailed.Data:=⟨[⟨819,13,261272,⟨2,[(51,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1835,2,346144,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10400,6,2162752,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,4402160,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14528,5,110942,⟨2,[(95,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14544,2,1377236,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14544,5,1117709,⟨2,[(95,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14784,5,221785,⟨2,[(95,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 0 87),157919),((.product 3 61),427567),((.product 4 95),573134),((.product 8 69),609515),((.product 8 70),1728236),((.product 8 83),1271153),((.product 8 88),213059),((.product 8 91),691046),((.product 8 92),25942),((.product 8 93),453889),((.product 11 79),524378),((.product 12 84),953715),((.product 12 90),163715),((.product 17 17),4458),((.product 17 19),210),((.product 17 34),4810),((.product 17 43),26697),((.product 17 47),7828),((.product 17 92),28349),((.product 18 53),79855),((.product 18 61),115125),((.product 18 82),140317),((.product 21 70),66990),((.product 23 82),3724),((.product 24 88),14098),((.product 25 43),74132),((.product 25 47),5868),((.product 25 92),9263),((.product 27 82),20204),((.product 30 82),22917),((.product 33 61),53478),((.product 34 53),96131),((.product 36 61),162184),((.product 36 82),254760),((.product 39 61),6629),((.product 39 88),5055),((.product 43 47),69498),((.product 43 82),230106),((.product 43 92),6626),((.product 46 88),634),((.product 47 90),4460),((.product 47 92),37826),((.product 48 82),238700),((.product 48 92),11366),((.product 52 91),19262),((.product 53 85),197539),((.product 53 90),177271),((.product 54 91),62858),((.product 55 57),61217),((.product 55 77),559703),((.product 55 80),46795),((.product 55 88),62595),((.product 57 69),60168),((.product 57 84),646333),((.product 57 90),25034),((.product 57 92),244638),((.product 58 91),19262),((.product 61 84),671958),((.product 61 89),213784),((.product 61 95),249989),((.product 63 88),94275),((.product 69 86),1049),((.product 70 86),18737),((.product 72 87),120883),((.product 77 88),2147206),((.product 78 83),606498),((.product 82 84),827304),((.product 82 95),268970),((.product 83 85),525),((.product 84 87),299825),((.product 84 88),329691),((.product 84 94),20530),((.product 85 88),47805),((.product 85 91),31429),((.product 86 92),2782),((.product 87 90),91751),((.product 87 92),12676),((.product 87 95),73812),((.product 88 89),35245),((.product 90 91),9631),((.product 94 95),20530),((.five 2457093918),15)]⟩
private def z11:Rows:=(((((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (flip (cutRow 14548))).push (cutRow 7372)).push (cutRow 3532)).push (cutRow 8260)).push (cutRow 14800)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t11:H14Rich.valid 63 z11 d11=true:=by decide +kernel
private theorem p11:pass z11 (.normal d11)=true:=decide_eq_true (H14Rich.validSound 63 z11 d11 t11)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d12:H14Detailed.Data:=⟨[⟨819,13,274,⟨2,[(51,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10400,6,3562,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,609,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,2464,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14640,7,3014,⟨2,[(82,2),(88,1)]⟩,⟨2,[(79,2),(95,1)]⟩⟩,⟨14672,7,77,⟨2,[(83,2),(88,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 4 78),288),((.product 8 55),395),((.product 8 69),84),((.product 8 70),679),((.product 8 93),615),((.product 11 55),371),((.product 11 69),53),((.product 11 93),540),((.product 12 54),444),((.product 14 70),10),((.product 15 95),3),((.product 17 53),29),((.product 18 82),243),((.product 18 84),5),((.product 19 95),6),((.product 25 53),166),((.product 25 90),45),((.product 26 70),39),((.product 26 84),23),((.product 33 61),11),((.product 33 95),18),((.product 34 90),5),((.product 34 95),11),((.product 36 53),26),((.product 36 82),230),((.product 36 95),21),((.product 38 70),29),((.product 39 95),2),((.product 42 83),108),((.product 43 90),119),((.product 44 53),97),((.product 44 70),279),((.product 44 82),304),((.product 44 90),107),((.product 47 82),387),((.product 47 84),27),((.product 48 70),85),((.product 48 82),5),((.product 48 90),67),((.product 49 84),41),((.product 49 88),61),((.product 51 54),586),((.product 51 85),244),((.product 54 55),49),((.product 54 66),342),((.product 54 88),58),((.product 54 91),218),((.product 55 85),102),((.product 57 84),80),((.product 58 84),61),((.product 61 86),155),((.product 69 78),143),((.product 69 85),249),((.product 69 87),9),((.product 69 92),296),((.product 70 87),12),((.product 73 84),176),((.product 75 78),118),((.product 77 88),1099),((.product 78 78),134),((.product 78 80),551),((.product 79 91),182),((.product 82 84),429),((.product 82 85),134),((.product 82 92),83),((.product 83 84),276),((.product 83 85),68),((.product 83 86),427),((.product 83 92),471),((.product 84 85),84),((.product 84 86),30),((.product 84 87),93),((.product 84 90),46),((.product 85 90),68),((.product 85 91),29),((.product 85 93),194),((.product 87 88),5),((.product 87 91),18),((.product 87 93),68),((.product 88 92),216),((.product 93 95),243)]⟩
private def z12:Rows:=(((((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (flip (cutRow 14548))).push (cutRow 7372)).push (cutRow 3532)).push (cutRow 8260)).push (flip (cutRow 14800))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t12:H14Rich.valid 63 z12 d12=true:=by decide +kernel
private theorem p12:pass z12 (.normal d12)=true:=decide_eq_true (H14Rich.validSound 63 z12 d12 t12)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d13:H14Detailed.Data:=⟨[⟨3276,13,11023439,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14752,6,20758978,⟨20,[(34,2),(41,2),(43,2),(45,2),(48,2),(84,5),(94,5)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,15705122,⟨20,[(34,2),(41,4),(47,2),(48,2),(84,5),(94,5)]⟩,⟨5,[(25,1)]⟩⟩,⟨14768,9,15916852,⟨20,[(34,2),(41,4),(47,2),(48,2),(84,5),(94,5)]⟩,⟨2,[(86,1)]⟩⟩,⟨14800,2,36595609,⟨20,[(34,2),(41,2),(42,2),(48,4),(84,5),(94,5)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 4 42),792629),((.product 8 25),4823772),((.product 8 86),5209400),((.product 11 94),1716492),((.product 14 17),243021),((.product 14 25),143492),((.product 14 87),1102344),((.product 14 88),415747),((.product 15 17),17961),((.product 15 43),124063),((.product 15 88),261454),((.product 16 47),234724),((.product 16 61),1963803),((.product 17 17),132337),((.product 17 19),225060),((.product 17 26),243021),((.product 17 34),1090525),((.product 17 48),275406),((.product 17 82),234119),((.product 17 84),1075510),((.product 17 94),3713388),((.product 18 43),108579),((.product 18 47),4622),((.product 18 88),9972),((.product 19 47),45996),((.product 19 77),1009951),((.product 19 80),454423),((.product 21 21),47619),((.product 21 25),353849),((.product 21 34),1844777),((.product 21 41),857143),((.product 21 47),53938),((.product 21 94),4991465),((.product 23 61),1579660),((.product 24 47),14162),((.product 25 26),161796),((.product 25 31),1115906),((.product 25 87),423050),((.product 25 89),137717),((.product 25 92),48090),((.product 25 94),2241741),((.product 26 43),317106),((.product 27 61),808978),((.product 27 87),425143),((.product 28 61),2147721),((.product 29 43),95439),((.product 31 47),824252),((.product 34 87),81845),((.product 35 88),514948),((.product 36 53),89805),((.product 37 88),171649),((.product 38 82),803078),((.product 41 53),405346),((.product 41 87),2615420),((.product 41 88),3814196),((.product 41 90),102525),((.product 41 94),276998),((.product 42 94),379523),((.product 43 94),1524876),((.product 44 61),8611),((.product 44 88),620542),((.product 45 55),850487),((.product 45 80),1937808),((.product 45 85),1223522),((.product 45 86),148936),((.product 45 87),251461),((.product 47 47),563892),((.product 47 89),149399),((.product 47 92),1026566),((.product 47 94),2612037),((.product 48 82),2552023),((.product 48 87),782219),((.product 49 87),139693),((.product 81 81),309153),((.product 85 87),199581),((.product 86 94),858246),((.five 2457095168),595)]⟩
private def z13:Rows:=((((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (flip (cutRow 14548))).push (cutRow 7372)).push (cutRow 3532)).push (flip (cutRow 8260))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t13:H14Rich.valid 63 z13 d13=true:=by decide +kernel
private theorem p13:pass z13 (.normal d13)=true:=decide_eq_true (H14Rich.validSound 63 z13 d13 t13)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d14:H14Detailed.Data:=⟨[⟨1823,5,893,⟨2,[(84,1)]⟩,⟨60,[(33,2),(39,2),(42,2),(44,10),(46,2),(48,2),(84,10),(88,5),(92,20),(93,15)]⟩⟩,⟨1823,6,5230,⟨2,[(84,1)]⟩,⟨60,[(33,2),(39,2),(41,4),(43,4),(44,4),(47,4),(84,10),(88,5),(92,20),(93,15)]⟩⟩,⟨3276,8,13265,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10400,6,13462,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,9184,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,39777,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,6,380,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,12,1454,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩,⟨14496,6,4713,⟨60,[(33,2),(39,2),(41,4),(43,4),(44,4),(47,4),(84,10),(88,5),(92,20),(93,15)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,8355,⟨60,[(33,2),(39,2),(42,2),(44,10),(46,2),(48,2),(84,10),(88,5),(92,20),(93,15)]⟩,⟨2,[(84,1)]⟩⟩,⟨15008,8,3287,⟨2,[(88,1),(92,1),(93,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 4 88),1290),((.product 4 89),3571),((.product 8 69),6122),((.product 8 91),8535),((.product 9 61),4902),((.product 12 84),6173),((.product 14 83),186),((.product 15 83),813),((.product 16 79),138),((.product 16 83),15),((.product 17 83),1904),((.product 17 88),123),((.product 18 70),1132),((.product 19 79),340),((.product 20 88),183),((.product 21 83),251),((.product 21 88),123),((.product 23 61),414),((.product 24 61),505),((.product 24 82),844),((.product 25 31),347),((.product 25 67),207),((.product 25 88),474),((.product 26 82),92),((.product 26 83),747),((.product 26 91),115),((.product 27 61),464),((.product 30 61),969),((.product 33 70),62),((.product 34 34),96),((.product 34 43),430),((.product 34 44),199),((.product 34 48),262),((.product 34 88),5),((.product 35 83),407),((.product 35 91),115),((.product 36 70),1193),((.product 37 82),593),((.product 38 61),505),((.product 38 82),431),((.product 40 82),2703),((.product 41 91),1444),((.product 42 83),1171),((.product 42 88),61),((.product 43 43),137),((.product 43 47),686),((.product 43 91),1129),((.product 44 44),81),((.product 44 47),369),((.product 44 48),67),((.product 44 91),1030),((.product 45 91),158),((.product 47 47),387),((.product 49 88),303),((.product 51 90),128),((.product 53 84),1998),((.product 55 90),2792),((.product 57 84),1977),((.product 61 84),2169),((.product 61 92),5599),((.product 67 84),773),((.product 67 92),4464),((.product 69 90),2792),((.product 70 90),1199),((.product 70 92),1922),((.product 70 93),3403),((.product 77 88),17813),((.product 78 78),4592),((.product 82 92),58),((.product 84 90),71),((.product 84 93),4390),((.product 90 93),1857),((.product 91 92),476),((.product 91 93),476)]⟩
private def z14:Rows:=(((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (flip (cutRow 14548))).push (cutRow 7372)).push (flip (cutRow 3532))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t14:H14Rich.valid 63 z14 d14=true:=by decide +kernel
private theorem p14:pass z14 (.normal d14)=true:=decide_eq_true (H14Rich.validSound 63 z14 d14 t14)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d15:H14Detailed.Data:=⟨[⟨1103,7,74,⟨2,[(87,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨1119,12,74,⟨2,[(86,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨2977,13,116,⟨2,[(69,2),(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10400,6,2199,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,5,1085,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10452,10,123,⟨2,[(93,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10452,12,1324,⟨2,[(93,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11056,7,172,⟨2,[(82,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11168,0,4629,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,4,83,⟨2,[(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨11168,12,123,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 2 61),37),((.product 2 83),312),((.product 4 84),31),((.product 4 93),179),((.product 8 70),2810),((.product 8 90),262),((.product 8 91),878),((.product 9 57),245),((.product 9 92),270),((.product 11 79),67),((.product 11 83),1018),((.product 11 91),61),((.product 13 61),110),((.product 15 88),2),((.product 16 88),4),((.product 18 82),108),((.product 20 61),114),((.product 21 91),96),((.product 23 88),1),((.product 24 61),23),((.product 25 47),38),((.product 27 61),47),((.product 28 61),55),((.product 28 82),156),((.product 28 87),11),((.product 30 82),47),((.product 31 82),152),((.product 33 61),154),((.product 33 87),3),((.product 35 82),76),((.product 35 87),15),((.product 37 82),23),((.product 38 61),78),((.product 38 82),56),((.product 39 61),29),((.product 41 79),7),((.product 41 88),124),((.product 42 88),91),((.product 43 47),31),((.product 43 91),68),((.product 44 83),75),((.product 44 91),68),((.product 47 47),30),((.product 47 48),5),((.product 47 87),1),((.product 48 48),4),((.product 48 87),38),((.product 48 91),99),((.product 49 88),8),((.product 53 56),31),((.product 53 70),132),((.product 54 54),116),((.product 55 56),116),((.product 55 80),116),((.product 56 56),255),((.product 57 70),294),((.product 57 77),270),((.product 57 84),441),((.product 61 84),219),((.product 70 92),8),((.product 70 93),265),((.product 77 88),1403),((.product 77 92),3),((.product 78 78),9),((.product 79 80),305),((.product 84 92),221),((.product 87 93),36),((.product 88 92),45),((.product 91 92),202),((.product 93 93),198)]⟩
private def z15:Rows:=(((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (flip (cutRow 14548))).push (flip (cutRow 7372))).push (cutRow 10452)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t15:H14Rich.valid 63 z15 d15=true:=by decide +kernel
private theorem p15:pass z15 (.normal d15)=true:=decide_eq_true (H14Rich.validSound 63 z15 d15 t15)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d16:H14Detailed.Data:=⟨[⟨2977,13,147,⟨2,[(69,2),(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨3276,12,671,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨7260,7,506,⟨2,[(82,2),(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10400,6,2994,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,5,535,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,2,1390,⟨50,[(18,2),(36,2),(42,2),(43,2),(44,8),(48,4),(84,10),(92,10),(94,15)]⟩,⟨2,[(93,1)]⟩⟩,⟨10912,6,43,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,2825,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,6,668,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,12,222,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 0 55),147),((.product 4 35),21),((.product 4 84),104),((.product 6 92),207),((.product 8 66),55),((.product 8 67),190),((.product 8 69),240),((.product 8 93),95),((.product 11 70),19),((.product 11 79),625),((.product 11 92),98),((.product 11 93),754),((.product 11 94),487),((.product 14 92),26),((.product 15 82),16),((.product 17 92),24),((.product 18 82),88),((.product 18 88),93),((.product 20 61),23),((.product 20 88),3),((.product 24 61),79),((.product 25 57),131),((.product 25 92),21),((.product 26 61),34),((.product 26 92),9),((.product 28 82),8),((.product 29 82),8),((.product 29 92),6),((.product 30 82),147),((.product 31 61),5),((.product 33 61),62),((.product 33 87),63),((.product 34 61),74),((.product 35 61),96),((.product 35 82),242),((.product 36 87),61),((.product 36 88),67),((.product 37 61),17),((.product 37 88),6),((.product 38 82),1),((.product 38 87),6),((.product 41 57),186),((.product 42 83),107),((.product 43 87),26),((.product 43 92),28),((.product 44 57),54),((.product 44 82),14),((.product 44 87),104),((.product 44 92),82),((.product 45 88),21),((.product 45 92),40),((.product 46 82),13),((.product 47 57),218),((.product 47 92),1),((.product 49 61),68),((.product 53 93),156),((.product 54 70),607),((.product 54 93),147),((.product 56 56),128),((.product 56 83),188),((.product 61 94),203),((.product 70 85),156),((.product 77 79),13),((.product 77 88),1144),((.product 78 78),268),((.product 79 82),534),((.product 80 84),276),((.product 80 94),38),((.product 83 83),38),((.product 84 87),149),((.product 87 94),41),((.product 92 92),66)]⟩
private def z16:Rows:=((((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (flip (cutRow 14548))).push (flip (cutRow 7372))).push (flip (cutRow 10452))).push (cutRow 3292)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t16:H14Rich.valid 63 z16 d16=true:=by decide +kernel
private theorem p16:pass z16 (.normal d16)=true:=decide_eq_true (H14Rich.validSound 63 z16 d16 t16)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d17:H14Detailed.Data:=⟨[⟨1119,7,4552846,⟨2,[(86,1)]⟩,⟨2,[(82,2),(88,1)]⟩⟩,⟨10400,6,34146341,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,56636374,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,12,4664439,⟨2,[(88,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 0 93),1463415),((.product 3 94),2276423),((.product 4 92),113710),((.product 8 70),24918699),((.product 8 84),3821138),((.product 8 90),3902439),((.product 8 91),650407),((.product 8 93),17804878),((.product 9 61),14520155),((.product 9 94),130193),((.product 12 94),4422653),((.product 18 70),2300813),((.product 18 82),816086),((.product 20 83),793543),((.product 21 67),268293),((.product 21 86),28455),((.product 23 61),214789),((.product 23 79),260539),((.product 24 61),341408),((.product 24 83),27676),((.product 25 34),432812),((.product 25 47),73665),((.product 25 48),443139),((.product 25 86),292422),((.product 25 92),11454),((.product 26 70),479675),((.product 26 88),361443),((.product 28 82),275318),((.product 30 88),93841),((.product 32 79),264271),((.product 32 83),2012933),((.product 33 61),2026284),((.product 34 43),661229),((.product 34 47),232789),((.product 34 93),203252),((.product 35 83),27676),((.product 36 83),2249528),((.product 37 61),84296),((.product 37 70),479675),((.product 37 82),275318),((.product 41 88),3900713),((.product 41 93),178862),((.product 43 47),2012951),((.product 43 86),3469360),((.product 43 93),1415804),((.product 44 47),97731),((.product 44 48),305847),((.product 44 86),392048),((.product 44 92),395050),((.product 44 93),73298),((.product 45 93),747967),((.product 46 83),96861),((.product 47 86),642918),((.product 48 82),1912623),((.product 48 93),145044),((.product 52 61),700526),((.product 52 90),406504),((.product 52 92),2276423),((.product 54 90),1056911),((.product 57 78),3739837),((.product 57 83),3816850),((.product 57 84),2926829),((.product 57 88),4225916),((.product 58 88),1863014),((.product 59 83),5525744),((.product 61 76),585037),((.product 61 84),5577347),((.product 61 85),5065710),((.product 61 88),9235050),((.product 62 90),406504),((.product 67 85),3739837),((.product 68 82),1793767),((.product 70 85),3211382),((.product 70 90),2154472),((.product 76 88),1393808),((.product 78 88),3806381),((.product 80 82),3291407),((.product 84 90),1422764),((.product 84 92),1178862),((.product 84 94),2292627),((.product 86 87),2731819),((.product 86 88),1331106),((.product 87 93),731707),((.product 88 94),2803820),((.product 90 90),1788618),((.product 93 94),406504),((.five 2554750168),73)]⟩
private def z17:Rows:=((((((base).push (flip (cutRow 11476))).push (flip (cutRow 14788))).push (flip (cutRow 14548))).push (flip (cutRow 7372))).push (flip (cutRow 10452))).push (flip (cutRow 3292))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t17:H14Rich.valid 63 z17 d17=true:=by decide +kernel
private theorem p17:pass z17 (.normal d17)=true:=decide_eq_true (H14Rich.validSound 63 z17 d17 t17)
private def tree:Chart:=(Chart.cut 11476 (Chart.cut 14753 (.normal d0) (Chart.cut 14752 (.normal d1) (.normal d2))) (Chart.cut 14788 (Chart.cut 1484 (Chart.cut 1996 (Chart.cut 10673 (.normal d3) (Chart.cut 14513 (.normal d4) (.normal d5))) (.normal d6)) (.normal d7)) (Chart.cut 14548 (Chart.cut 334 (Chart.cut 14753 (.normal d8) (.normal d9)) (.normal d10)) (Chart.cut 7372 (Chart.cut 3532 (Chart.cut 8260 (Chart.cut 14800 (.normal d11) (.normal d12)) (.normal d13)) (.normal d14)) (Chart.cut 10452 (.normal d15) (Chart.cut 3292 (.normal d16) (.normal d17)))))))
set_option maxRecDepth 8192 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩),p6⟩),p7⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p8,p9⟩),p10⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p11,p12⟩),p13⟩),p14⟩),(Bool.and_eq_true_iff.mpr ⟨p15,(Bool.and_eq_true_iff.mpr ⟨p16,p17⟩)⟩)⟩)⟩)⟩)⟩)
end Cert

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma baseEq:Cert.base=((((((baseOf 10400)).push (H14Detailed.cutRow 5919)).push (H14Packet.flip (H14Detailed.cutRow 11169))).push (H14Packet.flip (H14Detailed.cutRow 15264))).push (H14Packet.flip (H14Detailed.cutRow 11184))).push (H14Detailed.cutRow 11168):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
 intro w h p0 p1 p2 p3 p4
 apply convert
 apply H14Detailed.chartSound Cert.tree Cert.base Cert.checked w h.1.1
 · rw[baseEq];exact (pushStrict (pushStrict (pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ true w p0)) _ (massSide ⟨11169,by decide⟩ false w p1)) _ (massSide ⟨15264,by decide⟩ false w p2)) _ (massSide ⟨11184,by decide⟩ false w p3)) _ (massSide ⟨11168,by decide⟩ true w p4))
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1.H3 := OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H3.Actual.closed
