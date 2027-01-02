import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2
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
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(1,16383,-2,5919),(-1,16383,2,11169),(-1,16383,2,15264),(1,16383,-2,11184)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1807,5,1369304,⟨2,[(84,1)]⟩,⟨2,[(79,2),(85,1),(87,1),(89,1)]⟩⟩,⟨1807,6,1257038,⟨2,[(84,1)]⟩,⟨2,[(85,1),(87,1),(89,1)]⟩⟩,⟨1884,1,231060,⟨2,[(57,2),(87,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10416,6,669917,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,405619,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10657,9,800000,⟨2,[(89,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,0,2387848,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14496,6,334041,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14528,5,463194,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,6,493768,⟨2,[(85,1),(87,1),(89,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨14768,9,1588212,⟨2,[(85,1),(87,1),(89,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 4 60),231060),((.product 7 79),171354),((.product 7 85),1160459),((.product 7 87),668133),((.product 7 89),694313),((.product 8 55),24251),((.product 8 66),1784859),((.product 8 67),2857401),((.product 8 69),487823),((.product 11 55),172984),((.product 12 85),558),((.product 16 79),95360),((.product 17 87),13894),((.product 19 61),25083),((.product 23 79),3115),((.product 24 79),95360),((.product 24 87),49),((.product 25 61),241977),((.product 27 61),2430),((.product 27 79),36107),((.product 30 79),84408),((.product 34 79),39222),((.product 36 82),116593),((.product 37 87),4795),((.product 43 79),16808),((.product 44 61),129228),((.product 44 79),155275),((.product 45 79),123630),((.product 47 61),23319),((.product 48 89),201383),((.product 49 57),76277),((.product 49 87),929),((.product 51 82),63659),((.product 53 63),527318),((.product 53 69),800000),((.product 53 82),269968),((.product 53 88),263659),((.product 53 89),65042),((.product 54 86),121424),((.product 54 87),40211),((.product 55 78),627016),((.product 56 57),138043),((.product 57 59),128018),((.product 57 75),128018),((.product 57 85),109958),((.product 57 86),34860),((.product 57 87),185305),((.product 57 88),64009),((.product 57 89),375349),((.product 61 86),11494),((.product 61 88),6076),((.product 61 89),270166),((.product 62 87),23727),((.product 78 87),275429),((.product 80 87),918495),((.product 82 89),236173),((.product 83 85),612776),((.product 83 87),325361),((.product 85 86),28743),((.product 86 86),30356),((.product 86 87),229685),((.product 87 87),199329),((.product 87 88),123),((.five 2554750168),6)]⟩
private def z0:Rows:=((base).push (cutRow 14788)).push (cutRow 14753)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 63 z0 d0=true:=by decide +kernel
private theorem p0:pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 63 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1807,5,14358440,⟨2,[(84,1)]⟩,⟨2,[(79,2),(90,1)]⟩⟩,⟨1807,6,7130708,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1823,5,2279241,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1823,6,6144654,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨2977,13,2608696,⟨2,[(69,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10416,6,7997549,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,4446895,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,27652174,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14528,5,3654625,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14752,0,7442064,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14768,0,13601414,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14768,6,2683539,⟨2,[(90,1)]⟩,⟨5,[(25,1)]⟩⟩],[((.product 4 56),252707),((.product 4 60),7190583),((.product 4 62),5927465),((.product 4 75),828740),((.product 4 76),4694153),((.product 4 89),2143565),((.product 4 90),9414775),((.product 7 85),550725),((.product 7 90),4589372),((.product 8 66),16845289),((.product 8 67),8347826),((.product 8 69),10661957),((.product 8 88),7585217),((.product 9 87),9662),((.product 11 87),1632850),((.product 17 88),169217),((.product 18 61),117874),((.product 18 69),1304348),((.product 18 83),763725),((.product 18 88),100348),((.product 20 82),661712),((.product 21 88),169217),((.product 24 83),99347),((.product 25 61),2164251),((.product 25 89),64734),((.product 28 79),100856),((.product 29 79),335873),((.product 32 83),215412),((.product 33 83),695934),((.product 33 89),155634),((.product 34 61),539130),((.product 34 83),732104),((.product 34 89),100348),((.product 36 83),706126),((.product 37 83),200203),((.product 40 82),169692),((.product 41 88),194664),((.product 42 88),359856),((.product 44 82),54560),((.product 44 89),258994),((.product 45 88),216495),((.product 47 82),1309867),((.product 47 88),138029),((.product 48 83),882178),((.product 53 54),231884),((.product 53 85),840580),((.product 54 55),1449275),((.product 54 61),202899),((.product 54 66),1101449),((.product 55 77),2529618),((.product 55 78),3789222),((.product 57 61),1681159),((.product 57 84),840580),((.product 59 78),6318841),((.product 62 82),1352738),((.product 63 80),1391304),((.product 63 86),396135),((.product 69 82),288062),((.product 69 86),3347826),((.product 69 89),5082409),((.product 77 83),882124),((.product 77 87),13497585),((.product 81 90),3275362),((.product 82 84),2426665),((.product 82 85),3315225),((.product 83 90),1174511),((.product 85 86),657005),((.product 85 89),579710),((.product 86 88),448937),((.product 86 90),1038647),((.product 89 89),1459275),((.five 2457093903),42)]⟩
private def z1:Rows:=(((base).push (cutRow 14788)).push (flip (cutRow 14753))).push (cutRow 14768)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
private theorem p1:pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1103,7,261,⟨2,[(90,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨1823,5,980,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5214,0,22,⟨2,[(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5391,6,608,⟨2,[(84,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨10400,6,1568,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,1242,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,12,2449,⟨2,[(87,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,0,2297,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14528,5,30,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,5,73,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14640,7,469,⟨2,[(82,2),(87,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 1 87),348),((.product 1 90),157),((.product 2 75),578),((.product 4 60),1048),((.product 4 77),961),((.product 4 78),326),((.product 4 84),485),((.product 4 87),255),((.product 4 88),239),((.product 8 55),269),((.product 8 69),4613),((.product 8 82),672),((.product 8 87),271),((.product 8 88),343),((.product 8 90),1211),((.product 9 60),98),((.product 9 69),265),((.product 9 77),206),((.product 9 84),243),((.product 11 59),200),((.product 11 75),214),((.product 11 87),835),((.product 11 88),211),((.product 15 82),49),((.product 17 88),3),((.product 18 82),101),((.product 23 54),64),((.product 23 79),113),((.product 26 82),38),((.product 27 54),42),((.product 27 78),28),((.product 27 79),49),((.product 27 85),60),((.product 31 82),5),((.product 33 54),10),((.product 33 88),10),((.product 34 85),58),((.product 35 82),58),((.product 37 82),49),((.product 44 47),5),((.product 47 48),9),((.product 47 85),151),((.product 48 82),157),((.product 54 59),321),((.product 54 75),641),((.product 54 86),267),((.product 54 87),478),((.product 54 88),403),((.product 57 86),44),((.product 58 86),22),((.product 58 87),315),((.product 58 90),49),((.product 59 78),14),((.product 59 84),140),((.product 61 88),69),((.product 62 82),345),((.product 62 86),114),((.product 62 88),23),((.product 63 77),43),((.product 63 79),9),((.product 69 69),138),((.product 69 78),138),((.product 69 83),159),((.product 69 84),78),((.product 69 86),22),((.product 71 88),23),((.product 72 88),272),((.product 75 84),96),((.product 79 88),439),((.product 80 87),100),((.product 82 89),232),((.product 84 84),178),((.product 84 90),306),((.product 85 86),165),((.product 85 87),50),((.product 85 88),25),((.product 85 89),17),((.product 85 90),110),((.product 86 86),40),((.product 86 90),63),((.product 88 88),18),((.product 90 90),45)]⟩
private def z2:Rows:=(((base).push (cutRow 14788)).push (flip (cutRow 14753))).push (flip (cutRow 14768))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
private theorem p2:pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1807,5,54937759,⟨2,[(84,1)]⟩,⟨2,[(79,2),(90,1)]⟩⟩,⟨1807,6,113360996,⟨2,[(84,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1819,5,83485477,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10416,6,86768139,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10448,5,105431032,⟨100000,[(14,3750),(24,3750),(44,16250),(48,3750),(49,1250),(86,15625),(87,25000),(90,15625)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,6,19546111,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,254107884,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14532,8,95767635,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14752,6,83487588,⟨2,[(90,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14768,9,103107380,⟨2,[(90,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 4 60),83485477),((.product 4 63),19419087),((.product 4 84),110894874),((.product 4 88),4845),((.product 7 54),6804979),((.product 7 83),10124481),((.product 7 90),35649821),((.product 8 66),208464730),((.product 11 69),1962440),((.product 12 89),43173003),((.product 16 61),1983911),((.product 17 70),7701245),((.product 18 82),53112),((.product 18 87),214290),((.product 22 61),1983911),((.product 22 87),846473),((.product 25 61),768820),((.product 25 70),1925311),((.product 26 82),4850215),((.product 29 82),1440664),((.product 31 82),822450),((.product 35 82),203391),((.product 36 82),8663421),((.product 36 87),2009776),((.product 37 82),4646823),((.product 38 87),783402),((.product 40 87),63071),((.product 42 59),9626556),((.product 44 61),3498602),((.product 44 82),6033588),((.product 47 82),2812040),((.product 49 82),996273),((.product 53 69),16597510),((.product 53 70),17925311),((.product 53 75),16597510),((.product 53 77),51120332),((.product 53 84),9946226),((.product 53 87),5768546),((.product 53 90),9122491),((.product 54 86),30705394),((.product 54 87),21799918),((.product 55 77),6141079),((.product 55 89),7385892),((.product 57 63),4481328),((.product 57 69),21078838),((.product 57 70),78174274),((.product 57 75),16597510),((.product 57 84),20090183),((.product 57 87),15502075),((.product 57 90),35659031),((.product 59 77),18091286),((.product 59 81),17261411),((.product 59 83),23236515),((.product 59 88),42987552),((.product 61 84),42195572),((.product 61 88),39233636),((.product 66 77),4178639),((.product 66 88),23583095),((.product 67 88),43651452),((.product 67 89),90290456),((.product 69 89),30968988),((.product 77 86),5194109),((.product 77 87),132563404),((.product 78 86),2343127),((.product 78 87),2027774),((.product 79 80),1659751),((.product 80 80),6141079),((.product 81 83),995851),((.product 82 90),87766723),((.product 83 88),2323651),((.product 84 88),6141079),((.product 85 86),17053942),((.product 85 87),6153983),((.product 86 86),7676349),((.product 86 87),7676349),((.product 86 88),9172547),((.product 86 90),7298299),((.product 87 88),9172547),((.five 2554750168),145)]⟩
private def z3:Rows:=(((base).push (flip (cutRow 14788))).push (cutRow 14532)).push (cutRow 14768)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 63 z3 d3=true:=by decide +kernel
private theorem p3:pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 63 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1103,7,4899,⟨2,[(90,1)]⟩,⟨2,[(82,2),(87,1)]⟩⟩,⟨1819,5,3067,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1823,5,5967,⟨2,[(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5391,6,3270,⟨2,[(84,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5899,5,4786,⟨2,[(84,1)]⟩,⟨2,[(86,1),(87,1),(89,1)]⟩⟩,⟨10400,6,23648,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,6560,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10672,12,16250,⟨2,[(87,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10928,6,568,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,25549,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14528,5,2370,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14532,5,1073,⟨2,[(89,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨14640,7,1993,⟨2,[(82,2),(87,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 1 55),83),((.product 1 90),545),((.product 2 59),5673),((.product 4 60),7202),((.product 4 75),993),((.product 4 84),1000),((.product 7 54),414),((.product 7 58),351),((.product 8 69),17481),((.product 8 70),6863),((.product 8 82),9488),((.product 8 86),1224),((.product 9 77),1135),((.product 11 59),298),((.product 11 69),1850),((.product 11 87),5480),((.product 15 82),352),((.product 16 82),212),((.product 17 82),58),((.product 18 59),118),((.product 18 66),153),((.product 18 67),343),((.product 18 70),99),((.product 18 75),266),((.product 18 82),482),((.product 18 87),474),((.product 20 75),241),((.product 21 87),402),((.product 21 90),109),((.product 22 66),307),((.product 22 67),60),((.product 22 87),587),((.product 23 90),282),((.product 25 69),143),((.product 25 86),489),((.product 26 59),213),((.product 26 69),48),((.product 26 86),97),((.product 27 59),39),((.product 27 90),148),((.product 28 75),197),((.product 28 82),628),((.product 29 90),67),((.product 31 82),1558),((.product 31 90),196),((.product 33 86),367),((.product 35 69),355),((.product 35 82),854),((.product 36 82),115),((.product 37 70),60),((.product 37 75),197),((.product 42 70),677),((.product 43 82),717),((.product 44 59),32),((.product 44 70),312),((.product 44 82),288),((.product 45 87),69),((.product 48 82),1117),((.product 54 67),2744),((.product 55 85),807),((.product 55 89),841),((.product 59 63),1163),((.product 59 73),1065),((.product 59 84),2674),((.product 59 89),1132),((.product 67 85),1167),((.product 67 89),487),((.product 70 89),1592),((.product 75 84),818),((.product 75 85),283),((.product 75 89),811),((.product 77 81),5236),((.product 77 84),84),((.product 77 87),7024),((.product 80 87),397),((.product 84 84),1963),((.product 84 88),2),((.product 84 90),2033),((.product 85 86),1937),((.product 86 86),42),((.product 86 89),81),((.product 87 90),417)]⟩
private def z4:Rows:=(((base).push (flip (cutRow 14788))).push (cutRow 14532)).push (flip (cutRow 14768))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
private theorem p4:pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1823,5,231362,⟨2,[(84,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10400,6,1068667,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,1113096,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,636934,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,4478747,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14528,2,1235597,⟨2,[(91,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14528,5,1235597,⟨2,[(91,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 3 4),231362),((.product 4 63),50586),((.product 4 77),993553),((.product 4 83),187512),((.product 4 85),232859),((.product 4 91),736524),((.product 7 75),99199),((.product 8 17),1140),((.product 8 25),47252),((.product 8 33),27698),((.product 8 47),102526),((.product 8 70),4177680),((.product 8 83),1528805),((.product 8 88),243456),((.product 8 89),1684510),((.product 9 87),59448),((.product 11 79),366689),((.product 12 84),487319),((.product 16 82),12199),((.product 17 33),3584),((.product 17 88),22597),((.product 18 61),125591),((.product 18 82),121045),((.product 21 69),19227),((.product 22 53),34985),((.product 24 82),12199),((.product 25 33),1857),((.product 25 43),95393),((.product 25 47),28479),((.product 27 82),17705),((.product 28 53),13227),((.product 31 87),8910),((.product 33 82),102215),((.product 34 82),26744),((.product 34 87),6358),((.product 36 82),102268),((.product 39 61),125591),((.product 39 82),22336),((.product 39 87),7950),((.product 43 47),25894),((.product 43 82),514696),((.product 47 82),153329),((.product 53 58),7042),((.product 53 69),237689),((.product 53 75),181967),((.product 53 84),341073),((.product 53 85),49446),((.product 53 89),595),((.product 53 90),124050),((.product 54 83),100424),((.product 55 77),528959),((.product 55 87),143593),((.product 57 58),115834),((.product 57 70),363423),((.product 57 75),49701),((.product 57 84),770730),((.product 57 89),262226),((.product 57 90),57917),((.product 58 87),1633),((.product 61 84),762311),((.product 61 87),155432),((.product 61 89),22597),((.product 61 91),351227),((.product 69 86),102363),((.product 69 87),186508),((.product 70 86),115681),((.product 75 86),99199),((.product 77 87),2071014),((.product 79 85),26994),((.product 80 87),214795),((.product 80 91),88840),((.product 81 83),644793),((.product 82 84),592028),((.product 82 85),467466),((.product 82 91),514698),((.product 83 89),22597),((.product 84 86),66107),((.product 86 89),35243),((.product 87 89),16389),((.product 87 90),816),((.five 2457093918),13)]⟩
private def z5:Rows:=((((base).push (flip (cutRow 14788))).push (flip (cutRow 14532))).push (cutRow 6604)).push (cutRow 14784)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 63 z5 d5=true:=by decide +kernel
private theorem p5:pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 63 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨6340,13,213,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10400,6,3338,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10432,5,1397,⟨5,[(44,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,12,1412,⟨2,[(87,1)]⟩,⟨2,[(79,2),(91,1)]⟩⟩,⟨10688,12,258,⟨2,[(79,2),(87,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11168,0,1919,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨14640,7,891,⟨2,[(82,2),(87,1)]⟩,⟨2,[(79,2),(91,1)]⟩⟩,⟨14656,7,42,⟨2,[(83,2),(87,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14672,7,530,⟨2,[(83,2),(87,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 2 69),109),((.product 2 89),107),((.product 3 54),484),((.product 3 85),120),((.product 4 55),66),((.product 4 81),152),((.product 4 83),56),((.product 5 91),301),((.product 7 54),276),((.product 7 58),161),((.product 7 75),50),((.product 8 69),328),((.product 8 70),212),((.product 8 89),959),((.product 8 90),523),((.product 9 54),114),((.product 9 56),109),((.product 9 58),109),((.product 9 75),109),((.product 9 91),93),((.product 11 89),429),((.product 11 90),213),((.product 12 75),111),((.product 15 90),11),((.product 18 90),14),((.product 21 91),5),((.product 23 79),7),((.product 25 58),79),((.product 25 75),88),((.product 25 83),45),((.product 25 90),41),((.product 25 91),133),((.product 26 83),60),((.product 26 90),19),((.product 27 91),11),((.product 31 54),49),((.product 32 91),3),((.product 34 85),68),((.product 35 82),102),((.product 35 83),95),((.product 35 90),7),((.product 36 90),1),((.product 37 83),19),((.product 37 90),12),((.product 41 75),87),((.product 43 75),28),((.product 43 91),141),((.product 44 58),10),((.product 44 83),240),((.product 44 91),94),((.product 45 58),87),((.product 45 90),11),((.product 47 82),281),((.product 47 85),28),((.product 47 91),97),((.product 48 58),90),((.product 48 75),62),((.product 48 85),14),((.product 49 61),30),((.product 54 67),509),((.product 54 84),135),((.product 54 87),166),((.product 54 89),325),((.product 56 87),55),((.product 58 84),45),((.product 60 84),112),((.product 61 61),5),((.product 61 79),63),((.product 70 85),378),((.product 75 84),134),((.product 77 77),287),((.product 77 78),249),((.product 77 87),905),((.product 80 84),221),((.product 84 84),111),((.product 84 89),55),((.product 85 87),82),((.product 85 89),299)]⟩
private def z6:Rows:=((((base).push (flip (cutRow 14788))).push (flip (cutRow 14532))).push (cutRow 6604)).push (flip (cutRow 14784))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 63 z6 d6=true:=by decide +kernel
private theorem p6:pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 63 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨2977,13,6574330,⟨2,[(69,2),(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10400,6,195410306,⟨5,[(43,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10416,6,104921332,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10656,6,55347609,⟨2,[(87,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨11168,0,588382486,⟨2,[(87,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨11168,12,49363938,⟨2,[(87,1)]⟩,⟨2,[(86,1)]⟩⟩],[((.product 1 89),16424730),((.product 4 15),12347861),((.product 4 16),14590550),((.product 4 24),8395314),((.product 4 28),1331806),((.product 4 41),80907183),((.product 4 42),36295245),((.product 4 49),16826498),((.product 4 71),1881928),((.product 7 85),664810),((.product 8 58),22368283),((.product 8 69),72526477),((.product 8 70),359694043),((.product 8 88),10046234),((.product 8 89),150315752),((.product 9 83),54297556),((.product 10 55),869819),((.product 10 58),15679143),((.product 10 87),12064820),((.product 10 89),17596861),((.product 12 85),1865294),((.product 15 83),9719544),((.product 16 70),7968564),((.product 16 83),835759),((.product 16 89),4141645),((.product 17 70),1667742),((.product 18 61),4030411),((.product 18 70),3328969),((.product 18 82),16725169),((.product 18 89),192409),((.product 21 70),1609168),((.product 21 79),2128814),((.product 21 83),1901910),((.product 22 82),12734675),((.product 22 87),769759),((.product 25 34),1920320),((.product 25 43),9496349),((.product 25 44),3910807),((.product 25 47),8255853),((.product 26 83),1216229),((.product 26 87),282545),((.product 27 90),2194137),((.product 28 61),8217394),((.product 28 83),7914723),((.product 29 79),8519677),((.product 33 61),8617629),((.product 34 34),499872),((.product 34 47),2163462),((.product 34 48),1801816),((.product 34 85),1097295),((.product 34 87),650559),((.product 35 82),13312394),((.product 37 83),8917540),((.product 38 61),4503518),((.product 38 70),33086),((.product 38 90),34548),((.product 39 61),7199889),((.product 39 83),6011243),((.product 40 61),1124056),((.product 40 90),1214121),((.product 42 83),10140334),((.product 42 87),3729855),((.product 43 47),5176874),((.product 43 89),13862718),((.product 43 90),693016),((.product 44 47),6728823),((.product 44 61),1439042),((.product 44 85),216212),((.product 44 90),276156),((.product 46 61),7846583),((.product 47 47),9427516),((.product 47 89),3619335),((.product 48 61),8187985),((.product 53 56),13811330),((.product 53 76),7709826),((.product 53 84),49692270),((.product 57 63),19406202),((.product 57 75),326686),((.product 57 76),17916989),((.product 57 84),59014685),((.product 57 87),5444751),((.product 58 70),17797843),((.product 61 84),65965909),((.product 61 87),5254408),((.product 70 88),31527340),((.product 70 90),19573383),((.product 77 87),277128186),((.product 81 87),19708671),((.product 85 86),4490741),((.product 85 90),1093255),((.product 86 89),8547195),((.product 87 87),3905469),((.product 89 90),20920393),((.square #[4,-4,10,-8,0,2,2,-9,12,-10,3,-6,-9,10]),101622),((.square #[-2,-3,-6,-6,0,3,3,7,-10,12,9,-3,7,-6]),70532),((.five 2544984543),119)]⟩
private def z7:Rows:=(((base).push (flip (cutRow 14788))).push (flip (cutRow 14532))).push (flip (cutRow 6604))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 63 z7 d7=true:=by decide +kernel
private theorem p7:pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 63 z7 d7 t7)
private def tree:Chart:=(Chart.cut 14788 (Chart.cut 14753 (.normal d0) (Chart.cut 14768 (.normal d1) (.normal d2))) (Chart.cut 14532 (Chart.cut 14768 (.normal d3) (.normal d4)) (Chart.cut 6604 (Chart.cut 14784 (.normal d5) (.normal d6)) (.normal d7))))
set_option maxRecDepth 8192 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩),p7⟩)⟩)⟩)
end Cert

namespace Actual
open H14Moment H14Packet H14Detailed H14ProfileBridge42
lemma baseEq:Cert.base=(((((baseOf 10400)).push (H14Detailed.cutRow 5919)).push (H14Packet.flip (H14Detailed.cutRow 11169))).push (H14Packet.flip (H14Detailed.cutRow 15264))).push (H14Detailed.cutRow 11184):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
 intro w h p0 p1 p2 p3
 apply convert
 apply H14Detailed.chartSound Cert.tree Cert.base Cert.checked w h.1.1
 · rw[baseEq];exact (pushStrict (pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ true w p0)) _ (massSide ⟨11169,by decide⟩ false w p1)) _ (massSide ⟨15264,by decide⟩ false w p2)) _ (massSide ⟨11184,by decide⟩ true w p3))
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1.H2 := OMA.P_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2.Actual.closed
