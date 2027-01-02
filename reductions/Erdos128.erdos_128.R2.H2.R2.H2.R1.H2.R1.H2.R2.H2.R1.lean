import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib
/-
All higher indices in the positive-width core-mass interval [8/17,1/2], every
real core fibre distribution, eight equal outer fibre sizes, incomplete graph
blow-ups, and odd orders. A monotone cut determines a fourteen-site envelope.
Its checked finite rational half allocations combine through fractional pullback;
no assumption on the edge densities between the three core colours is used.
The two children are the smaller core band and the genuinely unequal periphery
in the upper band; both exclude this proved set of instances. Not full
Erdős #128 or all unrestricted higher Vega weights. Credit @sanchan for the Vega
host, @sbeurms (#191470) for the aggregate reduction, @damred for the earlier
rooted-neighbourhood approach and the independent temporal certificate. Graph
rounding adapted from @bigdegenenergy and @damred (#260573). Compare Bedenknecht,
Mota, Reiher and Schacht (arXiv:1609.05712) on the Andrásfai core.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1
open scoped Classical
namespace VegaChronBudgetJan2
open Finset
private abbrev S := Fin 14
private def adj (i j:S) : Bool :=
  if i.val<6 ∧ j.val<6 then
    if i.val/3=j.val/3 then decide (i.val%3≠ j.val%3)
    else if i.val<3 then decide (j.val%3=(i.val+1)%3) else decide (i.val%3=(j.val+1)%3)
  else if i.val<6 then decide (j.val<12 ∧ (j.val-6)%3=i.val%3)
  else if j.val<6 then decide (i.val<12 ∧ (i.val-6)%3=j.val%3)
  else if i.val<12 ∧ j.val<12 then decide (((i.val-6+1)%6=j.val-6) ∨ ((j.val-6+1)%6=i.val-6))
  else if i.val<12 then decide (j.val=12+(i.val-6)%2)
  else if j.val<12 then decide (i.val=12+(j.val-6)%2)
  else decide (i≠ j)
private def key (i:S) : Fin 7 := ⟨min i.val 6,by omega⟩
private def slot (a b c d e f t:ℝ) : Fin 7→ℝ := ![a,b,c,d,e,f,t]
private def good (C:Fin 7→ℝ) : Prop :=
  ∃ x:S→ℝ,(∀i,0≤ x i ∧ x i≤ C (key i)) ∧ (∑i,x i)=1/2 ∧
    25*(∑i,∑j,if adj i j then x i*x j else 0)≤1

private def readN (a:Array ℕ) {n:ℕ} (i:Fin n) : ℕ := a[i.val]?.getD 0
private def check (D:ℕ) (cap x:Array ℕ) : Bool := decide (
    0< D ∧ (∀i:S,readN x i≤ readN cap (key i)) ∧
    2*(∑i:S,readN x i)=D ∧
    25*(∑i:S,∑j:S,if adj i j then readN x i*readN x j else 0)≤ D^2)

theorem certified (D:ℕ) (c a:Array ℕ) (yes:check D c a=true) (C:Fin 7→ℝ)
    (bound:∀j,(readN c j:ℝ)≤(D:ℝ)*C j) : good C := by
  obtain ⟨dp,box,sz,pay⟩ := of_decide_eq_true yes
  let f:S→ℝ := fun i=>(readN a i:ℝ)/(D:ℝ)
  have pd:(0:ℝ)< D:=by exact_mod_cast dp
  refine ⟨f,?_,?_,?_⟩
  · intro i
    have le:(readN a i:ℝ)≤(readN c (key i):ℝ):=by exact_mod_cast box i
    exact ⟨div_nonneg (Nat.cast_nonneg _) pd.le,(div_le_iff₀ pd).mpr (by simpa only[mul_comm (C _) (D:ℝ)] using le.trans (bound _))⟩
  · have eq:(2:ℝ)*(∑i:S,(readN a i:ℝ))=D:=by exact_mod_cast sz
    dsimp only[f];rw[←Finset.sum_div,div_eq_div_iff pd.ne' (by norm_num : (2:ℝ)≠0)];linarith
  · have t (i j:S) : (D:ℝ)^2*(if adj i j then f i*f j else 0)=
        ((if adj i j then readN a i*readN a j else 0:ℕ):ℝ) := by
      by_cases h:adj i j=true
      · simp only[h,ite_true,f,Nat.cast_mul];field_simp
      · simp [h]
    have eq : (D:ℝ)^2*(∑i:S,∑j:S,if adj i j then f i*f j else 0)=
        ((∑i:S,∑j:S,if adj i j then readN a i*readN a j else 0:ℕ):ℝ) := by
      simp only [Finset.mul_sum,t,Nat.cast_sum]
    have pay' : (25:ℝ)*((∑i:S,∑j:S,if adj i j then readN a i*readN a j else 0:ℕ):ℝ)≤(D:ℝ)^2 := by exact_mod_cast pay
    rw [←eq] at pay'
    exact (le_of_mul_le_mul_left (a:=(D:ℝ)^2) (by nlinarith only [pay']) (sq_pos_of_pos pd))

theorem slot_bound (D:ℕ)(c a:Array ℕ)(yes:check D c a=true)
    (x₀ x₁ x₂ y₀ y₁ y₂ t:ℝ)
    (b₀:(readN c (0:Fin 7):ℝ)≤ D*x₀) (b₁:(readN c (1:Fin 7):ℝ)≤ D*x₁)
    (b₂:(readN c (2:Fin 7):ℝ)≤ D*x₂) (b₃:(readN c (3:Fin 7):ℝ)≤ D*y₀)
    (b₄:(readN c (4:Fin 7):ℝ)≤ D*y₁) (b₅:(readN c (5:Fin 7):ℝ)≤ D*y₂)
    (b₆:(readN c (6:Fin 7):ℝ)≤ D*t) : good (slot x₀ x₁ x₂ y₀ y₁ y₂ t) := by
  apply certified D c a yes
  intro j
  rcases j with ⟨j,hj⟩
  interval_cases j <;> assumption
end VegaChronBudgetJan2

namespace VegaClockMedianJan2
open Finset
private def massBefore {V:Type} [Fintype V] (w:V→ℝ) (clock:V→ℕ) (k:ℕ) : ℝ :=
  ∑ v, if clock v< k then w v else 0
private def rate (t:ℕ) (f:ℝ) (s:ℕ) : ℝ := if s< t then 1 else if s=t then f else 0
lemma rate_box (t s:ℕ) (f:ℝ) (f0:0≤ f) (f1:f≤1) : 0≤ rate t f s ∧ rate t f s≤1 := by
  unfold rate;split_ifs <;> constructor <;> linarith
lemma ordered (t:ℕ) (f:ℝ) (u v:ℕ) (e:u< v) (hu:0<1-rate t f u) (hv:0< rate t f v) : False := by
  have a:t≤ u:=by by_contra! h;simp [rate,h] at hu
  have b:v≤ t:=by by_contra! h;simp [rate,not_lt_of_ge h.le,ne_of_gt h] at hv
  omega

theorem quantile {V:Type} [Fintype V] (w:V→ℝ) (clock:V→ℕ) (wn:∀v,0≤ w v) (mu:ℝ)
    (mz:0≤ mu) (ms:mu≤∑v,w v) :
    ∃t:ℕ,∃f:ℝ,0≤ f ∧ f≤1 ∧ ∑v,w v*rate t f (clock v)=mu := by
  classical
  by_cases z:mu=0
  · exact ⟨0,0,by norm_num,by norm_num,by simp [rate,z]⟩
  let L:=∑v,clock v
  have up (v:V):clock v< L+1:=by
    have le:clock v≤ L:=Finset.single_le_sum (f:=clock) (fun _ _=> Nat.zero_le _) (mem_univ v)
    omega
  have endp:massBefore w clock (L+1)=∑v,w v:=by unfold massBefore;simp only [if_pos (up _)]
  have ex:∃k,mu≤ massBefore w clock k:=⟨L+1,endp.symm ▸ ms⟩
  let k:=Nat.find ex
  have pos:0< k:=by
    by_contra! bad
    have e:k=0:=by omega
    have c:mu≤ massBefore w clock k:=Nat.find_spec ex
    rw [e] at c;simp [massBefore] at c;exact z (le_antisymm c mz)
  let t:=k-1
  have lt:t< k:=by unfold t;omega
  have hi:mu≤ massBefore w clock (t+1):=by
    have e:t+1=k:=by unfold t;omega
    rw [e];exact Nat.find_spec ex
  have lo:massBefore w clock t< mu:=lt_of_not_ge (Nat.find_min ex lt)
  let f:=(mu-massBefore w clock t)/(massBefore w clock (t+1)-massBefore w clock t)
  have dp:0< massBefore w clock (t+1)-massBefore w clock t:=by linarith
  have f0:0≤ f:=div_nonneg (by linarith) dp.le
  have f1:f≤1:=(div_le_one dp).mpr (by linarith)
  have rel (v:V) : w v*rate t f (clock v) =
      (if clock v< t then w v else 0)+f*((if clock v< t+1 then w v else 0)-(if clock v< t then w v else 0)) := by
    rcases lt_trichotomy (clock v) t with h|h|h
    · simp [rate,h,(by omega:clock v< t+1)]
    · simp [rate,h,mul_comm]
    · have k : ¬clock v< t+1 := by omega
      simp only [rate,if_neg (not_lt_of_ge h.le),if_neg (ne_of_gt h),if_neg k,mul_zero,sub_zero,add_zero]
  refine ⟨t,f,f0,f1,?_⟩
  simp_rw [rel];rw [sum_add_distrib,←mul_sum,sum_sub_distrib]
  change massBefore w clock t+f*(massBefore w clock (t+1)-massBefore w clock t)=mu
  dsimp only [f];field_simp;ring
end VegaClockMedianJan2

namespace VegaChronLabelsJan2
open Finset VegaChronBudgetJan2
private def core (i:Fin 3) (late:Bool) : S := ⟨(if late then 3 else 0)+i.val,by have := i.isLt;split_ifs <;> omega⟩
private def out (p:Fin 8) : S := ⟨6+p.val,by have := p.isLt;omega⟩
private def same (i:Fin 3) (p:Fin 8) : Bool := decide (p.val<6 ∧ p.val%3=i.val)
private def tail (p q:Fin 8) : Bool := adj (out p) (out q)
private abbrev Clock := (Fin 3×ℕ) ⊕ Fin 8
private def lab (v:Clock) (late:Bool) : S := match v with | .inl a => core a.1 late | .inr p=> out p
private def earlyRate (v:Clock) (t:ℕ) (f:ℝ) : ℝ := match v with | .inl a=> VegaClockMedianJan2.rate t f a.2 | .inr _=>1
private def gain (v:Clock) (t:ℕ) (f:ℝ) (late:Bool) : ℝ :=
  if late then 1-earlyRate v t f else earlyRate v t f
private def edge : Clock→Clock→Prop
  | .inl a,.inl b => (b.1=a.1+1 ∧ a.2< b.2) ∨ (a.1=b.1+1 ∧ b.2< a.2)
  | .inl a,.inr q | .inr q,.inl a => same a.1 q=true
  | .inr p,.inr q => tail p q=true
private lemma core_ok : ∀ i j:Fin 3,j=i+1→∀d e:Bool,(d=true→e=false→False)→adj (core i d) (core j e)=true := by decide +kernel
private lemma mix_ok : ∀i:Fin 3,∀p:Fin 8,∀b:Bool,same i p=true→adj (core i b) (out p)=true := by decide +kernel
private lemma sym : ∀i j:S,adj i j=adj j i := by decide +kernel
lemma gains (v:Clock)(t:ℕ)(f:ℝ)(f0:0≤ f)(f1:f≤1)(d:Bool) : 0≤ gain v t f d ∧ gain v t f d≤1 := by
  rcases v with v|v
  · have h:=VegaClockMedianJan2.rate_box t v.2 f f0 f1
    cases d <;> simp only [gain,earlyRate,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith
  · cases d <;> norm_num [gain,earlyRate]
lemma cover (v u:Clock) (E:edge v u) (t:ℕ) (f:ℝ) (d e:Bool)
  (a:0< gain v t f d) (b:0< gain u t f e) : adj (lab v d) (lab u e)=true := by
  rcases v with v|v <;> rcases u with u|u
  · rcases E with h|h
    · apply core_ok v.1 u.1 h.1 d e
      rintro rfl rfl
      exact VegaClockMedianJan2.ordered t f v.2 u.2 h.2 a b
    · rw [sym]
      apply core_ok u.1 v.1 h.1 e d
      rintro rfl rfl
      exact VegaClockMedianJan2.ordered t f u.2 v.2 h.2 b a
  · exact mix_ok _ _ d E
  · rw [sym];exact mix_ok _ _ e E
  · exact E

lemma parts {V:Type} [Fintype V] (w:V→ℝ) (clk:V→Clock) (t:ℕ) (f:ℝ) (wn:∀v,0≤ w v)
    (f0:0≤ f) (f1:f≤1) :
    let a:= fun v i => (if lab (clk v) false=i then w v*gain (clk v) t f false else 0)+
                        (if lab (clk v) true=i then w v*gain (clk v) t f true else 0)
    (∀v i,0≤ a v i) ∧ (∀v,∑i,a v i≤ w v) ∧
    ∀v u,edge (clk v) (clk u)→∀i j,0< a v i→0< a u j→adj i j=true := by
  classical
  dsimp only
  constructor
  · intro v i;apply add_nonneg <;> split_ifs
    all_goals first | exact le_rfl | exact mul_nonneg (wn _) (gains _ _ _ f0 f1 _).1
  constructor
  · intro v
    rw [sum_add_distrib]
    simp only [sum_ite_eq,mem_univ,if_true,gain,Bool.false_eq_true,if_false]
    linarith
  · intro v u E i j ai aj
    have pos (v:V) (i:S) (h:0<(if lab (clk v) false=i then w v*gain (clk v) t f false else 0)+
                         (if lab (clk v) true=i then w v*gain (clk v) t f true else 0)) :
        ∃d:Bool,lab (clk v) d=i ∧ 0< gain (clk v) t f d := by
      by_cases a:0<(if lab (clk v) false=i then w v*gain (clk v) t f false else 0)
      · split_ifs at a with eq
        · exact ⟨false,eq,pos_of_mul_pos_right a (wn _)⟩
        · exact False.elim (lt_irrefl _ a)
      · have b:0<(if lab (clk v) true=i then w v*gain (clk v) t f true else 0):=by linarith
        split_ifs at b with eq
        · exact ⟨true,eq,pos_of_mul_pos_right b (wn _)⟩
        · exact False.elim (lt_irrefl _ b)
    obtain ⟨d,rfl,hd⟩ := pos _ _ ai
    obtain ⟨e,rfl,he⟩ := pos _ _ aj
    exact cover _ _ E _ _ _ _ hd he
end VegaChronLabelsJan2

namespace VegaChronShellBaseJan2
open VegaChronBudgetJan2
private def triple (a b c : ℝ) : Fin 3→ℝ := ![a,b,c]
private def atlas (a b c t : ℝ) : Prop := ∃ i:Fin 3,∃u:ℝ,0≤ u ∧ u≤1 ∧ ∀ x y z:ℝ,
  0≤ x→x≤ a→0≤ y→y≤ b→0≤ z→z≤ c→triple x y z i=u*triple a b c i→
  good (slot x y z (a-x) (b-y) (c-z) t)
end VegaChronShellBaseJan2

namespace VegaClockPropagateJan2
open Finset
variable {V K : Type} [Fintype V] [Fintype K]

lemma exch (F:V→V→K→K→ℝ) :
  (∑v:V,∑u:V,∑i:K,∑j:K,F v u i j) = ∑i:K,∑j:K,∑v:V,∑u:V,F v u i j := by
  calc
    _ = ∑v:V,∑i:K,∑u:V,∑j:K,F v u i j := by
      apply sum_congr rfl;intro v _;rw [sum_comm]
    _ = ∑i:K,∑v:V,∑u:V,∑j:K,F v u i j := by rw [sum_comm]
    _ = ∑i:K,∑v:V,∑j:K,∑u:V,F v u i j := by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro v _;rw [sum_comm]
    _ = _ := by apply sum_congr rfl;intro i _;rw [sum_comm]

/-- Pull a sparse payload back through a fractional, not necessarily deterministic, vertex labelling.
Only simultaneous positive sites of an actual edge need be allowed by the envelope. -/
theorem pull (R:V→V→Prop) [DecidableRel R] (A:K→K→Bool)
    (w:V→ℝ) (α:V→K→ℝ) (an:∀v i,0≤α v i) (row:∀v,∑i,α v i≤ w v)
    (hom:∀ v u,R v u→∀i j,0<α v i→0<α u j→A i j=true)
    (z:K→ℝ) (zb:∀i,0≤ z i ∧ z i≤∑v,α v i) (sz:(∑i,z i)=1/2)
    (pay:25*(∑i:K,∑j:K,if A i j then z i*z j else 0)≤1) :
    ∃s:V→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V,∑u:V,if R v u then s v*s u else 0)≤1 := by
  classical
  let m:=fun i:K=>∑v,α v i
  let t:=fun i:K=> z i/m i
  have mt (i:K) : 0≤ m i := sum_nonneg (fun _ _=> an _ _)
  have tb (i:K) : 0≤ t i ∧ t i≤1 := by
    refine ⟨div_nonneg (zb i).1 (mt i),?_⟩
    by_cases h:m i=0
    · simp [t,h]
    · exact (div_le_one (lt_of_le_of_ne (mt i) (Ne.symm h))).mpr (zb i).2
  let b:=fun v i=>α v i*t i
  let s:=fun v=>∑i,b v i
  have bn (v:V) (i:K):0≤ b v i:=mul_nonneg (an _ _) (tb _).1
  have ba (v:V) (i:K):b v i≤α v i:=by
    calc b v i=α v i*t i:=rfl
         _≤α v i*1:=mul_le_mul_of_nonneg_left (tb i).2 (an _ _)
         _=α v i:=mul_one _
  have cs (i:K): (∑v,b v i)=z i:=by
    dsimp only [b];rw [←sum_mul]
    change m i*(z i/m i)=z i
    by_cases h:m i=0
    · have e:z i=0:=le_antisymm (by simpa only[h] using (show z i≤ m i from (zb i).2)) (zb i).1
      simp [e]
    · exact mul_div_cancel₀ _ h
  have nn (v:V):0≤ s v:=sum_nonneg (fun _ _=> bn _ _)
  refine ⟨s,fun v=>⟨nn v,le_trans (sum_le_sum (fun i _=> ba v i)) (row v)⟩,?_,?_⟩
  · dsimp only[s];rw [sum_comm];simpa only[cs] using sz
  · let F:=fun v u i j=> if A i j then b v i*b u j else 0
    have one (v u:V) : (if R v u then s v*s u else 0)≤∑i,∑j,F v u i j := by
      by_cases h:R v u
      · rw [if_pos h];dsimp only [s];rw [sum_mul]
        apply sum_le_sum;intro i _;rw [mul_sum];apply sum_le_sum;intro j _
        by_cases e:A i j=true
        · simp only[F,e,ite_true,le_refl]
        · have zz:b v i*b u j=0:=by
            by_contra nz
            have p:0< b v i:=lt_of_le_of_ne (bn _ _) (fun zz=> nz (by rw [←zz,zero_mul]))
            have q:0< b u j:=lt_of_le_of_ne (bn _ _) (fun zz=> nz (by rw [←zz,mul_zero]))
            exact e (hom v u h i j (p.trans_le (ba _ _)) (q.trans_le (ba _ _)))
          simp [F,e,zz]
      · rw [if_neg h];apply sum_nonneg;intro i _;apply sum_nonneg;intro j _
        dsimp only [F];split_ifs
        · exact mul_nonneg (bn _ _) (bn _ _)
        · exact le_rfl
    have exactF (i j:K) : (∑v:V,∑u:V,F v u i j)=if A i j then z i*z j else 0 := by
      by_cases e:A i j=true
      · simp only [F,e,ite_true,←mul_sum,cs,←sum_mul]
      · simp [F,e]
    have bound:=sum_le_sum (s:=(univ:Finset V)) (fun v _=> sum_le_sum (s:=(univ:Finset V)) (fun u _=> one v u))
    rw [exch F] at bound
    simp only [exactF] at bound
    linarith
end VegaClockPropagateJan2

namespace VegaChronTemplateJan2
open Finset VegaChronLabelsJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2
open scoped Classical
variable {I : Type} [Fintype I]
private abbrev V (I:Type) := I ⊕ Fin 8
private def liftClk (c:I→Fin 3) (k:I→ℕ) : V I→Clock := Sum.elim (fun p=>.inl (c p,k p)) Sum.inr
private def group (w:V I→ℝ) (c:I→Fin 3) (j:Fin 3) (p:I) : ℝ := if c p=j then w (.inl p) else 0
private def X (w:V I→ℝ)(c:I→Fin 3)(j:Fin 3) : ℝ := ∑p,group w c j p
private def H (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(j:Fin 3) : ℝ :=
  ∑p,group w c j p*VegaClockMedianJan2.rate d f (k p)
private def A (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(v:V I)(i:S) : ℝ :=
  (if lab (liftClk c k v) false=i then w v*gain (liftClk c k v) d f false else 0)+
  (if lab (liftClk c k v) true=i then w v*gain (liftClk c k v) d f true else 0)
private lemma coreinj : ∀i j:Fin 3,∀d e:Bool,(core i d=core j e) ↔ (i=j ∧ d=e) := by decide +kernel
private lemma outinj : ∀p q:Fin 8,(out p=out q) ↔ p=q := by decide +kernel
private lemma dis : ∀i:Fin 3,∀p:Fin 8,∀d:Bool,out p≠ core i d := by decide +kernel
private lemma apart (i:Fin 3)(p:Fin 8)(d:Bool) : core i d≠ out p := Ne.symm (dis i p d)
private lemma cases14 : ∀j:S,(∃i:Fin 3,j=core i false) ∨ (∃i:Fin 3,j=core i true) ∨ (∃p:Fin 8,j=out p) := by decide +kernel
private lemma tailcol (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(q:Fin 8):
   (∑v:V I,A w c k d f v (out q))=w (.inr q) := by
   classical
   rw [Fintype.sum_sum_type]
   simp [A,liftClk,lab,gain,earlyRate,apart,outinj]
private lemma ecore (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(j:Fin 3):
  (∑v:V I,A w c k d f v (core j false))=H w c k d f j := by
  classical
  rw [Fintype.sum_sum_type]
  simp [A,liftClk,lab,gain,earlyRate,dis,coreinj,H,group,ite_mul]
private lemma lcore (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(j:Fin 3):
  (∑v:V I,A w c k d f v (core j true))=X w c j-H w c k d f j := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [A,liftClk,Sum.elim_inl,Sum.elim_inr,lab,dis,coreinj,Bool.false_ne_true,
    false_and,and_false,if_false,if_true,and_true,true_and,zero_add,add_zero,gain,earlyRate,
    Bool.false_eq_true,sub_self,mul_zero,Finset.sum_const_zero]
  dsimp only [X,H]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h:c p=j <;> simp [h,group] <;> ring
private lemma se (a b c d e f t:ℝ)(i:Fin 3) :
  slot a b c d e f t (key (core i false))=triple a b c i := by fin_cases i <;> rfl
private lemma sl (a b c d e f t:ℝ)(i:Fin 3) :
  slot a b c d e f t (key (core i true))=triple d e f i := by fin_cases i <;> rfl
private lemma so (a b c d e f t:ℝ)(p:Fin 8) :
  slot a b c d e f t (key (out p))=t := by fin_cases p <;> rfl
private lemma tr (x:Fin 3→ℝ)(j:Fin 3):triple (x 0) (x 1) (x 2) j=x j := by fin_cases j <;> rfl
theorem caps (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f t:ℝ)(s:∀p,t≤ w (.inr p)):
    let x:=X w c
    let h:=H w c k d f
    ∀j:S,slot (h 0) (h 1) (h 2) (x 0-h 0) (x 1-h 1) (x 2-h 2) t (key j)≤
      ∑v:V I,A w c k d f v j := by
    dsimp only
    intro j
    rcases cases14 j with ⟨i,rfl⟩|⟨i,rfl⟩|⟨p,rfl⟩
    · rw [ecore,se,tr]
    · rw [lcore,sl,tr (fun j=> X w c j-H w c k d f j)]
    · rw [tailcol,so];exact s p
end VegaChronTemplateJan2

namespace VegaChronRealJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2
open scoped Classical
variable {I : Type} [Fintype I]
theorem real (R:V I→V I→Prop) [DecidableRel R] (w:V I→ℝ) (c:I→Fin 3) (k:I→ℕ)
    (wn:∀v,0≤ w v) (hom:∀ v u,R v u→edge (liftClk c k v) (liftClk c k u))
    (t:ℝ) (outside:∀p,t≤ w (.inr p))
    (policy:atlas (X w c 0) (X w c 1) (X w c 2) t) :
    ∃s:V I→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V I,∑u:V I,if R v u then s v*s u else 0)≤1 := by
  classical
  obtain ⟨i,u,u0,u1,pick⟩:=policy
  have gn (j:Fin 3)(p:I) : 0≤ group w c j p:=by dsimp only [group];split <;> first | exact wn _ | exact le_rfl
  have xn (j:Fin 3) : 0≤ X w c j:=sum_nonneg (fun p _=> gn _ _)
  have st:u*X w c i≤ X w c i:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right u1 (xn i)
  obtain ⟨d,f,f0,f1,atq⟩:=VegaClockMedianJan2.quantile (group w c i) k (gn i) (u*X w c i) (mul_nonneg u0 (xn i)) st
  let h:=H w c k d f
  have hb (j:Fin 3):0≤ h j ∧ h j≤ X w c j:=by
    constructor
    · exact sum_nonneg (fun p _=> mul_nonneg (gn j p) (VegaClockMedianJan2.rate_box d (k p) f f0 f1).1)
    · apply sum_le_sum;intro p _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (VegaClockMedianJan2.rate_box d (k p) f f0 f1).2 (gn j p)
  have tr (z:Fin 3→ℝ)(j:Fin 3):triple (z 0) (z 1) (z 2) j=z j:=by fin_cases j <;> rfl
  have atmed:triple (h 0) (h 1) (h 2) i=u*triple (X w c 0) (X w c 1) (X w c 2) i:=by rw [tr,tr];exact atq
  obtain ⟨z,zb,mass,pay⟩:=pick (h 0) (h 1) (h 2) (hb _).1 (hb _).2 (hb _).1 (hb _).2 (hb _).1 (hb _).2 atmed
  have cap:=caps w c k d f t outside
  obtain ⟨nn,row,inc⟩:=parts w (liftClk c k) d f wn f0 f1
  apply VegaClockPropagateJan2.pull R adj w (A w c k d f) nn row (fun v j e=> inc v j (hom v j e)) z _ mass pay
  exact fun j=>⟨(zb j).1,(zb j).2.trans (cap j)⟩
end VegaChronRealJan2

namespace VegaChronSymJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2
open scoped Classical
private def col (a:Fin 3) (r:Bool) (j:Fin 3) : Fin 3 := if r then a-j else a+j
private def ax (a:Fin 3)(r:Bool) : Fin 3 := if r then a else -a
private def ring (a:Fin 3)(r:Bool)(p:Fin 8) : Fin 8 :=
  if h:p.val<6 then ⟨(4*a.val+(if r then 6-p.val else p.val))%6,by omega⟩ else p
private theorem lring : ∀a:Fin 3,∀r:Bool,∀p:Fin 8,ring (ax a r) r (ring a r p)=p := by decide +kernel
private theorem rring : ∀a:Fin 3,∀r:Bool,∀p:Fin 8,ring a r (ring (ax a r) r p)=p := by decide +kernel
private def te (a:Fin 3)(r:Bool):Fin 8≃Fin 8:=⟨ring a r,ring (ax a r) r,lring a r,rring a r⟩
lemma eqcol : ∀a:Fin 3,∀r:Bool,∀i j:Fin 3,(col a r i=j ↔ i=col (ax a r) r j) := by decide +kernel
private lemma step0 : ∀a i j:Fin 3,j=i+1→col a false j=col a false i+1 := by decide +kernel
private lemma step1 : ∀a i j:Fin 3,j=i+1→col a true i=col a true j+1 := by decide +kernel
private lemma star : ∀a:Fin 3,∀r:Bool,∀j:Fin 3,∀p:Fin 8,same j p→same (col a r j) (ring a r p) := by decide +kernel
private lemma circ : ∀a:Fin 3,∀r:Bool,∀p q:Fin 8,tail p q→tail (ring a r p) (ring a r q) := by decide +kernel
private def clk (a:Fin 3)(r:Bool)(M:ℕ) : Clock→Clock :=
  Sum.elim (fun p=>.inl (col a r p.1,if r then M-p.2 else p.2)) (fun p=>.inr (ring a r p))
private def inside (M:ℕ) : Clock→Prop := Sum.elim (fun p=> p.2≤ M) (fun _=> True)
theorem edge_map (a:Fin 3)(r:Bool)(M:ℕ)(v u:Clock)(vM:inside M v)(uM:inside M u)
    (e:edge v u):edge (clk a r M v) (clk a r M u) := by
  rcases v with v|v <;> rcases u with u|u
  · have vM':v.2≤ M:=vM
    have uM':u.2≤ M:=uM
    cases r
    · rcases e with h|h
      · exact Or.inl ⟨step0 _ _ _ h.1,h.2⟩
      · exact Or.inr ⟨step0 _ _ _ h.1,h.2⟩
    · rcases e with h|h
      · exact Or.inr ⟨step1 _ _ _ h.1,by change M-u.2< M-v.2;have := h.2;omega⟩
      · exact Or.inl ⟨step1 _ _ _ h.1,by change M-v.2< M-u.2;have := h.2;omega⟩
  · exact star _ _ _ _ e
  · exact star _ _ _ _ e
  · exact circ _ _ _ _ e
theorem sorted (w:Fin 3→ℝ) : ∃a:Fin 3,∃r:Bool,
    w (col (ax a r) r 1)≤ w (col (ax a r) r 0) ∧ w (col (ax a r) r 2)≤ w (col (ax a r) r 1) := by
  by_cases a:w 0≤ w 1 <;> by_cases b:w 1≤ w 2 <;> by_cases c:w 0≤ w 2
  all_goals first
    | refine ⟨0,false,?_⟩;change w 1≤ w 0 ∧ w 2≤ w 1;constructor <;> linarith
    | refine ⟨1,false,?_⟩;change w 0≤ w 2 ∧ w 1≤ w 0;constructor <;> linarith
    | refine ⟨2,false,?_⟩;change w 2≤ w 1 ∧ w 0≤ w 2;constructor <;> linarith
    | refine ⟨0,true,?_⟩;change w 2≤ w 0 ∧ w 1≤ w 2;constructor <;> linarith
    | refine ⟨1,true,?_⟩;change w 0≤ w 1 ∧ w 2≤ w 0;constructor <;> linarith
    | refine ⟨2,true,?_⟩;change w 1≤ w 2 ∧ w 0≤ w 1;constructor <;> linarith
variable {I:Type} [Fintype I]
private def e (a:Fin 3)(r:Bool) : V I≃V I := Equiv.sumCongr (Equiv.refl I) (te a r)
lemma colsum (w:V I→ℝ)(c:I→Fin 3)(a:Fin 3)(r:Bool)(j:Fin 3):
  X (fun v=> w ((e a r).symm v)) (fun p=> col a r (c p)) j = X w c (col (ax a r) r j) := by
  classical
  unfold X group;apply sum_congr rfl;intro p _;simp only [eqcol];rfl
end VegaChronSymJan2

namespace VegaChronSortRealJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2 VegaChronSymJan2
open scoped Classical
variable {I:Type} [Fintype I]
lemma total (w:V I→ℝ)(c:I→Fin 3):X w c 0+X w c 1+X w c 2=∑p:I,w (.inl p) := by
  classical
  unfold X;rw [←sum_add_distrib,←sum_add_distrib];apply sum_congr rfl;intro p _
  rcases h:c p with ⟨j,hj⟩
  interval_cases j <;> norm_num [group,h,Fin.ext_iff]
lemma lift_eq (c:I→Fin 3)(k:I→ℕ)(a:Fin 3)(r:Bool)(M:ℕ)(v:V I):
    liftClk (fun p=> col a r (c p)) (fun p=> if r then M-k p else k p) (e a r v)
     =clk a r M (liftClk c k v) := by cases v <;> rfl
theorem sorted_real (R:V I→V I→Prop) [DecidableRel R] (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)
    (wn:∀v,0≤ w v) (hom:∀ v u,R v u→edge (liftClk c k v) (liftClk c k u))
    (t:ℝ)(outside:∀p,t≤ w (.inr p))
    (pick:∀x y z:ℝ,y≤ x→z≤ y→0≤ z→x+y+z=(∑p:I,w (.inl p))→atlas x y z t) :
    ∃s:V I→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V I,∑u:V I,if R v u then s v*s u else 0)≤1 := by
  classical
  obtain ⟨a,r,sb,sc⟩:=sorted (X w c)
  let E: V I≃V I:=e a r
  let w':V I→ℝ:=fun v=> w (E.symm v)
  let M:=∑p,k p
  let k':I→ℕ:=fun p=> if r then M-k p else k p
  let c':I→Fin 3:=fun p=> col a r (c p)
  let R':V I→V I→Prop:=fun v u=> R (E.symm v) (E.symm u)
  have bd (p:I):k p≤ M:=single_le_sum (f:=k) (fun _ _=> Nat.zero_le _) (mem_univ p)
  have ins (v:V I):inside M (liftClk c k v):=by cases v with
    | inl p=> exact bd p
    | inr p=> trivial
  have he (v:V I):liftClk c' k' v=clk a r M (liftClk c k (E.symm v)):=by
    obtain ⟨j,rfl⟩:=E.surjective v
    simpa only [Equiv.symm_apply_apply] using lift_eq c k a r M j
  have comp (v u:V I) (h:R' v u):edge (liftClk c' k' v) (liftClk c' k' u):=by
    rw [he,he];exact edge_map _ _ _ _ _ (ins _) (ins _) (hom _ _ h)
  have eq (j:Fin 3):X w' c' j=X w c (col (ax a r) r j):=colsum w c a r j
  have pos : 0≤ X w' c' 2:=by
    apply sum_nonneg;intro p _;dsimp only [group];split <;> first | exact wn _ | exact le_rfl
  have pl:=pick (X w' c' 0) (X w' c' 1) (X w' c' 2) (by rwa [eq,eq]) (by rwa [eq,eq]) pos (total w' c')
  obtain ⟨s,box,sz,pay⟩:=VegaChronRealJan2.real R' w' c' k' (fun v=> wn _) comp t (fun p=> outside _) pl
  refine ⟨fun v=> s (E v),?_,(E.sum_comp s).trans sz,?_⟩
  · intro v;simpa only [w',Equiv.symm_apply_apply] using box (E v)
  · let Q:=fun v u=> if R' v u then s v*s u else 0
    have q (v u:V I): (if R v u then s (E v)*s (E u) else 0)=Q (E v) (E u):=by simp [Q,R']
    simp_rw [q]
    simp only [E.sum_comp] 
    rw [E.sum_comp (fun j=>∑i,Q j i)]
    exact pay
end VegaChronSortRealJan2

namespace VegaRankJan2
open Finset
private abbrev Core (i:ℕ):=Fin (3*i-1)
private def shade (i:ℕ) (v:Core i):Fin 3:=if v.val< i then 0 else if v.val<2*i then 1 else 2
private def whenAt (i:ℕ) (v:Core i):ℕ:=if v.val< i then 3*v.val else if v.val<2*i then 3*(v.val-i)+1 else 3*(v.val-2*i)+2
private def circ (i:ℕ) (p q:Core i):Prop:=
 i≤(q.val+(3*i-1)-p.val)%(3*i-1) ∧ (q.val+(3*i-1)-p.val)%(3*i-1)≤2*i-1
private def step (p q:Fin 3×ℕ):Prop:=q.1=p.1+1 ∧ p.2< q.2
private def time (i:ℕ) (p:Core i):Fin 3×ℕ:=(shade i p,whenAt i p)
lemma remF {p q N:ℕ}(h:p≤ q) (hq:q< N):
 (q+N-p)%N=q-p:=by
 have e:q+N-p=q-p+N:=by omega
 rw[e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
lemma remB {p q N:ℕ}(h:q< p) (hp:p< N):
 (q+N-p)%N=q+N-p:=Nat.mod_eq_of_lt (by omega)
private lemma succ_table : ∀a b:Fin 3,b=a+1→ a.val< b.val∨(a=2 ∧ b=0):=by decide
set_option maxHeartbeats 1000000 in
lemma circ_iff (i:ℕ) (hi:0< i) (p q:Core i):
 circ i p q↔step (time i p) (time i q)∨step (time i q) (time i p):=by
 have hp:=p.isLt;have hq:=q.isLt
 unfold circ step time
 dsimp only[Prod.fst,Prod.snd]
 by_cases ord:p.val≤ q.val
 · rw[remF ord hq]
   by_cases p0:p.val< i <;> by_cases p1:p.val<2*i <;> by_cases q0:q.val< i <;> by_cases q1:q.val<2*i <;>
      simp only[shade,whenAt,p0,p1,q0,q1,if_true,if_false] <;> norm_num <;> omega
 · rw[remB (by omega) hp]
   by_cases p0:p.val< i <;> by_cases p1:p.val<2*i <;> by_cases q0:q.val< i <;> by_cases q1:q.val<2*i <;>
      simp only[shade,whenAt,p0,p1,q0,q1,if_true,if_false] <;> norm_num <;> omega

end VegaRankJan2

namespace VegaChronGeomJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2 VegaRankJan2
open scoped Classical
private def adjV (i:ℕ) : V (Core i)→V (Core i)→Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
      i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
      (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
private lemma same_tab : ∀j:Fin 3,∀p:Fin 8,
  same j p=true ↔ (((p.val=0∨p.val=3)∧j=0) ∨ ((p.val=4∨p.val=1)∧j=1) ∨ ((p.val=2∨p.val=5)∧j=2)) := by decide +kernel
private lemma mixed (i:ℕ)(v:Core i)(p:Fin 8)(e:adjV i (.inl v) (.inr p)):same (shade i v) p=true := by
  apply (same_tab _ _).mpr
  rcases e with ⟨h,k⟩|⟨h,a,b⟩|⟨h,k⟩
  · exact Or.inl ⟨h,by simp only[shade,if_pos k]⟩
  · exact Or.inr (Or.inl ⟨h,by simp only[shade,if_neg (not_lt_of_ge a),if_pos b]⟩)
  · exact Or.inr (Or.inr ⟨h,by simp only[shade,if_neg (show ¬ v.val < i by omega),if_neg (not_lt_of_ge k)]⟩)
private lemma shell : ∀p q:Fin 8,adjV 1 (.inr p) (.inr q)→tail p q = true := by
  intro p q;fin_cases p <;> fin_cases q <;> simp +decide [adjV,tail,adj,out]
theorem hom (i:ℕ)(hi:0 < i) (v u:V (Core i))(e:adjV i v u):
    edge (liftClk (shade i) (whenAt i) v) (liftClk (shade i) (whenAt i) u) := by
  rcases v with v|v <;> rcases u with u|u
  · exact (circ_iff i hi v u).mp e
  · exact mixed i v u e
  · exact mixed i u v e
  · exact shell v u e
end VegaChronGeomJan2

namespace VegaChronShellABlock10Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (15/68:ℝ)≤ a) (l1 : (13/136:ℝ)≤ b) (l2 : (13/136:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 272  #[30,0,0,30,0,0,17]  #[30,0,0,30,0,0,8,17,17,0,17,17,0,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (15/68:ℝ)≤ a) (l1 : (13/136:ℝ)≤ b) (l2 : (13/136:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock10Jan2

namespace VegaChronShellABlock88Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (47/272:ℝ)≤ a) (l1 : (47/272:ℝ)≤ b) (l2 : (1/8:ℝ)≤ c) (lt : (9/136:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 544  #[47,0,0,47,0,0,36]  #[47,0,0,47,0,0,0,36,36,0,36,36,34,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (47/272:ℝ)≤ a) (l1 : (47/272:ℝ)≤ b) (l2 : (1/8:ℝ)≤ c) (lt : (9/136:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock88Jan2

namespace VegaChronShellABlock89Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (47/272:ℝ)≤ a) (l1 : (43/272:ℝ)≤ b) (l2 : (13/136:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 544  #[47,0,0,47,0,0,34]  #[47,0,0,47,0,0,0,34,34,0,34,34,34,8] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (47/272:ℝ)≤ a) (l1 : (43/272:ℝ)≤ b) (l2 : (13/136:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock89Jan2

namespace VegaChronShellABlock45Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (3/16:ℝ)≤ a) (l1 : (1/8:ℝ)≤ b) (l2 : 0≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 32  #[3,0,0,3,0,0,2]  #[3,0,0,3,0,0,0,2,2,0,2,2,2,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (3/16:ℝ)≤ a) (l1 : (1/8:ℝ)≤ b) (l2 : 0≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock45Jan2

namespace VegaChronShellABlock1488Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (43/272:ℝ)≤ a) (l1 : (83/544:ℝ)≤ b) (l2 : (83/544:ℝ)≤ c) (lt : (143/2176:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2176  #[172,0,0,172,0,0,143]  #[172,0,0,172,0,0,0,143,143,0,143,143,143,29] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (43/272:ℝ)≤ a) (l1 : (83/544:ℝ)≤ b) (l2 : (83/544:ℝ)≤ c) (lt : (143/2176:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock1488Jan2

namespace VegaChronShellABlock1489Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (11/68:ℝ)≤ a) (l1 : (81/544:ℝ)≤ b) (l2 : (81/544:ℝ)≤ c) (lt : (71/1088:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1088  #[88,0,0,88,0,0,71]  #[88,0,0,88,0,0,0,71,71,0,71,71,71,13] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (11/68:ℝ)≤ a) (l1 : (81/544:ℝ)≤ b) (l2 : (81/544:ℝ)≤ c) (lt : (71/1088:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock1489Jan2

namespace VegaChronShellABlock745Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (45/272:ℝ)≤ a) (l1 : (77/544:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (35/544:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 544  #[45,0,0,45,0,0,35]  #[45,0,0,45,0,0,0,35,35,0,35,35,35,7] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (45/272:ℝ)≤ a) (l1 : (77/544:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (35/544:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock745Jan2

namespace VegaChronShellABlock373Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (47/272:ℝ)≤ a) (l1 : (69/544:ℝ)≤ b) (l2 : (69/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 544  #[47,0,0,47,0,0,34]  #[47,0,0,47,0,0,0,34,34,0,34,34,34,8] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (47/272:ℝ)≤ a) (l1 : (69/544:ℝ)≤ b) (l2 : (69/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock373Jan2

namespace VegaChronShellABlock2992Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (179/1088:ℝ)≤ a) (l1 : (179/1088:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (9/136:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2176  #[179,0,0,179,0,0,144]  #[179,0,0,179,0,0,10,144,144,0,144,144,144,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (179/1088:ℝ)≤ a) (l1 : (179/1088:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (9/136:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock2992Jan2

namespace VegaChronShellABlock2993Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (179/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (69/544:ℝ)≤ c) (lt : (35/544:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2176  #[179,0,0,179,0,0,140]  #[179,0,0,179,0,0,0,140,140,0,140,140,140,30] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (179/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (69/544:ℝ)≤ c) (lt : (35/544:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock2993Jan2

namespace VegaChronShellABlock5988Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b16 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,0,0,1368,2052,1860,1137]  #[1368,0,0,1368,0,1860,0,1137,0,0,1137,697,1137,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b68 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,0,620,1368,2394,1550,1137]  #[1368,0,620,1368,0,1550,0,1137,0,0,1137,0,1137,387] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b69 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,0,930,1368,2394,1240,1137]  #[0,0,930,0,2394,1240,1137,0,0,1137,0,0,1137,729] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b34 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b68 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b69 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b70 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,342,620,1368,2052,1550,1137]  #[1368,0,620,1368,0,1550,0,1137,0,0,1137,0,1137,387] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b142 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(3/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,342,930,1368,2223,1240,1137]  #[0,342,930,0,2223,1240,1137,0,0,1137,0,0,1137,558] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b143 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/16:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,513,930,1368,2052,1240,1137]  #[0,513,930,0,2052,661,1137,0,0,1137,0,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b71 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/16:ℝ)*b
  · exact b142 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b143 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b35 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b70 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b71 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b17 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/8:ℝ)*b
  · exact b34 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b35 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b8 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/4:ℝ)*c
  · exact b16 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b17 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b18 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,684,0,1368,1368,1860,1137]  #[1368,0,0,1368,0,1860,0,1137,0,0,1137,697,1137,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b76 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,684,620,1368,1710,1550,1137]  #[1368,0,620,1368,0,1550,0,1137,0,0,1137,0,1137,387] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b308 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(5/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(7/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,684,930,1368,1881,1395,1137]  #[1368,25,0,1368,0,1395,0,1137,0,0,1137,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b309 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(5/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,684,1085,1368,1881,1240,1137]  #[0,684,1085,0,1881,506,1137,0,0,1137,0,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b154 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(5/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(7/16:ℝ)*c
  · exact b308 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b309 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b310 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(7/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,855,930,1368,1710,1395,1137]  #[1368,25,0,1368,0,1395,0,1137,0,0,1137,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b622 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(11/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,1710,2170,2736,3591,2480,2274]  #[0,1710,2170,0,3591,841,2274,0,0,2274,0,0,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b623 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (11/32:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,1881,2170,2736,3420,2480,2274]  #[0,1881,2170,0,3420,841,2274,0,0,2274,0,0,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b311 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(11/32:ℝ)*b
  · exact b622 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b623 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b155 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(7/16:ℝ)*c
  · exact b310 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b311 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b77 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(5/16:ℝ)*b
  · exact b154 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b155 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b38 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b76 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b77 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b78 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1026,620,1368,1368,1550,1137]  #[1368,0,620,1368,0,1550,0,1137,0,0,1137,0,1137,387] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b316 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(7/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1026,930,1368,1539,1395,1137]  #[1368,25,0,1368,0,1395,0,1137,0,0,1137,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1268 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(13/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(15/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,2052,2170,2736,3249,2635,2274]  #[2736,0,205,2736,0,2635,0,2274,0,0,2274,0,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1269 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(13/32:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,2052,2325,2736,3249,2480,2274]  #[0,2052,2325,0,3249,686,2274,0,0,2274,0,0,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b634 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(13/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(15/32:ℝ)*c
  · exact b1268 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1269 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b1270 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(15/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,2223,2170,2736,3078,2635,2274]  #[2736,0,205,2736,0,2635,0,2274,0,0,2274,0,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2542 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(27/64:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5472,4446,4650,5472,6327,4960,4548]  #[0,4446,4650,0,6327,1201,4548,0,0,4548,0,0,4548,4548] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2543 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (27/64:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5472,4617,4650,5472,6156,4960,4548]  #[0,4617,4650,0,6156,1201,4548,0,0,4548,0,0,4548,4548] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1271 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(27/64:ℝ)*b
  · exact b2542 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b2543 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b635 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(15/32:ℝ)*c
  · exact b1270 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1271 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b317 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(13/32:ℝ)*b
  · exact b634 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b635 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b158 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(7/16:ℝ)*c
  · exact b316 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b317 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b318 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(7/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1197,930,1368,1368,1395,1137]  #[1368,25,0,1368,0,1395,0,1137,0,0,1137,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1276 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(15/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,2394,2170,2736,2907,2635,2274]  #[2736,0,205,2736,0,2635,0,2274,0,0,2274,0,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b5108 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(29/64:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(31/64:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5472,4788,4650,5472,5985,5115,4548]  #[5472,0,565,5472,0,5115,0,4548,0,0,4548,0,4548,4548] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b5109 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(29/64:ℝ)*b) (g2 : (31/64:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5472,4788,4805,5472,5985,4960,4548]  #[0,4788,4805,0,5985,1046,4548,0,0,4548,0,0,4548,4548] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2554 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(29/64:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(31/64:ℝ)*c
  · exact b5108 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5109 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5110 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (29/64:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(31/64:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5472,4959,4650,5472,5814,5115,4548]  #[5472,0,565,5472,0,5115,0,4548,0,0,4548,0,4548,4548] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10222 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (29/64:ℝ)*b≤ y) (j1 : y≤(59/128:ℝ)*b) (g2 : (31/64:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 139264  #[10944,9918,9610,10944,11799,9920,9096]  #[0,9918,9610,0,11799,1921,9096,0,0,9096,0,0,9096,9096] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10223 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (59/128:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (31/64:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 139264  #[10944,10089,9610,10944,11628,9920,9096]  #[0,10089,9610,0,11628,1921,9096,0,0,9096,0,0,9096,9096] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b5111 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (29/64:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (31/64:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(59/128:ℝ)*b
  · exact b10222 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b10223 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2555 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (29/64:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(31/64:ℝ)*c
  · exact b5110 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5111 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b1277 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(29/64:ℝ)*b
  · exact b2554 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b2555 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b638 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(15/32:ℝ)*c
  · exact b1276 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1277 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b639 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,2565,2170,2736,2736,2480,2274]  #[2736,2565,0,2736,275,0,0,0,2274,0,0,2274,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b319 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b638 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b639 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b159 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(7/16:ℝ)*c
  · exact b318 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b319 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b79 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b158 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b159 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b39 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b78 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b79 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b19 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b38 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b39 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b9 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/4:ℝ)*c
  · exact b18 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b19 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b4 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b8 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b9 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b40 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,0,1240,1368,2394,620,1137]  #[0,0,1240,0,2394,522,0,1137,0,1137,0,1137,1137,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b41 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,342,1240,1368,2052,620,1137]  #[0,342,1240,0,2052,620,1137,0,0,1137,0,0,1137,1039] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b20 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/8:ℝ)*b
  · exact b40 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b41 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b21 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,0,1860,1368,2052,0,1137]  #[244,0,1860,0,2052,0,0,1137,0,1137,0,1137,1137,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b20 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b21 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b44 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,684,1240,1368,1710,620,1137]  #[0,684,1240,0,1710,620,1137,0,0,1137,0,0,1137,1039] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b180 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1026,1240,1368,1539,930,1137]  #[0,1026,1240,0,1539,351,1137,0,0,1137,0,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2896 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(29/64:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5472,4788,4960,5472,5985,4650,4548]  #[0,4788,4960,0,5985,891,4548,0,0,4548,0,0,4548,4548] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2897 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (29/64:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5472,4959,4960,5472,5814,4650,4548]  #[0,4959,4960,0,5814,891,4548,0,0,4548,0,0,4548,4548] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1448 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(29/64:ℝ)*b
  · exact b2896 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b2897 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b1449 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (17/32:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,2394,2635,2736,2907,2170,2274]  #[0,2394,2635,0,2907,376,2274,0,0,2274,0,0,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b724 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(17/32:ℝ)*c
  · exact b1448 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1449 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b725 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2736,2565,2480,2736,2736,2170,2274]  #[2736,2565,0,2736,275,0,0,0,2274,0,0,2274,2274,2274] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b362 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b724 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b725 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b363 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1197,1395,1368,1368,930,1137]  #[0,1197,1395,0,1368,196,1137,0,0,1137,0,0,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b181 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(9/16:ℝ)*c
  · exact b362 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b363 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b90 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b180 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b181 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b91 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (5/8:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1026,1550,1368,1368,620,1137]  #[0,1026,1550,0,1368,620,1137,0,0,1137,0,0,1137,729] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b45 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(5/8:ℝ)*c
  · exact b90 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b91 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b22 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b44 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b45 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b46 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,684,1860,1368,1710,0,1137]  #[0,684,1860,0,1710,0,1137,0,1137,1137,0,0,0,1039] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b47 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1026,1860,1368,1368,0,1137]  #[0,1026,1860,0,1368,0,1137,0,0,1137,0,0,1137,1039] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b23 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b46 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b47 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b11 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b22 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b23 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b10 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b11 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/2:ℝ)*c
  · exact b4 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b3 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/2:ℝ)*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1368,1368,0,1368,0,0,1137]  #[1368,1368,0,1368,0,0,52,0,1137,0,0,1137,1137,1137] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/2:ℝ)*b
  · exact b2 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b3 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (171/1088:ℝ)≤ a) (l1 : (171/1088:ℝ)≤ b) (l2 : (155/1088:ℝ)≤ c) (lt : (1137/17408:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock5988Jan2

namespace VegaChronShellABlock11978Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b16 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,0,0,1360,2040,1962,1139]  #[1360,0,0,1360,0,1962,0,1139,0,0,1139,605,1139,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b17 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,0,654,1360,2040,1308,1139]  #[1360,0,120,1360,0,1308,0,1139,0,0,1139,0,1139,1139] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b8 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/4:ℝ)*c
  · exact b16 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b17 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b18 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,680,0,1360,1360,1962,1139]  #[1360,0,0,1360,0,1962,0,1139,0,0,1139,605,1139,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b19 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,680,654,1360,1360,1308,1139]  #[1360,0,120,1360,0,1308,0,1139,0,0,1139,0,1139,1139] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b9 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/4:ℝ)*c
  · exact b18 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b19 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b4 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b8 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b9 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b20 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,0,1308,1360,2040,654,1139]  #[146,0,1308,0,2040,654,1139,0,0,1139,0,0,1139,1139] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b21 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,0,1962,1360,2040,0,1139]  #[146,0,1962,0,2040,0,0,1139,0,1139,0,1139,1139,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b20 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b21 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b44 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,680,1308,1360,1700,654,1139]  #[0,680,1308,0,1700,654,1139,0,0,1139,0,0,1139,945] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b180 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,1020,1308,1360,1530,981,1139]  #[0,1020,1308,0,1530,290,1139,0,0,1139,0,0,1139,1139] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b724 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2720,2380,2616,2720,2890,2289,2278]  #[0,2380,2616,0,2890,410,2278,0,0,2278,0,0,2278,2278] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b725 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2720,2550,2616,2720,2720,2289,2278]  #[2720,2550,0,2720,306,0,0,0,2278,0,0,2278,2278,2278] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b362 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b724 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b725 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b363 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2720,2380,2943,2720,2720,1962,2278]  #[0,2380,2943,0,2720,253,2278,0,0,2278,0,0,2278,2278] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b181 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(9/16:ℝ)*c
  · exact b362 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b363 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b90 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b180 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b181 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b91 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (5/8:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,1020,1635,1360,1360,654,1139]  #[0,1020,1635,0,1360,654,1139,0,0,1139,0,0,1139,618] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b45 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(5/8:ℝ)*c
  · exact b90 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b91 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b22 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b44 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b45 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b23 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1360,680,1962,1360,1360,0,1139]  #[0,680,1962,146,1360,0,1139,0,0,1139,0,0,1139,1139] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b11 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b22 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b23 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b10 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b11 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/2:ℝ)*c
  · exact b4 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b3 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/2:ℝ)*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[80,80,0,80,0,0,67]  #[80,80,0,80,0,0,0,4,67,0,0,67,67,67] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/2:ℝ)*b
  · exact b2 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b3 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (327/2176:ℝ)≤ c) (lt : (67/1024:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock11978Jan2

namespace VegaChronShellABlock11979Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b4 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[697,0,0,697,680,650,561]  #[697,0,0,697,0,650,0,561,64,0,561,0,561,561] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b20 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[697,0,650,697,1020,325,561]  #[0,0,650,0,1020,325,561,0,113,561,0,0,561,561] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b21 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[697,0,975,697,1020,0,561]  #[113,0,975,0,1020,0,0,561,0,561,0,561,561,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b20 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b21 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b44 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[697,340,650,697,850,325,561]  #[0,340,650,0,850,325,561,0,0,561,0,0,561,504] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b180 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1394,1020,1300,1394,1530,975,1122]  #[0,1020,1300,0,1530,366,1122,0,0,1122,0,0,1122,1122] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1448 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5576,4760,5200,5576,5780,4875,4488]  #[5576,0,837,5576,0,4875,0,4488,0,0,4488,0,4488,4488] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1449 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (17/32:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5576,4760,5525,5576,5780,4550,4488]  #[0,4760,5525,0,5780,799,4488,0,0,4488,0,0,4488,4488] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b724 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(17/32:ℝ)*c
  · exact b1448 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1449 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b725 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2788,2550,2600,2788,2720,2275,2244]  #[2788,2550,0,2788,306,0,0,0,2244,0,0,2244,2244,2244] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b362 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b724 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b725 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b363 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2788,2380,2925,2788,2720,1950,2244]  #[0,2380,2925,0,2720,407,2244,0,0,2244,0,0,2244,2244] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b181 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(9/16:ℝ)*c
  · exact b362 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b363 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b90 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b180 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b181 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b91 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (5/8:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1394,1020,1625,1394,1360,650,1122]  #[0,1020,1625,0,1360,650,1122,0,0,1122,0,0,1122,683] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b45 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(5/8:ℝ)*c
  · exact b90 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b91 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b22 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b44 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b45 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b23 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[697,340,975,697,680,0,561]  #[0,340,975,0,680,0,561,0,113,561,0,0,561,561] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b11 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b22 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b23 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b10 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b11 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/2:ℝ)*c
  · exact b4 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b3 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/2:ℝ)*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 512  #[41,40,0,41,0,0,33]  #[41,40,0,41,0,0,2,0,33,0,0,33,33,33] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/2:ℝ)*b
  · exact b2 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b3 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (325/2176:ℝ)≤ c) (lt : (33/512:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock11979Jan2

namespace VegaChronShellABlock5990Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,0,0,84,0,0,65]  #[84,0,0,84,0,0,0,65,65,0,65,65,65,19] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock5990Jan2

namespace VegaChronShellABlock5991Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b16 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[714,0,0,714,1071,924,544]  #[714,0,0,714,0,924,0,544,0,0,544,368,544,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b68 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,0,616,1428,2499,1540,1088]  #[1428,0,0,1428,0,1540,0,1088,0,0,1088,0,1088,1044] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b69 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,0,924,1428,2499,1232,1088]  #[0,0,924,0,2499,1232,1088,0,0,1088,0,0,1088,785] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b34 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b68 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b69 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b70 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,357,616,1428,2142,1540,1088]  #[1428,0,0,1428,0,1540,0,1088,0,0,1088,0,1088,1044] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b142 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(3/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,714,1848,2856,4641,2464,2176]  #[0,714,1848,0,4641,0,2176,0,1501,2176,0,2176,2176,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b143 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/16:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,1071,1848,2856,4284,2464,2176]  #[0,1071,1848,0,4284,1501,2176,0,0,2176,0,0,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b71 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/16:ℝ)*b
  · exact b142 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b143 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b35 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b70 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b71 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b17 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/8:ℝ)*b
  · exact b34 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b35 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b8 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/4:ℝ)*c
  · exact b16 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b17 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b18 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[714,357,0,714,714,924,544]  #[714,0,0,714,0,924,0,544,0,0,544,368,544,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b76 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,714,616,1428,1785,1540,1088]  #[1428,0,0,1428,0,1540,0,1088,0,0,1088,0,1088,1044] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b308 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(5/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(7/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,1428,1848,2856,3927,2772,2176]  #[2856,0,220,2856,0,2772,0,2176,0,0,2176,0,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b309 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(5/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,1428,2156,2856,3927,2464,2176]  #[0,1428,2156,0,3927,1193,2176,0,0,2176,0,0,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b154 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(5/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(7/16:ℝ)*c
  · exact b308 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b309 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b310 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(7/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,1785,1848,2856,3570,2772,2176]  #[2856,0,220,2856,0,2772,0,2176,0,0,2176,0,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b622 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(11/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5712,3570,4312,5712,7497,4928,4352]  #[0,3570,4312,0,7497,2029,4352,0,0,4352,0,0,4352,4352] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b623 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (11/32:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5712,3927,4312,5712,7140,4928,4352]  #[0,3927,4312,0,7140,2029,4352,0,0,4352,0,0,4352,4352] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b311 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(11/32:ℝ)*b
  · exact b622 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b623 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b155 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (5/16:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(7/16:ℝ)*c
  · exact b310 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b311 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b77 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(5/16:ℝ)*b
  · exact b154 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b155 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b38 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b76 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b77 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b78 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(3/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,1071,616,1428,1428,1540,1088]  #[1428,0,0,1428,0,1540,0,1088,0,0,1088,0,1088,1044] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b316 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(7/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,2142,1848,2856,3213,2772,2176]  #[2856,0,220,2856,0,2772,0,2176,0,0,2176,0,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1268 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(13/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(15/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5712,4284,4312,5712,6783,5236,4352]  #[5712,0,748,5712,0,5236,0,4352,0,0,4352,0,4352,4352] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1269 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(13/32:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5712,4284,4620,5712,6783,4928,4352]  #[0,4284,4620,0,6783,1721,4352,0,0,4352,0,0,4352,4352] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b634 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(13/32:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(15/32:ℝ)*c
  · exact b1268 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1269 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b1270 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(15/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 69632  #[5712,4641,4312,5712,6426,5236,4352]  #[5712,0,748,5712,0,5236,0,4352,0,0,4352,0,4352,4352] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2542 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(27/64:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 139264  #[11424,9282,9240,11424,13209,9856,8704]  #[0,9282,9240,0,13209,3085,8704,0,0,8704,0,0,8704,8704] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2543 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (27/64:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 139264  #[11424,9639,9240,11424,12852,9856,8704]  #[0,9639,9240,0,12852,3085,8704,0,0,8704,0,0,8704,8704] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1271 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (15/32:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(27/64:ℝ)*b
  · exact b2542 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b2543 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b635 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(15/32:ℝ)*c
  · exact b1270 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1271 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b317 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (7/16:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(13/32:ℝ)*b
  · exact b634 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b635 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b158 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(7/16:ℝ)*c
  · exact b316 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b317 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b159 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,2499,1848,2856,2856,2464,2176]  #[2856,2499,0,2856,493,0,0,0,2176,0,0,2176,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b79 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/8:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b158 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b159 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b39 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/8:ℝ)*c
  · exact b78 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b79 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b19 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/4:ℝ)*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b38 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b39 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b9 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/4:ℝ)*c
  · exact b18 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b19 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b4 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b8 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b9 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b40 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,0,1232,1428,2499,616,1088]  #[0,0,1232,0,2499,0,1088,621,0,1088,0,1088,1088,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b41 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,357,1232,1428,2142,616,1088]  #[5,357,1232,0,2142,616,1088,0,0,1088,0,0,1088,1088] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b20 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/8:ℝ)*b
  · exact b40 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b41 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b21 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 8704  #[714,0,924,714,1071,0,544]  #[0,0,924,0,1071,0,181,544,0,544,0,544,544,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b20 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b21 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b44 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,714,1232,1428,1785,616,1088]  #[5,714,1232,0,1785,616,1088,0,0,1088,0,0,1088,1088] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b180 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,2142,2464,2856,3213,1848,2176]  #[0,2142,2464,0,3213,885,2176,0,0,2176,0,0,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b181 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 34816  #[2856,2499,2464,2856,2856,1848,2176]  #[2856,2499,0,2856,493,0,0,0,2176,0,0,2176,2176,2176] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b90 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b180 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b181 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b91 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (5/8:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,1071,1540,1428,1428,616,1088]  #[0,1071,1540,0,1428,313,1088,0,0,1088,0,0,1088,1088] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b45 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(5/8:ℝ)*c
  · exact b90 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b91 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b22 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b44 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b45 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b46 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,714,1848,1428,1785,0,1088]  #[5,714,1848,0,1785,0,1088,0,0,1088,0,1088,1088,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b47 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 17408  #[1428,1071,1848,1428,1428,0,1088]  #[5,1071,1848,0,1428,0,1088,0,0,1088,0,0,1088,1088] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b23 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b46 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b47 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b11 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b22 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b23 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b10 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b11 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/2:ℝ)*c
  · exact b4 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b3 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/2:ℝ)*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,21,0,21,0,0,16]  #[21,21,0,21,0,0,1,0,16,0,0,16,16,16] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/2:ℝ)*b
  · exact b2 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b3 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (21/128:ℝ)≤ b) (l2 : (77/544:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock5991Jan2

namespace VegaChronShellABlock749Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (11/64:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (1/8:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 128  #[11,0,0,11,0,0,8]  #[11,0,0,11,0,0,0,8,8,0,8,8,8,2] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (11/64:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (1/8:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock749Jan2

namespace VegaChronShellABlock3000Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b4 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,0,0,160,160,160,133]  #[160,0,0,160,0,160,0,133,12,0,133,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b20 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,0,160,160,240,80,133]  #[12,0,160,0,240,80,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b21 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,0,240,160,240,0,133]  #[12,0,240,0,240,0,0,133,0,133,0,133,133,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b20 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b21 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b44 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,80,160,160,200,80,133]  #[0,80,160,0,200,80,133,0,0,133,0,0,133,105] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b180 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,120,160,160,180,120,133]  #[0,120,160,0,180,32,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b724 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,140,160,160,170,140,133]  #[0,140,160,0,170,22,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2900 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(31/64:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,150,160,160,165,150,133]  #[0,150,160,0,165,17,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b2901 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (31/64:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,155,160,160,160,150,133]  #[0,155,160,0,160,17,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1450 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(31/64:ℝ)*b
  · exact b2900 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b2901 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b1451 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (17/32:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,150,170,160,160,140,133]  #[0,150,170,0,160,12,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b725 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(17/32:ℝ)*c
  · exact b1450 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1451 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b362 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b724 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b725 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b363 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,140,180,160,160,120,133]  #[0,140,180,0,160,12,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b181 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(9/16:ℝ)*c
  · exact b362 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b363 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b90 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b180 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b181 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b91 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (5/8:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,120,200,160,160,80,133]  #[0,120,200,0,160,80,133,0,0,133,0,0,133,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b45 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(5/8:ℝ)*c
  · exact b90 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b91 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b22 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b44 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b45 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b23 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,80,240,160,160,0,133]  #[12,80,240,0,160,0,133,0,0,133,0,0,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b11 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b22 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b23 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b10 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b11 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/2:ℝ)*c
  · exact b4 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b3 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/2:ℝ)*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 2048  #[160,160,0,160,0,0,133]  #[160,160,0,160,0,0,0,12,133,0,0,133,133,133] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/2:ℝ)*b
  · exact b2 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b3 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (5/32:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (133/2048:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock3000Jan2

namespace VegaChronShellABlock3001Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b4 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,0,0,82,80,80,65]  #[82,0,0,82,0,80,0,65,8,0,65,0,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b20 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,0,80,82,120,40,65]  #[0,0,80,0,120,40,65,12,0,65,0,0,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b21 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,0,120,82,120,0,65]  #[12,0,120,0,120,0,0,65,0,65,0,65,65,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b20 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b21 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b44 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,40,80,82,100,40,65]  #[0,40,80,0,100,40,65,0,0,65,0,0,65,57] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b180 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,60,80,82,90,60,65]  #[0,60,80,0,90,22,65,0,0,65,0,0,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b724 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,70,80,82,85,70,65]  #[0,70,80,0,85,17,65,0,0,65,0,0,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b725 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,75,80,82,80,70,65]  #[82,75,0,82,13,0,0,0,65,0,0,65,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b362 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b724 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b725 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b363 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,70,90,82,80,60,65]  #[0,70,90,0,80,12,65,0,0,65,0,0,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b181 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(9/16:ℝ)*c
  · exact b362 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b363 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b90 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b180 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b181 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b91 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (5/8:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,60,100,82,80,40,65]  #[0,60,100,0,80,40,65,0,0,65,0,0,65,37] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b45 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(5/8:ℝ)*c
  · exact b90 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b91 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b22 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b44 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b45 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b23 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,40,120,82,80,0,65]  #[0,40,120,0,80,0,65,12,0,65,0,0,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b11 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b22 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b23 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b10 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b11 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/2:ℝ)*c
  · exact b4 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b3 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/2:ℝ)*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[82,80,0,82,0,0,65]  #[82,80,0,82,0,0,0,8,65,0,0,65,65,65] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/2:ℝ)*b
  · exact b2 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b3 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (41/256:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (65/1024:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock3001Jan2

namespace VegaChronShellABlock1501Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b4 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤(1/2:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,0,0,21,20,20,16]  #[21,0,0,21,0,20,0,16,2,0,16,0,16,16] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b40 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,0,20,21,35,10,16]  #[0,0,20,0,35,9,16,0,0,16,0,16,16,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b41 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/8:ℝ)*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,5,20,21,30,10,16]  #[0,5,20,0,30,10,16,0,0,16,0,0,16,15] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b20 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/8:ℝ)*b
  · exact b40 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b41 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b21 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,0,30,21,30,0,16]  #[4,0,30,0,30,0,0,16,0,16,0,16,16,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b10 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/4:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b20 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b21 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b44 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,10,20,21,25,10,16]  #[0,10,20,0,25,10,16,0,0,16,0,0,16,15] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b720 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(13/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,60,80,84,95,70,64]  #[0,60,80,0,95,21,64,0,0,64,0,0,64,64] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b721 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (13/32:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,65,80,84,90,70,64]  #[0,65,80,0,90,21,64,0,0,64,0,0,64,64] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b360 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(13/32:ℝ)*b
  · exact b720 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b721 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b361 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 512  #[42,30,45,42,45,30,32]  #[0,30,45,0,45,8,32,0,0,32,0,0,32,32] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b180 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(7/16:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(9/16:ℝ)*c
  · exact b360 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b361 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b1448 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(17/32:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,70,80,84,85,75,64]  #[84,0,13,84,0,75,0,64,0,0,64,0,64,64] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1449 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (17/32:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,70,85,84,85,70,64]  #[0,70,85,0,85,16,64,0,0,64,0,0,64,64] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b724 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(17/32:ℝ)*c
  · exact b1448 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b1449 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b725 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,75,80,84,80,70,64]  #[84,75,0,84,13,0,0,0,64,0,0,64,64,64] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b362 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(9/16:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b724 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b725 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b726 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(15/32:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,70,90,84,85,60,64]  #[0,70,90,0,85,11,64,0,0,64,0,0,64,64] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b727 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (15/32:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 1024  #[84,75,90,84,80,60,64]  #[0,75,90,0,80,11,64,0,0,64,0,0,64,64] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b363 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (9/16:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(15/32:ℝ)*b
  · exact b726 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b727 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b181 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (7/16:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(9/16:ℝ)*c
  · exact b362 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b363 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b90 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(5/8:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(7/16:ℝ)*b
  · exact b180 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b181 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b91 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (5/8:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,15,25,21,20,10,16]  #[0,15,25,0,20,10,16,0,0,16,0,0,16,10] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b45 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(5/8:ℝ)*c
  · exact b90 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b91 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b22 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤(3/4:ℝ)*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b44 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b45 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b46 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(3/8:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,10,30,21,25,0,16]  #[0,10,30,0,25,0,16,0,16,16,0,0,0,15] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b47 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (3/8:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,15,30,21,20,0,16]  #[0,15,30,0,20,0,16,0,0,16,0,0,16,15] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b23 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (3/4:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(3/8:ℝ)*b
  · exact b46 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b47 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b11 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/4:ℝ)*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(3/4:ℝ)*c
  · exact b22 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b23 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b5 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : (1/2:ℝ)*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/4:ℝ)*b
  · exact b10 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b11 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
private theorem b2 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤(1/2:ℝ)*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : z≤(1/2:ℝ)*c
  · exact b4 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 g2 cut
  · exact b5 a b c t x y z l0 l1 l2 lt g0 j0 g1 j1 (le_of_not_ge cut) j2
set_option maxHeartbeats 1500000 in
private theorem b3 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : (1/2:ℝ)*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 256  #[21,20,0,21,0,0,16]  #[21,20,0,21,0,0,0,2,16,0,0,16,16,16] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  by_cases cut : y≤(1/2:ℝ)*b
  · exact b2 a b c t x y z l0 l1 l2 lt g0 j0 g1 cut g2 j2
  · exact b3 a b c t x y z l0 l1 l2 lt g0 j0 (le_of_not_ge cut) j1 g2 j2
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (21/128:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock1501Jan2

namespace VegaChronShellABlock751Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (11/64:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 128  #[11,0,0,11,0,0,8]  #[11,0,0,11,0,0,0,8,8,0,8,8,8,2] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (11/64:ℝ)≤ a) (l1 : (5/32:ℝ)≤ b) (l2 : (5/32:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock751Jan2

namespace VegaChronShellABlock47Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (3/16:ℝ)≤ a) (l1 : (1/8:ℝ)≤ b) (l2 : (1/8:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 32  #[3,0,0,3,0,0,2]  #[3,0,0,3,0,0,0,2,2,0,2,2,2,0] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (3/16:ℝ)≤ a) (l1 : (1/8:ℝ)≤ b) (l2 : (1/8:ℝ)≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock47Jan2

namespace VegaChronShellABlock3Jan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
private theorem b1 (a b c t : ℝ) (x y z : ℝ) (l0 : (1/4:ℝ)≤ a) (l1 : 0≤ b) (l2 : 0≤ c) (lt : (1/16:ℝ)≤ t) (g0 : (1/2:ℝ)*a≤ x) (j0 : x≤(1/2:ℝ)*a) (g1 : 0*b≤ y) (j1 : y≤1*b) (g2 : 0*c≤ z) (j2 : z≤1*c) : good (slot x y z (a-x) (b-y) (c-z) t) := by
  apply slot_bound 16  #[2,0,0,2,0,0,1]  #[2,0,0,2,0,0,1,0,1,0,1,0,0,1] (by decide +kernel)
  all_goals norm_num [readN] <;> linarith
set_option maxHeartbeats 1500000 in
theorem block (a b c t : ℝ) (l0 : (1/4:ℝ)≤ a) (l1 : 0≤ b) (l2 : 0≤ c) (lt : (1/16:ℝ)≤ t) : atlas a b c t := by
  refine ⟨0,(1/2:ℝ),by norm_num,by norm_num,?_⟩
  intro x y z x0 xa y0 yb z0 zc med
  change x=(1/2:ℝ)*a at med
  apply b1 a b c t x y z l0 l1 l2 lt <;> linarith
end VegaChronShellABlock3Jan2

namespace VegaChronShellAJan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
set_option maxHeartbeats 1500000 in
theorem b4 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : 0≤ a) (hi0 : a≤(1/8:ℝ)) (lo1 : 0≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/4:ℝ)) : atlas a b c t := by
  exfalso;linarith
set_option maxHeartbeats 1500000 in
theorem b10 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : 0≤ b) (hi1 : b≤(1/8:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/4:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock10Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b88 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (43/272:ℝ)≤ a) (hi0 : a≤(47/272:ℝ)) (lo1 : (43/272:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (13/136:ℝ)≤ c) (hi2 : c≤(1/8:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock88Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b89 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (47/272:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (43/272:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (13/136:ℝ)≤ c) (hi2 : c≤(1/8:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock89Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b44 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/8:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(47/272:ℝ)
  · apply b88 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b89 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b45 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (3/16:ℝ)≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/8:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock45Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b22 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/8:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(3/16:ℝ)
  · apply b44 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b45 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b92 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(5/32:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(3/16:ℝ)) : atlas a b c t := by
  exfalso;linarith
set_option maxHeartbeats 1500000 in
theorem b1488 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (43/272:ℝ)≤ a) (hi0 : a≤(11/68:ℝ)) (lo1 : (81/544:ℝ)≤ b) (hi1 : b≤(5/32:ℝ)) (lo2 : (81/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock1488Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b1489 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (11/68:ℝ)≤ a) (hi0 : a≤(45/272:ℝ)) (lo1 : (81/544:ℝ)≤ b) (hi1 : b≤(5/32:ℝ)) (lo2 : (81/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock1489Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b744 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (43/272:ℝ)≤ a) (hi0 : a≤(45/272:ℝ)) (lo1 : (77/544:ℝ)≤ b) (hi1 : b≤(5/32:ℝ)) (lo2 : (77/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(11/68:ℝ)
  · apply b1488 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b1489 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b745 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (45/272:ℝ)≤ a) (hi0 : a≤(47/272:ℝ)) (lo1 : (77/544:ℝ)≤ b) (hi1 : b≤(5/32:ℝ)) (lo2 : (77/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock745Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b372 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (43/272:ℝ)≤ a) (hi0 : a≤(47/272:ℝ)) (lo1 : (69/544:ℝ)≤ b) (hi1 : b≤(5/32:ℝ)) (lo2 : (69/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(45/272:ℝ)
  · apply b744 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b745 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b373 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (47/272:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (69/544:ℝ)≤ b) (hi1 : b≤(5/32:ℝ)) (lo2 : (69/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock373Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b186 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(5/32:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(3/16:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(47/272:ℝ)
  · apply b372 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b373 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b2992 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (171/1088:ℝ)≤ a) (hi0 : a≤(179/1088:ℝ)) (lo1 : (171/1088:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (69/544:ℝ)≤ c) (hi2 : c≤(77/544:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock2992Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b2993 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (179/1088:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (171/1088:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (69/544:ℝ)≤ c) (hi2 : c≤(77/544:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock2993Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b1496 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (69/544:ℝ)≤ c) (hi2 : c≤(77/544:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(179/1088:ℝ)
  · apply b2992 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b2993 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b5988 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(21/128:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(21/128:ℝ)) (lo2 : (155/1088:ℝ)≤ c) (hi2 : c≤(325/2176:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock5988Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b11978 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(41/256:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(21/128:ℝ)) (lo2 : (325/2176:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock11978Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b11979 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (41/256:ℝ)≤ a) (hi0 : a≤(21/128:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(21/128:ℝ)) (lo2 : (325/2176:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock11979Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b5989 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(21/128:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(21/128:ℝ)) (lo2 : (325/2176:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(41/256:ℝ)
  · apply b11978 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b11979 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b2994 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(21/128:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (77/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : c≤(325/2176:ℝ)
  · apply b5988 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b5989 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b5990 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (21/128:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(21/128:ℝ)) (lo2 : (77/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock5990Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b5991 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (21/128:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (21/128:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (77/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock5991Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b2995 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (21/128:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (77/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : b≤(21/128:ℝ)
  · apply b5990 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b5991 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b1497 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (77/544:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(21/128:ℝ)
  · apply b2994 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b2995 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b748 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : c≤(77/544:ℝ)
  · apply b1496 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b1497 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b749 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (11/64:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock749Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b374 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(5/32:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(11/64:ℝ)
  · apply b748 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b749 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b3000 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(41/256:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(21/128:ℝ)) (lo2 : (5/32:ℝ)≤ c) (hi2 : c≤(21/128:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock3000Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b3001 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (41/256:ℝ)≤ a) (hi0 : a≤(21/128:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(21/128:ℝ)) (lo2 : (5/32:ℝ)≤ c) (hi2 : c≤(21/128:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock3001Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b1500 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(21/128:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (5/32:ℝ)≤ c) (hi2 : c≤(11/64:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(41/256:ℝ)
  · apply b3000 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b3001 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b1501 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (21/128:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(11/64:ℝ)) (lo2 : (5/32:ℝ)≤ c) (hi2 : c≤(11/64:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock1501Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b750 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(11/64:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (5/32:ℝ)≤ c) (hi2 : c≤(3/16:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(21/128:ℝ)
  · apply b1500 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b1501 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b751 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (11/64:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (5/32:ℝ)≤ c) (hi2 : c≤(3/16:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock751Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b375 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (5/32:ℝ)≤ c) (hi2 : c≤(3/16:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(11/64:ℝ)
  · apply b750 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b751 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b187 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (5/32:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(3/16:ℝ)) : atlas a b c t := by
  by_cases cut : c≤(5/32:ℝ)
  · apply b374 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b375 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b93 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (5/32:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(3/16:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(3/16:ℝ)) : atlas a b c t := by
  by_cases cut : b≤(5/32:ℝ)
  · apply b186 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b187 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b46 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(3/16:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(1/4:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(5/32:ℝ)
  · apply b92 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b93 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b47 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (3/16:ℝ)≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(1/4:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock47Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b23 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : (1/8:ℝ)≤ c) (hi2 : c≤(1/4:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(3/16:ℝ)
  · apply b46 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b47 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b11 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : (1/8:ℝ)≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/4:ℝ)) : atlas a b c t := by
  by_cases cut : c≤(1/8:ℝ)
  · apply b22 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b23 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b5 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/8:ℝ)≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : 0≤ b) (hi1 : b≤(1/4:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/4:ℝ)) : atlas a b c t := by
  by_cases cut : b≤(1/8:ℝ)
  · apply b10 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b11 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b2 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : 0≤ a) (hi0 : a≤(1/4:ℝ)) (lo1 : 0≤ b) (hi1 : b≤(1/2:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/2:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(1/8:ℝ)
  · apply b4 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b5 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem b3 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : (1/4:ℝ)≤ a) (hi0 : a≤(1/2:ℝ)) (lo1 : 0≤ b) (hi1 : b≤(1/2:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/2:ℝ)) : atlas a b c t := by
  apply VegaChronShellABlock3Jan2.block <;> linarith
set_option maxHeartbeats 1500000 in
theorem b1 (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) (lo0 : 0≤ a) (hi0 : a≤(1/2:ℝ)) (lo1 : 0≤ b) (hi1 : b≤(1/2:ℝ)) (lo2 : 0≤ c) (hi2 : c≤(1/2:ℝ)) : atlas a b c t := by
  by_cases cut : a≤(1/4:ℝ)
  · apply b2 a b c t  hba hcb hc ht hl hu <;> linarith
  · apply b3 a b c t  hba hcb hc ht hl hu <;> linarith
set_option maxHeartbeats 1500000 in
theorem all (a b c t : ℝ) (hba : b≤ a) (hcb : c≤ b) (hc : 0≤ c) (ht : 8*t+a+b+c=1) (hl : (8/17:ℝ)≤ a+b+c) (hu : a+b+c≤(1/2:ℝ)) : atlas a b c t := by
  apply b1 a b c t  hba hcb hc ht hl hu <;> linarith
end VegaChronShellAJan2

namespace VegaChronMediumJan2
open Finset VegaChronTemplateJan2 VegaChronGeomJan2 VegaChronSortRealJan2 VegaRankJan2
open scoped Classical
/-- The difficult all-index 8/17 to 1/2 band, uniformly sized peripheral classes and any core. -/
theorem weighted (i:ℕ)(hi:0 < i)(w:V (Core i)→ℝ)(wn:∀z,0≤ w z)(one:(∑z,w z)=1)
    (uniform:∀p:Fin 8,w (.inr p)=w (.inr 0))
    (lo:8/17≤∑p:Core i,w (.inl p))(hu:(∑p:Core i,w (.inl p))≤1/2) :
    ∃s:V (Core i)→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V (Core i),∑u:V (Core i),if adjV i v u then s v*s u else 0)≤1 := by
  classical
  apply sorted_real (adjV i) w (shade i) (whenAt i) wn (hom i hi) (w (.inr 0)) (fun p=>(uniform p).ge)
  intro x y z yx zy zp eq
  apply VegaChronShellAJan2.all x y z _ yx zy zp _ (eq.symm ▸ lo) (eq.symm ▸ hu)
  have cal (p:Fin 8):w (.inr p)=w (.inr 0):=uniform p
  have st:(∑p:Fin 8,w (.inr p))=8*w (.inr 0):=by
    calc (∑p:Fin 8,w (.inr p))=∑_p:Fin 8,w (.inr 0) := sum_congr rfl (fun p _=> cal p)
         _=8*w (.inr 0):=by norm_num
  rw [Fintype.sum_sum_type,st] at one;linarith
end VegaChronMediumJan2

/- Real-valued extension of merged @bigdegenenergy/#260573 rounding,
 adapted from the Apache-2.0 OMA pentagon-edit proof. -/
namespace ErdosRealHalfRound29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]

end ErdosRealHalfRound29

namespace ErdosRealGraphTemplate29
open Finset SimpleGraph
open scoped Classical
variable {V W:Type} [Fintype V] [Fintype W] [DecidableEq W]
private noncomputable def fibreMass(C:V→W)(f:V→ℝ)(i:W):ℝ:=∑v:V,if C v=i then f v else 0
lemma massSum(C:V→W)(f:V→ℝ):∑i:W,fibreMass C f i=∑v:V,f v:=by unfold fibreMass;rw[sum_comm];simp
lemma modelFubini(near:W→W→Bool)(C:V→W)(f:V→ℝ):
 (∑u:V,∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑i:W,∑j:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
 have one(u:V):(∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if near (C u) j=true then f u*fibreMass C f j else 0:=by
  have t(v:V):(if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if C v=j then (if near (C u) j=true then f u*f v else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro j _;unfold fibreMass
  by_cases e:near (C u) j=true
  · simp only[e,if_true,mul_sum];apply sum_congr rfl;intro v _;by_cases he:C v=j <;> simp[he]
  · simp[e]
 simp_rw[one];rw[sum_comm]
 have two(j:W):(∑u:V,if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
  have t(u:V):(if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if C u=i then (if near i j=true then f u*fibreMass C f j else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro i _;unfold fibreMass
  by_cases e:near i j=true
  · simp only[e,if_true,sum_mul];apply sum_congr rfl;intro u _;by_cases he:C u=i <;> simp[he]
  · simp[e]
 simp_rw[two];rw[sum_comm]

private noncomputable def weights(C:V→W)(i:W):ℝ:=((univ.filter fun v=> C v=i).card:ℝ)
omit [Fintype W] in
lemma weightsEq(C:V→W)(i:W):weights C i=fibreMass C (fun _=>1) i:=by unfold weights fibreMass;rw[←sum_filter];simp
omit [Fintype W] in
lemma weightsNN(C:V→W)(i:W):0≤ weights C i:=Nat.cast_nonneg _
lemma weightsTotal(C:V→W):(∑i,weights C i)=Fintype.card V:=by simp_rw[weightsEq];rw[massSum];simp
omit [Fintype W] in
lemma weightsPos(C:V→W)(v:V):0< weights C (C v):=by
 unfold weights;exact_mod_cast (Finset.card_pos.mpr ⟨v,by simp⟩)

private def goal(G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 3000000 in
theorem realize(G:SimpleGraph V)(C:V→W)(H:W→W→Bool)
 (map:∀u v,G.Adj u v→H (C u) (C v)=true)(x:W→ℝ)(box:∀i,0≤ x i∧x i≤ weights C i)
 (sz:∑i,x i=(∑i,weights C i)/2)
 (cost:25*(∑i,∑j,if H i j=true then x i*x j else 0)≤(∑i,weights C i)^2):goal G:=by
 classical
 let f:V→ℝ:=fun v=> x (C v)/weights C (C v)
 have fb(v:V):0≤ f v∧f v≤1:=⟨div_nonneg (box _).1 (weightsNN C _),(div_le_one₀ (weightsPos C v)).mpr (box _).2⟩
 have fm(i:W):fibreMass C f i=x i:=by
  unfold fibreMass f;have e(v:V):(if C v=i then x (C v)/weights C (C v) else 0)=(if C v=i then x i/weights C i else 0):=by split_ifs with h <;> simp[h]
  simp_rw[e];rw[←sum_filter,sum_const,nsmul_eq_mul];change weights C i*(x i/weights C i)=x i
  by_cases z:weights C i=0
  · have x0:x i=0:=le_antisymm (z ▸ (box i).2) (box i).1;simp[z,x0]
  · field_simp
 have mass:(∑v,f v)=(Fintype.card V:ℝ)/2:=by rw[←massSum C f];simp_rw[fm];rw[sz,weightsTotal]
 have cost' : (∑u:V,∑v:V,if G.Adj u v then f u*f v else 0)≤(Fintype.card V:ℝ)^2/25:=by
  have t(u v:V):(if G.Adj u v then f u*f v else 0)≤(if H (C u) (C v)=true then f u*f v else 0):=by
   by_cases e:G.Adj u v
   · rw[if_pos e,if_pos (map u v e)]
   · rw[if_neg e];split_ifs
     · exact mul_nonneg (fb u).1 (fb v).1
     · exact le_rfl
  have le:=sum_le_sum (fun u (_:u∈(univ:Finset V))=> sum_le_sum (fun v (_:v∈(univ:Finset V))=> t u v))
  rw[modelFubini H C f]at le;simp_rw[fm]at le;rw[weightsTotal]at cost;linarith only[le,cost]
 obtain ⟨S,hs,he⟩:=ErdosRealHalfRound29.round_to G f ((Fintype.card V:ℝ)^2/50) (by positivity) fb mass.ge (by linarith only[cost'])
 refine ⟨S,hs,?_⟩;have c:(50:ℝ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℝ)^2:=by linarith only[he]
 exact_mod_cast c
end ErdosRealGraphTemplate29

namespace VegaChronMediumGraphJan2
open Finset SimpleGraph VegaChronGeomJan2 ErdosRealGraphTemplate29 VegaRankJan2
open scoped Classical
/-- Actual floor-half, allowing missing legal edges, every index, arbitrary individual core fibres and odd orders. -/
theorem graph {A:Type} [Fintype A] (G:SimpleGraph A)(i:ℕ)(hi:0 < i)
  (c:A → Core i ⊕ Fin 8)(hom:∀ v u,G.Adj v u→adjV i (c v) (c u))
  (uniform:∀p:Fin 8, weights c (.inr p)=weights c (.inr 0))
  (lo:8*(Fintype.card A:ℝ)≤17*∑p:Core i,weights c (.inl p))
  (hu:2*(∑p:Core i,weights c (.inl p))≤ Fintype.card A):
  ∃T:Finset A,T.card=Fintype.card A/2 ∧ 50*(G.induce (T:Set A)).edgeSet.ncard≤(Fintype.card A)^2:=by
  classical
  by_cases z:Fintype.card A=0
  · refine ⟨∅,by simp[z],?_⟩
    let _ : IsEmpty A:=Fintype.card_eq_zero_iff.mp z
    have e:G.induce ((∅:Finset A):Set A)=⊥:=Subsingleton.elim _ _
    rw[e,SimpleGraph.edgeSet_bot,Set.ncard_empty,mul_zero];exact Nat.zero_le _
  let n:ℝ:=Fintype.card A
  have hn:0< n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero z
  let w:(Core i⊕Fin 8)→ℝ:=fun j=> weights c j/n
  have nn (j):0≤ w j:=div_nonneg (weightsNN _ _) hn.le
  have sz:(∑j,w j)=1:=by dsimp only[w];rw[←Finset.sum_div,weightsTotal];exact div_self hn.ne'
  have cap:(∑j:Core i,w (.inl j))=(∑j:Core i,weights c (.inl j))/n:=by dsimp only[w];rw [Finset.sum_div]
  have lo':8/17≤∑p:Core i,w (.inl p):=by rw[cap,le_div_iff₀ hn];dsimp only [n];linarith
  have hu':(∑p:Core i,w (.inl p))≤1/2:=by rw[cap,div_le_iff₀ hn];dsimp only [n];linarith
  obtain ⟨s,box,half,pay⟩:=VegaChronMediumJan2.weighted i hi w nn sz (fun p=> congrArg (·/n) (uniform p)) lo' hu'
  let t:=fun j=> n*s j
  have bx(j):0≤ t j ∧ t j≤ weights c j:=by
    refine ⟨mul_nonneg hn.le (box j).1,?_⟩
    have v:s j*n≤ weights c j:=(le_div_iff₀ hn).mp (box j).2
    simpa[t,mul_comm] using v
  have mass:(∑j,t j)=(∑j,weights c j)/2:=by dsimp only[t];rw[←mul_sum,half,weightsTotal];change n*(1/2)=n/2;ring
  let B:=fun u v=> decide (adjV i u v)
  have norm (u v): (if B u v then t u*t v else 0)=n^2*(if adjV i u v then s u*s v else 0):=by
    by_cases h:adjV i u v <;> simp [B,h,t] <;> ring
  have scaled:(∑u,∑v,if B u v then t u*t v else 0)=n^2*(∑u,∑v,if adjV i u v then s u*s v else 0):=by simp_rw[norm,←Finset.mul_sum]
  apply realize G c B (fun v u e=> decide_eq_true (hom v u e)) t bx mass
  rw[scaled,weightsTotal];change 25*(n^2*_)≤ n^2
  nlinarith only[mul_le_mul_of_nonneg_left pay (sq_nonneg n)]
end VegaChronMediumGraphJan2

open Finset
private def residualRegion (low : Bool) : Prop :=
  ∀ (i : ℕ), 4 ≤ i →
    let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun x y =>
      match x, y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
    ∀ w : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
      w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤ 
        w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
      1/3 < (∑ p : Fin (3 * i - 1), w (Sum.inl p)) →
      (∑ p : Fin (3 * i - 1), w (Sum.inl p)) ≤ 1 / 2 →
      (∀ I : Finset (Fin (3 * i - 1) ⊕ Fin 8),
        (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
      (∀ (T X : Finset (Fin (3 * i - 1) ⊕ Fin 8)) (u : (Fin (3 * i - 1) ⊕ Fin 8) → ℝ) (L:ℝ),
        (∀j,0 ≤ u j) → (∀j,u j ≤ w j) →
        (∀x y,0 < u x → 0 < u y → ¬ adj x y) → (∀t∈T,u t=0) →
        (∑j,u j) ≤ 1/2 → (∀t∈T,(∑y,if adj t y then u y else 0) ≤ L) →
        0 < ∑x∈X,w x → (1/2-∑j,u j)*L ≤ 1/50 →
        (∑x∈X,w x*(∑y,if y∈T.filter (adj x) then w y else 0)) <
          (1/2-∑j,u j)*(∑x∈X,w x)) →
      (if low then (∑ p : Fin (3*i-1), w (Sum.inl p)) < 8/17 else 8/17 ≤ (∑ p : Fin (3*i-1), w (Sum.inl p)) ∧ ¬ (∀ p : Fin 8, w (Sum.inr p) = w (Sum.inr 0))) →
      ∃ s : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
        (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H1 : Prop := residualRegion true
def H2 : Prop := residualRegion false

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro below unequal i hi adj w wn one ab small upper ind avoid
  by_cases low : (∑ p : Fin (3*i-1), w (Sum.inl p)) < 8/17
  · exact below i hi w wn one ab small upper ind avoid (by simpa only [if_true] using low)
  · have ge : 8/17 ≤ (∑ p : Fin (3*i-1), w (Sum.inl p)) := le_of_not_gt low
    by_cases same : (∀ p : Fin 8, w (Sum.inr p) = w (Sum.inr 0))
    · exact VegaChronMediumJan2.weighted i (by omega) w wn one same ge upper
    · exact unequal i hi w wn one ab small upper ind avoid (by simpa only [Bool.false_eq_true,if_false] using And.intro ge same)
end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1
