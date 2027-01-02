import OMAReductions.R_arxiv_2008_05916_R2_H1_R1

/-!
Bounded fourth moment estimate for Toeplitz–Hankel words.
Source: S. S. Mukherjee, https://arxiv.org/pdf/2008.05916v2, §3.5,
Lemma 3.9(b) and (34). The counting argument below uses two shared
labels to save two starting vertices, giving the explicit exponent 2.
This estimate does not identify the eigenvalue law.

For a word of length L, centering and independence leave only quartets
with no singleton label and no isolated circuit. If two distinct pairs
of circuits share sums, encode the at most 2L distinct differences and
two initial vertices. A shared sum fixes a missing circuit from a known
one, since the sum and difference together determine both endpoints.
The same argument works with the two types interchanged. Otherwise
there are two disjoint pairs, one for each type, and we encode the
opposite type on each pair. The pattern of equalities has bounded cost
independent of n. Thus O(n^(2L+2)) terms survive before normalization
by n^(2L+4).
-/
noncomputable section
open Finset MeasureTheory ProbabilityTheory Matrix
namespace Quartet
open scoped Classical

abbrev Row := Fin 4

private lemma others : ∀ a b : Row, a ≠ b →
    ∃ c d : Row, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ∀ i : Row, i = a ∨ i = b ∨ i = c ∨ i = d := by decide

/-- Select one label type per row. No match of this type crosses to a
row of another selection. Two rows have a match of the opposite type
with a row outside those two. -/
private lemma select (E : Bool → Row → Row → Prop)
    (sym : ∀ t a b, E t a b → E t b a)
    (ne : ∀ t a b, E t a b → a ≠ b)
    (all : ∀ a, ∃ t b, E t a b) :
    ∃ (f : Row → Bool) (i k : Row), i ≠ k ∧
      (∀ a b, E (f a) a b → f a = f b) ∧
      ∀ a, a = i ∨ a = k → ∃ b, b ≠ i ∧ b ≠ k ∧ E (!(f a)) a b := by
  by_cases h : ∃ t i k j l, i ≠ k ∧ j ≠ k ∧ l ≠ i ∧ E t i j ∧ E t k l
  · obtain ⟨t,i,k,j,l,hik,hjk,hli,hij,hkl⟩ := h
    refine ⟨fun _ => !t, i, k, hik, fun _ _ _ => rfl, ?_⟩
    rintro a (rfl|rfl)
    · exact ⟨j,(ne _ _ _ hij).symm,hjk,by simpa using hij⟩
    · exact ⟨l,hli,(ne _ _ _ hkl).symm,by simpa using hkl⟩
  have forced {t u a b c d} (ab : E t a b) (ca : c ≠ a) (cb : c ≠ b) (cd : E u c d) : u = !t := by
    by_contra hu
    obtain rfl : u = t := by simpa using hu
    by_cases da : d = a
    · subst d
      exact h ⟨_,b,c,a,a,cb.symm,ca.symm,ne _ _ _ ab,sym _ _ _ ab,cd⟩
    exact h ⟨_,a,c,b,d,ca.symm,cb.symm,da,ab,cd⟩
  obtain ⟨t,b,ab⟩ := all 0
  obtain ⟨c,d,hc,hcb,hd,hdb,hcd,-⟩ := others 0 b (ne _ _ _ ab)
  obtain ⟨u,e,ce⟩ := all c
  obtain ⟨v,g,dg⟩ := all d
  obtain rfl := forced ab hc hcb ce
  obtain rfl := forced ab hd hdb dg
  obtain rfl : d = e := by
    by_contra he
    simpa using forced ce hcd.symm he dg
  refine ⟨fun a => if a = c ∨ a = d then t else !t,0,c,hc.symm,fun a z az => ?_,?_⟩
  · by_cases ha : a = c ∨ a = d
    · simpa [ha] using forced ab (by grind) (by grind) az
    · simpa [ha] using forced ce (by tauto) (by tauto) az
  rintro a (rfl|rfl)
  · exact ⟨b,(ne _ _ _ ab).symm,hcb.symm,by simpa [hc.symm,hd.symm] using ab⟩
  · exact ⟨d,hd,hcd.symm,by simpa using ce⟩

variable {m n : ℕ}
abbrev Circuit (m n : ℕ) := Fin (m+1) → Fin n
abbrev Pos (m : ℕ) := Row × Fin (m+1)
abbrev Place (m : ℕ) := Fin (m+1) × Bool
abbrev Four (m n : ℕ) := Row → Circuit m n
abbrev Key := Bool × ℤ
variable (w : Fin (m+1) → Bool)

/-- False denotes an oriented difference, true an unoriented sum. -/
def link (v : Circuit m n) (j : Fin (m+1)) (t : Bool) : Key :=
  let a : ℤ := (v j).val + 1
  let b : ℤ := (v (j+1)).val + 1
  (t, if t then a+b else if w j then b-a else a-b)

private lemma propagate {v u : Circuit m n} (t : Bool)
    (eq : ∀ j, link w v j t = link w u j t)
    (j : Fin (m+1)) (atj : v j = u j) : v = u := by
  have all (i : Fin (m+1)) : v i = u i ↔ v 0 = u 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e := eq i.castSucc
      simp only [link, Fin.coeSucc_eq_succ, Prod.mk.injEq, true_and] at e
      rw [← ih,Fin.ext_iff,Fin.ext_iff]
      split_ifs at e <;> omega
  exact funext fun i => (all i).mpr ((all j).mp atj)

def linked (q : Four m n) (t : Bool) (a b : Row) : Prop :=
  a ≠ b ∧ ∃ j k, link w (q a) j t = link w (q b) k t

def good (q : Four m n) : Prop :=
  (∀ a, ∃ t b, linked w q t a b) ∧
  ∀ (p : Pos m) t, ∃ z : Pos m, p ≠ z ∧ link w (q p.1) p.2 t = link w (q z.1) z.2 t

abbrev Pattern (m : ℕ) :=
  (Row → Bool) × Row × Row × (Bool → Pos m → Pos m → Prop) × (Pos m → Fin (2*(m+1)))

def contact (q : Four m n) (t : Bool) (p z : Pos m) :=
  link w (q p.1) p.2 t = link w (q z.1) z.2 t

def fits (q : Four m n)
    (c : Pattern m × (Fin (2*(m+1)) → Ico (-n : ℤ) (3*n)) × Fin n × Fin n) : Prop :=
  let ((f,x,y,R,tag),vals,s,r) := c
  contact w q = R ∧ q x 0 = s ∧ q y 0 = r ∧
    ∀ p : Pos m, (vals (tag p)).1 = (link w (q p.1) p.2 (f p.1)).2

/-- Two starting vertices and at most half as many labels as positions
suffice, together with a pattern independent of the matrix size. -/
private lemma encode (q : Four m n) (hq : good w q) :
    ∃ c, fits w q c ∧ ∀ u, fits w u c → u = q := by
  obtain ⟨f,i,k,hik,hf,save⟩ := select (linked w q)
    (fun _ _ _ ⟨ab,j,k,h⟩ => ⟨ab.symm,k,j,h.symm⟩) (fun _ _ _ h => h.1) hq.1
  obtain ⟨x,y,-,-,-,-,-,cover⟩ := others i k hik
  let L (p : Pos m) : Ico (-n : ℤ) (3*n) := ⟨(link w (q p.1) p.2 (f p.1)).2, by
    have h := (q p.1 p.2).isLt
    have k := (q p.1 (p.2+1)).isLt
    rw [mem_Ico]
    dsimp only [link]
    split_ifs <;> omega⟩
  have h := mul_card_image_le_card univ 2 (f := L) (forall_mem_image.2 fun p _ => by
    obtain ⟨z,hz,eq⟩ := hq.2 p (f p.1)
    have e : f p.1 = f z.1 :=
      (eq_or_ne p.1 z.1).elim (congrArg f) fun h => hf _ _ ⟨h,p.2,z.2,eq⟩
    have ez : L z = L p := Subtype.ext (by simp only [L,eq,← e])
    exact one_lt_card.2 ⟨p,by simp,z,by simp [ez],hz⟩)
  obtain ⟨g⟩ : Nonempty (univ.image L ↪ Fin (2*(m+1))) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe, Fintype.card_fin]; simp [Pos,Row] at h; omega)
  let tag (p : Pos m) := g ⟨L p,mem_image_of_mem _ (mem_univ _)⟩
  let vals := Function.extend g Subtype.val fun _ => L 0
  have hv p : vals (tag p) = L p := g.injective.extend_apply _ _ _
  refine ⟨((f,x,y,contact w q,tag),vals,q x 0,q y 0),
    ⟨rfl,rfl,rfl,fun p => congrArg Subtype.val (hv p)⟩, fun u ⟨R,hx,hy,huv⟩ => ?_⟩
  have eq (a : Row) (j : Fin (m+1)) : link w (u a) j (f a) = link w (q a) j (f a) :=
    Prod.ext rfl ((huv (a,j)).symm.trans (congrArg Subtype.val (hv (a,j))))
  have fixed (a : Row) (ai : a ≠ i) (ak : a ≠ k) : u a = q a := by
    apply propagate w (f a) (eq a) 0
    rcases cover a with h|h|rfl|rfl
    exacts [absurd h ai, absurd h ak, hx, hy]
  funext a
  by_cases ha : a = i ∨ a = k
  · obtain ⟨b,bi,bk,-,j,l,e⟩ := save a ha
    have e' : link w (u a) j (!(f a)) = link w (u b) l (!(f a)) :=
      (congrFun (congrFun (congrFun R _) (a,j)) (b,l)).mpr e
    rw [fixed b bi bk] at e'
    have other := e'.trans e.symm
    have h := eq a j
    apply propagate w (f a) (eq a) j
    apply Fin.ext
    cases ft : f a <;> cases wj : w j <;> simp [link,ft,wj] at h other <;> omega
  exact fixed a (by tauto) (by tauto)

private lemma count : (univ.filter (good w) : Finset (Four m n)).card ≤
    Fintype.card (Pattern m) * ((4*n)^(2*(m+1)) * (n*n)) := by
  choose code hc huniq using fun q : {q : Four m n // good w q} => encode w q.1 q.2
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective code fun q u h =>
    Subtype.ext (huniq u q.1 (h ▸ hc q))).trans_eq ?_
  simp [show ((3:ℤ)*n + n).toNat = 4*n by omega]

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (Z : Key → Ω → ℝ)

abbrev info (s : Set Key) : MeasurableSpace Ω :=
  ⨆ i ∈ s, MeasurableSpace.comap (Z i) inferInstance

private lemma inside {s : Set Key} {i : Key} (hi : i ∈ s) : Measurable[info Z s] (Z i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

def monoTerm (v : Circuit m n) (ω : Ω) : ℝ :=
  ∏ p : Place m, Z (link w v p.1 p.2) ω

def centered (v : Circuit m n) (ω : Ω) := monoTerm w Z v ω - ∫ z, monoTerm w Z v z

def joint (q : Four m n) (ω : Ω) := ∏ a, centered w Z (q a) ω

private lemma cent_meas {s : Set Key} {v : Circuit m n}
    (h : ∀ p : Place m, link w v p.1 p.2 ∈ s) :
    Measurable[info Z s] (centered w Z v) :=
  (Finset.measurable_prod _ fun p _ => inside Z (h p)).sub_const _

variable {Z} (mz : ∀ i, Measurable (Z i)) (ind : iIndepFun Z volume)

include mz ind in
private lemma cancel {s : Set Key} {X Y : Ω → ℝ} (mx : Measurable[info Z s] X)
    (my : Measurable[info Z sᶜ] Y) (zero : (∫ ω, X ω) = 0) :
    (∫ ω, X ω * Y ω) = 0 := by
  have le (A : Set Key) : info Z A ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun i _ => (mz i).comap_le
  have h : IndepFun X Y := indep_of_indep_of_le
    (indep_iSup_of_disjoint (fun i => (mz i).comap_le) ind disjoint_compl_right)
    mx.comap_le my.comap_le
  rw [h.integral_fun_mul_eq_mul_integral (mx.mono (le _) le_rfl).aestronglyMeasurable
    (my.mono (le _) le_rfl).aestronglyMeasurable,zero,zero_mul]

-- Factor a whole centered circuit from the other three.
include mz ind in
private lemma isolated (q : Four m n) (a : Row) (ha : ¬ ∃ t b, linked w q t a b)
    (integ : Integrable (monoTerm w Z (q a))) :
    (∫ ω, joint w Z q ω) = 0 := by
  simp_rw [joint, ← mul_prod_erase univ _ (mem_univ a)]
  refine cancel mz ind
    (cent_meas w Z (s := Set.range fun p : Place m => link w (q a) p.1 p.2)
      fun p => ⟨p,rfl⟩)
    (Finset.measurable_prod _ fun b hb => cent_meas w Z fun p ⟨(k,u),h⟩ => ha ?_)
    (by simp [centered,integral_sub integ (integrable_const _)])
  obtain rfl : u = p.2 := congrArg Prod.fst h
  exact ⟨_,b,(mem_erase.1 hb).1.symm,k,p.1,h⟩

-- A singleton kills its own monomial mean first, then the joint integral.
include mz ind in
private lemma single (hz : ∀ i, (∫ ω, Z i ω) = 0)
    (q : Four m n) (a : Row) (j : Fin (m+1)) (t : Bool)
    (unique : ∀ z : Pos m, link w (q a) j t = link w (q z.1) z.2 t → (a,j) = z) :
    (∫ ω, joint w Z q ω) = 0 := by
  let i := link w (q a) j t
  let Y := fun ω => ∏ p ∈ univ.erase (j,t), Z (link w (q a) p.1 p.2) ω
  have uniq (b : Row) (p : Place m) (he : link w (q b) p.1 p.2 = i) :
      a = b ∧ (j,t) = p := by
    obtain ⟨k,u⟩ := p
    obtain rfl : u = t := congrArg Prod.fst he
    obtain ⟨⟩ := unique (b,k) he.symm
    exact ⟨rfl,rfl⟩
  have mx : Measurable[info Z {i}] (Z i) := inside Z rfl
  have my : Measurable[info Z {i}ᶜ] Y := Finset.measurable_prod _ fun p hp =>
    inside Z fun he => (mem_erase.1 hp).1 (uniq a p he).2.symm
  have fact (ω : Ω) : monoTerm w Z (q a) ω = Z i ω * Y ω :=
    (mul_prod_erase univ (fun p : Place m => Z (link w (q a) p.1 p.2) ω) (mem_univ (j,t))).symm
  have mean : (∫ ω, monoTerm w Z (q a) ω) = 0 := by
    simp_rw [fact]
    exact cancel mz ind mx my (hz i)
  have he (ω : Ω) : joint w Z q ω =
      Z i ω * (Y ω * ∏ b ∈ univ.erase a, centered w Z (q b) ω) := by
    rw [joint, ← mul_prod_erase univ _ (mem_univ a),centered,mean,sub_zero,fact,mul_assoc]
  simp_rw [he]
  exact cancel mz ind mx (my.mul (Finset.measurable_prod _ fun b hb => cent_meas w Z
    fun p he => (mem_erase.1 hb).1 (uniq b p he).1.symm)) (hz i)

include mz ind in
private lemma supported (hz : ∀ i, (∫ ω, Z i ω) = 0)
    (integ : ∀ v : Circuit m n, Integrable (monoTerm w Z v)) (q : Four m n)
    (h : (∫ ω, joint w Z q ω) ≠ 0) : good w q :=
  ⟨fun a => by_contra fun ha => h (isolated w mz ind q a ha (integ _)),
    fun ⟨a,j⟩ t => by_contra fun no => h (single w mz ind hz q a j t
      fun z he => by_contra fun ne => no ⟨z,ne,he⟩)⟩

private lemma consSum (f : Circuit m n → ℂ) :
    (∑ v, f v) = ∑ a : Fin n, ∑ u : Fin m → Fin n, f (Fin.cons a u) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

private lemma path (A : Bool → Matrix (Fin n) (Fin n) ℂ) (l : List Bool) (b : Bool)
    (a z : Fin n) :
    ((b :: l).map A).prod a z =
      ∑ u : Fin l.length → Fin n, ∏ j : Fin (l.length+1),
        A ((b :: l).get j) ((Fin.cons a u : Fin (l.length + 1) → Fin n) j) ((Fin.snoc u z : Fin (l.length + 1) → Fin n) j) := by
  induction l generalizing a b with
  | nil =>
    simp [Fin.snoc_zero]
  | cons c l ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    simp only [List.length_cons]
    rw [consSum]
    refine sum_congr rfl fun x _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
    simp

private lemma traceSum (A : Bool → Matrix (Fin n) (Fin n) ℂ) (l : List Bool) (b : Bool) :
    ((b :: l).map A).prod.trace =
      ∑ v : Circuit l.length n, ∏ j : Fin (l.length+1),
        A ((b :: l).get j) (v j) (v (j+1)) := by
  rw [Matrix.trace,consSum]
  refine sum_congr rfl fun a _ => ?_
  rw [diag_apply,path]
  simp_rw [Fin.snoc_eq_cons_rotate, finRotate_apply]

def matrixAt (Z : Key → Ω → ℝ) (n : ℕ) (ω : Ω) (b : Bool) :=
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    (((1 / Real.sqrt (n : ℝ)) *
      (Z (false, ((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
       Z (true, ((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) : ℝ) : ℂ)
  if b then Mᴴ else M

def scale (m n : ℕ) : ℝ := 1 / (n:ℝ) * (1 / Real.sqrt (n:ℝ))^(m+1)

def traceVar (Z : Key → Ω → ℝ) (n : ℕ) (word : List Bool) (ω : Ω) :=
  (1 / (n:ℝ)) * ((word.map (matrixAt Z n ω)).prod.trace).re

private lemma entry (ω : Ω) (v : Circuit m n) (j : Fin (m+1)) :
    matrixAt Z n ω (w j) (v j) (v (j+1)) =
    (((1 / Real.sqrt (n:ℝ)) * ∏ t, Z (link w v j t) ω : ℝ) : ℂ) := by
  rw [Fintype.prod_bool]
  cases h : w j <;> simp [matrixAt,link,h] <;> ring_nf <;> simp

private lemma expand (ω : Ω) (l : List Bool) (b : Bool) :
    traceVar Z n (b::l) ω =
      scale l.length n * ∑ v : Circuit l.length n, monoTerm (b::l).get Z v ω := by
  unfold traceVar scale
  rw [traceSum,Complex.re_sum,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [entry (b::l).get]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,monoTerm,Fintype.prod_prod_type]

def bound (m : ℕ) (B : ℝ) := |B| ^ ((m+1)*2)

variable {B : ℝ} (hb : ∀ i ω, |Z i ω| ≤ B)

include hb in
private lemma mono_bound (v : Circuit m n) (ω : Ω) :
    ‖monoTerm w Z v ω‖ ≤ bound m B := by
  rw [monoTerm,norm_prod]
  exact (prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ =>
    (hb _ _).trans (le_abs_self B)).trans_eq (by simp [bound])

include mz hb in
private lemma mono_int (v : Circuit m n) : Integrable (monoTerm w Z v) :=
  .of_bound (by unfold monoTerm; fun_prop) _ (ae_of_all _ (mono_bound w hb v))

include hb in
private lemma joint_bound (q : Four m n) (ω : Ω) :
    ‖joint w Z q ω‖ ≤ (2 * bound m B)^4 := by
  rw [joint,norm_prod]
  refine (prod_le_prod (g := fun _ => 2 * bound m B) (fun _ _ => norm_nonneg _)
    fun a _ => ?_).trans_eq (by simp)
  have h := norm_integral_le_of_norm_le_const (μ := volume) (ae_of_all _ (mono_bound w hb (q a)))
  rw [probReal_univ, mul_one] at h
  exact (norm_sub_le _ _).trans ((add_le_add (mono_bound w hb _ ω) h).trans_eq (two_mul _).symm)

include mz hb ind in
private lemma unscaled (hz : ∀ i, (∫ ω, Z i ω) = 0) :
    (∫ ω, (∑ v : Circuit m n, centered w Z v ω)^4) ≤
      (Fintype.card (Pattern m) : ℝ) * ((4*(n:ℝ))^(2*(m+1)) * (n*n:ℝ)) *
        (2 * bound m B)^4 := by
  have ex (ω : Ω) : (∑ v : Circuit m n, centered w Z v ω)^4 = ∑ q : Four m n, joint w Z q ω :=
    Fintype.sum_pow _ 4
  simp_rw [ex]
  rw [integral_finsetSum, ← sum_filter_of_ne fun q _ h =>
    supported w mz ind hz (mono_int w mz hb) q h]
  · refine (sum_le_card_nsmul _ _ ((2 * bound m B)^4) fun q _ => ?_).trans ?_
    · simpa using (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (μ := volume)
        (ae_of_all _ (joint_bound w hb q)))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mod_cast count w) (by positivity)
  exact fun q _ => .of_bound (by unfold joint centered monoTerm; fun_prop) _
    (ae_of_all _ (joint_bound w hb q))

include mz hb ind in
theorem estimate (hz : ∀ i, (∫ ω, Z i ω) = 0) (word : List Bool) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∫ ω, (traceVar Z n word ω - ∫ z, traceVar Z n word z)^4) ≤ C / (n:ℝ)^2 := by
  cases word with
  | nil => exact ⟨0,fun n _ => by simp [traceVar]⟩
  | cons b l =>
    refine ⟨Fintype.card (Pattern l.length) * 4^(2*(l.length+1)) * (2 * bound l.length B)^4,
      fun n hn => ?_⟩
    have e (ω : Ω) :
        traceVar Z n (b::l) ω - (∫ z, traceVar Z n (b::l) z) =
        scale l.length n * ∑ v : Circuit l.length n, centered (b::l).get Z v ω := by
      simp_rw [expand]
      rw [integral_const_mul,integral_finsetSum _ (fun v _ => mono_int _ mz hb v),
        ← mul_sub, ← sum_sub_distrib]
      rfl
    simp_rw [e,mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (unscaled _ mz ind hb hz) (by positivity)).trans_eq ?_
    have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have : 0 < Real.sqrt n := by positivity
    unfold scale
    generalize Real.sqrt n = s at *
    rw [← h]
    simp only [one_div,inv_pow]
    field_simp
    ring

end Quartet
end

theorem OMA.solution : OMA.R_arxiv_2008_05916_R2_H1_R1.H2 := by
  intro Ω _ _ x y B mx my ind _ _ bx byy ex ey word
  exact Quartet.estimate (Z := fun p => Sum.elim x y (Equiv.boolProdEquivSum ℤ p))
    (by rintro ⟨_|_,a⟩; exacts [mx a,my a]) (ind.precomp (Equiv.injective _))
    (by rintro ⟨_|_,a⟩; exacts [bx a,byy a])
    (by rintro ⟨_|_,a⟩; exacts [(ex a).1,(ey a).1]) word
