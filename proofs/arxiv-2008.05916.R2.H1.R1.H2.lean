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
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace Quartet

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
  by_cases h : ∃ (t : Bool) (i k j l : Row), i ≠ k ∧ j ≠ i ∧ j ≠ k ∧
      l ≠ i ∧ l ≠ k ∧ E t i j ∧ E t k l
  · obtain ⟨t,i,k,j,l,hik,hji,hjk,hli,hlk,hij,hkl⟩ := h
    refine ⟨fun _ => !t, i, k, hik, fun _ _ _ => rfl, ?_⟩
    rintro a (rfl|rfl)
    · exact ⟨j,hji,hjk,by simpa using hij⟩
    · exact ⟨l,hli,hlk,by simpa using hkl⟩
  have forced (t : Bool) (a b c d : Row) (ab : E t a b) (ca : c ≠ a) (cb : c ≠ b)
      (u : Bool) (cd : E u c d) : u = !t := by
    by_contra hu
    have eq : u = t := by cases u <;> cases t <;> simp_all only [Bool.not_true,
      Bool.not_false, not_true_eq_false, not_false_eq_true, Bool.false_eq_true]
    subst u
    by_cases da : d = a
    · subst d
      exact h ⟨t,b,c,a,a,cb.symm,ne _ _ _ ab,ca.symm,ne _ _ _ ab,ca.symm,sym _ _ _ ab,cd⟩
    exact h ⟨t,a,c,b,d,ca.symm,(ne _ _ _ ab).symm,cb.symm,da,(ne _ _ _ cd).symm,ab,cd⟩
  obtain ⟨t,b,ab⟩ := all 0
  obtain ⟨c,d,hc,hcb,hd,hdb,hcd,cover⟩ := others 0 b (ne _ _ _ ab)
  obtain ⟨u,e,ce⟩ := all c
  obtain ⟨v,g,dg⟩ := all d
  have eu := forced t 0 b c e ab hc hcb u ce
  have ev := forced t 0 b d g ab hd hdb v dg
  subst u v
  have ed : e = d := by
    by_contra he
    have hh := forced (!t) c e d g ce hcd.symm (Ne.symm he) (!t) dg
    cases t <;> contradiction
  subst e
  let f := fun a : Row => if a = 0 ∨ a = b then !t else t
  have no (a z : Row) (az : E (f a) a z) : False := by
    by_cases ha : a = 0 ∨ a = b
    · have ac : a ≠ c := by grind
      have ad : a ≠ d := by grind
      have heq := forced (!t) c d a z ce ac ad (f a) az
      simp [f,ha] at heq
    · have heq := forced t 0 b a z ab (by tauto) (by tauto) (f a) az
      simp [f,ha] at heq
  refine ⟨f,0,c,hc.symm,fun a z az => (no a z az).elim,?_⟩
  rintro a (rfl|rfl)
  · exact ⟨b,(ne _ _ _ ab).symm,hcb.symm,by simpa [f] using ab⟩
  · exact ⟨d,hd,hcd.symm,by simpa [f,hc,hcb] using ce⟩

variable {m n : ℕ}
abbrev Circuit (m n : ℕ) := Fin (m+1) → Fin n
abbrev Pos (m : ℕ) := Row × Fin (m+1)
abbrev Four (m n : ℕ) := Row → Circuit m n

def next (j : Fin (m+1)) : Fin (m+1) :=
  if h : j.val < m then ⟨j.val+1, by omega⟩ else 0

/-- False denotes an oriented difference, true an unoriented sum. -/
def link (w : Fin (m+1) → Bool) (v : Circuit m n) (j : Fin (m+1)) (t : Bool) : ℤ :=
  let a : ℤ := (v j).val + 1
  let b : ℤ := (v (next j)).val + 1
  if t then a+b else if w j then b-a else a-b

variable (w : Fin (m+1) → Bool)

private lemma propagate {v u : Circuit m n} (t : Bool)
    (eq : ∀ j, link w v j t = link w u j t)
    (j : Fin (m+1)) (atj : v j = u j) : v = u := by
  have all (i : Fin (m+1)) : v i = u i ↔ v 0 = u 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e := eq i.castSucc
      have hn : next i.castSucc = i.succ := by simp [next,i.isLt,Fin.ext_iff]
      rw [← ih]
      unfold link at e
      rw [hn] at e
      cases t <;> cases b : w i.castSucc <;> simp [b] at e <;> simp only [Fin.ext_iff] <;> omega
  exact funext fun i => (all i).mpr ((all j).mp atj)

private lemma recover {v u : Circuit m n} (t : Bool)
    (eq : ∀ j, link w v j t = link w u j t)
    (j : Fin (m+1)) (other : link w v j (!t) = link w u j (!t)) : v = u := by
  apply propagate w t eq j
  have h := eq j
  apply Fin.ext
  cases t <;> cases b : w j <;> simp [link,b] at h other <;> omega

def linked (q : Four m n) (t : Bool) (a b : Row) : Prop :=
  a ≠ b ∧ ∃ j k, link w (q a) j t = link w (q b) k t

def good (q : Four m n) : Prop :=
  (∀ a, ∃ t b, linked w q t a b) ∧
  ∀ (p : Pos m) t, ∃ z : Pos m, p ≠ z ∧ link w (q p.1) p.2 t = link w (q z.1) z.2 t

private lemma small {α β : Type} [Fintype α] [DecidableEq β] (L : α → β)
    (rep : ∀ p, ∃ z, p ≠ z ∧ L p = L z) :
    (univ.image L).card * 2 ≤ Fintype.card α := by
  classical
  calc
    _ = ∑ _b ∈ univ.image L, 2 := by simp
    _ ≤ ∑ b ∈ univ.image L, (univ.filter fun p => L p = b).card := by
      apply sum_le_sum
      intro b hb
      obtain ⟨p,_,rfl⟩ := mem_image.mp hb
      obtain ⟨z,hz,ez⟩ := rep p
      have sub : ({p,z} : Finset α) ⊆ univ.filter fun a => L a = L p := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl|rfl <;> simp [ez]
      simpa [hz] using card_le_card sub
    _ = _ := by
      rw [← card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem L hi),card_univ]

abbrev Slots (m : ℕ) := Fin (2*(m+1))

private lemma pack (L : Pos m → Fin (4*n)) (rep : ∀ p, ∃ z, p ≠ z ∧ L p = L z)
    (hn : 0 < n) :
    ∃ (tag : Pos m → Slots m) (vals : Slots m → Fin (4*n)), ∀ p, vals (tag p) = L p := by
  let S := univ.image L
  have h : Fintype.card S ≤ Fintype.card (Slots m) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have hh := small L rep
    simp only [Pos, Row, Fintype.card_prod, Fintype.card_fin] at hh
    unfold S
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let a (p : Pos m) : S := ⟨L p,mem_image_of_mem _ (mem_univ _)⟩
  let d : Fin (4*n) := ⟨0, by omega⟩
  exact ⟨fun p => e (a p), Function.extend e Subtype.val (fun _ => d),
    fun p => e.injective.extend_apply _ _ (a p)⟩

def digit (v : Circuit m n) (j : Fin (m+1)) (t : Bool) : Fin (4*n) :=
  ⟨(link w v j t + n).toNat, by
    have h := (v j).isLt
    have k := (v (next j)).isLt
    dsimp only [link]
    split_ifs <;> omega⟩

private lemma digit_eq {v u : Circuit m n} {j : Fin (m+1)} {t : Bool}
    (h : digit w v j t = digit w u j t) : link w v j t = link w u j t := by
  have lo (x : Circuit m n) : 0 ≤ link w x j t + n := by
    have a := (x j).isLt
    have b := (x (next j)).isLt
    dsimp only [link]
    split_ifs <;> omega
  have hh := congrArg Fin.val h
  change (link w v j t + n).toNat = (link w u j t + n).toNat at hh
  have := lo v
  have := lo u
  omega

abbrev Pattern (m : ℕ) :=
  (Row → Bool) × Row × Row × (Bool → Pos m → Pos m → Prop) × (Pos m → Slots m)

abbrev Code (m n : ℕ) := Pattern m × (Slots m → Fin (4*n)) × Fin n × Fin n

def contact (q : Four m n) (t : Bool) (p z : Pos m) :=
  link w (q p.1) p.2 t = link w (q z.1) z.2 t

def fits (q : Four m n) (c : Code m n) : Prop :=
  let (pat,vals,s,r) := c
  let (f,x,y,R,tag) := pat
  contact w q = R ∧ q x 0 = s ∧ q y 0 = r ∧
    ∀ p : Pos m, vals (tag p) = digit w (q p.1) p.2 (f p.1)

/-- Two starting vertices and at most half as many labels as positions
suffice, together with a pattern independent of the matrix size. -/
private lemma encode (hn : 0 < n) (q : Four m n) (hq : good w q) :
    ∃ c : Code m n, fits w q c ∧ ∀ u, fits w u c → u = q := by
  have sym : ∀ t a b, linked w q t a b → linked w q t b a := by
    rintro t a b ⟨ab,j,k,h⟩
    exact ⟨ab.symm,k,j,h.symm⟩
  obtain ⟨f,i,k,hik,hf,save⟩ := select (linked w q) sym (fun _ _ _ h => h.1) hq.1
  obtain ⟨x,y,hxi,hxk,hyi,hyk,hxy,cover⟩ := others i k hik
  let L := fun p : Pos m => digit w (q p.1) p.2 (f p.1)
  have rep (p : Pos m) : ∃ z, p ≠ z ∧ L p = L z := by
    obtain ⟨z,hz,eq⟩ := hq.2 p (f p.1)
    have e : f p.1 = f z.1 := by
      by_cases h : p.1 = z.1
      · rw [h]
      exact hf _ _ ⟨h,p.2,z.2,eq⟩
    refine ⟨z,hz,Fin.ext ?_⟩
    simp only [L,digit,eq,← e]
  obtain ⟨tag,vals,hv⟩ := pack L rep hn
  refine ⟨((f,x,y,contact w q,tag),vals,q x 0,q y 0), ⟨rfl,rfl,rfl,hv⟩,?_⟩
  intro u hu
  obtain ⟨R,hx,hy,huv⟩ := hu
  have eq (a : Row) (j : Fin (m+1)) :
      link w (u a) j (f a) = link w (q a) j (f a) :=
    digit_eq w ((huv (a,j)).symm.trans (hv (a,j)))
  have fixed (a : Row) (ai : a ≠ i) (ak : a ≠ k) : u a = q a := by
    apply propagate w (f a) (eq a) 0
    rcases cover a with h|h|rfl|rfl
    · contradiction
    · contradiction
    · exact hx
    · exact hy
  funext a
  by_cases ha : a = i ∨ a = k
  · obtain ⟨b,bi,bk,_,j,l,e⟩ := save a ha
    have e' : contact w u (!(f a)) (a,j) (b,l) := by rw [R]; exact e
    change link w (u a) j (!(f a)) = link w (u b) l (!(f a)) at e'
    rw [fixed b bi bk] at e'
    exact recover w (f a) (eq a) j (e'.trans e.symm)
  exact fixed a (by tauto) (by tauto)

def quartets (n : ℕ) := (univ : Finset (Four m n)).filter (good w)

theorem count (hn : 0 < n) :
    (quartets w n).card ≤ Fintype.card (Pattern m) * ((4*n)^(2*(m+1)) * (n*n)) := by
  have ex (q : ↥(quartets w n)) := encode w hn q.val (mem_filter.mp q.property).2
  choose code hc huniq using ex
  have inj : Function.Injective code := by
    intro q u h
    exact Subtype.ext (huniq u q.val (by rw [← h]; exact hc q))
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe] at h
  simpa only [Code, Slots, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using h

abbrev Key := ℤ ⊕ ℤ
abbrev Place (m : ℕ) := Fin (m+1) × Bool

def key (v : Circuit m n) (p : Place m) : Key :=
  if p.2 then .inr (link w v p.1 true) else .inl (link w v p.1 false)

private lemma same_key {u v : Circuit m n} {p z : Place m} :
    key w u p = key w v z ↔ p.2 = z.2 ∧ link w u p.1 p.2 = link w v z.1 p.2 := by
  obtain ⟨j,b⟩ := p
  obtain ⟨k,c⟩ := z
  cases b <;> cases c <;> simp [key]

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (Z : Key → Ω → ℝ)

abbrev info (s : Set Key) : MeasurableSpace Ω :=
  ⨆ i ∈ s, MeasurableSpace.comap (Z i) inferInstance

omit [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma inside {s : Set Key} {i : Key} (hi : i ∈ s) : Measurable[info Z s] (Z i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

def monoTerm (v : Circuit m n) (ω : Ω) : ℝ := ∏ p, Z (key w v p) ω

def centered (v : Circuit m n) (ω : Ω) := monoTerm w Z v ω - ∫ z, monoTerm w Z v z

def joint (q : Four m n) (ω : Ω) := ∏ a, centered w Z (q a) ω

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma cent_meas {s : Set Key} {v : Circuit m n} (h : ∀ p, key w v p ∈ s) :
    Measurable[info Z s] (centered w Z v) :=
  (univ.measurable_prod (f := fun p => Z (key w v p)) (fun p _ => inside Z (h p))).sub
    measurable_const

variable {Z} (mz : ∀ i, Measurable (Z i)) (ind : iIndepFun Z volume)

include mz ind in
omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma cancel {s : Set Key} {X Y : Ω → ℝ} (mx : Measurable[info Z s] X)
    (my : Measurable[info Z sᶜ] Y) (zero : (∫ ω, X ω) = 0) :
    (∫ ω, X ω * Y ω) = 0 := by
  have le (A : Set Key) : info Z A ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun i _ => (mz i).comap_le
  have h : Indep (info Z s) (info Z sᶜ) volume :=
    indep_iSup_of_disjoint (fun i => (mz i).comap_le)
      ((iIndepFun_iff_iIndep _ Z volume).mp ind) disjoint_compl_right
  have hi : IndepFun X Y volume := indep_of_indep_of_le h mx.comap_le my.comap_le
  exact (hi.integral_mul_eq_mul_integral (mx.mono (le _) le_rfl).aestronglyMeasurable
    (my.mono (le _) le_rfl).aestronglyMeasurable).trans (by rw [zero,zero_mul])

-- Factor a whole centered circuit from the other three.
include mz ind in
private lemma isolated (q : Four m n) (a : Row) (ha : ¬ ∃ t b, linked w q t a b)
    (integ : Integrable (monoTerm w Z (q a))) :
    (∫ ω, joint w Z q ω) = 0 := by
  let S := Set.range (key w (q a))
  let Y := fun ω => ∏ b ∈ univ.erase a, centered w Z (q b) ω
  have my : Measurable[info Z Sᶜ] Y := by
    apply Finset.measurable_prod
    intro b hb
    apply cent_meas
    intro p
    rintro ⟨z,h⟩
    exact ha ⟨z.2,b,(mem_erase.mp hb).1.symm,z.1,p.1,((same_key w).mp h).2⟩
  have zero : (∫ ω, centered w Z (q a) ω) = 0 := by
    unfold centered
    rw [integral_sub integ (integrable_const _)]
    simp
  have he (ω : Ω) : joint w Z q ω = centered w Z (q a) ω * Y ω :=
    (mul_prod_erase univ (fun b => centered w Z (q b) ω) (mem_univ a)).symm
  simp_rw [he]
  exact cancel mz ind (cent_meas w Z (fun p => Set.mem_range_self p)) my zero

-- A singleton kills its own monomial mean first, then the joint integral.
include mz ind in
omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma single (hz : ∀ i, (∫ ω, Z i ω) = 0)
    (q : Four m n) (a : Row) (r : Place m)
    (unique : ∀ b p, key w (q a) r = key w (q b) p → a = b ∧ r = p) :
    (∫ ω, joint w Z q ω) = 0 := by
  let i := key w (q a) r
  let Y := fun ω => ∏ p ∈ univ.erase r, Z (key w (q a) p) ω
  let W := fun ω => ∏ b ∈ univ.erase a, centered w Z (q b) ω
  have mx : Measurable[info Z {i}] (Z i) := inside Z (Set.mem_singleton i)
  have my : Measurable[info Z {i}ᶜ] Y := by
    apply Finset.measurable_prod
    intro p hp
    apply inside
    intro he
    exact (mem_erase.mp hp).1 (unique a p (Eq.symm he)).2.symm
  have mw : Measurable[info Z {i}ᶜ] W := by
    apply Finset.measurable_prod
    intro b hb
    apply cent_meas
    intro p he
    exact (mem_erase.mp hb).1 (unique b p (Eq.symm he)).1.symm
  have fact (ω : Ω) : monoTerm w Z (q a) ω = Z i ω * Y ω :=
    (mul_prod_erase univ (fun p => Z (key w (q a) p) ω) (mem_univ r)).symm
  have mean : (∫ ω, monoTerm w Z (q a) ω) = 0 := by
    simp_rw [fact]
    exact cancel mz ind mx my (hz i)
  have he (ω : Ω) : joint w Z q ω = Z i ω * (Y ω * W ω) := by
    have e : joint w Z q ω = centered w Z (q a) ω * W ω :=
      (mul_prod_erase univ (fun b => centered w Z (q b) ω) (mem_univ a)).symm
    rw [e, centered, mean,sub_zero,fact,mul_assoc]
  simp_rw [he]
  exact cancel mz ind mx (my.mul mw) (hz i)

include mz ind in
private lemma supported (hz : ∀ i, (∫ ω, Z i ω) = 0)
    (integ : ∀ v : Circuit m n, Integrable (monoTerm w Z v)) (q : Four m n)
    (h : (∫ ω, joint w Z q ω) ≠ 0) : good w q := by
  constructor
  · intro a
    by_contra ha
    exact h (isolated w mz ind q a ha (integ _))
  · rintro ⟨a,j⟩ t
    by_contra no
    apply h
    apply single w mz ind hz q a (j,t)
    rintro b ⟨k,u⟩ he
    obtain ⟨et,el⟩ := (same_key w).mp he
    change t = u at et
    subst u
    by_cases eq : (a,j) = (b,k)
    · simp_all only [Prod.mk.injEq, and_true]
    exact (no ⟨(b,k),eq,el⟩).elim

section Trace
open Matrix

private lemma consSum (f : Circuit m n → ℂ) :
    (∑ v, f v) = ∑ a : Fin n, ∑ u : Fin m → Fin n, f (Fin.cons a u) := by
  let e := Fin.consEquiv (n := m) (fun _ => Fin n)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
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
    apply sum_congr rfl
    intro x _
    rw [ih, Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    conv_rhs => rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
    simp

private lemma closePath (a : Fin n) (u : Fin m → Fin n) (j : Fin (m+1)) :
    (Fin.snoc u a : Fin (m+1) → Fin n) j = (Fin.cons a u : Fin (m+1) → Fin n) (next j) := by
  cases j using Fin.lastCases with
  | last => simp [next]
  | cast i =>
    have hn : next i.castSucc = i.succ := by simp [next,i.isLt,Fin.ext_iff]
    rw [hn, Fin.snoc_castSucc, Fin.cons_succ]

private lemma traceSum (A : Bool → Matrix (Fin n) (Fin n) ℂ) (l : List Bool) (b : Bool) :
    ((b :: l).map A).prod.trace =
      ∑ v : Circuit l.length n, ∏ j : Fin (l.length+1),
        A ((b :: l).get j) (v j) (v (next j)) := by
  rw [Matrix.trace,consSum]
  apply sum_congr rfl
  intro a _
  change ((b :: l).map A).prod a a = _
  rw [path]
  simp_rw [closePath]

def matrixAt (Z : Key → Ω → ℝ) (n : ℕ) (ω : Ω) (b : Bool) :=
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    (((1 / Real.sqrt (n : ℝ)) *
      (Z (.inl (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ))) ω *
       Z (.inr (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ))) ω) : ℝ) : ℂ)
  if b then Mᴴ else M

def scale (m n : ℕ) : ℝ := 1 / (n:ℝ) * (1 / Real.sqrt (n:ℝ))^(m+1)

def traceVar (Z : Key → Ω → ℝ) (n : ℕ) (word : List Bool) (ω : Ω) :=
  (1 / (n:ℝ)) * ((word.map (matrixAt Z n ω)).prod.trace).re

omit [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma entry (ω : Ω) (v : Circuit m n) (j : Fin (m+1)) :
    matrixAt Z n ω (w j) (v j) (v (next j)) =
    (((1 / Real.sqrt (n:ℝ)) * ∏ t : Bool, Z (key w v (j,t)) ω : ℝ) : ℂ) := by
  rw [Fintype.prod_bool]
  cases h : w j <;> simp [matrixAt,key,link,h] <;> ring_nf <;> simp

omit [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma expand (ω : Ω) (l : List Bool) (b : Bool) :
    traceVar Z n (b::l) ω =
      scale l.length n * ∑ v : Circuit l.length n, monoTerm (b::l).get Z v ω := by
  let W : Fin (l.length+1) → Bool := (b::l).get
  unfold traceVar scale
  rw [traceSum,Complex.re_sum,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  change (∏ j, matrixAt Z n ω (W j) (v j) (v (next j))).re = _
  simp_rw [entry W]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,monoTerm,Fintype.prod_prod_type]
end Trace

def bound (m : ℕ) (B : ℝ) := |B| ^ ((m+1)*2)

variable {B : ℝ} (hb : ∀ i ω, |Z i ω| ≤ B)

include hb in
omit [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma mono_bound (v : Circuit m n) (ω : Ω) :
    ‖monoTerm w Z v ω‖ ≤ bound m B := by
  unfold monoTerm
  rw [norm_prod]
  calc
    _ ≤ ∏ _p : Place m, |B| := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro p _
      rw [Real.norm_eq_abs]
      exact (hb _ _).trans (le_abs_self _)
    _ = _ := by simp [Place,bound]

include mz hb in
private lemma mono_int (v : Circuit m n) : Integrable (monoTerm w Z v) :=
  Integrable.of_bound
    (univ.measurable_prod (f := fun p => Z (key w v p)) (fun _ _ => mz _)).aestronglyMeasurable
      (bound m B) (Filter.Eventually.of_forall (mono_bound w hb v))

include hb in
private lemma joint_bound (q : Four m n) (ω : Ω) :
    ‖joint w Z q ω‖ ≤ (2 * bound m B)^4 := by
  unfold joint
  rw [norm_prod]
  calc
    _ ≤ ∏ _a : Row, 2 * bound m B := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro a _
      have h : ‖∫ z, monoTerm w Z (q a) z‖ ≤ bound m B := by
        simpa using norm_integral_le_of_norm_le_const (μ := volume)
          (Filter.Eventually.of_forall (mono_bound w hb (q a)))
      unfold centered
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (mono_bound w hb _ ω) h)
    _ = _ := by simp [Row]

include mz hb in
private lemma joint_int (q : Four m n) : Integrable (joint w Z q) := by
  apply Integrable.of_bound _ _ (Filter.Eventually.of_forall (joint_bound w hb q))
  apply Measurable.aestronglyMeasurable
  apply Finset.measurable_prod
  intro a _
  exact (univ.measurable_prod (f := fun p => Z (key w (q a) p))
    (fun p _ => mz _)).sub measurable_const

include mz hb ind in
private lemma unscaled (hz : ∀ i, (∫ ω, Z i ω) = 0) (hn : 0 < n) :
    (∫ ω, (∑ v : Circuit m n, centered w Z v ω)^4) ≤
      (Fintype.card (Pattern m) : ℝ) * ((4*(n:ℝ))^(2*(m+1)) * (n*n:ℝ)) *
        (2 * bound m B)^4 := by
  have ex (ω : Ω) : (∑ v : Circuit m n, centered w Z v ω)^4 =
      ∑ q : Four m n, joint w Z q ω := by
    rw [sum_pow',Fintype.piFinset_univ]
    rfl
  simp_rw [ex]
  rw [integral_finsetSum _ (fun i _ => joint_int w mz hb i)]
  have rest (q : Four m n) (hq : q ∉ quartets w n) : (∫ ω, joint w Z q ω) = 0 := by
    by_contra h
    exact hq (mem_filter.mpr ⟨mem_univ _, supported w mz ind hz (mono_int w mz hb) q h⟩)
  rw [← sum_subset (subset_univ (quartets w n)) (fun q _ hq => rest q hq)]
  calc
    _ ≤ ∑ _q ∈ quartets w n, (2 * bound m B)^4 := by
      apply sum_le_sum
      intro q _
      apply le_trans (le_abs_self _)
      rw [← Real.norm_eq_abs]
      simpa using norm_integral_le_of_norm_le_const (μ := volume)
        (Filter.Eventually.of_forall (joint_bound w hb q))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast count w hn

private lemma normalize (hn : 0 < n) (m : ℕ) (A D : ℝ) :
    scale m n ^ 4 * (A * ((4*(n:ℝ))^(2*(m+1)) * (n*n:ℝ)) * D) =
      A * 4^(2*(m+1)) * D / (n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by positivity
  have h : (Real.sqrt (n:ℝ) ^ (m+1))^4 = (n:ℝ)^(2*(m+1)) := by
    rw [← pow_mul, show (m+1)*4 = 2*(2*(m+1)) by omega,pow_mul,Real.sq_sqrt hp.le]
  unfold scale
  rw [mul_pow, one_div_pow, one_div_pow, one_div_pow, h, mul_pow (4:ℝ)]
  field_simp

include mz hb ind in
theorem estimate (hz : ∀ i, (∫ ω, Z i ω) = 0) (word : List Bool) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∫ ω, (traceVar Z n word ω - ∫ z, traceVar Z n word z)^4) ≤ C / (n:ℝ)^2 := by
  cases word with
  | nil =>
    refine ⟨0,fun n _ => ?_⟩
    simp [traceVar]
  | cons b l =>
    let W : Fin (l.length+1) → Bool := (b::l).get
    let A : ℝ := Fintype.card (Pattern l.length)
    let D := (2 * bound l.length B)^4
    refine ⟨A * 4^(2*(l.length+1)) * D,?_⟩
    intro n hn
    have e (ω : Ω) :
        traceVar Z n (b::l) ω - (∫ z, traceVar Z n (b::l) z) =
        scale l.length n * ∑ v : Circuit l.length n, centered W Z v ω := by
      simp_rw [expand]
      rw [integral_const_mul,integral_finsetSum _ (fun v _ => mono_int W mz hb v),
        ← mul_sub, ← sum_sub_distrib]
      rfl
    simp_rw [e,mul_pow]
    rw [integral_const_mul, ← normalize hn l.length A D]
    exact mul_le_mul_of_nonneg_left (unscaled W mz ind hb hz hn) (by positivity)

end Quartet
open Quartet

theorem OMA.solution : OMA.R_arxiv_2008_05916_R2_H1_R1.H2 := by
  intro Ω _ _ x y B mx my ind _ _ bx byy ex ey word
  let Z : Key → Ω → ℝ := Sum.elim x y
  have mz : ∀ i, Measurable (Z i) := Sum.rec mx my
  have hb : ∀ i ω, |Z i ω| ≤ B := Sum.rec bx byy
  have hz : ∀ i, (∫ ω, Z i ω) = 0 := by
    rintro (a|a)
    · exact (ex a).1
    · exact (ey a).1
  exact estimate mz ind hb hz word
