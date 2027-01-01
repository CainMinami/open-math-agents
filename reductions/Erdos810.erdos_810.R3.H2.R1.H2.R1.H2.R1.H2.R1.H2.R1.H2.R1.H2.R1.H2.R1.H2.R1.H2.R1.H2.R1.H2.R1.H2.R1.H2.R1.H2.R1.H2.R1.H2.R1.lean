import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-!
# Erdős 810 via the collision cost of a symmetric walk

At a mark one may stay or move along an equal-symbol diagonal
of a marked rectangle. Minimize the total coincidence count of
two independent choices from the same starting mark, summed over
all starts. The transition probabilities must be symmetric.

For every symmetric graph the minimum is at most its independence
number. The diagonal of a minimizer pays for the collision count.
A two-vertex perturbation lets a greedy selection pay for that
diagonal. A disjoint union of cliques attains the bound.

H1 is proved below. H2 asks for boards on which every such walk
has large collision cost. It remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Loops are always permitted, regardless of G. -/
def H1 : Prop :=
  ∀ (X : Type) [DecidableEq X] [Fintype X] (G : X → X → Prop),
    (∀ x y, G x y → G y x) →
    ∃ (p : X → X → ℝ) (A : Finset X),
      (∀ x y, 0 ≤ p x y) ∧ (∀ x y, p x y = p y x) ∧
      (∀ x, ∑ y, p x y = 1) ∧ (∀ x y, p x y ≠ 0 → x = y ∨ G x y) ∧
      (∀ x ∈ A, ∀ y ∈ A, G x y → x = y) ∧
      (∑ x, ∑ y, p x y ^ 2) ≤ (A.card : ℝ)

/-- A single convex minimization on a marked Latin square. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2*q
    ∃ (L : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n)),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      ∀ p : ↥T → ↥T → ℝ,
        (∀ x y, 0 ≤ p x y) → (∀ x y, p x y = p y x) →
        (∀ x, ∑ y, p x y = 1) →
        (∀ x y, p x y ≠ 0 → x = y ∨
          (L x.val.1 x.val.2 = L y.val.1 y.val.2 ∧
            (x.val.1,y.val.2) ∈ T ∧ (y.val.1,x.val.2) ∈ T)) →
        (n : ℝ)^2 ≤ K * (∑ x, ∑ y, p x y ^ 2)


/-- Pick a largest diagonal entry. Its row pays for every diagonal
entry removed with it. No balance inequality is needed at a zero. -/
theorem pivot {X : Type} [DecidableEq X] (G : X → X → Prop)
    (sym : ∀ x y, G x y → G y x) (p : X → X → ℝ) (T : Finset X)
    (nn : ∀ x y, 0 ≤ p x y) (row : ∀ x, ∑ y ∈ T, p x y ≤ 1)
    (balance : ∀ x ∈ T, ∀ y ∈ T, G x y → 0 < p x x → 0 < p y y →
      p x x + p y y ≤ 2*p x y) :
    ∃ A : Finset X, A ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ A, G x y → x = y) ∧
      (∑ x ∈ T, p x x) ≤ (A.card : ℝ) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    obtain ⟨v,hv,top⟩ := exists_max_image T (fun x => p x x) ne
    let B := T.filter fun y => y = v ∨ G v y
    have sub : B ⊆ T := filter_subset _ _
    have vb : v ∈ B := mem_filter.mpr ⟨hv,Or.inl rfl⟩
    have pay : (∑ y ∈ B, p y y) ≤ 1 := by
      calc
        _ ≤ ∑ y ∈ B, p v y := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨h, rfl | edge⟩ := mem_filter.mp hy
          · exact le_rfl
          rcases le_or_gt (p y y) 0 with hz | pos
          · exact hz.trans (nn v y)
          have hi : p y y ≤ p v v := top y h
          linarith only [hi, balance v hv y h edge (pos.trans_le hi) pos]
        _ ≤ ∑ y ∈ T, p v y := sum_le_sum_of_subset_of_nonneg sub fun y _ _ => nn v y
        _ ≤ 1 := row v
    have smaller : T \ B ⊂ T := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 vb⟩
    have budget (x) : ∑ y ∈ T \ B, p x y ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ => nn x y).trans (row x)
    obtain ⟨A,sa,free,bound⟩ := ih _ smaller budget
      (fun x hx y hy => balance x (sdiff_subset hx) y (sdiff_subset hy))
    have va : v ∉ A := fun h => (mem_sdiff.mp (sa h)).2 vb
    have off (x) (hx : x ∈ A) : ¬ G v x := by
      obtain ⟨ht,hb⟩ := mem_sdiff.mp (sa hx)
      exact fun h => hb (mem_filter.mpr ⟨ht,Or.inr h⟩)
    refine ⟨insert v A,insert_subset hv (Subset.trans sa sdiff_subset),?_,?_⟩
    · intro x hx y hy edge
      rcases mem_insert.mp hx with rfl | hxa <;> rcases mem_insert.mp hy with rfl | hya
      · rfl
      · exact (off _ hya edge).elim
      · exact (off _ hxa (sym _ _ edge)).elim
      · exact free _ hxa _ hya edge
    rw [card_insert_of_notMem va,Nat.cast_add,Nat.cast_one,← sum_sdiff sub]
    exact add_le_add bound pay

set_option maxHeartbeats 1800000 in
/-- Minimize once and round using the diagonal. -/
theorem round_walk : H1 := by
  intro X _ _ G sym
  let Walk (G : X → X → Prop) (p : X → X → ℝ) : Prop :=
    (∀ x y, 0 ≤ p x y) ∧ (∀ x y, p x y = p y x) ∧
    (∀ x, ∑ y, p x y = 1) ∧ (∀ x y, p x y ≠ 0 → x = y ∨ G x y)

  let cost (p : X → X → ℝ) : ℝ := ∑ x, ∑ y, p x y ^ 2

  let stay (x y : X) : ℝ := if x = y then 1 else 0

  have still : Walk G stay := by
    refine ⟨fun x y => ?_,fun x y => ?_,fun x => ?_,fun x y h => ?_⟩
    · unfold stay
      split <;> norm_num
    · simp [stay,eq_comm]
    · simp [stay]
    · exact Or.inl (by by_contra a; simp [stay,a] at h)

  have optimize :
      ∃ p, Walk G p ∧ ∀ r, Walk G r → cost p ≤ cost r := by
    let S : Set (X → X → ℝ) := {p | Walk G p}
    have closed : IsClosed S := by
      have ev (x y : X) : Continuous (fun p : X → X → ℝ => p x y) := by fun_prop
      have repr : S = {p : X → X → ℝ | ∀ x y, 0 ≤ p x y} ∩
        ({p | ∀ x y, p x y = p y x} ∩ ({p | ∀ x, ∑ y, p x y = 1} ∩
        {p | ∀ x y, ∀ _ : ¬(x = y ∨ G x y), p x y = 0})) := by
        ext p
        simp only [S, Walk, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun x => forall_congr' fun y => by tauto
      have allClosed {I : Type} {P : (X → X → ℝ) → I → Prop}
          (h : ∀ i, IsClosed {p | P p i}) : IsClosed {p | ∀ i, P p i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter h
      rw [repr]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact allClosed fun x => allClosed fun y =>
          isClosed_le continuous_const (ev x y)
      · exact allClosed fun x => allClosed fun y =>
          isClosed_eq (ev x y) (ev y x)
      · exact allClosed fun x => isClosed_eq (by fun_prop) continuous_const
      · exact allClosed fun x => allClosed fun y =>
          by
            by_cases h : x = y ∨ G x y
            · simp [h]
            · simpa [h] using (isClosed_eq (ev x y) (continuous_const (y := (0:ℝ))))
    have compact : IsCompact S := by
      refine (isCompact_Icc (a := (0 : X → X → ℝ)) (b := 1)).of_isClosed_subset closed ?_
      intro p hp
      change Walk G p at hp
      refine ⟨hp.1,fun x y => ?_⟩
      change p x y ≤ 1
      exact (single_le_sum (f := p x) (fun z _ => hp.1 x z) (mem_univ y)).trans_eq (hp.2.2.1 x)
    obtain ⟨p,hp,low⟩ := compact.exists_isMinOn ⟨stay,still⟩
      (show Continuous (cost) from by unfold cost; fun_prop).continuousOn
    exact ⟨p,hp,fun r hr => low hr⟩

  have direction {p : X → X → ℝ}
      (low : ∀ r, Walk G r → cost p ≤ cost r) (d : X → X → ℝ)
      (a : ℝ) (ha : 0 < a)
      (ok : ∀ t : ℝ, 0 < t → t ≤ a → Walk G (fun i j => p i j + t * d i j)) :
      0 ≤ ∑ i, ∑ j, p i j * d i j := by
    let b := ∑ i, ∑ j, p i j * d i j
    change 0 ≤ b
    by_contra! hb
    have hn : 0 ≤ cost d := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    let t := min a (-b / (cost d + 1))
    have ht : 0 < t := lt_min ha (div_pos (by linarith) (by linarith))
    have small : t * (cost d + 1) ≤ -b :=
      (le_div_iff₀ (by linarith : 0 < cost d + 1)).mp (min_le_right _ _)
    have cmp := low _ (ok t ht (min_le_left _ _))
    have eq : cost (fun i j => p i j + t * d i j) = cost p + 2*t*b + t^2*cost d := by
      unfold cost b
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [eq] at cmp
    have h : 2*b + t * cost d < 0 := by linarith
    linarith only [cmp,mul_neg_of_pos_of_neg ht h]

  obtain ⟨p,hp,low⟩ := optimize
  have trace_bound : cost p ≤ ∑ x, p x x := by
    have ok (t : ℝ) (ht : 0 < t) (le : t ≤ 1) :
        Walk G (fun i j => p i j + t * (stay i j - p i j)) := by
      have hs := still
      refine ⟨fun i j => ?_,fun i j => ?_,fun i => ?_,fun i j nz => ?_⟩
      · nlinarith only [mul_nonneg (sub_nonneg.mpr le) (hp.1 i j),
          mul_nonneg ht.le (hs.1 i j)]
      · simp only [hp.2.1 i j,hs.2.1 i j]
      · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hp.2.2.1 i, hs.2.2.1 i]
        ring
      · by_contra bad
        have a := not_ne_iff.mp (mt (hp.2.2.2 i j) bad)
        have b := not_ne_iff.mp (mt (hs.2.2.2 i j) bad)
        simp [a,b] at nz
    have h := direction low (fun i j => stay i j - p i j) 1 one_pos ok
    simp only [mul_sub, sum_sub_distrib, stay, mul_ite, mul_zero, mul_one, sum_ite_eq,
      mem_univ, if_true, ← sq] at h
    exact sub_nonneg.mp h

  have balance (x y : X) (xy : G x y) (px : 0 < p x x) (py : 0 < p y y) :
      p x x + p y y ≤ 2*p x y := by
    by_cases same : x = y
    · subst y
      linarith
    let v (i : X) : ℝ := stay x i - stay y i
    let d (i j : X) := -(v i * v j)
    have van (i : X) (a : i ≠ x) (b : i ≠ y) : v i = 0 := by
      simp [v,stay,a.symm,b.symm]
    have vx : v x = 1 := by simp [v,stay,Ne.symm same]
    have vy : v y = -1 := by simp [v,stay,same]
    have vs : ∑ j, v j = 0 := by simp [v,stay,sum_sub_distrib]
    have ok (t : ℝ) (ht : 0 < t) (h : t ≤ min (p x x) (p y y)) :
        Walk G (fun i j => p i j + t * d i j) := by
      obtain ⟨tx,ty⟩ := le_min_iff.mp h
      refine ⟨fun i j => ?_,fun i j => ?_,fun i => ?_,fun i j nz => ?_⟩
      · by_cases a : i = x ∨ i = y
        · by_cases b : j = x ∨ j = y
          · have h0 := hp.1 i j
            rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at h0 ⊢ <;>
              simp only [d,vx,vy] <;> linarith
          · simp [d,van j (not_or.mp b).1 (not_or.mp b).2,hp.1]
        · simp [d,van i (not_or.mp a).1 (not_or.mp a).2,hp.1]
      · unfold d
        simp only [hp.2.1 i j, mul_comm (v i) (v j)]
      · simp only [sum_add_distrib,← mul_sum,hp.2.2.1,d,sum_neg_distrib,vs,mul_zero,neg_zero,add_zero]
      · by_cases a : i = x ∨ i = y
        · by_cases b : j = x ∨ j = y
          · rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> simp [xy,sym x y xy]
          · apply hp.2.2.2 i j
            simpa [d,van j (not_or.mp b).1 (not_or.mp b).2] using nz
        · apply hp.2.2.2 i j
          simpa [d,van i (not_or.mp a).1 (not_or.mp a).2] using nz
    have test (f : X → ℝ) : ∑ j, f j * v j = f x - f y := by
      simp [v,stay,mul_sub,sum_sub_distrib]
    have h := direction low d _ (lt_min px py) ok
    have eq (i : X) : ∑ j, p i j * d i j = (p i y - p i x) * v i := by
      calc
        _ = -v i * ∑ j, p i j * v j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by unfold d; ring
        _ = _ := by rw [test]; ring
    simp_rw [eq] at h
    rw [test (fun i => p i y - p i x),hp.2.1 y x] at h
    linarith

  obtain ⟨A,_,ind,diag⟩ := pivot G sym p univ hp.1
    (fun x => (hp.2.2.1 x).le)
    (fun x _ y _ => balance x y)
  exact ⟨p,A,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,ind,trace_bound.trans diag⟩

/-- On the selected subboard every cut admits the empty matching.
The parent converse converts unit scores into the lifetime test. -/
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  apply OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.converse
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,lr,lc,test⟩ := boards q hq
  let G (x y : ↥T) := L x.val.1 x.val.2 = L y.val.1 y.val.2 ∧
    (x.val.1,y.val.2) ∈ T ∧ (y.val.1,x.val.2) ∈ T
  obtain ⟨p,A,nn,sym,row,supp,ind,small⟩ :=
    take ↥T G (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩)
  have big := (test p nn sym row supp).trans
    (mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ K))
  let U := A.image Subtype.val
  have eq : U.card = A.card := card_image_of_injective _ Subtype.val_injective
  have sub : U ⊆ T := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact a.property
  refine ⟨L,U,fun _ _ => (1:ℝ),lr,lc,fun _ _ _ => le_rfl,?_,?_⟩
  · intro s x hx y hy same a b cut
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have e := ind i hi j hj ⟨same,sub a,sub b⟩
    exact (cut (by rw [e])).elim
  · simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, eq]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left big (by positivity)

theorem rigid {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (row : ∀ x, ∑ y, p x y = 1) (only : ∀ x y, p x y ≠ 0 → x = y) :
    (∑ x, ∑ y, p x y ^ 2) = (Fintype.card V : ℝ) := by
  have diag (x : V) : ∑ y, p x y ^ 2 = 1 := by
    have off (y : V) (ne : y ≠ x) : p x y = 0 :=
      not_ne_iff.mp (mt (only x y) ne.symm)
    have e := row x
    rw [sum_eq_single x (fun y _ ne => off y ne) (by simp)] at e
    rw [sum_eq_single x (fun y _ ne => by simp [off y ne]) (by simp),e,one_pow]
  simp [diag]

/-- Apply the parent layer estimate and the common-cut extraction.
The square stays fixed. The selected marks can change. -/
theorem converse (h : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2) : H2 := by
  have src := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.main
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.search h
  have take := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.extract
  obtain ⟨K,k,hK,hk,boards⟩ := src
  refine ⟨K^2,k,pow_pos hK _,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,w,lr,lc,one,zero,cost⟩ := boards q hq
  let d := fun x : Fin n × Fin n => L x.1 x.2
  let G := fun x y : Fin n × Fin n =>
    x ≠ y ∧ d x = d y ∧ (x.1,y.2) ∈ T ∧ (y.1,x.2) ∈ T
  have inj (x) (_ : x ∈ T) (y) (_ : y ∈ T) (a : d x = d y) (b : x.2 = y.2) : x = y := by
    unfold d at a
    rw [b] at a
    exact Prod.ext (lc _ a) b
  obtain ⟨U,sub,avoid,sz⟩ := take _ _ _ T Prod.snd d G w inj
    (fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩) (fun _ h => h.1 rfl)
    (fun _ _ h => h.2.1) one
    (fun s x hx y hy h => zero s x hx y hy h.2.1 h.2.2.1 h.2.2.2) K (by positivity)
  have big : (n : ℝ)^2 ≤ (↑(K^2 : ℕ) : ℝ)*U.card := by
    rw [Nat.cast_pow]
    let N : ℝ := Fintype.card (Fin n → Bool)
    have npos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have small : (T.card : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast (show T.card ≤ n^2 by simpa [sq] using card_le_univ T)
    simp_rw [← mul_sum] at sz
    apply le_of_mul_le_mul_left _ npos
    unfold N
    linarith only [sz,cost,mul_le_mul_of_nonneg_left small npos.le]
  have safe : ∀ e ∈ U, ∀ f ∈ U, L e.1 e.2 = L f.1 f.2 →
      (e.1,f.2) ∈ U → (f.1,e.2) ∈ U → e = f := by
    intro e he f hf eq a b
    by_contra h
    exact avoid e he f hf ⟨h,eq,sub a,sub b⟩
  refine ⟨L,U,lr,lc,?_⟩
  intro p _ _ row supp
  have diag (x y : ↥U) (nz : p x y ≠ 0) : x = y := by
    rcases supp x y nz with eq|⟨eq,a,b⟩
    · exact eq
    · exact Subtype.ext (safe x.val x.property y.val y.property eq a b)
  rw [rigid p row diag,Fintype.card_coe]
  exact big

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
