import OMAStatements.S_mo_508336
import Mathlib

/-!
# Finite weighted tests for MO 508336

A test may use any finite list of integer vectors and any weights of positive
total mass. One test in k directions yields the same bound simultaneously
for every n ≥ k and every cyclic group. We average over translations and
cyclic rotations of an enumeration of the offsets, and reflect the test to
balance the two layers. This incurs no boundary loss.
-/

namespace OMA.R_mo_508336_R3

open OMA.S_mo_508336 SimpleGraph Finset
open scoped Classical

/-- Encode only the incidences through a middle vertex. -/
def H1 : Prop :=
  ∀ (n N : ℕ) [NeZero N] (A : Finset (ZMod N)), A.card = n →
    ∀ G : SimpleGraph (Fin 3 × ZMod N), G ≤ cyclicGraph A → (cycleGraph 4).Free G →
    (cyclicGraph A).edgeSet.ncard = N * (n + n) ∧
    ∃ (a : Fin n ↪ ZMod N) (U L : ZMod N → Fin n → Prop),
      (G.edgeSet.ncard : ℝ) =
        ∑ x, ∑ i, ((if U x i then (1 : ℝ) else 0) + (if L x i then 1 else 0)) ∧
      ∀ x y i j, i ≠ j → y = x + a i - a j →
        U x i → L x j → U y j → L y i → False

/-- For each tolerance one finite weighted test suffices. Its positions and
directions need not fill a box, and the weights need not be uniform. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k m : ℕ), 0 < k ∧
    ∃ (F : Fin m → Fin k → ℤ) (w v : Fin m → Fin k → ℝ),
    0 < (∑ x, ∑ i, (w x i + v x i)) ∧
    ∀ U L : Fin m → Fin k → Prop,
      (∀ x y i j, i ≠ j →
        F y = F x + Pi.single i 1 - Pi.single j 1 →
        U x i → L x j → U y j → L y i → False) →
      (∑ x, ∑ i, (w x i * (if U x i then (1 : ℝ) else 0) +
        v x i * (if L x i then 1 else 0))) ≤
        (1/2 + ε) * (∑ x, ∑ i, (w x i + v x i))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-508336.R2.lean#L122-L142 (via LTS Wiki)
-- Credit: @bigdegenenergy
private lemma four_cycle {V : Type*} {G : SimpleGraph V} {p q r s : V}
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s) (hsp : G.Adj s p)
    (hpr : p ≠ r) (hqs : q ≠ s) : ¬ (cycleGraph 4).Free G := by
  have hpq' := hpq.symm
  have hqr' := hqr.symm
  have hrs' := hrs.symm
  have hsp' := hsp.symm
  have n₁ := hpq.ne
  have n₂ := hqr.ne
  have n₃ := hrs.ne
  have n₄ := hsp.ne
  let f : Fin 4 → V := ![p, q, r, s]
  intro hfree
  apply hfree
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | (simp [f]; assumption) | (exfalso; revert h; decide)
  · change Function.Injective f
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]


lemma incidence {n N : ℕ} [NeZero N] (A : Finset (ZMod N))
    (a : Fin n ≃ ↥A) (G : SimpleGraph (Fin 3 × ZMod N)) (hs : G ≤ cyclicGraph A) :
    G.edgeSet.ncard = ∑ x : ZMod N, ∑ i : Fin n,
      ((if G.Adj (2,x + (a i).val) (1,x) then (1 : ℕ) else 0) +
       (if G.Adj (0,x - (a i).val) (1,x) then 1 else 0)) := by
  let p (x : ZMod N) (i : Fin n) (b : Bool) : Fin 3 × ZMod N :=
    if b then (2, x + (a i).val) else (0, x - (a i).val)
  let f := fun q : ZMod N × Fin n × Bool => s(p q.1 q.2.1 q.2.2, (1,q.1))
  let S := univ.filter fun q : ZMod N × Fin n × Bool =>
    G.Adj (p q.1 q.2.1 q.2.2) (1,q.1)
  have hf : Function.Injective f := by
    rintro ⟨x,i,b⟩ ⟨y,j,c⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · have hxy : x = y := congrArg Prod.snd h₂
      subst y
      cases b <;> cases c <;> simp [p] at h₁ ⊢
      · exact h₁
      · exact h₁
    · cases b <;> simp [p] at h₁
  have orient (u v : Fin 3 × ZMod N) (h : G.Adj u v) (hv : v.1 = 1)
      (hu : (u.1 = 2 ∧ ∃ d ∈ A, v.2 = u.2 - d) ∨
        (u.1 = 0 ∧ ∃ d ∈ A, v.2 = u.2 + d)) : s(u,v) ∈ f '' (S : Set _) := by
    have he : (1, v.2) = v := Prod.ext hv.symm rfl
    rcases hu with ⟨hl,d,hd,hx⟩ | ⟨hl,d,hd,hx⟩
    · obtain ⟨i,hi⟩ := a.surjective ⟨d,hd⟩
      have hp : p v.2 i true = u :=
        Prod.ext hl.symm (by simp [p,hi,hx])
      refine ⟨(v.2,i,true), ?_, ?_⟩
      · simpa only [S,mem_coe,mem_filter,mem_univ,true_and,hp,he] using h
      · exact congrArg₂ Sym2.mk hp he
    · obtain ⟨i,hi⟩ := a.surjective ⟨d,hd⟩
      have hp : p v.2 i false = u :=
        Prod.ext hl.symm (by simp [p,hi,hx])
      refine ⟨(v.2,i,false), ?_, ?_⟩
      · simpa only [S,mem_coe,mem_filter,mem_univ,true_and,hp,he] using h
      · exact congrArg₂ Sym2.mk hp he
  have hset : G.edgeSet = f '' (S : Set _) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · intro h
        rw [mem_edgeSet] at h
        have hh := hs h
        rw [cyclicGraph,fromRel_adj] at hh
        rcases hh.2 with ⟨hv,hu⟩ | ⟨hu,hv⟩
        · exact orient u v h hv hu
        · rw [Sym2.eq_swap]
          exact orient v u h.symm hu hv
      · rintro ⟨q,hq,he⟩
        rw [← he]
        exact (mem_filter.mp hq).2
  rw [hset,Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]
  simp only [S, card_filter,Fintype.sum_prod_type,Fintype.sum_bool,p, Bool.false_eq_true, ↓reduceIte]


theorem encode : H1 := by
  intro n N inst A hA G hs hf
  let a := (A.equivFinOfCardEq hA).symm
  let e : Fin n ↪ ZMod N := a.toEmbedding.trans (Function.Embedding.subtype _)
  constructor
  · rw [incidence A a _ le_rfl]
    have upper (x : ZMod N) (i : Fin n) :
        (cyclicGraph A).Adj (2,x + (a i).val) (1,x) := by
      rw [cyclicGraph,fromRel_adj]
      exact ⟨by simp,Or.inl ⟨rfl,Or.inl ⟨rfl,_,(a i).property,by simp⟩⟩⟩
    have lower (x : ZMod N) (i : Fin n) :
        (cyclicGraph A).Adj (0,x - (a i).val) (1,x) := by
      rw [cyclicGraph,fromRel_adj]
      exact ⟨by simp,Or.inl ⟨rfl,Or.inr ⟨rfl,_,(a i).property,by simp⟩⟩⟩
    simp [upper,lower,ZMod.card,mul_two]
  refine ⟨e,fun x i => G.Adj (2,x + e i) (1,x),fun x i => G.Adj (0,x - e i) (1,x),?_,?_⟩
  · rw [incidence A a _ hs]
    push_cast
    rfl
  intro x y i j hij he h₁ h₂ h₃ h₄
  have hxy : x ≠ y := by
    intro h
    apply hij
    apply e.injective
    rw [← h] at he
    exact add_left_cancel (show x + e i = x + e j by rw [← eq_sub_iff_add_eq.mp he])
  rw [show y + e j = x + e i by rw [he]; abel] at h₃
  rw [show y - e i = x - e j by rw [he]; abel] at h₄
  exact four_cycle h₁.symm h₃ h₄.symm h₂ (by simp [hxy]) (by simp) hf


/-- A test at a single position and direction samples every incidence once. -/
lemma orbit_sum {n N : ℕ} [NeZero n] [NeZero N] (f : ZMod N → Fin n → ℝ)
    (b : Fin n) (v : Fin n → ZMod N) :
    (∑ r : Fin n, ∑ z : ZMod N, f (z + v r) (r + b)) =
      ∑ x, ∑ i, f x i := by
  rw [sum_comm (f := fun x i => f x i)]
  refine (sum_congr rfl (fun r _ => Fintype.sum_equiv (Equiv.addRight (v r))
    (fun z => f (z + v r) (r+b)) (fun z => f z (r+b)) (fun _ => rfl))).trans ?_
  exact Fintype.sum_equiv (Equiv.addRight b) _ (fun i => ∑ x, f x i) (fun _ => rfl)

lemma shift {k N : ℕ} (a : Fin k → ZMod N) (p : Fin k → ℤ) (i j : Fin k) :
    (∑ t, (p + Pi.single i 1 - Pi.single j 1 : Fin k → ℤ) t • a t) =
      (∑ t, p t • a t) + a i - a j := by
  simp only [Pi.sub_apply,Pi.add_apply,sub_smul,add_smul,sum_sub_distrib,sum_add_distrib]
  simp [Pi.single_apply]


/-- Double averaging transfers a single weighted bound with no error term.
No positivity condition on individual entries of w is needed. -/
lemma orbit_total {k m n N : ℕ} [NeZero n] [NeZero N]
    (w : Fin m → Fin k → ℝ)
    (f : ZMod N → Fin n → ℝ) (b : Fin k → Fin n)
    (v : Fin n → Fin m → ZMod N) :
    (∑ r, ∑ z, ∑ x, ∑ i, w x i * f (z + v r x) (r + b i)) =
      (∑ x, ∑ i, w x i) * ∑ z, ∑ i, f z i := by
  let B := fun (p : Fin n × ZMod N) (q : Fin m × Fin k) =>
    w q.1 q.2 * f (p.2 + v p.1 q.1) (p.1 + b q.2)
  have col (q : Fin m × Fin k) :
      ∑ p, B p q = w q.1 q.2 * ∑ z, ∑ i, f z i := by
    unfold B
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    rw [orbit_sum f (b q.2) (fun r => v r q.1)]
  calc
    _ = ∑ p, ∑ q, B p q := by simp only [Fintype.sum_prod_type,B]
    _ = _ := by
      rw [sum_comm]
      simp only [col, ← sum_mul]
      rw [Fintype.sum_prod_type]

/-- A single test bounds all hosts with at least k offsets, independently of
the existence of any further tests. -/
theorem finite_test (encodeBound : H1) (ε : ℝ) {k m : ℕ} (hk : 0 < k)
    (F : Fin m → Fin k → ℤ) (w u : Fin m → Fin k → ℝ)
    (hw : 0 < ∑ x, ∑ i, (w x i + u x i))
    (test : ∀ U L : Fin m → Fin k → Prop,
      (∀ x y i j, i ≠ j →
        F y = F x + Pi.single i 1 - Pi.single j 1 →
        U x i → L x j → U y j → L y i → False) →
      (∑ x, ∑ i, (w x i * (if U x i then (1 : ℝ) else 0) +
        u x i * (if L x i then 1 else 0))) ≤
        (1/2 + ε) * (∑ x, ∑ i, (w x i + u x i))) :
    ∀ (n N : ℕ), k ≤ n → n < N →
      ∀ A : Finset (ZMod N), A.card = n →
      ∀ G : SimpleGraph (Fin 3 × ZMod N), G ≤ cyclicGraph A →
        (cycleGraph 4).Free G →
        (G.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * ((cyclicGraph A).edgeSet.ncard : ℝ) := by
  intro n N hn hN A hA G hsub hfree
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨host,a,U,L,count,sq⟩ := encodeBound n N A hA G hsub hfree
  let b := Fin.castLE hn
  let v := fun (r : Fin n) (x : Fin m) => ∑ t, F x t • a (r + b t)
  let P := fun z i => if U z i then (1:ℝ) else 0
  let Q := fun z i => if L z i then (1:ℝ) else 0
  let W := ∑ x, ∑ i, (w x i + u x i)
  let D := (1/2 + ε) * W
  have distinct (r : Fin n) {i j} (hij : i ≠ j) : r + b i ≠ r + b j := by
    intro h
    have hi : b i = b j := add_left_cancel h
    have hv := congrArg Fin.val hi
    exact hij (Fin.ext hv)
  have step (r : Fin n) {x y i j} (he : F y = F x + Pi.single i 1 - Pi.single j 1) :
      v r y = v r x + a (r + b i) - a (r + b j) := by
    unfold v
    rw [he]
    exact shift (fun t => a (r + b t)) (F x) i j
  have pos (r : Fin n) (z : ZMod N) :
      (∑ x, ∑ i, (w x i * P (z + v r x) (r + b i) + u x i * Q (z + v r x) (r + b i))) ≤ D := by
    apply test (fun x i => U (z + v r x) (r + b i)) (fun x i => L (z + v r x) (r + b i))
    intro x y i j hij he
    apply sq _ _ _ _ (distinct r hij)
    rw [step r he]
    abel
  have neg (r : Fin n) (z : ZMod N) :
      (∑ x, ∑ i, (w x i * Q (z + -v r x) (r + b i) + u x i * P (z + -v r x) (r + b i))) ≤ D := by
    apply test (fun x i => L (z + -v r x) (r + b i)) (fun x i => U (z + -v r x) (r + b i))
    intro x y i j hij he h₁ h₂ h₃ h₄
    refine sq _ _ _ _ (distinct r hij.symm) ?_ h₂ h₁ h₄ h₃
    rw [step r he]
    abel
  have hp := sum_le_sum (s := univ) fun r _ =>
    sum_le_sum (s := univ) fun z _ => pos r z
  have hm := sum_le_sum (s := univ) fun r _ =>
    sum_le_sum (s := univ) fun z _ => neg r z
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,ZMod.card,nsmul_eq_mul] at hp hm
  rw [orbit_total w P b v,orbit_total u Q b v] at hp
  rw [orbit_total w Q b (fun r x => -v r x),orbit_total u P b (fun r x => -v r x)] at hm
  rw [count,host]
  apply le_of_mul_le_mul_left _ hw
  change W * (∑ z, ∑ i, (P z i + Q z i)) ≤ W * _
  push_cast
  unfold D at hp hm
  unfold W at hp hm ⊢
  simp only [sum_add_distrib] at hp hm ⊢
  linarith only [hp,hm]

theorem main : H1 → H2 → type_of% @OMA.S_mo_508336.main := by
  intro encodeBound family ε hε
  obtain ⟨k,m,hk,F,w,u,hw,test⟩ := family ε hε
  exact ⟨k,hk,finite_test encodeBound ε hk F w u hw test⟩

end OMA.R_mo_508336_R3

