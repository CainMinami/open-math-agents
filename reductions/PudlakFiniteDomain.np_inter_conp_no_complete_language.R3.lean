import FormalConjectures.Paper.PudlakFiniteDomainConjectures
import Mathlib

-- Reduction PudlakFiniteDomain.np_inter_conp_no_complete_language.R3
-- Credit: @kumagi
-- Source: https://arxiv.org/abs/1601.01487

/-!
# Long blocks of identical padding slices

The only maps in the diagonal question prepend a string of false bits
of length (|x|+2)^i, then a true delimiter. H3 asks for just one error
somewhere in every sufficiently late window [n,n^k], for some fixed k
depending on the two languages. These windows can be very wide.

H1 is a universal simulation task. Assign block m to the first component
of the unpairing of m. Its exponents range from 2^(m!) up to but excluding
2^((m+1)!). A simulator can read the exponent from the padding, recover
the program index and run it with a clock bounded by the padded length.
Only sufficiently late blocks assigned to that program must work.

H2 concerns polynomial time verification including the original witness
cutoff. Below we derive the size bound for polynomial time outputs from
the stack semantics, including the cost of encoding a list of bits.
-/

open ComplexityTheory PudlakFiniteDomain Turing Polynomial

namespace OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R3

private theorem stmtBound {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (q : TM2.Stmt Γ Λ σ) :
    ∃ c : ℕ, ∀ (v : σ) (s : ∀ k, List (Γ k)) (k : K),
      ((TM2.stepAux q v s).stk k).length ≤ (s k).length + c := by
  induction q with
  | halt => exact ⟨0,fun _ _ _ => by simp⟩
  | goto f => exact ⟨0,fun _ _ _ => by simp⟩
  | load f q ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c,fun v s k => h (f v) s k⟩
  | peek j f q ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c,fun v s k => h (f v (s j).head?) s k⟩
  | branch f a b ia ib =>
    obtain ⟨c,h⟩ := ia
    obtain ⟨d,g⟩ := ib
    refine ⟨c+d,?_⟩
    intro v s k
    rw [TM2.stepAux]
    cases f v
    · exact (g v s k).trans (Nat.add_le_add_left (by omega) _)
    · exact (h v s k).trans (Nat.add_le_add_left (by omega) _)
  | push j f q ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c+1,?_⟩
    intro v s k
    rw [TM2.stepAux]
    apply (h _ _ _).trans
    by_cases he : k = j
    · subst k; rw [Function.update_self,List.length_cons]; omega
    · rw [Function.update_of_ne he]; omega
  | pop j f q ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c,?_⟩
    intro v s k
    rw [TM2.stepAux]
    apply (h _ _ _).trans
    by_cases he : k = j
    · subst k; rw [Function.update_self,List.length_tail]; omega
    · rw [Function.update_of_ne he]

private theorem stepBound (M : FinTM2) :
    ∃ c : ℕ, ∀ u v : M.Cfg, M.step u = some v →
      ∀ k, (v.stk k).length ≤ (u.stk k).length + c := by
  let : Fintype M.Λ := M.ΛFin
  choose b hb using fun l => stmtBound (M.m l)
  refine ⟨Finset.univ.sup b,?_⟩
  rintro ⟨_|l,w,s⟩ v h k
  · contradiction
  · change some (TM2.stepAux (M.m l) w s) = some v at h
    obtain rfl := Option.some.inj h
    exact (hb l w s k).trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ l)) _)

private theorem runBound (M : FinTM2) (c : ℕ)
    (h : ∀ u v : M.Cfg, M.step u = some v →
      ∀ k, (v.stk k).length ≤ (u.stk k).length + c)
    (u : M.Cfg) (n : ℕ) (v : M.Cfg)
    (hv : (flip bind M.step)^[n] (some u) = some v) :
    ∀ k, (v.stk k).length ≤ (u.stk k).length + n*c := by
  induction n generalizing v with
  | zero =>
    change some u = some v at hv
    obtain rfl := Option.some.inj hv
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hv
    cases he : (flip bind M.step)^[n] (some u) with
    | none => rw [he] at hv; contradiction
    | some w =>
      rw [he] at hv
      intro k
      exact (h w v hv k).trans ((Nat.add_le_add_right (ih w he k) c).trans_eq
        (by rw [Nat.succ_mul,add_assoc]))

private theorem initialLength (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  by_cases h : k = M.k₀
  · subst k; simp [initList]
  · simp [initList,h]

private theorem finalLength (M : FinTM2) (l : List (M.Γ M.k₁)) :
    ((haltList M l).stk M.k₁).length = l.length := by
  simp [haltList]

theorem outputBound (M : FinTM2) :
    ∃ c : ℕ, ∀ (l : List (M.Γ M.k₀)) (r : List (M.Γ M.k₁)) (n : ℕ),
      TM2OutputsInTime M l (some r) n → r.length ≤ l.length + n*c := by
  obtain ⟨c,hc⟩ := stepBound M
  refine ⟨c,?_⟩
  intro l r n h
  have g := runBound M c hc (initList M l) h.steps (haltList M r) h.evals_in_steps M.k₁
  rw [finalLength] at g
  exact g.trans (Nat.add_le_add (initialLength M l _) (Nat.mul_le_mul_right _ h.steps_le_m))

private theorem encodedLength (x : List Bool) :
    (BitstringEncoding.bitEncode x).length = 3*x.length := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    change (BitstringEncoding.bitEncode l).length + 1 + 1 + 1 = 3 * (l.length + 1)
    omega

/-- This bound is on raw bitstring lengths, whereas the machine clock
uses the lengths after encoding. -/
theorem polyOutput (f : List Bool → List Bool) (hf : IsPolyTime f) :
    ∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval x.length := by
  obtain ⟨F⟩ := hf
  obtain ⟨c,hc⟩ := outputBound F.tm
  refine ⟨C 3 * X + F.time.comp (C 3 * X) * C c,?_⟩
  intro x
  have h := hc _ _ _ (F.outputsFun x)
  rw [List.length_map,List.length_map] at h
  change (BitstringEncoding.bitEncode (f x)).length ≤
    (BitstringEncoding.bitEncode x).length + F.time.eval (BitstringEncoding.bitEncode x).length * c at h
  rw [encodedLength,encodedLength] at h
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_comp]
  omega

private theorem polyMono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,eval_add]; exact Nat.add_le_add hp hq
  | monomial n a => rw [eval_monomial,eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- One polynomial-time interpreter. The assigned exponents are in
disjoint half-open blocks and no efficiency bound in the unpadded
input is imposed on the interpreter. -/
def H1 : Prop :=
  ∃ E : List Bool → List Bool, IsPolyTime E ∧
    ∀ f : List Bool → List Bool, IsPolyTime f →
      ∃ c b : ℕ, ∀ t : ℕ, b ≤ t →
        let m := Nat.pair c t
        ∀ i : ℕ, 2^m.factorial ≤ i → i < 2^(m+1).factorial →
          ∀ x : List Bool, E (List.replicate ((x.length+2)^i) false ++ true :: x) = f x

/-- A machine closure question. The predicate guards the old cutoff
even when the new witness budget is larger. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f →
    ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
      ∀ p : Polynomial ℕ,
        IsPolyTime (fun z : List Bool × List Bool =>
          decide (z.2.length ≤ p.eval (f z.1).length) && R (f z.1,z.2))

/-- Diagonal problem for fixed padding maps. It suffices to find
one bad exponent per window. The distinguishing input can vary. -/
def H3 : Prop :=
  ∀ B ∈ NP ∩ coNP, ∃ A ∈ NP ∩ coNP, ∃ k N : ℕ, 2 ≤ k ∧
    ∀ n : ℕ, N ≤ n → ∃ i : ℕ, n ≤ i ∧ i ≤ n^k ∧
      ∃ x : List Bool, A x ≠ B (List.replicate ((x.length+2)^i) false ++ true :: x)

theorem pullNP (guarded : H2) (f : List Bool → List Bool) (hf : IsPolyTime f)
    (L : DecisionProblem) (hl : L ∈ NP) : (fun x => L (f x)) ∈ NP := by
  obtain ⟨p,R,hR,hs⟩ := hl
  obtain ⟨q,hq⟩ := polyOutput f hf
  refine ⟨p.comp q,_,guarded f hf R hR p,?_⟩
  intro x
  simp only [Bool.and_eq_true,decide_eq_true_eq,eval_comp]
  rw [hs (f x)]
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw.trans (polyMono p (hq x)),hw,h⟩
  · rintro ⟨w,_,hw,h⟩
    exact ⟨w,hw,h⟩

theorem pullBoth (guarded : H2) (f : List Bool → List Bool) (hf : IsPolyTime f)
    (L : DecisionProblem) (hl : L ∈ NP ∩ coNP) : (fun x => L (f x)) ∈ NP ∩ coNP :=
  ⟨pullNP guarded f hf L hl.1,pullNP guarded f hf Lᶜ hl.2⟩

/-- Even at length zero the base is at least two. A padded string
uniquely determines both the exponent and the original input. -/
theorem padding_injective (i j : ℕ) (x y : List Bool)
    (h : List.replicate ((x.length+2)^i) false ++ true :: x =
      List.replicate ((y.length+2)^j) false ++ true :: y) : i = j ∧ x = y := by
  have sep (a b : ℕ) (s t : List Bool)
      (he : List.replicate a false ++ true :: s = List.replicate b false ++ true :: t) :
      a = b ∧ s = t := by
    induction a generalizing b with
    | zero => cases b <;> simp [List.replicate_succ] at he ⊢; exact he
    | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at he
      | succ b =>
        simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at he
        exact ⟨congrArg Nat.succ (ih b he).1,(ih b he).2⟩
  obtain ⟨he,rfl⟩ := sep _ _ _ _ h
  refine ⟨?_,rfl⟩
  exact (show StrictMono fun n : ℕ => (x.length+2)^n from
    fun _ _ hi => Nat.pow_lt_pow_right (by omega) hi).injective he

theorem disjointBlocks (m r i : ℕ) (hm : m < r)
    (h : i < 2^(m+1).factorial) : i < 2^r.factorial :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.factorial_le hm))

/-- Inside a sufficiently late block one can fit the entire window
[n,n^k], starting at its left endpoint. -/
theorem window (c b k N : ℕ) :
    ∃ t : ℕ, b ≤ t ∧
      let m := Nat.pair c t
      N ≤ 2^m.factorial ∧ (2^m.factorial)^k < 2^(m+1).factorial := by
  let t := b+k+N
  let m := Nat.pair c t
  have ht : t ≤ m := Nat.right_le_pair _ _
  have hk : k < m+1 := by unfold t at ht; omega
  have hn : N ≤ m := by unfold t at ht; omega
  refine ⟨t,by unfold t; omega,?_⟩
  change N ≤ 2^m.factorial ∧ (2^m.factorial)^k < 2^(m+1).factorial
  refine ⟨hn.trans ((Nat.self_le_factorial m).trans Nat.lt_two_pow_self.le),?_⟩
  rw [← pow_mul,Nat.factorial_succ,mul_comm (m+1)]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hk (Nat.factorial_pos m))

/-- Conversely, if fixed padding is polynomial time, failure of the
diagonal already makes a language complete. No simulator is needed
in this direction. -/
theorem diagonal_of_no_complete
    (pad : ∀ i : ℕ, IsPolyTime (fun x : List Bool =>
      List.replicate ((x.length+2)^i) false ++ true :: x))
    (h : ¬∃ L : DecisionProblem, IsCompleteFor (NP ∩ coNP) L) : H3 := by
  intro B hB
  have hmiss : ∃ A ∈ NP ∩ coNP, ¬ ManyOneReducible A B := by
    by_contra! hall
    exact h ⟨B,hB,hall⟩
  obtain ⟨A,hA,ha⟩ := hmiss
  refine ⟨A,hA,2,1,le_rfl,?_⟩
  intro n hn
  refine ⟨n,le_rfl,by rw [sq]; exact Nat.le_mul_of_pos_left n hn,?_⟩
  by_contra! heq
  exact ha ⟨_,pad n,heq⟩

theorem main : H1 → H2 → H3 →
    type_of% @PudlakFiniteDomain.np_inter_conp_no_complete_language := by
  rintro ⟨E,hE,hsim⟩ guarded diag ⟨L,hL,hcomplete⟩
  obtain ⟨A,hA,k,N,_,hd⟩ := diag _ (pullBoth guarded E hE L hL)
  obtain ⟨f,hf,heq⟩ := hcomplete A hA
  obtain ⟨c,b,hc⟩ := hsim f hf
  obtain ⟨t,ht,hw⟩ := window c b k N
  dsimp only at hw
  obtain ⟨i,hi,hi',x,hx⟩ := hd _ hw.1
  have h := hc t ht i hi (hi'.trans_lt hw.2) x
  exact hx ((heq x).trans (congrArg L h.symm))

end OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R3
