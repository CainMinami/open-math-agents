import OMAStatements.S_mo_225618
import Mathlib

/-!
A binary branching counterexample to approximate stationarity.
Source: https://mathoverflow.net/questions/225618.
Credit: @sashaMSU. Earlier multiscale disproof by @Git-Tim1.
Source: https://github.com/lefttosolve2/open-math-agents/pull/11427

On the lower half of a finite interval, two permutations append opposite
binary digits. Start at zero and average the first K laws of the walk.
The mixture changes this average only by the two endpoint terms divided
by K. The individual pushes are supported on opposite parities, hence
their mean distance from the average is at least one half.
-/

open Finset OMA.S_mo_225618
namespace BinaryWalk

variable {X : Type} [Fintype X]

private lemma mass {v : X → ℝ} (hv : IsProb v) (p : Equiv.Perm X) :
    ∑ x, push p v x = 1 :=
  (Equiv.sum_comp p.symm v).trans hv.2

-- The two pushforwards are mutually singular on the support of v.
private lemma separated (v : X → ℝ) (hv : IsProb v) (p q : Equiv.Perm X)
    (disj : ∀ x, push p v x = 0 ∨ push q v x = 0) :
    1 ≤ tv v (push p v) + tv v (push q v) := by
  have h (x : X) : push p v x + push q v x ≤
      |v x - push p v x| + |v x - push q v x| := by
    rcases disj x with h | h
    · linarith [le_abs_self (v x - push p v x), neg_le_abs (v x - push q v x)]
    · linarith [neg_le_abs (v x - push p v x), le_abs_self (v x - push q v x)]
  have hs := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, sum_add_distrib, mass hv, mass hv] at hs
  unfold tv
  linarith

private lemma average (K : ℕ) (hK : 0 < K) (p q : Equiv.Perm X) (x₀ : X)
    (S : ℕ → Set X) (hx : x₀ ∈ S 0)
    (step : ∀ j, ∀ x ∈ S j, p x ∈ S (j+1) ∧ q x ∈ S (j+1))
    (apart : ∀ i < K, ∀ j < K, ∀ x ∈ S i, ∀ y ∈ S j, p x ≠ q y) :
    ∃ v : X → ℝ, IsProb v ∧
      tv v (fun x => (push p v x + push q v x)/2) ≤ 1 / K ∧
      1 ≤ tv v (push p v) + tv v (push q v) := by
  classical
  let T := fun (f : X → ℝ) x => (push p f x + push q f x)/2
  let u := fun j : ℕ => T^[j] (fun x => if x = x₀ then 1 else 0)
  have succ (j : ℕ) : u (j+1) = T (u j) := Function.iterate_succ_apply' _ _ _
  have law (j : ℕ) : IsProb (u j) ∧ ∀ x, u j x ≠ 0 → x ∈ S j := by
    induction j with
    | zero =>
      simp [u, IsProb, hx]
      intro x; split <;> norm_num
    | succ j ih =>
      rw [succ]
      refine ⟨⟨fun x => div_nonneg (add_nonneg (ih.1.1 _) (ih.1.1 _)) (by norm_num), ?_⟩, ?_⟩
      · unfold T
        rw [← sum_div, sum_add_distrib, mass ih.1, mass ih.1]
        norm_num
      · intro x hn
        by_cases hp : u j (p.symm x) = 0
        · have hq : u j (q.symm x) ≠ 0 := fun h => hn (by simp [T,push,hp,h])
          simpa using (step j _ (ih.2 _ hq)).2
        simpa using (step j _ (ih.2 _ hp)).1
  let v := fun x => (∑ j ∈ range K, u j x) / K
  have pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hv : IsProb v := by
    refine ⟨fun x => div_nonneg (sum_nonneg fun j _ => (law j).1.1 x) pos.le, ?_⟩
    unfold v
    rw [← sum_div, sum_comm]
    simp [fun j => (law j).1.2, pos.ne']
  refine ⟨v,hv,?_,separated v hv p q ?_⟩
  · have bound (x : X) : |v x - T v x| ≤ (u 0 x + u K x) / K := by
      have shift : T v x = (∑ j ∈ range K, u (j+1) x) / K := by
        simp_rw [succ]
        simp only [T,push,v,← sum_div,sum_add_distrib]
        ring
      have telesc := sum_range_succ' (fun j => u j x) K
      rw [sum_range_succ] at telesc
      rw [shift]
      unfold v
      rw [ ← sub_div, abs_div, abs_of_pos pos]
      apply div_le_div_of_nonneg_right _ pos.le
      rw [abs_le]
      constructor <;> linarith [(law 0).1.1 x, (law K).1.1 x]
    have h := sum_le_sum (s := univ) (fun x _ => bound x)
    rw [← sum_div, sum_add_distrib, (law 0).1.2, (law K).1.2] at h
    change (∑ x, |v x - T v x|) / 2 ≤ _
    rw [add_div] at h
    linarith
  · intro x
    by_cases h : ∀ i ∈ range K, u i (p.symm x) = 0
    · exact Or.inl (by simp [push,v,sum_eq_zero h])
    push Not at h
    obtain ⟨i,hi,hu⟩ := h
    right
    unfold push v
    rw [div_eq_zero_iff]
    left
    apply sum_eq_zero
    intro j hj
    by_contra hj'
    exact apart i (mem_range.mp hi) j (mem_range.mp hj) _ ((law i).2 _ hu)
      _ ((law j).2 _ hj') (by simp)

private def branch (M : ℕ) (b : Fin 2) (x : Fin (2*M)) : Fin (2*M) :=
  if h : x.val < M then ⟨2*x.val + b.val, by omega⟩
  else ⟨2*(x.val-M) + (1-b.val), by omega⟩

private noncomputable def perm (M : ℕ) (b : Fin 2) : Equiv.Perm (Fin (2*M)) :=
  Equiv.ofBijective (branch M b) (Finite.injective_iff_bijective.mp (by
    intro x y he
    have := congrArg Fin.val he
    unfold branch at this
    apply Fin.ext
    split_ifs at this <;> simp only at this <;> omega))

private lemma exampleLaw (K : ℕ) (hK : 0 < K) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (w : Equiv.Perm X → ℝ) (v : X → ℝ),
      IsProb w ∧ IsProb v ∧ tv v (mix w v) ≤ 1 / K ∧
        1/2 ≤ ∑ p, w p * tv v (push p v) := by
  let M := 2^K
  let p := perm M 0
  let q := perm M 1
  let S := fun j : ℕ => {x : Fin (2*M) | x.val < 2^j}
  have step (j : ℕ) (x : Fin (2*M)) (hx : x ∈ S j) :
      p x ∈ S (j+1) ∧ q x ∈ S (j+1) := by
    change x.val < 2^j at hx
    change (branch M 0 x).val < 2^(j+1) ∧ (branch M 1 x).val < 2^(j+1)
    rw [pow_succ]
    unfold branch
    split_ifs <;> simp only [Fin.val_zero, Fin.val_one] <;> omega
  have apart : ∀ i < K, ∀ j < K, ∀ x ∈ S i, ∀ y ∈ S j, p x ≠ q y := by
    intro i hi j hj x hx y hy he
    have hxm : x.val < M := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi.le)
    have hym : y.val < M := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hj.le)
    change branch M 0 x = branch M 1 y at he
    simp [branch,hxm,hym] at he
    omega
  obtain ⟨v,hv,ht,hl⟩ := average K hK p q ⟨0,by unfold M; positivity⟩ S
    (by change 0 < 2^0; decide) step apart
  let w := fun r : Equiv.Perm (Fin (2*M)) =>
    (if p = r then (1/2 : ℝ) else 0) + (if q = r then 1/2 else 0)
  have weighted (f : Equiv.Perm (Fin (2*M)) → ℝ) :
      ∑ r, w r * f r = (f p + f q)/2 := by
    simp [w,add_mul,ite_mul,sum_add_distrib]
    ring
  refine ⟨Fin (2*M),inferInstance,inferInstance,w,v,⟨?_,?_⟩,hv,?_,?_⟩
  · intro r
    unfold w
    split_ifs <;> norm_num
  · simpa using weighted (fun _ => 1)
  · have eq : mix w v = fun x => (push p v x + push q v x)/2 :=
      funext fun x => weighted (fun r => push r v x)
    rwa [eq]
  · rw [weighted]
    linarith

end BinaryWalk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225618.main) := by
  intro h
  obtain ⟨δ,hδ,small⟩ := h (1/4) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨X,fin,dec,w,v,hw,hv,ht,hl⟩ := BinaryWalk.exampleLaw (n+1) (by omega)
  push_cast at ht
  have := small X w v hw hv (ht.trans hn.le)
  linarith

