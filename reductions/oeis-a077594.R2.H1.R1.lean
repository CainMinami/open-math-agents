import OMAReductions.R_oeis_a077594_R2
import Mathlib

/-!
At each pair of symmetric cuts store a low carry and a high discrepancy
for every transition. The latter also works across a length increase.
Repeated vectors allow the deletion of both intervening digit blocks
in every row at once. Thus a minimal witness has an explicit finite
length bound depending only on the number of transitions.
-/

open OMA.S_oeis_a077594 OMA.R_oeis_a077594_R2

namespace OMA.R_oeis_a077594_R2_H1_R1

/-- Symmetric deletion commutes with reversal. The value identity records
the contributions of the two outer pieces at each cut. -/
def H1 : Prop :=
  ∀ (L : List ℕ) (d e : ℕ), 0 < d → d < e → 2*e ≤ L.length →
    let T := fun A : List ℕ => A.take d ++ (A.drop e).take (A.length-2*e) ++ A.drop (A.length-d)
    let v := Nat.ofDigits 10
    (T L).reverse = T L.reverse ∧ 0 < (T L).length ∧ (T L).length < L.length ∧
    ((∀ x ∈ L, x < 10) → (∀ h : L ≠ [], L.getLast h ≠ 0) → Nat.digits 10 (v (T L)) = T L) ∧
    10^(e-d)*v (T L) + v (L.take e) + 10^(L.length-e)*v (L.drop (L.length-e)) =
      v L + 10^(e-d)*v (L.take d) + 10^(L.length-e)*v (L.drop (L.length-d))

/-- Every cut of one addition has a signature from an alphabet of size 22. -/
def H2 : Prop :=
  ∀ x d : ℕ, 0 < x → d ≤ (Nat.digits 10 x).length →
    let L := Nat.digits 10 x
    let R := Nat.digits 10 (revAdd10 x)
    let v := Nat.ofDigits 10
    ∃ s : Fin 2 × Fin 11,
      v (L.take d) + v (L.reverse.take d) = v (R.take d) + 10^d*s.1.val ∧
      v (L.drop (L.length-d)) + v (L.reverse.drop (L.length-d)) + 1 =
        10^(R.length-L.length)*v (R.drop (R.length-d)) + s.2.val

/-- The cut positions can be chosen simultaneously in all rows. -/
def H3 : Prop :=
  ∀ (n : ℕ) (f : ℕ → Fin n → Fin 2 × Fin 11),
    ∃ d e : ℕ, 0 < d ∧ d < e ∧ e ≤ 22^n+1 ∧ ∀ i : Fin n, f d i = f e i

/-- Remaining finite search for the endpoint of a shortest witness. -/
def H4 : Prop :=
  ∀ (p : ℕ) (t : Fin 12 → ℕ), 0 < p → StrictMono t → t 0 = 0 →
    (∀ i, isPalBase10 (Nat.iterate revAdd10 (t i) p)) →
    t 11 ≤ 73 → (Nat.digits 10 p).length < 2*(22^(t 11)+1) → t 11 = 52

lemma splice (cut : H1) (L R : List ℕ) (d e : ℕ)
    (hd : 0 < d) (hde : d < e) (hel : 2*e ≤ L.length) (hlen : L.length ≤ R.length)
    (hv : Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse = Nat.ofDigits 10 R)
    (s : Fin 2 × Fin 11)
    (hs : ∀ i : ℕ, i = d ∨ i = e →
      let v := Nat.ofDigits 10
      v (L.take i) + v (L.reverse.take i) = v (R.take i) + 10^i*s.1.val ∧
      v (L.drop (L.length-i)) + v (L.reverse.drop (L.length-i)) + 1 =
        10^(R.length-L.length)*v (R.drop (R.length-i)) + s.2.val) :
    let T := fun A : List ℕ => A.take d ++ (A.drop e).take (A.length-2*e) ++ A.drop (A.length-d)
    let v := Nat.ofDigits 10
    v (T L) + v (T L).reverse = v (T R) := by
  intro T v
  obtain ⟨hre,_,_,_,hl⟩ := cut L d e hd hde hel
  have hr := (cut L.reverse d e hd hde (by simpa using hel)).2.2.2.2
  have ho := (cut R d e hd hde (hel.trans hlen)).2.2.2.2
  simp only [List.length_reverse] at hr
  obtain ⟨hd1,hd2⟩ := hs d (Or.inl rfl)
  obtain ⟨he1,he2⟩ := hs e (Or.inr rfl)
  rw [show 10^e = 10^(e-d)*10^d by rw [← pow_add,Nat.sub_add_cancel hde.le]] at he1
  rw [show 10^(R.length-e) = 10^(L.length-e)*10^(R.length-L.length) by
    rw [← pow_add,show L.length-e+(R.length-L.length) = R.length-e by omega]] at ho
  change (T L).reverse = T L.reverse at hre
  rw [hre]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^(e-d))
  unfold T v
  simp only [List.length_reverse] at hl ho ⊢
  linarith only [hl,hr,ho,hv,he1, congrArg (fun z => 10^(e-d)*z) hd1,
    congrArg (fun z => 10^(L.length-e)*z) hd2,congrArg (fun z => 10^(L.length-e)*z) he2]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a077594_R2.H1 := by
  intro cut state pigeon short p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro t hp ht h0 hits bound
    let n := t 11
    by_cases hs : (Nat.digits 10 p).length < 2*(22^n+1)
    · exact short p t hp ht h0 hits bound hs
    let x := fun j : ℕ => Nat.iterate revAdd10 j p
    let L := fun j : ℕ => Nat.digits 10 (x j)
    let v := Nat.ofDigits 10
    have step (j : ℕ) : x (j+1) = revAdd10 (x j) := Function.iterate_succ_apply' _ _ _
    have hpos (j : ℕ) : 0 < x j := positive_iterate p hp j
    have hle (j : ℕ) : (L j).length ≤ (L (j+1)).length := by
      unfold L
      rw [step]
      exact Nat.le_length_digits_le _ _ _ (Nat.le_add_right _ _)
    have large (j : ℕ) : 2*(22^n+1) ≤ (L j).length := by
      induction j with
      | zero => exact le_of_not_gt hs
      | succ j hj => exact hj.trans (hle j)
    let F := fun (j k : ℕ) (s : Fin 2 × Fin 11) =>
      v ((L j).take k) + v ((L j).reverse.take k) = v ((L (j+1)).take k) + 10^k*s.1.val ∧
      v ((L j).drop ((L j).length-k)) + v ((L j).reverse.drop ((L j).length-k)) + 1 =
        10^((L (j+1)).length-(L j).length)*v ((L (j+1)).drop ((L (j+1)).length-k)) + s.2.val
    have hex : ∀ k : ℕ, ∀ i : Fin n, ∃ s, k ≤ 22^n+1 → F i.val k s := by
      intro k i
      by_cases hk : k ≤ 22^n+1
      · have hl : k ≤ (L i.val).length := by have := large i.val; omega
        obtain ⟨s,hs⟩ := state (x i.val) k (hpos i.val) hl
        refine ⟨s,fun _ => ?_⟩
        unfold F L
        rw [step]
        exact hs
      exact ⟨(0,0),fun h => (hk h).elim⟩
    choose f hf using hex
    obtain ⟨d,e,hd,hde,he,hpair⟩ := pigeon n f
    have hel (j : ℕ) : 2*e ≤ (L j).length := (Nat.mul_le_mul_left _ he).trans (large j)
    let T := fun A : List ℕ => A.take d ++ (A.drop e).take (A.length-2*e) ++ A.drop (A.length-d)
    let y := fun j => v (T (L j))
    have digits (j : ℕ) : Nat.digits 10 (y j) = T (L j) :=
      (cut (L j) d e hd hde (hel j)).2.2.2.1
        (fun _ h => Nat.digits_lt_base (by decide) h)
        (fun _ => Nat.getLast_digit_ne_zero 10 (hpos j).ne')
    have newstep (j : ℕ) (hj : j < n) : y (j+1) = revAdd10 (y j) := by
      have hv : v (L j) + v (L j).reverse = v (L (j+1)) := by
        unfold v L
        rw [Nat.ofDigits_digits,Nat.ofDigits_digits,step]
        rfl
      let i : Fin n := ⟨j,hj⟩
      unfold revAdd10
      rw [digits]
      symm
      apply splice cut _ _ d e hd hde (hel j) (hle j) hv (f e i)
      intro k hk
      rcases hk with hk|hk <;> subst k
      · rw [← hpair i]
        exact hf d i (hde.le.trans he)
      · exact hf e i he
    have trajectory (j : ℕ) (hj : j ≤ n) : Nat.iterate revAdd10 j (y 0) = y j := by
      induction j with
      | zero => rfl
      | succ j hj' =>
        rw [Function.iterate_succ_apply',hj' (by omega),newstep j hj]
    have shrink := cut (L 0) d e hd hde (hel 0)
    have hy : 0 < y 0 := by
      have hl : 0 < (Nat.digits 10 (y 0)).length := by rw [digits]; exact shrink.2.1
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hl
    have hlt : y 0 < p := by
      by_contra! hh
      have hl := Nat.le_length_digits_le 10 _ _ hh
      rw [digits] at hl
      exact shrink.2.2.1.not_ge hl
    refine ih (y 0) hlt t hy ht h0 ?_ bound
    intro i
    have hi : t i ≤ n := ht.monotone (Fin.le_last _)
    unfold isPalBase10
    rw [trajectory _ hi,digits]
    have hpal : (L (t i)).reverse = L (t i) := hits i
    exact (cut (L (t i)) d e hd hde (hel _)).1.trans (congrArg T hpal)

end OMA.R_oeis_a077594_R2_H1_R1
