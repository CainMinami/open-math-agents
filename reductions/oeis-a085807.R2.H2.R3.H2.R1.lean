import OMAReductions.R_oeis_a085807_R2_H2_R3

/-!
# A085807. A discrete test for stationary points in both directions
For qtyan0721 with OpenAI Codex (GPT-6).

Expand one marked row and mix the other rows between the two endpoints.
The two hypotheses concern initial sums of mixed coefficients. They allow
individual negative coefficients. Neither test uses a real interpolation
parameter, a zero of the first derivative or a two-deletion permanent.
-/
namespace OMA.R_oeis_a085807_R2_H2_R3_H2_R1
open Finset

lemma abel (a w : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range (m+1), a i*w i) =
    (∑ j ∈ range m, (∑ i ∈ range (j+1), a i)*(w j - w (j+1))) +
    (∑ i ∈ range (m+1), a i)*w m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun i => a i*w i) (m+1), ih,
      sum_range_succ (fun j => (∑ i ∈ range (j+1), a i)*(w j - w (j+1))) m,
      sum_range_succ a (m+1)]
    ring

lemma positive (a : ℕ → ℝ) (m : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : 0 < y)
    (hp : ∀ k, k ≤ m → 0 < ∑ i ∈ range (k+1), a i) :
    0 < ∑ i ∈ range (m+1), a i * (x^i*y^(m-i)) := by
  let w := fun i => x^i * y^(m-i)
  have step (i : ℕ) (hi : i < m) : w (i+1) ≤ w i := by
    unfold w
    rw [show m-i = m-(i+1)+1 by omega, pow_succ x, pow_succ y]
    have := mul_le_mul_of_nonneg_left h
      (show 0 ≤ x^i*y^(m-(i+1)) by positivity)
    linarith only [this]
  rw [abel a w m]
  have hn : 0 ≤ ∑ j ∈ range m, (∑ i ∈ range (j+1), a i)*(w j - w (j+1)) :=
    sum_nonneg fun j hj => mul_nonneg (hp j (mem_range.mp hj).le).le
      (sub_nonneg.mpr (step j (mem_range.mp hj)))
  rcases hx.eq_or_lt with hz|hx'
  · by_cases hm : m = 0
    · subst m; simpa [w] using hp 0 le_rfl
    have hp' : 0 < w 0 - w (0+1) := by
      simp [w, ←hz, hy]
    have hl := sum_pos' (s := range m)
      (f := fun j => (∑ i ∈ range (j+1), a i)*(w j - w (j+1)))
      (fun j hj => mul_nonneg (hp j (mem_range.mp hj).le).le
        (sub_nonneg.mpr (step j (mem_range.mp hj))))
      ⟨0,mem_range.mpr (by omega),mul_pos (hp 0 (by omega)) hp'⟩
    exact add_pos_of_pos_of_nonneg hl (mul_nonneg (hp m le_rfl).le (by unfold w; positivity))
  exact add_pos_of_nonneg_of_pos hn (mul_pos (hp m le_rfl) (by unfold w; positivity))

lemma mix {ι : Type*} [DecidableEq ι] (s : Finset ι) (A B : ι → ℝ)
    (E x y : ℝ) :
    (∏ i ∈ s, (x*A i + y*B i))*E =
      ∑ j ∈ range (s.card+1), (∑ u ∈ s.powerset,
        if u.card = j then (∏ i ∈ u, A i)*(∏ i ∈ s \ u, B i)*E else 0) *
          (x^j*y^(s.card-j)) := by
  rw [prod_add, sum_mul]
  simp only [sum_mul]
  rw [sum_comm (s := range (s.card+1))]
  refine sum_congr rfl fun u hu => ?_
  have h := mem_powerset.mp hu
  have hc : u.card ∈ range (s.card+1) := mem_range.mpr (Nat.lt_succ_of_le (card_le_card h))
  simp only [prod_mul_distrib, prod_const,card_sdiff_of_subset h,ite_mul,zero_mul,
    sum_ite_eq,if_pos hc]
  ring

lemma half {n : ℕ} (hn : 0 < n) (A B E : Fin n → Fin n → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : 0 < y)
    (hp : ∀ k, k < n → 0 < ∑ j ∈ range (k+1), ∑ σ : Equiv.Perm (Fin n), ∑ i,
      ∑ u ∈ (univ.erase i).powerset, if u.card = j then
        (∏ l ∈ u, A l (σ l))*(∏ l ∈ (univ.erase i) \ u, B l (σ l))*E i (σ i) else 0) :
    0 < ∑ σ : Equiv.Perm (Fin n), ∑ i, (∏ l ∈ univ.erase i,
      (x*A l (σ l) + y*B l (σ l)))*E i (σ i) := by
  let a := fun j : ℕ => ∑ σ : Equiv.Perm (Fin n), ∑ i,
      ∑ u ∈ (univ.erase i).powerset, if u.card = j then
        (∏ l ∈ u, A l (σ l))*(∏ l ∈ (univ.erase i) \ u, B l (σ l))*E i (σ i) else 0
  refine (positive a (n-1) hx h hy (fun k hk => hp k (by omega))).trans_eq ?_
  unfold a
  simp only [sum_mul]
  rw [sum_comm (s := range (n-1+1))]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm (s := range (n-1+1))]
  refine sum_congr rfl fun i _ => ?_
  have eq := mix (univ.erase i) (fun l => A l (σ l)) (fun l => B l (σ l)) (E i (σ i)) x y
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at eq
  simpa only [sum_mul] using eq.symm

/-- Prefix sums marking the switched rows. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → (∃ d ∈ Ico 1 n, f d ≠ d) →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let A (i j : Fin n) := (f (D i j) : ℝ)
  let B (i j : Fin n) := (D i j : ℝ)
  ∀ k, k < n → 0 < ∑ j ∈ range (k+1), ∑ σ : Equiv.Perm (Fin n), ∑ i,
    ∑ u ∈ (univ.erase i).powerset, if u.card = j then
      (∏ l ∈ u, A l (σ l))*(∏ l ∈ (univ.erase i) \ u, B l (σ l))*
        (A i (σ i)-B i (σ i)) else 0

/-- Prefix sums marking the unswitched rows. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → (∃ d ∈ Ico 1 n, f d ≠ d) →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let A (i j : Fin n) := (f (D i j) : ℝ)
  let B (i j : Fin n) := (D i j : ℝ)
  ∀ k, k < n → 0 < ∑ j ∈ range (k+1), ∑ σ : Equiv.Perm (Fin n), ∑ i,
    ∑ u ∈ (univ.erase i).powerset, if u.card = j then
      (∏ l ∈ u, B l (σ l))*(∏ l ∈ (univ.erase i) \ u, A l (σ l))*
        (A i (σ i)-B i (σ i)) else 0

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H2_R3.H2 := by
  intro h₁ h₂ n f hn h0 hf he t ht D E M hzero
  let A (i j : Fin n) := (f (D i j) : ℝ)
  let B (i j : Fin n) := (D i j : ℝ)
  exfalso
  apply ne_of_gt _ hzero
  rcases le_total t (1-t) with hl|hr
  · have hm (i j : Fin n) : M i j = t*A i j + (1-t)*B i j := by
      unfold M E A B
      ring
    simp only [hm]
    exact half (by omega) A B E ht.1 hl (sub_pos.mpr ht.2) (h₁ n f hn h0 hf he)
  · have hm (i j : Fin n) : M i j = (1-t)*B i j + t*A i j := by
      unfold M E A B
      ring
    simp only [hm]
    exact half (by omega) B A E (sub_pos.mpr ht.2).le hr (by linarith) (h₂ n f hn h0 hf he)

end OMA.R_oeis_a085807_R2_H2_R3_H2_R1
