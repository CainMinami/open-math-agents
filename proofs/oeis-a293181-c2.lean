import OMAStatements.S_oeis_a293181_c2
import Mathlib

/-!
Proof of the completing edition of oeis-a293181.

Conjunct 1 is the parent's theorem, proved by the parent's Lean proof on upstream (exponential
generating functions; its theorem `conjecture`), copied below unchanged apart from the namespace.
New part: an invariant partition of {1..2n+2} restricts to one of {1..2n} by deleting 2n+1 and 2n+2.
Splitting on the block of 2n+1: it is {2n+1, 2n+2} (the restriction has k-1 blocks), or {2n+1} (then
{2n+2} is a block too, k-2 blocks), or it meets {1..2n} in a block B of the restriction (then 2n+2
sits in the block over sw(B); k blocks and k choices of B). Each case is a bijection, which gives
Russell's recurrence for the count.
-/

namespace OMA.P_oeis_a293181_c2

open OMA.S_oeis_a293181_c2


open PowerSeries

/-- E.g.f. of A000085. -/
noncomputable def α : ℚ⟦X⟧ := mk fun m => (a85 m : ℚ) / (m.factorial : ℚ)
/-- E.g.f. of A038205. -/
noncomputable def β : ℚ⟦X⟧ := mk fun m => (a38205 m : ℚ) / (m.factorial : ℚ)
/-- Φ n = Sum_m m^n α_m t^m. -/
noncomputable def Φ (n : ℕ) : ℚ⟦X⟧ := mk fun m => (m : ℚ) ^ n * coeff m α
/-- Row generating polynomial of T. -/
noncomputable def τ (n : ℕ) : ℚ⟦X⟧ := mk fun k => (T n k : ℚ)

theorem deriv_α : derivative ℚ α = (1 + X) * α := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_derivative, add_mul, one_mul, map_add]
  rcases m with _ | m
  · simp [α, a85]
  · rw [coeff_succ_X_mul]
    simp only [α, coeff_mk]
    rw [show m + 1 + 1 = m + 2 from rfl, a85]
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp (disch := positivity)

theorem deriv_β : (1 - X) * derivative ℚ β = X ^ 2 * β := by
  refine PowerSeries.ext fun m => ?_
  rw [sub_mul, one_mul, map_sub]
  rcases m with _ | _ | m
  · simp [β, coeff_derivative, a38205]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, pow_two, mul_assoc, coeff_succ_X_mul,
      coeff_zero_X_mul]
    simp [β, a38205]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, pow_two, mul_assoc, coeff_succ_X_mul,
      coeff_succ_X_mul]
    simp only [β, coeff_mk]
    rw [show m + 1 + 1 + 1 = m + 3 from rfl, a38205]
    rw [show m + 3 = (m + 2) + 1 from rfl, Nat.factorial_succ (m + 2), show m + 1 + 1 = m + 2 from rfl,
      Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp (disch := positivity)
    ring

/-- Γ = (1 - t) β, the e.g.f. exp(-t - t^2/2). -/
noncomputable def Γ : ℚ⟦X⟧ := (1 - X) * β

theorem deriv_Γ : derivative ℚ Γ = -((1 + X) * Γ) := by
  rw [Γ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_X, Derivation.map_one_eq_zero]
  linear_combination deriv_β

theorem eq_C_of_deriv {f : ℚ⟦X⟧} (h : derivative ℚ f = 0) : f = C (constantCoeff f) := by
  refine PowerSeries.ext fun m => ?_
  rcases m with _ | m
  · simp
  · have := congrArg (coeff m) h
    rw [coeff_derivative, map_zero] at this
    rw [coeff_C, if_neg (by omega)]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by positivity)

theorem αΓ : α * Γ = 1 := by
  have hd : derivative ℚ (α * Γ) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_α, deriv_Γ]; ring
  rw [eq_C_of_deriv hd, map_mul]
  simp [α, β, Γ, a85, a38205]

/-- θ = t d/dt. -/
noncomputable def θ (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * derivative ℚ f

theorem coeff_θ (f : ℚ⟦X⟧) (m : ℕ) : coeff m (θ f) = (m : ℚ) * coeff m f := by
  rcases m with _ | m
  · simp [θ]
  · rw [θ, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem Φ_succ (n : ℕ) : Φ (n + 1) = θ (Φ n) := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_θ]; simp only [Φ, coeff_mk]; ring

theorem τ_succ (n : ℕ) : τ (n + 1) = θ (τ n) + (X + X ^ 2) * τ n := by
  refine PowerSeries.ext fun k => ?_
  rw [map_add, coeff_θ, add_mul, map_add, pow_two, mul_assoc]
  rcases k with _ | _ | k <;>
    simp only [coeff_succ_X_mul, coeff_zero_X_mul, τ, coeff_mk, T] <;> push_cast <;> ring

theorem τ_eq (n : ℕ) : τ n = Φ n * Γ := by
  induction n with
  | zero =>
    have : Φ 0 = α := by
      refine PowerSeries.ext fun m => ?_; simp [Φ]
    rw [this, αΓ]
    refine PowerSeries.ext fun k => ?_
    simp [τ, T, coeff_one]
  | succ n ih =>
    rw [τ_succ, ih, Φ_succ]
    simp only [θ]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_Γ]
    ring

theorem coeff_Φβ (n k : ℕ) : coeff k (Φ n * β) = R n k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Φ n) * coeff j β)]
  unfold R
  apply Finset.sum_congr rfl
  intro m _
  simp only [Φ, α, β, coeff_mk]
  field_simp (disch := positivity)

theorem conjecture : ∀ n k : ℕ, (T n k : ℚ) = R n k - (if k = 0 then 0 else R n (k - 1)) := by
  intro n k
  have h := congrArg (coeff k) (τ_eq n)
  simp only [τ, coeff_mk] at h
  rw [h, Γ, show Φ n * ((1 - X) * β) = (Φ n * β) - X * (Φ n * β) by ring, map_sub]
  rcases k with _ | k
  · simp [coeff_Φβ]
  · rw [coeff_succ_X_mul, coeff_Φβ, coeff_Φβ, if_neg (by omega), Nat.add_sub_cancel]


end OMA.P_oeis_a293181_c2

namespace OMA.P_oeis_a293181_c2

open OMA.S_oeis_a293181_c2

/-! New part: the invariant partitions of the entry's name. -/

/-- The ground set {1, ..., 2n}. -/
def G (n : ℕ) : Finset ℕ := Finset.Icc 1 (2 * n)

/-- An invariant partition of {1, ..., 2n} (any number of blocks). -/
def Pt (n : ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ B ∈ P, B ⊆ G n) ∧ (∀ x ∈ G n, ∃ B ∈ P, x ∈ B) ∧ (∀ B ∈ P, B.image sw ∈ P)

theorem Pt_sub {n : ℕ} {P : Finset (Finset ℕ)} (h : Pt n P) : ∀ B ∈ P, B ⊆ G n := by
  obtain ⟨-, -, h3, -, -⟩ := h; exact h3

theorem Pt_cov {n : ℕ} {P : Finset (Finset ℕ)} (h : Pt n P) : ∀ x ∈ G n, ∃ B ∈ P, x ∈ B := by
  obtain ⟨-, -, -, h4, -⟩ := h; exact h4

theorem Pt_inv {n : ℕ} {P : Finset (Finset ℕ)} (h : Pt n P) : ∀ B ∈ P, B.image sw ∈ P := by
  obtain ⟨-, -, -, -, h5⟩ := h; exact h5

open Classical in
/-- The invariant partitions with k blocks, as a finset. -/
noncomputable def S (n k : ℕ) : Finset (Finset (Finset ℕ)) :=
  (G n).powerset.powerset.filter (fun P => Pt n P ∧ P.card = k)

theorem mem_S {n k : ℕ} {P : Finset (Finset ℕ)} : P ∈ S n k ↔ Pt n P ∧ P.card = k := by
  classical
  unfold S
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun B hB => Finset.mem_powerset.mpr (Pt_sub h.1 B hB), h⟩

theorem count_eq (n k : ℕ) : count n k = (S n k).card := by
  have : InvPart n k = ↑(S n k) := by
    ext P
    rw [Finset.mem_coe, mem_S]
    simp only [InvPart, Pt, G, Set.mem_setOf_eq, and_assoc]
  unfold count
  rw [this, Set.ncard_coe_finset]

theorem sw_sw {x : ℕ} (hx : 1 ≤ x) : sw (sw x) = x := by
  unfold sw; split_ifs <;> omega

theorem sw_G {n x : ℕ} (hx : x ∈ G n) : sw x ∈ G n := by
  unfold G at *; rw [Finset.mem_Icc] at *; unfold sw; split_ifs <;> omega

theorem sw_a (n : ℕ) : sw (2 * n + 1) = 2 * n + 2 := by unfold sw; split_ifs <;> omega

theorem sw_b (n : ℕ) : sw (2 * n + 2) = 2 * n + 1 := by unfold sw; split_ifs <;> omega

theorem memG (n x : ℕ) : x ∈ G (n + 1) ↔ x ∈ G n ∨ x = 2 * n + 1 ∨ x = 2 * n + 2 := by
  unfold G; rw [Finset.mem_Icc, Finset.mem_Icc]; omega

theorem a_notG (n : ℕ) : 2 * n + 1 ∉ G n := by unfold G; rw [Finset.mem_Icc]; omega

theorem b_notG (n : ℕ) : 2 * n + 2 ∉ G n := by unfold G; rw [Finset.mem_Icc]; omega

theorem G_sub (n : ℕ) : G n ⊆ G (n + 1) := fun x hx => (memG n x).mpr (Or.inl hx)

theorem pos_G {n x : ℕ} (hx : x ∈ G n) : 1 ≤ x := by
  unfold G at hx; rw [Finset.mem_Icc] at hx; omega

theorem swsw_set {n : ℕ} {B : Finset ℕ} (hB : B ⊆ G n) : (B.image sw).image sw = B := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := B)]
  exact Finset.image_congr (fun x hx => sw_sw (pos_G (hB hx)))

theorem sw_set_G {n : ℕ} {B : Finset ℕ} (hB : B ⊆ G n) : B.image sw ⊆ G n := by
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact sw_G (hB hy)

theorem sw_set_inj {n : ℕ} {B C : Finset ℕ} (hB : B ⊆ G n) (hC : C ⊆ G n)
    (h : B.image sw = C.image sw) : B = C := by
  rw [← swsw_set hB, ← swsw_set hC, h]

theorem uniq {n : ℕ} {Q : Finset (Finset ℕ)} (hQ : Pt n Q) {C C' : Finset ℕ} (hC : C ∈ Q)
    (hC' : C' ∈ Q) {x : ℕ} (hx : x ∈ C) (hx' : x ∈ C') : C = C' := by
  by_contra h
  exact Finset.disjoint_left.mp (hQ.2.1 C hC C' hC' h) hx hx'

/-- The pair {2n+1, 2n+2}. -/
def D (n : ℕ) : Finset ℕ := {2 * n + 1, 2 * n + 2}

theorem D_sw (n : ℕ) : (D n).image sw = D n := by
  unfold D
  rw [Finset.image_insert, Finset.image_singleton, sw_a, sw_b, Finset.pair_comm]

theorem D_sub (n : ℕ) : D n ⊆ G (n + 1) := by
  intro x hx
  unfold D at hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [memG]; omega

theorem disj_GD (n : ℕ) : Disjoint (G n) (D n) := by
  rw [Finset.disjoint_left]
  intro x hx hD
  unfold D at hD
  rw [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl
  · exact a_notG n hx
  · exact b_notG n hx

/-- A block of an invariant partition of {1..2n+2} that misses 2n+1 and 2n+2 lies in {1..2n}. -/
theorem sub_of_miss {n : ℕ} {C : Finset ℕ} (hC : C ⊆ G (n + 1)) (ha : 2 * n + 1 ∉ C)
    (hb : 2 * n + 2 ∉ C) : C ⊆ G n := by
  intro x hx
  rcases (memG n x).mp (hC hx) with h | rfl | rfl
  · exact h
  · exact absurd hx ha
  · exact absurd hx hb

/-! Case 1: the pair is a block. -/

theorem case1 (n k : ℕ) :
    ((S (n + 1) (k + 1)).filter (fun Q => D n ∈ Q)).card = (S n k).card := by
  classical
  symm
  apply Finset.card_nbij' (fun P => insert (D n) P) (fun Q => Q.erase (D n))
  · intro P hP
    rw [Finset.mem_coe, mem_S] at hP
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩ := hP
    have hDP : D n ∉ P := by
      intro h
      have := h3 _ h (show 2 * n + 1 ∈ D n by simp [D])
      exact a_notG n this
    rw [Finset.mem_coe, Finset.mem_filter, mem_S]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [Finset.card_insert_of_notMem hDP, hc]⟩,
      Finset.mem_insert_self _ _⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · simp [D]
      · exact h1 B hB
    · intro B hB C hC hne
      rcases Finset.mem_insert.mp hB with rfl | hB <;> rcases Finset.mem_insert.mp hC with rfl | hC
      · exact absurd rfl hne
      · exact Finset.disjoint_of_subset_right (h3 C hC) (disj_GD n).symm
      · exact Finset.disjoint_of_subset_left (h3 B hB) (disj_GD n)
      · exact h2 B hB C hC hne
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact D_sub n
      · exact (h3 B hB).trans (G_sub n)
    · intro x hx
      rcases (memG n x).mp hx with h | rfl | rfl
      · obtain ⟨B, hB, hxB⟩ := h4 x h
        exact ⟨B, Finset.mem_insert_of_mem hB, hxB⟩
      · exact ⟨D n, Finset.mem_insert_self _ _, by simp [D]⟩
      · exact ⟨D n, Finset.mem_insert_self _ _, by simp [D]⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · rw [D_sw]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h5 B hB)
  · intro Q hQ
    rw [Finset.mem_coe, Finset.mem_filter, mem_S] at hQ
    obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, hc⟩, hDQ⟩ := hQ
    have hsub : ∀ C ∈ Q, C ≠ D n → C ⊆ G n := by
      intro C hC hne
      have hd := h2 C hC (D n) hDQ hne
      refine sub_of_miss (h3 C hC) (fun h => ?_) (fun h => ?_)
      · exact Finset.disjoint_left.mp hd h (by simp [D])
      · exact Finset.disjoint_left.mp hd h (by simp [D])
    rw [Finset.mem_coe, mem_S]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [Finset.card_erase_of_mem hDQ, hc]; rfl⟩
    · intro B hB; exact h1 B (Finset.mem_of_mem_erase hB)
    · intro B hB C hC hne
      exact h2 B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC) hne
    · intro B hB
      exact hsub B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB)
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := h4 x (G_sub n hx)
      refine ⟨B, Finset.mem_erase.mpr ⟨fun h => ?_, hB⟩, hxB⟩
      rw [h] at hxB
      exact Finset.disjoint_left.mp (disj_GD n) hx hxB
    · intro B hB
      have hB' := Finset.mem_erase.mp hB
      refine Finset.mem_erase.mpr ⟨fun h => ?_, h5 B hB'.2⟩
      apply hB'.1
      have := congrArg (Finset.image sw) h
      rw [swsw_set (h3 B hB'.2), D_sw] at this
      exact this
  · intro P hP
    rw [Finset.mem_coe, mem_S] at hP
    apply Finset.erase_insert
    intro h
    exact a_notG n (Pt_sub hP.1 _ h (show 2 * n + 1 ∈ D n by simp [D]))
  · intro Q hQ
    rw [Finset.mem_coe, Finset.mem_filter] at hQ
    exact Finset.insert_erase hQ.2

/-! Case 2: the pair gives two singleton blocks. -/

theorem case2 (n k : ℕ) :
    ((S (n + 1) (k + 2)).filter (fun Q => {2 * n + 1} ∈ Q)).card = (S n k).card := by
  classical
  have hab : ({2 * n + 1} : Finset ℕ) ≠ {2 * n + 2} := by
    intro h; have := Finset.singleton_inj.mp h; omega
  have swa : ({2 * n + 1} : Finset ℕ).image sw = {2 * n + 2} := by
    rw [Finset.image_singleton, sw_a]
  have swb : ({2 * n + 2} : Finset ℕ).image sw = {2 * n + 1} := by
    rw [Finset.image_singleton, sw_b]
  symm
  apply Finset.card_nbij' (fun P => insert {2 * n + 1} (insert {2 * n + 2} P))
    (fun Q => (Q.erase {2 * n + 1}).erase {2 * n + 2})
  · intro P hP
    rw [Finset.mem_coe, mem_S] at hP
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩ := hP
    have haP : ({2 * n + 1} : Finset ℕ) ∉ P := fun h => a_notG n (h3 _ h (Finset.mem_singleton_self _))
    have hbP : ({2 * n + 2} : Finset ℕ) ∉ P := fun h => b_notG n (h3 _ h (Finset.mem_singleton_self _))
    have haP' : ({2 * n + 1} : Finset ℕ) ∉ insert {2 * n + 2} P := by
      rw [Finset.mem_insert, not_or]; exact ⟨hab, haP⟩
    have dGa : ∀ C ∈ P, Disjoint C {2 * n + 1} := fun C hC =>
      Finset.disjoint_singleton_right.mpr (fun h => a_notG n (h3 C hC h))
    have dGb : ∀ C ∈ P, Disjoint C {2 * n + 2} := fun C hC =>
      Finset.disjoint_singleton_right.mpr (fun h => b_notG n (h3 C hC h))
    rw [Finset.mem_coe, Finset.mem_filter, mem_S]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, by
      rw [Finset.card_insert_of_notMem haP', Finset.card_insert_of_notMem hbP, hc]⟩,
      Finset.mem_insert_self _ _⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · simp
      rcases Finset.mem_insert.mp hB with rfl | hB
      · simp
      · exact h1 B hB
    · intro B hB C hC hne
      rcases Finset.mem_insert.mp hB with rfl | hB <;> rcases Finset.mem_insert.mp hC with rfl | hC
      · exact absurd rfl hne
      · rcases Finset.mem_insert.mp hC with rfl | hC
        · rw [Finset.disjoint_singleton]; omega
        · exact (dGa C hC).symm
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · rw [Finset.disjoint_singleton]; omega
        · exact dGa B hB
      · rcases Finset.mem_insert.mp hB with rfl | hB <;> rcases Finset.mem_insert.mp hC with rfl | hC
        · exact absurd rfl hne
        · exact (dGb C hC).symm
        · exact dGb B hB
        · exact h2 B hB C hC hne
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · intro x hx; rw [Finset.mem_singleton] at hx; rw [memG]; omega
      rcases Finset.mem_insert.mp hB with rfl | hB
      · intro x hx; rw [Finset.mem_singleton] at hx; rw [memG]; omega
      · exact (h3 B hB).trans (G_sub n)
    · intro x hx
      rcases (memG n x).mp hx with h | rfl | rfl
      · obtain ⟨B, hB, hxB⟩ := h4 x h
        exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB), hxB⟩
      · exact ⟨{2 * n + 1}, Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩
      · exact ⟨{2 * n + 2}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.mem_singleton_self _⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · rw [swa]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hB with rfl | hB
      · rw [swb]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h5 B hB))
  · intro Q hQ
    rw [Finset.mem_coe, Finset.mem_filter, mem_S] at hQ
    obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, hc⟩, haQ⟩ := hQ
    have hbQ : ({2 * n + 2} : Finset ℕ) ∈ Q := by rw [← swa]; exact h5 _ haQ
    have hQ' : Pt (n + 1) Q := ⟨h1, h2, h3, h4, h5⟩
    have hmem : ∀ C, C ∈ (Q.erase {2 * n + 1}).erase {2 * n + 2} ↔
        C ∈ Q ∧ C ≠ {2 * n + 1} ∧ C ≠ {2 * n + 2} := by
      intro C; rw [Finset.mem_erase, Finset.mem_erase]; tauto
    have hsub : ∀ C ∈ Q, C ≠ {2 * n + 1} → C ≠ {2 * n + 2} → C ⊆ G n := by
      intro C hC ha hb
      refine sub_of_miss (h3 C hC) (fun h => ha ?_) (fun h => hb ?_)
      · exact uniq hQ' hC haQ h (Finset.mem_singleton_self _)
      · exact uniq hQ' hC hbQ h (Finset.mem_singleton_self _)
    rw [Finset.mem_coe, mem_S]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro B hB; exact h1 B ((hmem B).mp hB).1
    · intro B hB C hC hne
      exact h2 B ((hmem B).mp hB).1 C ((hmem C).mp hC).1 hne
    · intro B hB
      obtain ⟨hB, ha, hb⟩ := (hmem B).mp hB
      exact hsub B hB ha hb
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := h4 x (G_sub n hx)
      refine ⟨B, (hmem B).mpr ⟨hB, fun h => ?_, fun h => ?_⟩, hxB⟩
      · rw [h, Finset.mem_singleton] at hxB; rw [hxB] at hx; exact a_notG n hx
      · rw [h, Finset.mem_singleton] at hxB; rw [hxB] at hx; exact b_notG n hx
    · intro B hB
      obtain ⟨hB, ha, hb⟩ := (hmem B).mp hB
      have hBG := h3 B hB
      refine (hmem _).mpr ⟨h5 B hB, fun h => hb ?_, fun h => ha ?_⟩
      · have := congrArg (Finset.image sw) h
        rw [swsw_set hBG, swa] at this; exact this
      · have := congrArg (Finset.image sw) h
        rw [swsw_set hBG, swb] at this; exact this
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbQ⟩),
        Finset.card_erase_of_mem haQ, hc]
      rfl
  · intro P hP
    rw [Finset.mem_coe, mem_S] at hP
    have haP : ({2 * n + 1} : Finset ℕ) ∉ P :=
      fun h => a_notG n (Pt_sub hP.1 _ h (Finset.mem_singleton_self _))
    have hbP : ({2 * n + 2} : Finset ℕ) ∉ P :=
      fun h => b_notG n (Pt_sub hP.1 _ h (Finset.mem_singleton_self _))
    have haP' : ({2 * n + 1} : Finset ℕ) ∉ insert {2 * n + 2} P := by
      rw [Finset.mem_insert, not_or]; exact ⟨hab, haP⟩
    simp only
    rw [Finset.erase_insert haP', Finset.erase_insert hbP]
  · intro Q hQ
    rw [Finset.mem_coe, Finset.mem_filter, mem_S] at hQ
    have hbQ : ({2 * n + 2} : Finset ℕ) ∈ Q := by rw [← swa]; exact Pt_inv hQ.1.1 _ hQ.2
    simp only
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hbQ⟩), Finset.insert_erase hQ.2]

/-! Case 3: 2n+1 joins a block B of the restriction and 2n+2 joins the image of B. -/

/-- Add 2n+1 to the block B and 2n+2 to the block sw(B). -/
def g (n : ℕ) (B C : Finset ℕ) : Finset ℕ :=
  C ∪ (if C = B then {2 * n + 1} else ∅) ∪ (if C = B.image sw then {2 * n + 2} else ∅)

theorem mem_g (n : ℕ) (B C : Finset ℕ) (x : ℕ) :
    x ∈ g n B C ↔ x ∈ C ∨ (x = 2 * n + 1 ∧ C = B) ∨ (x = 2 * n + 2 ∧ C = B.image sw) := by
  unfold g
  rw [Finset.mem_union, Finset.mem_union]
  by_cases h1 : C = B
  · rw [if_pos h1]
    by_cases h2 : C = B.image sw
    · rw [if_pos h2, Finset.mem_singleton, Finset.mem_singleton]; tauto
    · rw [if_neg h2, Finset.mem_singleton]
      simp only [Finset.notMem_empty, or_false]; tauto
  · rw [if_neg h1]
    by_cases h2 : C = B.image sw
    · rw [if_pos h2, Finset.mem_singleton]
      simp only [Finset.notMem_empty, or_false]; tauto
    · rw [if_neg h2]
      simp only [Finset.notMem_empty, or_false]; tauto

theorem g_sdiff {n : ℕ} (B : Finset ℕ) {C : Finset ℕ} (hC : C ⊆ G n) : g n B C \ D n = C := by
  ext x
  rw [Finset.mem_sdiff, mem_g]
  unfold D
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | ⟨h, -⟩ | ⟨h, -⟩, hnd⟩
    · exact h
    · exact absurd (Or.inl h) hnd
    · exact absurd (Or.inr h) hnd
  · intro hx
    refine ⟨Or.inl hx, fun h => ?_⟩
    rcases h with rfl | rfl
    · exact a_notG n (hC hx)
    · exact b_notG n (hC hx)

theorem g_sw {n : ℕ} {B C : Finset ℕ} (hB : B ⊆ G n) (hC : C ⊆ G n) :
    (g n B C).image sw = g n B (C.image sw) := by
  have e1 : (C.image sw = B.image sw) ↔ C = B := ⟨sw_set_inj hC hB, fun h => by rw [h]⟩
  have e2 : (C.image sw = B) ↔ C = B.image sw :=
    ⟨fun h => by rw [← h, swsw_set hC], fun h => by rw [h, swsw_set hB]⟩
  unfold g
  rw [Finset.image_union, Finset.image_union, apply_ite (Finset.image sw),
    apply_ite (Finset.image sw), Finset.image_singleton, Finset.image_singleton, Finset.image_empty,
    sw_a, sw_b]
  simp only [e1, e2]
  exact Finset.union_right_comm _ _ _

/-- The block containing 2n+1. -/
def blk (n : ℕ) (Q : Finset (Finset ℕ)) : Finset ℕ :=
  (Q.filter (fun C => 2 * n + 1 ∈ C)).biUnion id

theorem blk_eq {n : ℕ} {Q : Finset (Finset ℕ)} {A : Finset ℕ} (hQ : Pt (n + 1) Q) (hA : A ∈ Q)
    (ha : 2 * n + 1 ∈ A) : blk n Q = A := by
  unfold blk
  have : Q.filter (fun C => 2 * n + 1 ∈ C) = {A} := by
    ext C
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => uniq hQ h.1 hA h.2 ha, fun h => h ▸ ⟨hA, ha⟩⟩
  rw [this, Finset.singleton_biUnion]
  rfl

theorem sw_D_iff {n y : ℕ} (hy : y ∈ G (n + 1)) : sw y ∈ D n ↔ y ∈ D n := by
  unfold D
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (memG n y).mp hy with h | rfl | rfl
  · have h1 := sw_G h
    constructor
    · rintro (h2 | h2)
      · rw [h2] at h1; exact absurd h1 (a_notG n)
      · rw [h2] at h1; exact absurd h1 (b_notG n)
    · rintro (rfl | rfl)
      · exact absurd h (a_notG n)
      · exact absurd h (b_notG n)
  · rw [sw_a]; simp
  · rw [sw_b]; simp

theorem sdiff_sw {n : ℕ} {X : Finset ℕ} (hX : X ⊆ G (n + 1)) :
    (X.image sw) \ D n = (X \ D n).image sw := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hnd⟩
    exact ⟨y, ⟨hy, fun h => hnd ((sw_D_iff (hX hy)).mpr h)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyD⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, fun h => hyD ((sw_D_iff (hX hy)).mp h)⟩

theorem img_Pt {n k : ℕ} {P : Finset (Finset ℕ)} {B : Finset ℕ} (hP : P ∈ S n k) (hB : B ∈ P) :
    Pt (n + 1) (P.image (g n B)) ∧ (P.image (g n B)).card = k ∧ D n ∉ P.image (g n B) ∧
      {2 * n + 1} ∉ P.image (g n B) := by
  classical
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩ := mem_S.mp hP
  have hBG := h3 B hB
  have na : ∀ C ∈ P, 2 * n + 1 ∉ C := fun C hC h => a_notG n (h3 C hC h)
  have nb : ∀ C ∈ P, 2 * n + 2 ∉ C := fun C hC h => b_notG n (h3 C hC h)
  have inj : Set.InjOn (g n B) P := by
    intro C hC C' hC' h
    rw [← g_sdiff B (h3 C hC), ← g_sdiff B (h3 C' hC')]
    exact congrArg (· \ D n) h
  have emp : ∀ C ∈ P, ∀ X : Finset ℕ, X \ D n = ∅ → g n B C ≠ X := by
    intro C hC X hX h
    have : C = ∅ := by rw [← g_sdiff B (h3 C hC), h, hX]
    obtain ⟨x, hx⟩ := h1 C hC
    rw [this] at hx
    exact Finset.notMem_empty x hx
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [Finset.card_image_of_injOn inj, hc], ?_, ?_⟩
  · intro X hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨x, hx⟩ := h1 C hC
    exact ⟨x, (mem_g n B C x).mpr (Or.inl hx)⟩
  · intro X hX Y hY hne
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hY
    have hCC' : C ≠ C' := fun h => hne (h ▸ rfl)
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_g] at hx hx'
    rcases hx with hx | ⟨hxa, hCB⟩ | ⟨hxb, hCB⟩ <;>
      rcases hx' with hx' | ⟨hxa', hCB'⟩ | ⟨hxb', hCB'⟩
    · exact Finset.disjoint_left.mp (h2 C hC C' hC' hCC') hx hx'
    · exact na C hC (hxa' ▸ hx)
    · exact nb C hC (hxb' ▸ hx)
    · exact na C' hC' (hxa ▸ hx')
    · exact hCC' (hCB.trans hCB'.symm)
    · omega
    · exact nb C' hC' (hxb ▸ hx')
    · omega
    · exact hCC' (hCB.trans hCB'.symm)
  · intro X hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
    intro x hx
    rw [mem_g] at hx
    rw [memG]
    rcases hx with hx | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl (h3 C hC hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro x hx
    rcases (memG n x).mp hx with h | rfl | rfl
    · obtain ⟨C, hC, hxC⟩ := h4 x h
      exact ⟨g n B C, Finset.mem_image_of_mem _ hC, (mem_g n B C x).mpr (Or.inl hxC)⟩
    · exact ⟨g n B B, Finset.mem_image_of_mem _ hB, (mem_g n B B _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨g n B (B.image sw), Finset.mem_image_of_mem _ (h5 B hB),
        (mem_g n B _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · intro X hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
    rw [g_sw hBG (h3 C hC)]
    exact Finset.mem_image_of_mem _ (h5 C hC)
  · intro h
    obtain ⟨C, hC, hCe⟩ := Finset.mem_image.mp h
    exact emp C hC (D n) (Finset.sdiff_self _) hCe
  · intro h
    obtain ⟨C, hC, hCe⟩ := Finset.mem_image.mp h
    refine emp C hC {2 * n + 1} ?_ hCe
    unfold D; simp

theorem restr {n k : ℕ} {Q : Finset (Finset ℕ)} (hQ : Q ∈ S (n + 1) k) (hD : D n ∉ Q)
    (ha1 : {2 * n + 1} ∉ Q) :
    ∃ A ∈ Q, 2 * n + 1 ∈ A ∧ A.image sw ∈ Q ∧ 2 * n + 2 ∈ A.image sw ∧
      (∀ C ∈ Q, (C \ D n).Nonempty) ∧ (∀ C ∈ Q, ∀ C' ∈ Q, C \ D n = C' \ D n → C = C') := by
  obtain ⟨hPt, hc⟩ := mem_S.mp hQ
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hPt
  obtain ⟨A, hA, haA⟩ := h4 (2 * n + 1) ((memG n _).mpr (Or.inr (Or.inl rfl)))
  have hA' := h5 A hA
  have hbA' : 2 * n + 2 ∈ A.image sw := by
    rw [← sw_a]; exact Finset.mem_image_of_mem _ haA
  have hAD : (A \ D n).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    by_cases hbA : 2 * n + 2 ∈ A
    · apply hD
      have : A = D n := by
        refine Finset.Subset.antisymm hne ?_
        intro x hx
        unfold D at hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haA
        · exact hbA
      rw [← this]; exact hA
    · apply ha1
      have : A = {2 * n + 1} := by
        ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hx
          have := hne hx
          unfold D at this
          rw [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact h
          · rw [h] at hx; exact absurd hx hbA
        · rintro rfl; exact haA
      rw [← this]; exact hA
  have hCD : ∀ C ∈ Q, (C \ D n).Nonempty := by
    intro C hC
    by_cases haC : 2 * n + 1 ∈ C
    · rw [uniq hPt hC hA haC haA]; exact hAD
    by_cases hbC : 2 * n + 2 ∈ C
    · rw [uniq hPt hC hA' hbC hbA', sdiff_sw (h3 A hA)]
      exact hAD.image _
    · obtain ⟨x, hx⟩ := h1 C hC
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => ?_⟩⟩
      unfold D at h
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact haC hx
      · exact hbC hx
  refine ⟨A, hA, haA, hA', hbA', hCD, ?_⟩
  intro C hC C' hC' h
  by_contra hne
  obtain ⟨x, hx⟩ := hCD C hC
  have hx' : x ∈ C' \ D n := h ▸ hx
  exact Finset.disjoint_left.mp (h2 C hC C' hC' hne) (Finset.mem_sdiff.mp hx).1
    (Finset.mem_sdiff.mp hx').1

theorem case3 (n k : ℕ) :
    ((S (n + 1) k).filter (fun Q => D n ∉ Q ∧ {2 * n + 1} ∉ Q)).card = k * (S n k).card := by
  classical
  have hdom : ((S n k).sigma (fun P => P)).card = k * (S n k).card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (fun P hP => (mem_S.mp hP).2), Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [← hdom]
  symm
  apply Finset.card_nbij' (fun x => x.1.image (g n x.2))
    (fun Q => (⟨Q.image (· \ D n), blk n Q \ D n⟩ : Σ _ : Finset (Finset ℕ), Finset ℕ))
  · rintro ⟨P, B⟩ hx
    rw [Finset.mem_coe, Finset.mem_sigma] at hx
    obtain ⟨hPt, hc, hD, ha⟩ := img_Pt hx.1 hx.2
    rw [Finset.mem_coe, Finset.mem_filter, mem_S]
    exact ⟨⟨hPt, hc⟩, hD, ha⟩
  · intro Q hQ
    rw [Finset.mem_coe, Finset.mem_filter] at hQ
    obtain ⟨A, hA, haA, hA', hbA', hCD, injQ⟩ := restr hQ.1 hQ.2.1 hQ.2.2
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩ := mem_S.mp hQ.1
    have hPt : Pt (n + 1) Q := ⟨h1, h2, h3, h4, h5⟩
    rw [Finset.mem_coe, Finset.mem_sigma, mem_S]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro X hX
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
      exact hCD C hC
    · intro X hX Y hY hne
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hY
      have hCC' : C ≠ C' := fun h => hne (h ▸ rfl)
      exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (h2 C hC C' hC' hCC')
    · intro X hX
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases (memG n x).mp (h3 C hC hx.1) with h | rfl | rfl
      · exact h
      · exact absurd (by unfold D; simp) hx.2
      · exact absurd (by unfold D; simp) hx.2
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := h4 x (G_sub n hx)
      exact ⟨C \ D n, Finset.mem_image_of_mem _ hC,
        Finset.mem_sdiff.mpr ⟨hxC, fun h => Finset.disjoint_left.mp (disj_GD n) hx h⟩⟩
    · intro X hX
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
      rw [← sdiff_sw (h3 C hC)]
      exact Finset.mem_image_of_mem _ (h5 C hC)
    · rw [Finset.card_image_of_injOn (fun C hC C' hC' h => injQ C hC C' hC' h), hc]
    · simp only
      rw [blk_eq hPt hA haA]
      exact Finset.mem_image_of_mem _ hA
  · rintro ⟨P, B⟩ hx
    rw [Finset.mem_coe, Finset.mem_sigma] at hx
    have hQ := (img_Pt hx.1 hx.2).1
    have h3 := Pt_sub (mem_S.mp hx.1).1
    have hab : g n B B ∈ P.image (g n B) := Finset.mem_image_of_mem _ hx.2
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · simp only
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := P)]
      exact Finset.image_congr (fun C hC => g_sdiff B (h3 C hC))
    · simp only
      rw [blk_eq hQ hab ((mem_g n B B _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), g_sdiff B (h3 B hx.2)]
  · intro Q hQ
    rw [Finset.mem_coe, Finset.mem_filter] at hQ
    obtain ⟨A, hA, haA, hA', hbA', hCD, injQ⟩ := restr hQ.1 hQ.2.1 hQ.2.2
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩ := mem_S.mp hQ.1
    have hPt : Pt (n + 1) Q := ⟨h1, h2, h3, h4, h5⟩
    simp only
    rw [blk_eq hPt hA haA, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Q)]
    refine Finset.image_congr (fun C hC => ?_)
    simp only [Function.comp_apply, id]
    ext x
    rw [mem_g, ← sdiff_sw (h3 A hA)]
    constructor
    · rintro (hx | ⟨rfl, hCA⟩ | ⟨rfl, hCA⟩)
      · exact (Finset.mem_sdiff.mp hx).1
      · rw [injQ C hC A hA hCA]; exact haA
      · rw [injQ C hC _ hA' hCA]; exact hbA'
    · intro hx
      by_cases hxD : x ∈ D n
      · unfold D at hxD
        rw [Finset.mem_insert, Finset.mem_singleton] at hxD
        rcases hxD with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, by rw [uniq hPt hC hA hx haA]⟩)
        · exact Or.inr (Or.inr ⟨rfl, by rw [uniq hPt hC hA' hx hbA']⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)

/-! The recursion. -/

theorem excl {n k : ℕ} {Q : Finset (Finset ℕ)} (hQ : Q ∈ S (n + 1) k) (hD : D n ∈ Q)
    (ha : {2 * n + 1} ∈ Q) : False := by
  have hPt := (mem_S.mp hQ).1
  have := uniq hPt hD ha (show 2 * n + 1 ∈ D n by unfold D; simp) (Finset.mem_singleton_self _)
  have hb : 2 * n + 2 ∈ D n := by unfold D; simp
  rw [this, Finset.mem_singleton] at hb
  omega

theorem split (n k : ℕ) :
    (S (n + 1) k).card = ((S (n + 1) k).filter (fun Q => D n ∈ Q)).card +
      ((S (n + 1) k).filter (fun Q => {2 * n + 1} ∈ Q)).card +
      ((S (n + 1) k).filter (fun Q => D n ∉ Q ∧ {2 * n + 1} ∉ Q)).card := by
  classical
  have A := Finset.card_filter_add_card_filter_not (s := S (n + 1) k) (fun Q => D n ∈ Q)
  have B := Finset.card_filter_add_card_filter_not
    (s := (S (n + 1) k).filter (fun Q => ¬ D n ∈ Q)) (fun Q => {2 * n + 1} ∈ Q)
  rw [Finset.filter_filter, Finset.filter_filter] at B
  have e1 : (S (n + 1) k).filter (fun Q => ¬ D n ∈ Q ∧ {2 * n + 1} ∈ Q) =
      (S (n + 1) k).filter (fun Q => {2 * n + 1} ∈ Q) :=
    Finset.filter_congr (fun Q hQ => ⟨fun h => h.2, fun h => ⟨fun hD => excl hQ hD h, h⟩⟩)
  rw [e1] at B
  omega

theorem S_succ_zero (n : ℕ) : (S (n + 1) 0).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro Q hQ
  obtain ⟨hPt, hc⟩ := mem_S.mp hQ
  rw [Finset.card_eq_zero] at hc
  obtain ⟨B, hB, -⟩ := Pt_cov hPt (2 * n + 1) ((memG n _).mpr (Or.inr (Or.inl rfl)))
  rw [hc] at hB
  exact Finset.notMem_empty B hB

theorem case2_one (n : ℕ) : ((S (n + 1) 1).filter (fun Q => {2 * n + 1} ∈ Q)).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro Q hQ
  rw [Finset.mem_filter] at hQ
  obtain ⟨⟨hPt, hc⟩, ha⟩ := And.intro (mem_S.mp hQ.1) hQ.2
  have hb : ({2 * n + 2} : Finset ℕ) ∈ Q := by
    have := Pt_inv hPt _ ha
    rwa [Finset.image_singleton, sw_a] at this
  have hsub : ({{2 * n + 1}, {2 * n + 2}} : Finset (Finset ℕ)) ⊆ Q := by
    intro X hX
    rw [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact ha
    · exact hb
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (by intro h; have := Finset.singleton_inj.mp h; omega), hc] at this
  omega

theorem S_zero (k : ℕ) : (S 0 k).card = T 0 k := by
  rw [T]
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have : S 0 0 = {∅} := by
      ext P
      rw [mem_S, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
        · intro B hB; exact absurd hB (Finset.notMem_empty B)
        · intro B hB; exact absurd hB (Finset.notMem_empty B)
        · intro B hB; exact absurd hB (Finset.notMem_empty B)
        · intro x hx; unfold G at hx; rw [Finset.mem_Icc] at hx; omega
        · intro B hB; exact absurd hB (Finset.notMem_empty B)
    rw [this, Finset.card_singleton]
  · rw [if_neg hk, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro P hP
    obtain ⟨hPt, hc⟩ := mem_S.mp hP
    have hne : P.Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    obtain ⟨B, hB⟩ := hne
    obtain ⟨x, hx⟩ := hPt.1 B hB
    have := hPt.2.2.1 B hB hx
    unfold G at this; rw [Finset.mem_Icc] at this; omega

theorem cT : ∀ n k : ℕ, (S n k).card = T n k := by
  intro n
  induction n with
  | zero => exact S_zero
  | succ n ih =>
    intro k
    rcases k with _ | _ | k
    · rw [S_succ_zero, T]
    · rw [split, case2_one, case3, T, ← ih, ← ih]
      have e : ((S (n + 1) (0 + 1)).filter (fun Q => D n ∈ Q)).card = (S n 0).card := case1 n 0
      simp only [zero_add] at e
      rw [e]; ring
    · have e1 : ((S (n + 1) (k + 2)).filter (fun Q => D n ∈ Q)).card = (S n (k + 1)).card :=
        case1 n (k + 1)
      have e2 : ((S (n + 1) (k + 2)).filter (fun Q => {2 * n + 1} ∈ Q)).card = (S n k).card :=
        case2 n k
      rw [split, e1, e2, case3, T, ← ih, ← ih, ← ih]
      ring

theorem count_T (n k : ℕ) : count n k = T n k := by
  rw [count_eq, cT]

theorem edition_thm :
    (∀ n k : ℕ, (T n k : ℚ) = R n k - (if k = 0 then 0 else R n (k - 1))) ∧
    ∀ n k : ℕ, count n k = T n k :=
  ⟨conjecture, count_T⟩

end OMA.P_oeis_a293181_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a293181_c2.main :=
  OMA.P_oeis_a293181_c2.edition_thm
