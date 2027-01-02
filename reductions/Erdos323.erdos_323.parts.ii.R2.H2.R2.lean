import OMAReductions.R_Erdos323_erdos_323_parts_ii_R2

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/323 (second question)
/-
It suffices to study exactly k-1 summands on a cube. The residual
question asks for a positive fraction of ordered tuples with bounded
multiplicity. It neither imposes an energy bound on the other tuples
nor requires a uniform multiplicity threshold across exponents.

We prove the projection estimate for every m. Each extra coordinate
can increase the number of sums by at most a factor N. We also prove
that the positive fraction condition follows from the original bound.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R2
open Finset Filter

/-- Bounded multiplicity on a positive proportion of the top-dimensional cube. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ N : ℕ in atTop,
    let B : Finset (Fin (k-1) → ℕ) := Fintype.piFinset fun _ => range N
    let F (v : Fin (k-1) → ℕ) := ∑ i, v i ^ k
    let L := B.filter fun v => (B.filter fun w => F w = F v).card ≤ D
    N^(k-1) ≤ D * L.card

/-- A common image bound propagating from k-1 summands to all smaller m. -/
def H2 : Prop :=
  ∀ k m N x : ℕ, m < k → k*N^k ≤ x →
    let B : Finset (Fin (k-1) → ℕ) := Fintype.piFinset fun _ => range N
    let F (v : Fin (k-1) → ℕ) := ∑ i, v i ^ k
    (B.image F).card ≤ N^(k-1-m) * Erdos323.f k m x

theorem projection : H2 := by
  classical
  intro k m N x hm hx
  let B (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => range N
  let F (r : ℕ) (v : Fin r → ℕ) := ∑ i, v i ^ k
  let S (r : ℕ) := (B r).image (F r)
  have step (r : ℕ) : (S (r+1)).card ≤ N * (S r).card := by
    let g (z : ℕ × ℕ) := z.1 ^ k + z.2
    have sub : S (r+1) ⊆ ((range N) ×ˢ S r).image g := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      let w (i : Fin r) := v i.succ
      have hw : w ∈ B r := Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hv i.succ
      refine mem_image.mpr ⟨(v 0,F r w),mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hv 0,mem_image_of_mem _ hw⟩,?_⟩
      dsimp only [g,F,w]
      rw [Fin.sum_univ_succ]
    exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,card_range]))
  have base : (S m).card ≤ Erdos323.f k m x := by
    rw [← Set.ncard_coe_finset]
    unfold Erdos323.f
    apply Set.ncard_le_ncard _ ((Set.finite_Iic x).subset (fun _ hv => hv.1))
    intro n hmem
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hmem
    refine ⟨?_,v,rfl⟩
    calc
      F m v ≤ ∑ _i : Fin m, N^k := by
        apply sum_le_sum
        intro i _
        exact Nat.pow_le_pow_left (mem_range.mp (Fintype.mem_piFinset.mp hv i)).le k
      _ = m * N^k := by simp
      _ ≤ k * N^k := Nat.mul_le_mul_right _ hm.le
      _ ≤ x := hx
  have iter (j : ℕ) : (S (m+j)).card ≤ N^j * Erdos323.f k m x := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (step (m+j)).trans (Nat.mul_le_mul_left N ih)
  have endpt := iter (k-1-m)
  rw [show m + (k-1-m) = k-1 by omega] at endpt
  exact endpt

theorem scale (k x N₀ : ℕ) (hk : 2 ≤ k) (hx : k*(N₀+1)^k ≤ x) :
    ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧ k*N^k ≤ x ∧ x ≤ (2*k*N)^k := by
  have ex : ∃ n : ℕ, x < k*(n+1)^k :=
    ⟨x,lt_of_lt_of_le (Nat.lt_succ_self x)
      ((Nat.le_self_pow (by omega : k ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by omega)))⟩
  let N := Nat.find ex
  have up : x < k*(N+1)^k := Nat.find_spec ex
  have hN : N₀ < N := by
    by_contra! h
    exact up.not_ge ((Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.succ_le_succ h) k)).trans hx)
  refine ⟨N,hN.le,by omega,?_,?_⟩
  · have low := Nat.find_min ex (show N-1 < N by omega)
    rw [Nat.sub_add_cancel (by omega)] at low
    exact le_of_not_gt low
  · calc
      x ≤ k*(N+1)^k := up.le
      _ ≤ k^k*(2*N)^k := Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
        (Nat.pow_le_pow_left (by omega) k)
      _ = (2*k*N)^k := by rw [← mul_pow]; ring

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R2.H2 := by
  intro density project k m hm mk
  obtain ⟨D,_,many⟩ := density k (by omega)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 many
  refine ⟨(2*k)^m*(D*D),k*(N₀+1)^k,?_⟩
  intro x hx
  obtain ⟨N,hn,pos,lo,hi⟩ := scale k x N₀ (by omega) hx
  let B : Finset (Fin (k-1) → ℕ) := Fintype.piFinset fun _ => range N
  let F (v : Fin (k-1) → ℕ) := ∑ i, v i ^ k
  let L := B.filter fun v => (B.filter fun w => F w = F v).card ≤ D
  have mass : N^(k-1) ≤ D * L.card := hN₀ N hn
  have count : L.card ≤ D*(L.image F).card := by
    apply Finset.card_le_mul_card_image
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    refine le_trans (card_le_card ?_) (mem_filter.mp hv).2
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
  have imageBound : (L.image F).card ≤ N^(k-1-m) * Erdos323.f k m x :=
    (card_le_card (image_mono F (show L ⊆ B from filter_subset _ _))).trans
      (project k m N x mk lo)
  have lower : N^m ≤ D*D*Erdos323.f k m x := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (k-1-m))
    calc
      N^(k-1-m) * N^m = N^(k-1) := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      _ ≤ D * (D * (N^(k-1-m) * Erdos323.f k m x)) :=
        mass.trans (Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_left _ imageBound)))
      _ = _ := by ring
  calc
    x^m ≤ ((2*k*N)^k)^m := Nat.pow_le_pow_left hi _
    _ = ((2*k)^m * N^m)^k := by rw [← mul_pow,pow_right_comm]
    _ ≤ ((2*k)^m * (D*D*Erdos323.f k m x))^k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lower) _
    _ = _ := by rw [← mul_assoc,mul_pow _ (Erdos323.f k m x)]

theorem necessary (h : OMA.R_Erdos323_erdos_323_parts_ii_R2.H2) : H1 := by
  intro k hk
  obtain ⟨C,M,hC⟩ := h k (k-1) (by omega) (by omega)
  let A := 2^(k-1)*(C+1)
  let D := 2*A
  have ap : 0 < A := by unfold A; positivity
  refine ⟨D,by unfold D; omega,?_⟩
  filter_upwards [eventually_ge_atTop (M+2)] with N hn
  let B : Finset (Fin (k-1) → ℕ) := Fintype.piFinset fun _ => range N
  let F (v : Fin (k-1) → ℕ) := ∑ i, v i ^ k
  let L := B.filter fun v => (B.filter fun w => F w = F v).card ≤ D
  let X := (N-1)^k
  have xm : M ≤ X := (show M ≤ N-1 by omega).trans (Nat.le_self_pow (by omega : k ≠ 0) _)
  have covers : Erdos323.f k (k-1) X ≤ (B.image F).card := by
    rw [← Set.ncard_coe_finset]
    unfold Erdos323.f
    apply Set.ncard_le_ncard _ (finite_toSet _)
    rintro n ⟨le,v,rfl⟩
    refine mem_image.mpr ⟨v,Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_,rfl⟩
    have low : v i ^ k ≤ ∑ j, v j ^ k :=
      single_le_sum (f := fun j => v j ^ k) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have : v i ≤ N-1 := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp (low.trans le)
    omega
  have estimate : (N-1)^(k-1) ≤ C * Erdos323.f k (k-1) X := by
    apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    rw [pow_right_comm, mul_pow]
    exact hC X xm
  have full : N^(k-1) ≤ A * (B.image F).card := by
    calc
      _ ≤ (2*(N-1))^(k-1) := Nat.pow_le_pow_left (by omega) _
      _ = 2^(k-1)*(N-1)^(k-1) := mul_pow _ _ _
      _ ≤ 2^(k-1)*((C+1)*(B.image F).card) :=
        Nat.mul_le_mul_left _ (estimate.trans (Nat.mul_le_mul (by omega) covers))
      _ = _ := by unfold A; ring
  let T := (B.image F).filter fun y => D < (B.filter fun w => F w = y).card
  have heavy : D * T.card ≤ N^(k-1) := by
    calc
      D * T.card = ∑ _y ∈ T, D := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ T, (B.filter fun v => F v = y).card :=
        sum_le_sum fun y hy => (mem_filter.mp hy).2.le
      _ = (B.filter fun v => F v ∈ T).card := sum_card_fiberwise_eq_card_filter B T F
      _ ≤ B.card := card_filter_le _ _
      _ = _ := by dsimp only [B]; rw [Fintype.card_piFinset_const,card_range]
  have sub : B.image F ⊆ L.image F ∪ T := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    by_cases small : (B.filter fun w => F w = F v).card ≤ D
    · exact mem_union_left _ (mem_image_of_mem F (show v ∈ L from mem_filter.mpr ⟨hv,small⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem F hv,lt_of_not_ge small⟩)
  have size : (B.image F).card ≤ L.card + T.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have b := full.trans (Nat.mul_le_mul_left A size)
  change N^(k-1) ≤ D * L.card
  unfold D at heavy ⊢
  linarith

end OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R2
