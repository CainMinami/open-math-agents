import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/323 (final open question)
/-
A box criterion for the large exponents of Erdős 323.

Fix D and work with ordered tuples in [N,DN)^k only. A tuple is light
if its sum has at most D representations inside that same box. We ask
for at most (DN)^k/D light tuples once N is large enough, with no
uniformity in D. The finite estimate is proved below. Its two error
terms pay for heavy fibers and for tuples outside the box respectively.
The converse uses only the trivial upper bound k(DN)^k on a box sum.
-/

namespace OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H2_R2
open Finset Filter Asymptotics

/-- Finite comparison with the exceptional tuples. -/
def H1 : Prop :=
  ∀ k D N x : ℕ, 1 ≤ k → 1 ≤ D → x < (D*N)^k →
    let B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ico N (D*N)
    let F (v : Fin k → ℕ) := ∑ i, v i ^ k
    let L := B.filter fun v => (B.filter fun w => F w = F v).card ≤ D
    D * Erdos323.f k k x ≤ D * L.card + (k+1)*(D*N)^k

/-- Scarcity of low-multiplicity tuples on each fixed positive box. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ D : ℕ, 1 ≤ D → ∀ᶠ N : ℕ in atTop,
    let B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ico N (D*N)
    let F (v : Fin k → ℕ) := ∑ i, v i ^ k
    let L := B.filter fun v => (B.filter fun w => F w = F v).card ≤ D
    D * L.card ≤ (D*N)^k

theorem boundary (k D N : ℕ) (hd : 1 ≤ D) :
    D * ((D*N)^k - (D*N-N)^k) ≤ k * (D*N)^k := by
  have hn := Nat.le_mul_of_pos_left N hd
  induction k with
  | zero => simp
  | succ k ih =>
    have le := Nat.pow_le_pow_left (Nat.sub_le (D*N) N) k
    have le' := Nat.pow_le_pow_left (Nat.sub_le (D*N) N) (k+1)
    have h := Nat.mul_le_mul_right (D*N) ih
    have g := Nat.mul_le_mul_left (D*N) le
    zify [le,le',hn] at h g ⊢
    rw [pow_succ,pow_succ]
    linarith

theorem finite_comparison : H1 := by
  classical
  intro k D N x _ hd hx
  let A : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => range (D*N)
  let B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ico N (D*N)
  let F (v : Fin k → ℕ) := ∑ i, v i ^ k
  let L := B.filter fun v => (B.filter fun w => F w = F v).card ≤ D
  let T := (B.image F).filter fun y => D < (B.filter fun v => F v = y).card
  have sub : B ⊆ A := by
    intro v hv
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      (mem_Ico.mp (Fintype.mem_piFinset.mp hv i)).2
  have ac : A.card = (D*N)^k := by
    dsimp only [A]
    rw [Fintype.card_piFinset_const, card_range]
  have bc : B.card = (D*N-N)^k := by
    dsimp only [B]
    rw [Fintype.card_piFinset_const, Nat.card_Ico]
  have tail : D * (A \ B).card ≤ k * (D*N)^k := by
    rw [card_sdiff_of_subset sub, ac, bc]
    exact boundary k D N hd
  have heavy : D * T.card ≤ (D*N)^k := by
    calc
      D * T.card = ∑ _y ∈ T, D := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ T, (B.filter fun v => F v = y).card :=
        sum_le_sum fun y hy => (mem_filter.mp hy).2.le
      _ = (B.filter fun v => F v ∈ T).card := sum_card_fiberwise_eq_card_filter B T F
      _ ≤ B.card := card_filter_le _ _
      _ ≤ A.card := card_le_card sub
      _ = _ := ac
  let C := (A \ B).image F ∪ L.image F ∪ T
  have cover : {n : ℕ | n ≤ x ∧ ∃ v : Fin k → ℕ, n = ∑ i, v i ^ k} ⊆ (C : Set ℕ) := by
    rintro n ⟨le,v,rfl⟩
    have va : v ∈ A := by
      apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_range.mpr
      by_contra! h
      have low := Nat.pow_le_pow_left h k
      have high : v i ^ k ≤ ∑ j, v j ^ k :=
        single_le_sum (f := fun j => v j ^ k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    change F v ∈ C
    by_cases vb : v ∈ B
    · by_cases light : (B.filter fun w => F w = F v).card ≤ D
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem F (show v ∈ L from
          mem_filter.mpr ⟨vb,light⟩)))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem F vb,lt_of_not_ge light⟩)
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem F (mem_sdiff.mpr ⟨va,vb⟩)))
  have count : Erdos323.f k k x ≤ (A \ B).card + L.card + T.card := by
    have le := Set.ncard_le_ncard cover (finite_toSet C)
    rw [Set.ncard_coe_finset] at le
    exact le.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  have b := Nat.mul_le_mul_left D count
  rw [mul_add,mul_add] at b
  change D * Erdos323.f k k x ≤ D * L.card + (k+1)*(D*N)^k
  rw [add_mul,one_mul]
  omega

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1.H2 := by
  intro finite light k hk
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨D,hD⟩ := exists_nat_gt ((((k+2)*2^k : ℕ) : ℝ) / c)
  have dp : 0 < (D : ℝ) := lt_trans (by positivity) hD
  have hd : 0 < D := by exact_mod_cast dp
  have key := (div_lt_iff₀ hc).mp hD
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (light k hk D hd)
  filter_upwards [eventually_ge_atTop ((D*(N₀+1))^k)] with x hx
  have ex : ∃ N : ℕ, x < (D*N)^k :=
    ⟨x+1, lt_of_lt_of_le (Nat.lt_succ_self x)
      ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_self_pow (by omega : k ≠ 0) _))⟩
  let N := Nat.find ex
  have up : x < (D*N)^k := Nat.find_spec ex
  have hn : N₀ + 1 < N := by
    by_contra! h
    exact up.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left D h) k).trans hx)
  have down : (D*(N-1))^k ≤ x := le_of_not_gt (Nat.find_min ex (show N-1 < N by omega))
  have box : (D*N)^k ≤ 2^k*x := by
    have le : D*N ≤ 2*(D*(N-1)) := by
      rw [mul_left_comm 2 D]
      exact Nat.mul_le_mul_left _ (by omega)
    have b := Nat.pow_le_pow_left le k
    rw [mul_pow 2 (D*(N-1)) k] at b
    exact b.trans (Nat.mul_le_mul_left _ down)
  have step : D * Erdos323.f k k x ≤ ((k+2)*2^k)*x := by
    calc
      _ ≤ _ := finite k D N x (by omega) hd up
      _ ≤ (D*N)^k + (k+1)*(D*N)^k :=
        Nat.add_le_add_right (hN₀ N (by omega)) _
      _ = (k+2)*(D*N)^k := by ring
      _ ≤ (k+2)*(2^k*x) := Nat.mul_le_mul_left _ box
      _ = _ := by ring
  simp only [Real.norm_natCast]
  apply le_of_mul_le_mul_left _ dp
  calc
    _ ≤ (((k+2)*2^k : ℕ) : ℝ) * (x : ℝ) := by exact_mod_cast step
    _ ≤ (D:ℝ)*c*x := mul_le_mul_of_nonneg_right key.le (by positivity)
    _ = _ := by ring

theorem necessary (h : OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1.H2) : H2 := by
  intro k hk D hd
  have pos : 0 < (D:ℝ)*(D:ℝ)*k := by positivity
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    (isLittleO_iff.mp (h k hk) (one_div_pos.mpr pos))
  filter_upwards [eventually_ge_atTop N₀] with N hn
  let B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ico N (D*N)
  let F (v : Fin k → ℕ) := ∑ i, v i ^ k
  let L := B.filter fun v => (B.filter fun w => F w = F v).card ≤ D
  let X := k*(D*N)^k
  have le : N₀ ≤ X := hn.trans ((Nat.le_mul_of_pos_left N hd).trans
    ((Nat.le_self_pow (by omega : k ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have many : L.card ≤ D*(L.image F).card := by
    apply Finset.card_le_mul_card_image
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    refine le_trans (card_le_card ?_) (mem_filter.mp hv).2
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
  have rangeBound : (L.image F).card ≤ Erdos323.f k k X := by
    rw [← Set.ncard_coe_finset]
    unfold Erdos323.f
    apply Set.ncard_le_ncard _ ((Set.finite_Iic X).subset (fun _ hv => hv.1))
    intro n hmem
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hmem
    refine ⟨?_,v,rfl⟩
    have vb : v ∈ B := (mem_filter.mp hv).1
    calc
      F v ≤ ∑ _i : Fin k, (D*N)^k := by
        apply sum_le_sum
        intro i _
        exact Nat.pow_le_pow_left (mem_Ico.mp (Fintype.mem_piFinset.mp vb i)).2.le k
      _ = X := by simp [X]
  have low := hN₀ X le
  simp only [Real.norm_natCast, one_div, le_inv_mul_iff₀ pos] at low
  have bound : D*D*k*Erdos323.f k k X ≤ X := by exact_mod_cast low
  change D * L.card ≤ (D*N)^k
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
  calc
    k*(D*L.card) ≤ k*(D*(D*Erdos323.f k k X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (many.trans (Nat.mul_le_mul_left _ rangeBound)))
    _ = D*D*k*Erdos323.f k k X := by ring
    _ ≤ _ := bound

end OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H2_R2
