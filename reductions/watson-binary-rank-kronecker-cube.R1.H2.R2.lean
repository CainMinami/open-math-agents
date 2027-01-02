import OMAReductions.R_watson_binary_rank_kronecker_cube_R1

/-!
왓슨 세제곱의 열별 분할에서 부분 행 블록의 랭크를 제한하는 환원.

R1의 엄격한 홀 조건과 열별 덮개는 iKzN의 PR #379047에서 가져왔다.
균형 단면과 결함 공간의 출발점은 EugeneDraitsev의 노트 #3153969와
bobjones523의 #3221095, #3221149다. minimumnz의 #3311383도 국소 결함을
다룬다. iKzN의 PR #380376은 한 띠에서의 2원체 종속을 제안했다.

여기서는 열 관계를 블록 사용행렬에 적용하고, 유리수 위에서 독립인
상들이 주어졌을 때 부분적으로 선택한 블록들까지 제약하는 부등식을 증명한다.
일곱 관계의 존재와 두 크기 구간의 배제는 각각 별도의 미해결 가설이다.
작은 경우의 동기는 Nishida, arXiv:2612.00585, 정리 3과 행 조각 랭크 계산이다.
-/

namespace OMA.R_watson_binary_rank_kronecker_cube_R1_H2_R2

open Finset OMA.S_watson_binary_rank_kronecker_cube

/-- 각 열의 분할을 하나씩 고르면 원래 행렬의 열 관계 중 일곱 개를
블록 사용행렬에 적용해 선형 독립인 벡터들을 얻을 수 있다는 가설. -/
def H1 : Prop :=
  let T := Matrix.kronecker (Matrix.kronecker M M) M
  ∀ (S : Finset ((Fin 5 × Fin 5) × Fin 5)) (r : ℕ)
    (A : Fin r → Finset ((Fin 5 × Fin 5) × Fin 5)),
    r + 1 = S.card →
    (∀ i, A i ⊆ S ∧ ∃ c, ∀ x ∈ A i, T x c = 1) →
    (∀ I : Finset (Fin r), I.Nonempty → I.card < (I.biUnion A).card) →
    ∀ D : ((Fin 6 × Fin 6) × Fin 6) → Finset (Fin r),
    (∀ c, (D c : Set (Fin r)).PairwiseDisjoint A) →
    (∀ c, (D c).biUnion A = S.filter (fun x => T x c = 1)) →
    ∃ P : Matrix ((Fin 6 × Fin 6) × Fin 6) (Fin 7) ℚ,
      (Matrix.of fun x c => if T x c = 1 then (1 : ℚ) else 0) * P = 0 ∧
      ((Matrix.of fun i c => if i ∈ D c then (1 : ℚ) else 0) * P).rank = 7

/-- 작은 행 집합에서 필요한 랭크 결손이 있는 경우의 배제. -/
def H2 : Prop :=
  let T := Matrix.kronecker (Matrix.kronecker M M) M
  ∀ (S : Finset ((Fin 5 × Fin 5) × Fin 5)) (r : ℕ)
    (A : Fin r → Finset ((Fin 5 × Fin 5) × Fin 5)),
    r + 1 = S.card →
    (∀ i, A i ⊆ S ∧ ∃ c, ∀ x ∈ A i, T x c = 1) →
    (∀ I : Finset (Fin r), I.Nonempty → I.card < (I.biUnion A).card) →
    S.card ≤ 27 →
    (Matrix.of (fun x i => if x ∈ A i then (1 : ℚ) else 0)).rank + 8 ≤ S.card →
    ∃ c, ¬ ∃ D : Finset (Fin r), D.card ≤ 13 ∧
      (D : Set (Fin r)).PairwiseDisjoint A ∧
      D.biUnion A = S.filter (fun x => T x c = 1)

/-- 큰 경우에는 임의의 부분 블록 목록을 행 제한의 열에 덧붙여도
랭크 상한을 통과하는 후보만 고려한다. -/
def H3 : Prop :=
  let T := Matrix.kronecker (Matrix.kronecker M M) M
  ∀ (S : Finset ((Fin 5 × Fin 5) × Fin 5)) (r : ℕ)
    (A : Fin r → Finset ((Fin 5 × Fin 5) × Fin 5)),
    r + 1 = S.card →
    (∀ i, A i ⊆ S ∧ ∃ c, ∀ x ∈ A i, T x c = 1) →
    (∀ I : Finset (Fin r), I.Nonempty → I.card < (I.biUnion A).card) →
    28 ≤ S.card →
    (∀ (k : ℕ) (j : Fin k → Fin r),
      (Matrix.fromCols
        (Matrix.of fun x c => if x ∈ S ∧ T x c = 1 then (1 : ℚ) else 0)
        (Matrix.of fun x t => if x ∈ A (j t) then (1 : ℚ) else 0)).rank + 8 ≤ S.card) →
    ∃ c, ¬ ∃ D : Finset (Fin r), D.card ≤ 13 ∧
      (D : Set (Fin r)).PairwiseDisjoint A ∧
      D.biUnion A = S.filter (fun x => T x c = 1)

/-- 열마다 겹침이 없는 덮개를 선택하면 행 제한의 지시행렬을 정확히 인수분해한다. -/
lemma cover_factor {X Y : Type} [DecidableEq X] {r : ℕ}
    (T : Matrix X Y ℕ) (S : Finset X) (A : Fin r → Finset X) (D : Y → Finset (Fin r))
    (dis : ∀ c, (D c : Set (Fin r)).PairwiseDisjoint A)
    (cov : ∀ c, (D c).biUnion A = S.filter (fun x => T x c = 1)) :
    (Matrix.of fun x i => if x ∈ A i then (1 : ℚ) else 0) *
      (Matrix.of fun i c => if i ∈ D c then (1 : ℚ) else 0) =
      (Matrix.of fun x c => if x ∈ S ∧ T x c = 1 then (1 : ℚ) else 0) := by
  ext x c
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have mem : x ∈ (D c).biUnion A ↔ x ∈ S ∧ T x c = 1 := by
    rw [cov, mem_filter]
  by_cases h : x ∈ S ∧ T x c = 1
  · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (mem.mpr h)
    rw [if_pos h, sum_eq_single_of_mem i (mem_univ i)]
    · simp [hi, hx]
    · intro j _ hji
      by_cases hj : j ∈ D c
      · have hn : x ∉ A j := fun h' => disjoint_left.mp (dis c hj hi hji) h' hx
        simp [hn]
      · simp [hj]
  · rw [if_neg h]
    apply sum_eq_zero
    intro j _
    by_cases hj : j ∈ D c
    · have hn : x ∉ A j := fun h' => h (mem.mp (mem_biUnion.mpr ⟨j, hj, h'⟩))
      simp [hn]
    · simp [hj]

/-- 행을 지워도 원래의 열 관계는 남는다. -/
lemma mask_relation {X Y Z : Type} [DecidableEq X] [Fintype Y]
    (T : Matrix X Y ℕ) (S : Finset X) (P : Matrix Y Z ℚ)
    (h : (Matrix.of fun x c => if T x c = 1 then (1 : ℚ) else 0) * P = 0) :
    (Matrix.of fun x c => if x ∈ S ∧ T x c = 1 then (1 : ℚ) else 0) * P = 0 := by
  ext x z
  by_cases hx : x ∈ S
  · simpa [Matrix.mul_apply, hx] using congrArg (fun N => N x z) h
  · simp [Matrix.mul_apply, hx]

/-- d개의 독립인 상이 있으면 블록 행렬의 랭크가 그만큼 감소한다. -/
lemma rank_deficit {X Y : Type} [Finite X] [Fintype Y] {r d : ℕ}
    (B : Matrix X (Fin r) ℚ) (U : Matrix (Fin r) Y ℚ) (P : Matrix Y (Fin d) ℚ)
    (h : (B * U) * P = 0) (hi : (U * P).rank = d) :
    B.rank + d ≤ r := by
  rw [Matrix.mul_assoc] at h
  simpa only [hi, Fintype.card_fin] using Matrix.rank_add_rank_le_card_of_mul_eq_zero h

/-- 어느 부분 목록을 선택해도 원본 열과 선택 블록을 합친 랭크는
전체 블록 행렬의 랭크를 넘지 않는다. 반복 선택이나 빈 목록도 허용한다. -/
lemma partial_rank {X Y : Type} [Fintype Y] {r k : ℕ}
    (B : Matrix X (Fin r) ℚ) (U : Matrix (Fin r) Y ℚ) (j : Fin k → Fin r) :
    (Matrix.fromCols (B * U) (B.submatrix id j)).rank ≤ B.rank := by
  let J := (1 : Matrix (Fin r) (Fin r) ℚ).submatrix (Equiv.refl (Fin r)) j
  have hj : B * J = B.submatrix id j :=
    Matrix.mul_submatrix_one (Equiv.refl (Fin r)) j B
  have h := Matrix.rank_mul_le_left B (Matrix.fromCols U J)
  rw [Matrix.mul_fromCols, hj] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_watson_binary_rank_kronecker_cube_R1.H2 := by
  intro relations small large S r A hs fit hall
  by_contra! hfail
  choose D size dis cov using hfail
  obtain ⟨P, hp, hi⟩ := relations S r A hs fit hall D dis cov
  let T := Matrix.kronecker (Matrix.kronecker M M) M
  let B := Matrix.of fun x i => if x ∈ A i then (1 : ℚ) else 0
  let U := Matrix.of fun i c => if i ∈ D c then (1 : ℚ) else 0
  have fact := cover_factor T S A D dis cov
  have hz : (B * U) * P = 0 := by
    unfold B U
    rw [fact]
    exact mask_relation T S P hp
  have hbound : B.rank + 8 ≤ S.card := by
    have h := rank_deficit B U P hz hi
    omega
  by_cases hsmall : S.card ≤ 27
  · obtain ⟨c, hc⟩ := small S r A hs fit hall hsmall hbound
    exact hc ⟨D c, size c, dis c, cov c⟩
  · have hbig : 28 ≤ S.card := by omega
    have test : ∀ (k : ℕ) (j : Fin k → Fin r),
        (Matrix.fromCols (B * U) (B.submatrix id j)).rank + 8 ≤ S.card := by
      intro k j
      exact le_trans (Nat.add_le_add_right (partial_rank B U j) 8) hbound
    change B * U = _ at fact
    rw [fact] at test
    obtain ⟨c, hc⟩ := large S r A hs fit hall hbig test
    exact hc ⟨D c, size c, dis c, cov c⟩

end OMA.R_watson_binary_rank_kronecker_cube_R1_H2_R2
