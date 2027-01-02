import OMAStatements.S_mo_106899_c2

open OMA.S_mo_106899_c2

noncomputable section

namespace CarnotCost

variable {m : ℕ} {d : Fin m → ℕ} (c : Tensor d)

private theorem lower {k : Idx d} {p : Idx d × Idx d} (hp : p ∈ support c k) :
    wt p.1 < wt k ∧ wt p.2 < wt k := by
  have eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  unfold wt at *
  omega

/- 分层三角性。计算第 k 个坐标的非线性部分只读更低层。 -/
private def tailTerm (x : Vec d) (k : Idx d) : ℝ :=
  br c x (stage c x 0 (m - 1)) k

private theorem tail_congr (x y : Vec d) (k : Idx d)
    (h : ∀ i, wt i < wt k → x i = y i) : tailTerm c x k = tailTerm c y k := by
  have hs : ∀ n i, wt i < wt k → stage c x 0 n i = stage c y 0 n i := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro i hi
      have hb : br c x (stage c x 0 n) i = br c y (stage c y 0 n) i := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨ha, hb⟩ := lower c hp
        rw [h _ (ha.trans hi), ih _ (hb.trans hi)]
      simp only [stage, h i hi, hb]
  unfold tailTerm br
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨ha, hb⟩ := lower c hp
  rw [h _ ha, hs _ _ hb]

private theorem orbit_eq (hm : 0 < m) (x : Vec d) (k : Idx d) :
    act c x 0 k = (wt k : ℝ) * x k + tailTerm c x k := by
  unfold act tailTerm
  have e : stage c x 0 m = stage c x 0 (m - 1 + 1) :=
    congrArg (stage c x 0) (by omega)
  rw [e, stage]
  simp [show m - (m - 1) = 1 by omega]

private theorem solve_coord (hm : 0 < m) (x w : Vec d) (k : Idx d) :
    act c x 0 k = w k ↔ x k = (wt k : ℝ)⁻¹ * (w k - tailTerm c x k) := by
  have hn : (wt k : ℝ) ≠ 0 := by unfold wt; positivity
  rw [orbit_eq c hm, ← eq_sub_iff_add_eq]
  constructor
  · intro h
    rw [← h, inv_mul_cancel_left₀ hn]
  · intro h
    rw [h, mul_inv_cancel_left₀ hn]

private theorem orbit_bij (hm : 0 < m) : Function.Bijective (fun x => act c x 0) := by
  constructor
  · intro x y he
    have aux (n : ℕ) : ∀ k, wt k ≤ n → x k = y k := by
      induction n with
      | zero => intro k hk; unfold wt at hk; omega
      | succ n ih =>
        intro k hk
        have ht := tail_congr c x y k (fun i hi => ih i (by omega))
        have hx := (solve_coord c hm x (act c y 0) k).mp (congrFun he k)
        rw [ht] at hx
        exact hx.trans ((solve_coord c hm y (act c y 0) k).mp rfl).symm
    exact funext fun k => aux (wt k) k le_rfl
  · intro w
    have aux (n : ℕ) : ∃ x, ∀ k, wt k ≤ n → act c x 0 k = w k := by
      induction n with
      | zero => exact ⟨0, fun k hk => by unfold wt at hk; omega⟩
      | succ n ih =>
        obtain ⟨x, hx⟩ := ih
        let y : Vec d := fun i => if wt i ≤ n then x i else
          (wt i : ℝ)⁻¹ * (w i - tailTerm c x i)
        refine ⟨y, ?_⟩
        intro k hk
        have ht := tail_congr c y x k (fun i hi => if_pos (by omega))
        rw [solve_coord c hm, ht]
        by_cases h : wt k ≤ n
        · simp only [y, if_pos h]
          exact (solve_coord c hm x w k).mp (hx k h)
        · exact if_neg h
    obtain ⟨x, hx⟩ := aux m
    exact ⟨x, funext fun k => hx k (by unfold wt; exact k.1.isLt)⟩

variable {P : Type} {S T : Set (P → ℝ)} {a : ℕ}

private theorem keeps (h : Run S a T) : S ⊆ T := by
  induction h with
  | idle => exact Set.Subset.rfl
  | add | sub | mul => exact Set.subset_insert _ _
  | seq _ _ _ ih jh => exact ih.trans jh

/-- 按权重从低到高串接程序，同一层的坐标彼此独立。 -/
private theorem sweep {I : Type} (s : Finset I) (rank price : I → ℕ)
    (ready : I → Set (P → ℝ) → Prop)
    (persist : ∀ i A B, A ⊆ B → ready i A → ready i B)
    (step : ∀ i ∈ s, ∀ A, S ⊆ A →
      (∀ j ∈ s, rank j < rank i → ready j A) →
      ∃ B, Run A (price i) B ∧ ready i B) :
    ∃ B, Run S (∑ i ∈ s, price i) B ∧ ∀ i ∈ s, ready i B := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s rank hs
      have smaller := ih (s.erase i) (Finset.erase_ssubset hi)
      obtain ⟨A, hA, rA⟩ := smaller (by
        intro j hj C hC rC
        apply step j (Finset.mem_of_mem_erase hj) C hC
        intro k hk hkj
        apply rC k _ hkj
        refine Finset.mem_erase.mpr ⟨?_, hk⟩
        rintro rfl
        exact (hmax j (Finset.mem_of_mem_erase hj)).not_gt hkj)
      obtain ⟨B, hB, rB⟩ := step i hi A (keeps hA) (by
        intro j hj hji
        exact rA j (Finset.mem_erase.mpr ⟨by rintro rfl; omega, hj⟩))
      refine ⟨B, .seq hA hB (le_of_eq (Finset.sum_erase_add _ _ hi)), ?_⟩
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ rB
      · exact persist j A B (keeps hB) (rA j (Finset.mem_erase.mpr ⟨he, hj⟩))
    · exact ⟨S, .idle, fun i hi => (hs ⟨i, hi⟩).elim⟩


private def Consts (A : Set (P → ℝ)) : Prop := ∀ r : ℝ, (fun _ => r) ∈ A

private theorem mulGate {f g : P → ℝ} (hf : f ∈ S) (hg : g ∈ S) :
    ∃ T, Run S 1 T ∧ (fun p => f p * g p) ∈ T :=
  ⟨_, .mul hf hg, Set.mem_insert _ _⟩

private theorem addGate {f g : P → ℝ} (hf : f ∈ S) (hg : g ∈ S) :
    ∃ T, Run S 1 T ∧ (fun p => f p + g p) ∈ T :=
  ⟨_, .add hf hg, Set.mem_insert _ _⟩

private theorem subGate {f g : P → ℝ} (hf : f ∈ S) (hg : g ∈ S) :
    ∃ T, Run S 1 T ∧ (fun p => f p - g p) ∈ T :=
  ⟨_, .sub hf hg, Set.mem_insert _ _⟩

private def price (k : Idx d) : ℕ := 3 * (support c k).card + 4

/- 一个非零结构常数对应两次乘法和一次累加。 -/
private theorem bracket_cost (hc : Consts S) (x y : P → Vec d) (k : Idx d)
    (hx : ∀ i, wt i < wt k → (fun p => x p i) ∈ S)
    (hy : ∀ i, wt i < wt k → (fun p => y p i) ∈ S) :
    ∃ T, Run S (3 * (support c k).card) T ∧ (fun p => br c (x p) (y p) k) ∈ T := by
  classical
  have aux (s : Finset (Idx d × Idx d)) (hs : s ⊆ support c k) :
      ∃ T, Run S (3 * s.card) T ∧
        (fun p => ∑ q ∈ s, c k q.1 q.2 * x p q.1 * y p q.2) ∈ T := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S, .idle, by simpa using hc 0⟩
    | @insert q s hq ih =>
      obtain ⟨A, ha, hsum⟩ := ih (Finset.subset_insert _ _ |>.trans hs)
      obtain ⟨hi, hj⟩ := lower c (hs (Finset.mem_insert_self q s))
      obtain ⟨B, hb, h1⟩ := mulGate (keeps ha (hc (c k q.1 q.2))) (keeps ha (hx _ hi))
      obtain ⟨C, hC, h2⟩ := mulGate h1 (keeps hb (keeps ha (hy _ hj)))
      obtain ⟨D, hd, h3⟩ := addGate h2 (keeps hC (keeps hb hsum))
      refine ⟨D, .seq ha (.seq hb (.seq hC hd (le_refl 2)) (le_refl 3)) ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hq]; omega
      · simp only [Finset.sum_insert hq]
        exact h3
  exact aux _ (Finset.Subset.refl _)

private def table (x v : P → Vec d) (k : Idx d) (A : Set (P → ℝ)) : Prop :=
  (fun p => x p k) ∈ A ∧ ∀ n ≤ m, (fun p => stage c (x p) (v p) n k) ∈ A

private theorem table_mono (x v : P → Vec d) (k : Idx d) (A B : Set (P → ℝ))
    (h : A ⊆ B) (ha : table c x v k A) : table c x v k B :=
  ⟨h ha.1, fun n hn => h (ha.2 n hn)⟩

/- 固定一个坐标。低层各阶段都已存好，每一阶段再算一次括号和四个标量门。 -/
private theorem stages_cost (hc : Consts S) (x v : P → Vec d) (k : Idx d)
    (hx : (fun p => x p k) ∈ S) (hv : (fun p => v p k) ∈ S)
    (prev : ∀ i, wt i < wt k → table c x v i S) :
    ∃ T, Run S (m * price c k) T ∧ table c x v k T := by
  have aux (n : ℕ) (hn : n ≤ m) :
      ∃ T, Run S (n * price c k) T ∧
        ∀ j ≤ n, (fun p => stage c (x p) (v p) j k) ∈ T := by
    induction n with
    | zero =>
      refine ⟨S, .idle, ?_⟩
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hv
    | succ n ih =>
      obtain ⟨A, ha, old⟩ := ih (by omega)
      obtain ⟨B, hb, hb'⟩ := bracket_cost c (fun r => keeps ha (hc r)) x
        (fun p => stage c (x p) (v p) n) k
        (fun i hi => keeps ha (prev i hi).1)
        (fun i hi => keeps ha ((prev i hi).2 n (by omega)))
      have sab := (keeps ha).trans (keeps hb)
      obtain ⟨C, hC, h1⟩ := mulGate (sab (hc (wt k))) (sab hx)
      obtain ⟨D, hd, h2⟩ := addGate h1 (keeps hC hb')
      have sad := (sab.trans (keeps hC)).trans (keeps hd)
      obtain ⟨E, he, h3⟩ := mulGate (sad (hc (((m - n : ℕ) : ℝ)⁻¹))) h2
      obtain ⟨F, hf, h4⟩ := addGate (keeps he (sad hv)) h3
      have hbf : Run B 4 F := .seq hC (.seq hd (.seq he hf le_rfl) le_rfl) le_rfl
      have haf : Run A (price c k) F := .seq hb hbf le_rfl
      refine ⟨F, .seq ha haf (le_of_eq (Nat.succ_mul _ _).symm), ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact h4
      · exact keeps haf (old j (by omega))
  obtain ⟨T, ht, h⟩ := aux m le_rfl
  exact ⟨T, ht, keeps ht hx, h⟩


private def total : ℕ := ∑ k, price c k

private theorem forward (hc : Consts S) (x v : P → Vec d)
    (hx : ∀ i, (fun p => x p i) ∈ S) (hv : ∀ i, (fun p => v p i) ∈ S) :
    ∃ T, Run S (m * total c) T ∧ ∀ k, (fun p => act c (x p) (v p) k) ∈ T := by
  obtain ⟨T, ht, h⟩ := sweep (S := S) Finset.univ wt (fun k => m * price c k)
    (table c x v) (table_mono c x v) (by
      intro i _ A hA prev
      exact stages_cost c (fun r => hA (hc r)) x v i (hA (hx i)) (hA (hv i))
        (fun j hj => prev j (Finset.mem_univ _) hj))
  rw [← Finset.mul_sum] at ht
  exact ⟨T, ht, fun k => (h k (Finset.mem_univ _)).2 m le_rfl⟩

/- 根据已知的原点像求回坐标。每层先求出新坐标，再保存它的所有阶段，
供更高层使用。逆向所用的额外两次运算是减法和乘以层数的倒数。 -/
private theorem backward (hm : 0 < m) (hc : Consts S) (z w : P → Vec d)
    (hw : ∀ i, (fun p => w p i) ∈ S) (heq : ∀ p, act c (z p) 0 = w p) :
    ∃ T, Run S ((m + 1) * total c) T ∧ ∀ k, (fun p => z p k) ∈ T := by
  let v : P → Vec d := fun _ => 0
  obtain ⟨T, ht, h⟩ := sweep (S := S) Finset.univ wt (fun k => (m + 1) * price c k)
    (table c z v) (table_mono c z v) (by
      intro k _ A hA prev
      have hp : ∀ j, wt j < wt k → table c z v j A :=
        fun j hj => prev j (Finset.mem_univ _) hj
      obtain ⟨B, hb, ht⟩ := bracket_cost c (fun r => hA (hc r)) z
        (fun p => stage c (z p) 0 (m - 1)) k (fun j hj => (hp j hj).1)
        (fun j hj => (hp j hj).2 _ (Nat.sub_le _ _))
      obtain ⟨C, hC, h1⟩ := subGate (keeps hb (hA (hw k))) ht
      obtain ⟨D, hd, h2⟩ := mulGate (keeps hC (keeps hb (hA (hc (wt k : ℝ)⁻¹)))) h1
      have had : Run A (price c k) D := .seq hb (.seq hC hd (le_refl 2))
        (by unfold price; omega)
      have hz : (fun p => z p k) ∈ D := by
        have eq : (fun p => z p k) =
            fun p => (wt k : ℝ)⁻¹ * (w p k - tailTerm c (z p) k) :=
          funext fun p => (solve_coord c hm (z p) (w p) k).mp (congrFun (heq p) k)
        rw [eq]
        exact h2
      obtain ⟨E, he, he'⟩ := stages_cost c (fun r => keeps had (hA (hc r))) z v k
        hz (keeps had (hA (hc 0)))
        (fun j hj => table_mono c z v j A D (keeps had) (hp j hj))
      exact ⟨E, .seq had he (by rw [Nat.succ_mul, Nat.add_comm]), he'⟩)
  rw [← Finset.mul_sum] at ht
  exact ⟨T, ht, fun k => (h k (Finset.mem_univ _)).1⟩

private theorem product_cost (hm : 0 < m) (F : Inputs d → Vec d)
    (hF : ∀ p, act c (F p) 0 = act c p.1 (act c p.2 0)) :
    Computes F (cost (support c)) := by
  have hc : Consts (initial d) := fun r => Or.inl ⟨r, rfl⟩
  obtain ⟨A, ha, hy⟩ := forward c hc Prod.snd (fun _ => 0)
    (fun i => Or.inr (Or.inr ⟨i, rfl⟩)) (fun _ => hc 0)
  obtain ⟨B, hb, hx⟩ := forward c (fun r => keeps ha (hc r)) Prod.fst
    (fun p => act c p.2 0) (fun i => keeps ha (Or.inr (Or.inl ⟨i, rfl⟩))) hy
  obtain ⟨C, hC, hz⟩ := backward c hm (fun r => keeps hb (keeps ha (hc r))) F
    (fun p => act c p.1 (act c p.2 0)) hx hF
  refine ⟨C, .seq (.seq ha hb le_rfl) hC ?_, hz⟩
  change _ ≤ (3 * m + 1) * total c
  exact le_of_eq (by ring)

private theorem dimension_bound : cost (support c) ≤ cost (slots (d := d)) := by
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro k _
  have h : (support c k).card ≤ (slots k).card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

/- 从单位元处的微分推出整个单参数子群的作用。 -/
private def velocity (x v : Vec d) : Vec d :=
  fun k => (wt k : ℝ) * x k + br c x v k

private theorem br_scale (x y : Vec d) (a : ℝ) (k : Idx d) :
    br c x (a • y) k = a * br c x y k := by
  unfold br
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem br_plus (x y z : Vec d) (k : Idx d) :
    br c x (y + z) k = br c x y k + br c x z k := by
  simp only [br, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem curve_step (x v : Vec d) (t : ℝ) (n : ℕ) :
    stage c (t • x) v (n + 1) =
      v + (((m - n : ℕ) : ℝ)⁻¹ * t) • velocity c x (stage c (t • x) v n) := by
  have h (y : Vec d) (k : Idx d) : br c (t • x) y k = t * br c x y k := by
    unfold br
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  ext k
  simp only [stage, Pi.add_apply, Pi.smul_apply, smul_eq_mul, velocity, h]
  ring

private theorem br_diff (x : Vec d) (y : ℝ → Vec d) (u : Vec d) (t : ℝ) (k : Idx d)
    (hy : ∀ i, wt i < wt k → HasDerivAt (fun s => y s i) (u i) t) :
    HasDerivAt (fun s => br c x (y s) k) (br c x u k) t := by
  unfold br
  apply HasDerivAt.fun_sum
  intro p hp
  exact (hy p.2 (lower c hp).2).const_mul (c k p.1 p.2 * x p.1)

/- 乘以剩余次数对应的 t 幂后，Horner 的分母恰好在求导时消掉。 -/
set_option maxHeartbeats 800000 in
private theorem weighted (x v : Vec d) (t : ℝ) (n r : ℕ) (hn : n + r = m)
    (k : Idx d) (hk : wt k ≤ n) :
    HasDerivAt (fun s : ℝ => s ^ r * stage c (s • x) v n k)
      ((r : ℝ) * t ^ (r - 1) * v k + t ^ r * velocity c x (stage c (t • x) v n) k) t := by
  induction n generalizing r k with
  | zero => unfold wt at hk; omega
  | succ n ih =>
    have hr : m - n = r + 1 := by omega
    let Y : ℝ → Vec d := fun s => stage c (s • x) v n
    let R : ℝ := ((r + 1 : ℕ) : ℝ)
    have hR : R ≠ 0 := by unfold R; positivity
    have hb := br_diff c x (fun s => s ^ (r + 1) • Y s)
      ((R * t ^ r) • v + t ^ (r + 1) • velocity c x (Y t)) t k (by
        intro i hi
        have hi' := ih (r + 1) (by omega) i (by omega)
        simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.add_sub_cancel, R, Y]
          using hi')
    have he : (fun s : ℝ => s ^ r * stage c (s • x) v (n + 1) k) =
        fun s : ℝ => s ^ r * v k + R⁻¹ *
          (s ^ (r + 1) * ((wt k : ℝ) * x k) + br c x (s ^ (r + 1) • Y s) k) := by
      funext s
      rw [curve_step, hr, br_scale]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, velocity, R, Y, pow_succ]
      ring
    rw [he]
    have hd := ((hasDerivAt_pow r t).mul_const (v k)).add
      ((((hasDerivAt_pow (r + 1) t).mul_const ((wt k : ℝ) * x k)).add hb).const_mul R⁻¹)
    convert hd using 1 <;> try rfl
    rw [curve_step, hr]
    simp only [velocity, br_plus, br_scale, Nat.add_sub_cancel, Y, R, pow_succ]
    unfold R at hR
    field_simp

private theorem act_diff (x v : Vec d) (t : ℝ) (k : Idx d) :
    HasDerivAt (fun s : ℝ => act c (s • x) v k) (velocity c x (act c (t • x) v) k) t := by
  simpa [act] using weighted c x v t m 0 rfl k k.1.isLt

variable {G : Type} [Group G] [MulAction G (Vec d)]

private theorem action_diff (e : Vec d ≃ G) (he : Chart c e) (x v : Vec d) (t : ℝ) (k : Idx d) :
    HasDerivAt (fun s : ℝ => (e (s • x) • v) k)
      (velocity c x (e (t • x) • v) k) t := by
  have h := he.2.2 x (e (t • x) • v) k
  have ht : t + -t = 0 := add_neg_cancel t
  rw [← ht] at h
  have hd := h.comp_add_const t (-t)
  simpa only [← mul_smul, ← he.2.1, neg_add_cancel_right, add_neg_cancel_right, velocity]
    using hd

private theorem act_eq (e : Vec d ≃ G) (he : Chart c e) (x v : Vec d) :
    act c x v = e x • v := by
  have aux (n : ℕ) : ∀ k, wt k ≤ n → ∀ t : ℝ,
      act c (t • x) v k = (e (t • x) • v) k := by
    induction n with
    | zero => intro k hk; unfold wt at hk; omega
    | succ n ih =>
      intro k hk
      let f : ℝ → ℝ := fun s => act c (s • x) v k - (e (s • x) • v) k
      have hd (t : ℝ) : HasDerivAt f 0 t := by
        have hv : velocity c x (act c (t • x) v) k = velocity c x (e (t • x) • v) k := by
          unfold velocity br
          congr 1
          apply Finset.sum_congr rfl
          intro p hp
          have hl := (lower c hp).2
          rw [ih _ (by omega) t]
        have h := (act_diff c x v t k).sub (action_diff c e he x v t k)
        rw [hv, sub_self] at h
        exact h
      intro t
      have hh := is_const_of_deriv_eq_zero (f := f) (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
      have h0 : act c ((0 : ℝ) • x) v = v := by
        unfold act
        cases m with
        | zero => rfl
        | succ m => rw [curve_step]; simp
      change f t = f 0 at hh
      unfold f at hh
      rw [h0, zero_smul, he.1, one_smul, sub_self] at hh
      exact sub_eq_zero.mp hh
  ext k
  simpa only [one_smul] using aux (wt k) k le_rfl 1

private theorem compose_origin (e : Vec d ≃ G) (he : Chart c e) (x y : Vec d) :
    act c (e.symm (e x * e y)) 0 = act c x (act c y 0) := by
  rw [act_eq c e he, act_eq c e he, act_eq c e he, e.apply_symm_apply, mul_smul]


end CarnotCost

open CarnotCost

theorem OMA.solution : type_of% @OMA.S_mo_106899_c2.main := by
  intro m d c hc
  let E : Vec d ≃ Vec d := Equiv.ofBijective _ (orbit_bij c hc.1)
  let F : Inputs d → Vec d := fun p => E.symm (act c p.1 (act c p.2 0))
  have hF (p : Inputs d) : act c (F p) 0 = act c p.1 (act c p.2 0) :=
    E.apply_symm_apply _
  refine ⟨F, product_cost c hc.1 F hF, dimension_bound c, ?_, ?_⟩
  · intro x y z
    exact ⟨fun h => h ▸ hF (x, y), fun h => E.injective ((hF (x, y)).trans h.symm)⟩
  · intro G inst action e he x y
    have h : F (x, y) = e.symm (e x * e y) :=
      E.injective ((hF (x, y)).trans (compose_origin c e he x y).symm)
    rw [h, e.apply_symm_apply]
