import OMAStatements.S_mo_360638_c2
open Filter Topology OMA.S_mo_360638_c2
open scoped RealInnerProductSpace

namespace Projected
variable {d : ℕ} (A : Space d →ₗ[ℝ] Space d) (n : Space d)

lemma proj (hn : ‖n‖ = 1) (u : Space d) :
    ⟪n, step A n u⟫ ≤ 0 ∧
    max 0 ⟪n, A u⟫ * ⟪n, step A n u⟫ = 0 := by
  have h : ⟪n, step A n u⟫ = ⟪n, A u⟫ - max 0 ⟪n, A u⟫ := by
    simp [step, inner_sub_right, real_inner_smul_right, hn]
  rw [h]
  rcases le_total 0 ⟪n, A u⟫ with h' | h'
  · simp [max_eq_right h']
  · simp [h']

lemma split_inner (u v : Space d) :
    ⟪A u, v⟫ = ⟪step A n u, v⟫ + max 0 ⟪n, A u⟫ * ⟪n, v⟫ := by
  simp [step, inner_sub_left, real_inner_smul_left]

lemma eq_sq (hn : ‖n‖ = 1) (u : Space d) :
    ⟪A u, step A n u⟫ = ‖step A n u‖ ^ 2 := by
  rw [split_inner A n u, (proj A n hn u).2, add_zero, real_inner_self_eq_norm_sq]

lemma bounds (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (pos : ∀ u, u ≠ 0 → 0 < ⟪u, A u⟫)
    (hn : ‖n‖ = 1) (u v : Space d) (hu : ⟪n,u⟫ ≤ 0) (hv : v = step A n u) :
    ‖v‖^2 - ⟪v,A v⟫ ≤ ‖u‖^2 - ⟪u,A u⟫ ∧
    (⟪v,A v⟫ ≤ ‖v‖^2 → ‖u-v‖^2 + ‖v‖^2 ≤ ‖u‖^2) := by
  have h : 0 ≤ ⟪u-v, A (u-v)⟫ := by
    by_cases e : u-v = 0
    · simp [e]
    · exact (pos _ e).le
  have he : ⟪A u,v⟫ = ‖v‖^2 := hv.symm ▸ eq_sq A n hn u
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← sym u v, real_inner_comm (A u) v, he] at h
  have hi : ⟪u,A u⟫ ≤ ⟪u,v⟫ := by
    rw [real_inner_comm (A u), split_inner A n u, ← hv, real_inner_comm u v]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hu)
  have hd := norm_sub_sq_real u v
  constructor
  · linarith only [hd, sq_nonneg ‖u-v‖, hi, h]
  · intro hs
    linarith only [hd, hi, h, hs]

lemma pairing (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (noOne : ∀ u, A u = u → u = 0)
    (hn : ‖n‖ = 1) (p u : Space d) (hp : step A n p = p) (hu : ⟪n,u⟫ ≤ 0) :
    ⟪p,step A n u⟫ ≤ ⟪p,u⟫ := by
  have h := proj A n hn p
  rw [hp] at h
  have e := split_inner A n p u
  rw [hp, sym, real_inner_comm (A u) p, split_inner A n u, real_inner_comm p] at e
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h.2 with hz | hz
  · have ep : p = 0 := noOne p (by simpa [step, hz] using hp)
    simp [ep]
  · rw [hz, mul_zero, add_zero] at e
    exact e.le.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hu))

lemma lower {f : ℕ → ℝ} (hm : Antitone f) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {a : ℝ} (ht : Tendsto (f ∘ φ) atTop (𝓝 a)) (k : ℕ) : a ≤ f k := by
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop k] with j hj
  exact hm (hj.trans (hφ.id_le j))

lemma criterion (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (pos : ∀ u, u ≠ 0 → 0 < ⟪u, A u⟫)
    (noOne : ∀ u, A u = u → u = 0)
    (hn : ‖n‖ = 1) (y : ℕ → Space d)
    (hy : ∀ k, ⟪n,y k⟫ ≤ 0) (recY : ∀ k, y (k+1) = step A n (y k)) :
    (∃ p, step A n p = p ∧ Tendsto y atTop (𝓝 p)) ↔
    ∀ k, ⟪y k,A (y k)⟫ ≤ ‖y k‖^2 := by
  have b := fun k => bounds A n sym pos hn _ _ (hy k) (recY k)
  have ca := A.continuous_of_finiteDimensional
  constructor
  · rintro ⟨p,hp,ht⟩ k
    have hm : Antitone (fun i => ‖y i‖^2 - ⟪y i,A (y i)⟫) :=
      antitone_nat_of_succ_le (fun i => (b i).1)
    have he := eq_sq A n hn p
    rw [hp, sym] at he
    have hl := (ht.norm.pow 2).sub (ht.inner ((ca.tendsto p).comp ht))
    rw [he, sub_self] at hl
    exact sub_nonneg.mp (lower hm strictMono_id hl k)
  · intro safe
    have drop := fun i => (b i).2 (safe (i+1))
    have hm : Antitone (fun i => ‖y i‖^2) := by
      apply antitone_nat_of_succ_le
      intro i
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (drop i)
    have hb : ∀ i, y i ∈ Metric.closedBall (0 : Space d) ‖y 0‖ := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_sq_le_sq (hm (Nat.zero_le i)) (norm_nonneg _)
    obtain ⟨p,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
    have hl : Tendsto (fun i => ‖y i‖^2) atTop (𝓝 (‖p‖^2)) := by
      have h := tendsto_atTop_ciInf hm ⟨0, by
        rintro _ ⟨i,rfl⟩
        exact sq_nonneg _⟩
      rwa [tendsto_nhds_unique (h.comp hφ.tendsto_atTop) (ht.norm.pow 2)] at h
    have cs : Continuous (step A n) := by
      unfold step
      fun_prop
    have hs : Tendsto (fun i => y (φ i + 1)) atTop (𝓝 (step A n p)) := by
      simp only [recY]
      exact (cs.tendsto p).comp ht
    have he : ‖step A n p‖^2 = ‖p‖^2 :=
      tendsto_nhds_unique (hs.norm.pow 2)
        (((tendsto_add_atTop_iff_nat 1).2 hl).comp hφ.tendsto_atTop)
    have hp : step A n p = p := by
      have he' := le_of_tendsto_of_tendsto
        (((ht.sub hs).norm.pow 2).add (hs.norm.pow 2)) (ht.norm.pow 2)
        (Eventually.of_forall (fun i => drop (φ i)))
      rw [he] at he'
      exact (sub_eq_zero.mp (norm_eq_zero.mp (by
        nlinarith only [he'] : ‖p - step A n p‖ = 0))).symm
    refine ⟨p,hp,?_⟩
    have hi : Antitone (fun i => ⟪p,y i⟫) := by
      apply antitone_nat_of_succ_le
      intro i
      simp only [recY]
      exact pairing A n sym noOne hn p _ hp (hy i)
    have hp' : Tendsto (fun i => ⟪p,y (φ i)⟫) atTop (𝓝 ⟪p,p⟫) :=
      tendsto_const_nhds.inner ht
    rw [real_inner_self_eq_norm_sq] at hp'
    have hd : Tendsto (fun i => ‖y i - p‖^2) atTop (𝓝 0) := by
      have hu := hl.sub (tendsto_const_nhds (x := ‖p‖^2))
      rw [sub_self] at hu
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun i => sq_nonneg _) ?_
      intro i
      change ‖y i - p‖^2 ≤ ‖y i‖^2 - ‖p‖^2
      rw [norm_sub_sq_real, real_inner_comm p]
      have hi' : ‖p‖^2 ≤ ⟪p,y i⟫ := lower hi hφ hp' i
      linarith only [hi']
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hd.sqrt

end Projected

theorem OMA.solution : type_of% @OMA.S_mo_360638_c2.main := by
  intro d A n x sym pos noOne hn hx
  dsimp only
  have hc : (∃ p, step A n p = p ∧ Tendsto x atTop (𝓝 p)) ↔
      ∀ k : ℕ, 1 ≤ k → ⟪x k,A (x k)⟫ ≤ ‖x k‖^2 := by
    have h := Projected.criterion A n sym pos noOne hn (fun k => x (k+1))
      (fun k => by rw [hx k]; exact (Projected.proj A n hn _).1)
      (fun k => hx (k+1))
    simp only [tendsto_add_atTop_iff_nat] at h
    rw [h]
    constructor
    · rintro hs (_ | k) hk
      · omega
      · exact hs k
    · exact fun hs k => hs _ (Nat.succ_pos k)
  refine ⟨hc, ?_⟩
  constructor
  · intro ht
    refine ⟨hc.mp ⟨0, by simp [step], ht⟩, ?_⟩
    intro p _ hne
    have hl : Tendsto (fun k => ⟪p,x (k+1)⟫) atTop (𝓝 ⟪p,(0 : Space d)⟫) :=
      tendsto_const_nhds.inner ((tendsto_add_atTop_iff_nat 1).2 ht)
    rw [inner_zero_right] at hl
    exact (hl.eventually (gt_mem_nhds (pow_pos (norm_pos_iff.mpr hne) 2))).exists
  · rintro ⟨hs,test⟩
    obtain ⟨p,hp,ht⟩ := hc.mpr hs
    suffices p = 0 by rwa [← this]
    by_contra hne
    obtain ⟨k,hk⟩ := test p hp hne
    have hm : Antitone (fun i => ⟪p,x (i+1)⟫) := by
      apply antitone_nat_of_succ_le
      intro i
      rw [hx (i+1)]
      apply Projected.pairing A n sym noOne hn p _ hp
      rw [hx i]
      exact (Projected.proj A n hn _).1
    have hl : Tendsto (fun i => ⟪p,x (i+1)⟫) atTop (𝓝 ⟪p,p⟫) :=
      tendsto_const_nhds.inner ((tendsto_add_atTop_iff_nat 1).2 ht)
    rw [real_inner_self_eq_norm_sq] at hl
    exact hk.not_ge (Projected.lower hm strictMono_id hl k)
