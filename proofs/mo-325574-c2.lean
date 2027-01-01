import OMAStatements.S_mo_325574_c2

open Filter OMA.S_mo_325574_c2
open scoped Topology

private theorem diagonal {A : Type} [Nonempty A] (P : ℕ → A → Prop)
    (h : ∀ x : ℕ → A, ∀ᶠ n in atTop, P n (x n)) :
    ∀ᶠ n in atTop, ∀ a, P n a := by
  classical
  have witness (n : ℕ) : ∃ a, P n a → ∀ b, P n b := by
    by_cases hp : ∀ b, P n b
    · exact ⟨Classical.arbitrary A, fun _ => hp⟩
    · obtain ⟨a, ha⟩ := not_forall.mp hp
      exact ⟨a, fun pa => (ha pa).elim⟩
  choose x hx using witness
  exact (h x).mono hx

theorem OMA.solution : type_of% @OMA.S_mo_325574_c2.main := by
  intro Γ G _ _ _ left right
  let N : Subgroup (∀ n, G n) := {
    carrier := {u | Tendsto (fun n => dist (u n) 1) atTop (𝓝 0)}
    one_mem' := by simp
    mul_mem' := by
      intro u v hu hv
      change Tendsto (fun n => dist (u n) 1) atTop (𝓝 0) at hu
      change Tendsto (fun n => dist (v n) 1) atTop (𝓝 0) at hv
      change Tendsto (fun n => dist (u n * v n) 1) atTop (𝓝 0)
      have hs := hu.add hv
      rw [zero_add] at hs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
        (fun n => dist_nonneg) ?_
      intro n
      change dist (u n * v n) 1 ≤ dist (u n) 1 + dist (v n) 1
      have ht := dist_triangle (u n * v n) (v n) 1
      have he := right n (v n) (u n) 1
      rw [one_mul] at he
      rwa [he] at ht
    inv_mem' := by
      intro u hu
      change Tendsto (fun n => dist (u n)⁻¹ 1) atTop (𝓝 0)
      have he (n : ℕ) : dist (u n)⁻¹ 1 = dist (u n) 1 := by
        rw [← left n (u n), mul_inv_cancel, mul_one, dist_comm]
      simp only [he]
      exact hu }
  have hn : N.Normal := by
    constructor
    intro u hu v
    change Tendsto (fun n => dist (v n * u n * (v n)⁻¹) 1) atTop (𝓝 0)
    have he (n : ℕ) : dist (v n * u n * (v n)⁻¹) 1 = dist (u n) 1 := by
      rw [← right n (v n), inv_mul_cancel_right, one_mul]
      simpa using left n (v n) (u n) 1
    simp only [he]
    exact hu
  refine ⟨N, hn, fun _ => Iff.rfl, ?_⟩
  let q := QuotientGroup.mk' N
  have eq_iff (u v : ∀ n, G n) : q u = q v ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, dist (u n) (v n) < ε := by
    refine (QuotientGroup.eq (s := N) (a := u) (b := v)).trans ?_
    change Tendsto (fun n => dist ((u n)⁻¹ * v n) 1) atTop (𝓝 0) ↔ _
    have he (n : ℕ) : dist ((u n)⁻¹ * v n) 1 = dist (u n) (v n) := by
      rw [← left n (u n), mul_inv_cancel_left, mul_one, dist_comm]
    simp only [he, Metric.tendsto_nhds, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  constructor
  · rintro stable F ⟨f, hf⟩
    have almost : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y,
        dist (f n (x * y)) (f n x * f n y) < ε := by
      intro ε hε
      have hd := diagonal (fun n (p : Γ × Γ) =>
        dist (f n (p.1 * p.2)) (f n p.1 * f n p.2) < ε)
      suffices h : ∀ᶠ n in atTop, ∀ p : Γ × Γ,
          dist (f n (p.1 * p.2)) (f n p.1 * f n p.2) < ε from
        h.mono fun _ hh a b => hh (a,b)
      apply hd
      intro p
      have hm := F.map_mul (fun n => (p n).1) (fun n => (p n).2)
      rw [hf, hf, hf, ← map_mul] at hm
      exact (eq_iff _ _).mp hm ε hε
    obtain ⟨g, hg⟩ := stable f almost
    let L : (ℕ → Γ) →* (∀ n, G n) :=
      MonoidHom.mk' (fun x n => g n (x n)) (by
        intro x y
        funext n
        exact map_mul (g n) (x n) (y n))
    refine ⟨L, fun n x y h => congrArg (g n) h, ?_⟩
    apply MonoidHom.ext
    intro x
    rw [hf]
    exact (eq_iff (L x) _).mpr fun ε hε => (hg ε hε).mono fun n h => h (x n)
  · intro lift f hf
    let D : (ℕ → Γ) → (∀ n, G n) := fun x n => f n (x n)
    have hm (x y : ℕ → Γ) : q (D (x * y)) = q (D x) * q (D y) := by
      rw [← map_mul]
      exact (eq_iff _ _).mpr fun ε hε => (hf ε hε).mono fun n h => h (x n) (y n)
    let F := MonoidHom.mk' (fun x => q (D x)) hm
    obtain ⟨L, localL, comm⟩ := lift F ⟨f, fun _ => rfl⟩
    let g (n : ℕ) : Γ →* G n := MonoidHom.mk' (fun a => L (fun _ => a) n)
      (fun a b => congrFun (L.map_mul (fun _ => a) (fun _ => b)) n)
    refine ⟨g, ?_⟩
    intro ε hε
    apply diagonal (fun n a => dist (g n a) (f n a) < ε)
    intro x
    have he : q (L x) = q (D x) := DFunLike.congr_fun comm x
    filter_upwards [(eq_iff _ _).mp he ε hε] with n h
    change dist (L (fun _ => x n) n) (f n (x n)) < ε
    rw [localL n (fun _ => x n) x rfl]
    exact h
