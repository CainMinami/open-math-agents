import OMAStatements.S_mo_53739_c2

private theorem initialVelocity {a b : ℝ} (hab : a < b) (u w : ℝ → ℝ)
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (w x) x)
    (hw : ∀ x ∈ Set.Icc a b, HasDerivAt w 0 x) :
    w a = (u b - u a) / (b - a) := by
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope u w hab
    (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
    (fun x hx => hu x (Set.Ioo_subset_Icc_self hx))
  have sub : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hc.2.le
  obtain ⟨_, _, hz⟩ := exists_hasDerivAt_eq_slope w (fun _ => 0) hc.1
    (fun x hx => (hw x (sub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hw x (sub (Set.Ioo_subset_Icc_self hx)))
  have eq := (eq_div_iff (sub_pos.mpr hc.1).ne').mp hz
  rw [zero_mul] at eq
  exact (sub_eq_zero.mp eq.symm).symm.trans hs

theorem OMA.solution : type_of% @OMA.S_mo_53739_c2.main := by
  intro F φ p r g d h a b A B hab inj hφ hp hn hg hd hF y v q hy hv u w m ode bvp
  have hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (w x) x := by
    intro x hx
    exact ((hφ (y x)).comp x (hy x hx)).sub (hg x hx)
  have transform : ode ↔ ∀ x ∈ Set.Icc a b, HasDerivAt w 0 x := by
    unfold ode
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    have hw : HasDerivAt w (p (y x) * q x + r (y x) * v x ^ 2 - h x) x := by
      rw [show p (y x) * q x + r (y x) * v x ^ 2 =
          r (y x) * v x * v x + p (y x) * q x by ring]
      exact (((hp (y x)).comp x (hy x hx)).mul (hv x hx)).sub (hd x hx)
    rw [hF x hx, ← sub_eq_zero]
    exact ⟨fun e => e ▸ hw, fun H => hw.unique H⟩
  have start : u a = φ A - g a ↔ y a = A :=
    ⟨fun e => inj (sub_left_inj.mp e), fun e => by unfold u; rw [e]⟩
  have finish (H : ode) (ha : y a = A) : w a = m ↔ y b = B := by
    rw [initialVelocity hab u w hu (transform.mp H), start.mpr ha]
    unfold m u
    rw [div_left_inj' (sub_pos.mpr hab).ne', sub_left_inj, sub_left_inj]
    exact inj.eq_iff
  constructor
  · constructor
    · rintro ⟨H, ha, hb⟩
      exact ⟨fun x hx => ⟨hu x hx, transform.mp H x hx⟩, start.mpr ha,
        (finish H ha).mpr hb⟩
    · rintro ⟨hw, ha, hm⟩
      have H := transform.mpr fun x hx => (hw x hx).2
      exact ⟨H, start.mp ha, (finish H (start.mp ha)).mp hm⟩
  · have slope (ha : y a = A) : v a = (m + d a) / p A ↔ w a = m := by
      unfold w
      rw [ha, eq_div_iff (hn A), mul_comm, sub_eq_iff_eq_add]
    constructor
    · rintro ⟨H, ha, hb⟩
      exact ⟨H, ha, (slope ha).mpr ((finish H ha).mpr hb)⟩
    · rintro ⟨H, ha, hs⟩
      exact ⟨H, ha, (finish H ha).mp ((slope ha).mp hs)⟩
