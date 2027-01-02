import OMAStatements.S_mo_107981_c2

noncomputable section
open OMA.S_mo_107981_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_107981_c2.main := by
  intro p q s hp hq hsum hs hle
  let D := √(1 - 4*p*q*s^2)
  have h0 : 0 ≤ D := Real.sqrt_nonneg _
  have hd : D^2 = 1 - 4*p*q*s^2 := Real.sq_sqrt (by
    nlinarith [sq_nonneg ((p-q)*s), mul_le_one₀ hle hs.le hle, congrArg (·^2*s^2) hsum])
  let r := 2*q*s / (1+D)
  have hr : 0 < r := by unfold r; positivity
  have eq : s * (q + p*r^2) = r := by
    unfold r
    field_simp
    linear_combination hd
  have zero t : hit p q s t 0 = 1 := by cases t <;> rfl
  have mono {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) : s*(q*a+p*c) ≤ s*(q*b+p*d) := by gcongr
  have key t d : 0 ≤ hit p q s t d ∧ hit p q s t d ≤ r^d ∧ hit p q s t d ≤ hit p q s (t+1) d := by
    induction t generalizing d with
    | zero => cases d <;> simp [hit, hr.le]; positivity
    | succ t ih =>
      cases d with
      | zero => simp [zero]
      | succ d =>
        have ⟨a, b, c⟩ := ih d
        have ⟨e, f, g⟩ := ih (d+2)
        exact ⟨by simpa [hit] using mono a e, (mono b f).trans_eq (by linear_combination r^d * eq), mono c g⟩
  have conv d := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => (key t d).2.2)
    ⟨r^d, Set.forall_mem_range.2 fun t => (key t d).2.1⟩
  have low d : 0 ≤ G p q s d := Real.iSup_nonneg fun t => (key t d).1
  have recG d : G p q s (d+1) = s*(q*G p q s d+p*G p q s (d+2)) :=
    tendsto_nhds_unique ((conv (d+1)).comp (tendsto_add_atTop_nat 1))
      ((((conv d).const_mul q).add ((conv (d+2)).const_mul p)).const_mul s)
  let x := G p q s 1
  have upper : x ≤ r := (ciSup_le fun t => (key t 1).2.1).trans_eq (pow_one r)
  have lower t d : hit p q s t d * x ≤ G p q s (d+1) := by
    induction t generalizing d with
    | zero => cases d <;> simp [hit, x, low]
    | succ t ih =>
      cases d with
      | zero => simp [zero, x]
      | succ d =>
        rw [hit, recG (d+1)]
        linarith [mono (ih d) (ih (d+2))]
  have quad : s*(q*1+p*(x*x)) ≤ x :=
    (mono (by simp [G, zero]) (le_of_tendsto ((conv 1).mul_const x) (.of_forall (lower · 1)))).trans_eq
      (recG 0).symm
  have slope : 0 ≤ 1 - 2*s*p*r := by
    unfold r
    field_simp
    nlinarith
  have xr : G p q s 1 = r := upper.eq_of_not_lt fun lt => by
    nlinarith [mul_nonneg slope (add_nonneg hr.le (low 1))]
  rw [xr, inv_div]

end
