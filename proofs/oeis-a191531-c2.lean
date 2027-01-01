import OMAStatements.S_oeis_a191531_c2
import Mathlib

namespace OMA.P_oeis_a191531_c2

open OMA.S_oeis_a191531_c2 PowerSeries

/-- `DPath h p e`: the steps `p`, drawn from height `h`, never go below the x-axis, have no H
step at positive height and end at height `e`. -/
def DPath : ℕ → List Step → ℕ → Prop
  | h, [], e => h = e
  | h, Step.U :: p, e => DPath (h + 1) p e
  | 0, Step.H :: p, e => DPath 0 p e
  | _ + 1, Step.H :: _, _ => False
  | 0, Step.D :: _, _ => False
  | h + 1, Step.D :: p, e => DPath h p e

lemma disp_iff_path : ∀ (h : ℕ) (p : List Step), IsDispersed h p ↔ DPath h p 0
  | h, [] => by simp [IsDispersed, DPath]
  | h, Step.U :: p => by simp only [IsDispersed, DPath]; exact disp_iff_path _ p
  | 0, Step.H :: p => by simp only [IsDispersed, DPath]; exact disp_iff_path _ p
  | h + 1, Step.H :: p => by simp [IsDispersed, DPath]
  | 0, Step.D :: p => by simp [IsDispersed, DPath]
  | h + 1, Step.D :: p => by simp only [IsDispersed, DPath]; exact disp_iff_path _ p

lemma dpath_append : ∀ (h : ℕ) (p s : List Step) (e : ℕ),
    DPath h (p ++ s) e ↔ ∃ c, DPath h p c ∧ DPath c s e
  | h, [], s, e => by simp [DPath]
  | h, Step.U :: p, s, e => by simp only [List.cons_append, DPath]; exact dpath_append _ p s e
  | 0, Step.H :: p, s, e => by simp only [List.cons_append, DPath]; exact dpath_append _ p s e
  | h + 1, Step.H :: p, s, e => by simp [DPath]
  | 0, Step.D :: p, s, e => by simp [DPath]
  | h + 1, Step.D :: p, s, e => by simp only [List.cons_append, DPath]; exact dpath_append _ p s e

/-- The step of the mirror image: U and D swapped, H kept. -/
def mirrorStep : Step → Step
  | Step.U => Step.D
  | Step.H => Step.H
  | Step.D => Step.U

/-- The mirror image of a list of steps. -/
def mir (p : List Step) : List Step := p.reverse.map mirrorStep

lemma mirrorStep_mirrorStep (x : Step) : mirrorStep (mirrorStep x) = x := by cases x <;> rfl

lemma mir_mir (p : List Step) : mir (mir p) = p := by
  simp [mir, List.map_reverse, List.map_map, Function.comp_def, mirrorStep_mirrorStep]

lemma mir_cons (x : Step) (p : List Step) : mir (x :: p) = mir p ++ [mirrorStep x] := by
  simp [mir]

lemma length_mir (p : List Step) : (mir p).length = p.length := by simp [mir]

lemma dpath_single (c : Step) (h e : ℕ) : DPath h [c] e ↔
    (c = Step.U ∧ e = h + 1) ∨ (c = Step.H ∧ h = 0 ∧ e = 0) ∨ (c = Step.D ∧ h = e + 1) := by
  cases c <;> rcases h with _ | h <;> simp [DPath] <;> omega

lemma dpath_mir : ∀ (p : List Step) (h e : ℕ), DPath h (mir p) e ↔ DPath e p h
  | [], h, e => by simp [mir, DPath, eq_comm]
  | x :: p, h, e => by
    rw [mir_cons, dpath_append]
    simp only [dpath_mir p, dpath_single]
    cases x <;> rcases e with _ | e <;> simp [mirrorStep, DPath]

lemma lead_map (q : List Step) : lead (q.map mirrorStep) = lead q := by
  induction q with
  | nil => rfl
  | cons x q ih => cases x <;> simp [lead, mirrorStep, ih]

lemma trail_eq (p : List Step) : trail p = lead (mir p) := by
  simp only [trail, mir, lead_map]

lemma lead_allH : ∀ p : List Step, (∀ s ∈ p, s = Step.H) → lead p = p.length
  | [], _ => rfl
  | x :: p, h => by
    have hx : x = Step.H := h x (by simp)
    subst hx
    simp only [lead, List.length_cons]
    rw [lead_allH p (fun s hs => h s (by simp [hs]))]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H) ++
      (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · simp only [List.disjoint_left, List.mem_append, List.mem_map]
      rintro a (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) ⟨c, -, hc⟩ <;> simp at hc

/-- The sum of `f` over all step lists of length `n`. -/
def W (f : List Step → ℕ) (n : ℕ) : ℕ := ((ws n).map f).sum

lemma W_succ (f : List Step → ℕ) (n : ℕ) : W f (n + 1) =
    W (fun p => f (Step.U :: p)) n + W (fun p => f (Step.H :: p)) n +
      W (fun p => f (Step.D :: p)) n := by
  simp [W, ws, List.map_map, Function.comp_def]
  omega

lemma W_zero_fun (n : ℕ) : W (fun _ => 0) n = 0 := by simp [W]

lemma W_add (f g : List Step → ℕ) (n : ℕ) : W (fun p => f p + g p) n = W f n + W g n := by
  simp [W, List.sum_map_add]

lemma W_congr (f g : List Step → ℕ) (h : ∀ p, f p = g p) (n : ℕ) : W f n = W g n := by
  rw [show f = g from funext h]

lemma W_mir (f : List Step → ℕ) (n : ℕ) : W (fun p => f (mir p)) n = W f n := by
  have hp : List.Perm ((ws n).map mir) (ws n) := by
    refine (List.perm_ext_iff_of_nodup ((nodup_ws n).map ?_) (nodup_ws n)).2 (fun p => ?_)
    · intro x y hxy
      have := congrArg mir hxy
      rwa [mir_mir, mir_mir] at this
    · simp only [List.mem_map, mem_ws]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [length_mir, hq]
      · intro hp
        exact ⟨mir p, by rw [length_mir, hp], mir_mir p⟩
  have := (hp.map f).sum_eq
  simp only [W, List.map_map, Function.comp_def] at this ⊢
  exact this

open Classical in
lemma a_eq_W (n : ℕ) : a n = W (fun p => if IsDispersed 0 p then segs p else 0) n := by
  have hs : {p : List Step | p.length = n ∧ IsDispersed 0 p} =
      ↑((ws n).toFinset.filter (fun p => IsDispersed 0 p)) := by
    ext p
    simp [mem_ws]
  rw [a, hs, finsum_mem_coe_finset, Finset.sum_filter, List.sum_toFinset _ (nodup_ws n)]
  rfl

open Classical in
/-- The number of dispersed paths of length `m` from height `h`. -/
noncomputable def cD (m h : ℕ) : ℕ := W (fun p => if IsDispersed h p then 1 else 0) m

lemma cD_zero (h : ℕ) : cD 0 h = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0 <;> simp [cD, W, ws, IsDispersed, hh]

lemma cD_succ (m h : ℕ) : cD (m + 1) h = cD m (h + 1) + (if h = 0 then cD m 0 else 0) +
    (if h = 0 then 0 else cD m (h - 1)) := by
  classical
  rw [cD, W_succ]
  rcases h with _ | h
  · simp [IsDispersed, W_zero_fun, cD]
    rfl
  · simp [IsDispersed, W_zero_fun, cD]
    rfl

open Classical in
/-- The sum of the initial segments. -/
noncomputable def Lw (m : ℕ) : ℕ := W (fun p => if IsDispersed 0 p then lead p else 0) m

lemma Lw_zero : Lw 0 = 0 := by simp [Lw, W, ws, lead]

lemma Lw_succ (m : ℕ) : Lw (m + 1) = Lw m + cD m 0 := by
  classical
  rw [Lw, W_succ]
  have e : ∀ p, (if IsDispersed 0 (Step.H :: p) then lead (Step.H :: p) else 0) =
      (if IsDispersed 0 p then lead p else 0) + (if IsDispersed 0 p then 1 else 0) := by
    intro p
    by_cases hp : IsDispersed 0 p <;> simp [IsDispersed, lead, hp]
  rw [W_congr _ _ e, W_add]
  simp [IsDispersed, lead, W_zero_fun, Lw, cD]

open Classical in
lemma Tw_eq (m : ℕ) : W (fun p => if IsDispersed 0 p then trail p else 0) m = Lw m := by
  classical
  rw [Lw, ← W_mir]
  apply W_congr
  intro p
  have e : IsDispersed 0 (mir p) ↔ IsDispersed 0 p := by
    rw [disp_iff_path, disp_iff_path, dpath_mir]
  rw [trail_eq]
  by_cases hp : IsDispersed 0 p
  · rw [if_pos hp, if_pos (e.2 hp), mir_mir]
  · rw [if_neg hp, if_neg (fun h => hp (e.1 h))]

open Classical in
/-- The number of horizontal dispersed paths (one for each length). -/
noncomputable def Aw (m : ℕ) : ℕ :=
  W (fun p => if IsDispersed 0 p ∧ ∀ s ∈ p, s = Step.H then 1 else 0) m

lemma Aw_eq : ∀ m, Aw m = 1
  | 0 => by simp [Aw, W, ws, IsDispersed]
  | m + 1 => by
    classical
    rw [Aw, W_succ]
    simp [IsDispersed, W_zero_fun]
    exact Aw_eq m

open Classical in
/-- The total length of the horizontal dispersed paths. -/
noncomputable def Ew (m : ℕ) : ℕ :=
  W (fun p => if IsDispersed 0 p ∧ ∀ s ∈ p, s = Step.H then p.length else 0) m

lemma Ew_eq : ∀ m, Ew m = m
  | 0 => by simp [Ew, W, ws, IsDispersed]
  | m + 1 => by
    classical
    rw [Ew, W_succ]
    have e : ∀ p : List Step, (if IsDispersed 0 (Step.H :: p) ∧ ∀ s ∈ Step.H :: p, s = Step.H
        then (Step.H :: p).length else 0) =
        (if IsDispersed 0 p ∧ ∀ s ∈ p, s = Step.H then p.length else 0) +
          (if IsDispersed 0 p ∧ ∀ s ∈ p, s = Step.H then 1 else 0) := by
      intro p
      by_cases hp : IsDispersed 0 p ∧ ∀ s ∈ p, s = Step.H
      · rw [if_pos hp, if_pos hp, if_pos (by simpa [IsDispersed] using hp)]
        simp
      · rw [if_neg hp, if_neg hp, if_neg (by simpa [IsDispersed] using hp)]
    rw [W_congr _ _ e, W_add]
    have h1 := Ew_eq m
    have h2 := Aw_eq m
    simp only [Ew, Aw] at h1 h2
    rw [h1, h2]
    simp [IsDispersed, W_zero_fun]

lemma a_add (m : ℕ) : a m + m = 2 * Lw m := by
  classical
  have e : ∀ p : List Step, (if IsDispersed 0 p then segs p else 0) +
      (if IsDispersed 0 p ∧ ∀ s ∈ p, s = Step.H then p.length else 0) =
      (if IsDispersed 0 p then lead p else 0) + (if IsDispersed 0 p then trail p else 0) := by
    intro p
    by_cases hd : IsDispersed 0 p
    · by_cases ha : ∀ s ∈ p, s = Step.H
      · have h1 : lead p = p.length := lead_allH p ha
        have h2 : trail p = p.length := by
          rw [trail, lead_allH p.reverse (fun s hs => ha s (List.mem_reverse.1 hs)),
            List.length_reverse]
        rw [if_pos hd, if_pos hd, if_pos hd, if_pos ⟨hd, ha⟩, segs, if_pos ha, h1, h2]
      · rw [if_pos hd, if_pos hd, if_pos hd, if_neg (fun h => ha h.2), segs, if_neg ha]
        omega
    · rw [if_neg hd, if_neg hd, if_neg hd, if_neg (fun h => hd h.1)]
  have := W_congr _ _ e m
  rw [W_add, W_add, Tw_eq] at this
  have h3 := Ew_eq m
  simp only [Ew] at h3
  rw [a_eq_W]
  simp only [Lw] at this ⊢
  omega

/-- The generating function of the dispersed paths from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cD m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = e0 h + X * (Φ (h + 1) + e0 h * Φ h + c2 h * Φ (h - 1)) := by
  ext n
  rcases n with _ | m
  · by_cases h0 : h = 0 <;> simp [Φ, e0, cD_zero, h0]
  · rw [map_add, coeff_succ_X_mul]
    have he : coeff (m + 1) (e0 h) = 0 := by
      unfold e0
      split_ifs <;> simp
    rw [he, zero_add]
    simp only [Φ, coeff_mk, cD_succ]
    by_cases h0 : h = 0 <;> simp [c2, e0, h0]

lemma uniq (D : ℕ → ℚ⟦X⟧) (hD : ∀ h, D h = X * (D (h + 1) + e0 h * D h + c2 h * D (h - 1))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih h) _))
        (Dvd.dvd.mul_left (ih (h - 1)) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

/-- (1 - S)/(2x), the g.f. of the elevated Dyck paths by half-lengths (in x). -/
noncomputable def mu : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_mu : X * mu = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [mu]

lemma S_eq : S = 1 - 2 * (X * mu) := by
  rw [X_mu, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma mu_quad : X * mu ^ 2 - mu + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * mu ^ 2 - mu + X)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact h''

/-- The g.f. of the dispersed paths. -/
noncomputable def K : ℚ⟦X⟧ := (1 - X - X * mu)⁻¹

lemma hK : (1 - X - X * mu) * K = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma Φ_eq (h : ℕ) : Φ h = K * mu ^ h := by
  have e2 : ∀ h, K * mu ^ h = e0 h + X * (K * mu ^ (h + 1) + e0 h * (K * mu ^ h) +
      c2 h * (K * mu ^ (h - 1))) := by
    intro h
    rcases h with _ | k
    · simp only [e0, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, one_mul]
      linear_combination hK
    · simp only [e0, c2, if_neg (show k + 1 ≠ 0 by omega), zero_mul, add_zero, one_mul,
        show k + 1 - 1 = k by omega]
      linear_combination (-(K * mu ^ k)) * mu_quad
  have := uniq (fun h => Φ h - K * mu ^ h) (fun h => by
    have e1 := Φ_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

/-- The g.f. of the sums of the initial segments. -/
noncomputable def Lser : ℚ⟦X⟧ := PowerSeries.mk fun m => (Lw m : ℚ)

lemma Lser_eq : (1 - X) * Lser = X * K := by
  have hΦ : Φ 0 = K := by rw [Φ_eq 0, pow_zero, mul_one]
  rw [← hΦ]
  ext n
  rcases n with _ | n
  · simp [Lser, Lw_zero]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [Lser, Φ, coeff_mk, Lw_succ]
    push_cast
    ring

/-- The series of the lengths. -/
noncomputable def Nser : ℚ⟦X⟧ := PowerSeries.mk fun m => (m : ℚ)

/-- The series of the ones. -/
noncomputable def Oser : ℚ⟦X⟧ := PowerSeries.mk fun _ => (1 : ℚ)

lemma Oser_eq : (1 - X) * Oser = 1 := by
  ext n
  rcases n with _ | n
  · simp [Oser]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp [Oser]

lemma Nser_eq : (1 - X) ^ 2 * Nser = X := by
  have h1 : (1 - X) * Nser = X * Oser := by
    ext n
    rcases n with _ | n
    · simp [Nser]
    · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_succ_X_mul]
      simp [Nser, Oser]
  linear_combination (1 - X) * h1 + X * Oser_eq

lemma G_eq_sum : G = 2 * Lser - Nser := by
  have hd : (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧) *
      (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have key : (2 * Lser - Nser) * (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) =
      -1 + 2 * X + (1 - X) * S := by
    have w : (1 - X - X * mu : ℚ⟦X⟧) ≠ 0 := by
      intro e
      have := congrArg constantCoeff e
      simp at this
    apply mul_right_cancel₀ w
    rw [S_eq]
    linear_combination (2 * (1 - X) * (1 - 2 * X) * (1 - X - X * mu)) * Lser_eq
      - ((1 - 2 * X) * (1 - X - X * mu)) * Nser_eq
      + (2 * X * (1 - X) * (1 - 2 * X)) * hK + (2 * X * (X - 1)) * mu_quad
  rw [G, ← key, mul_assoc, hd, mul_one]

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- The coefficients of the g.f. -/
noncomputable def pa (n : ℕ) : ℚ := coeff n G

/-- The former edition's theorem: Mathar's recurrence for the coefficients of the g.f. (the proof
is the proof of oeis-a191531 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) ^ 2 - 3 * (n : ℚ)) * pa n + (-2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 4) * pa (n - 1)
      + (-3 * (n : ℚ) ^ 2 + 21 * (n : ℚ) - 32) * pa (n - 2)
      + (8 * (n : ℚ) ^ 2 - 42 * (n : ℚ) + 52) * pa (n - 3)
      + (-4 * (n : ℚ) ^ 2 + 20 * (n : ℚ) - 24) * pa (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 2 * D (D A) * X - C 4 * D (D A) * X ^ 2 - C 6 * D (D A) * X ^ 3
        + C 16 * D (D A) * X ^ 4 - C 8 * D (D A) * X ^ 5 - C 4 * D A - C 4 * D A * X
        + C 12 * D A * X ^ 2 + C 28 * D A * X ^ 3 - C 32 * D A * X ^ 4 + C 12 * A - C 4 * A * X
        - C 4 * A * X ^ 2 - C 16 * A * X ^ 3 =
      -C 4 := by
    refine mul_left_cancel₀ (a := (-1 + 5 * X - 8 * X ^ 2 + 4 * X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - X)
      (A * (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) - (-1 + 2 * X))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-X + 2 * X ^ 2) * h2 + (2 - 6 * X) * h
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 2 * c

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  have h3 : ((a n : ℕ) : ℚ) + n = 2 * (Lw n : ℚ) := by exact_mod_cast a_add n
  have e : (2 : ℚ⟦X⟧) * Lser = PowerSeries.C (2 : ℚ) * Lser := by rw [map_ofNat]
  rw [G_eq_sum, map_sub, e, coeff_C_mul]
  simp only [Lser, Nser, coeff_mk]
  linear_combination h3

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) ^ 2 - 3 * (n : ℚ)) * (a n : ℚ) + (-2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 4) * (a (n - 1) : ℚ)
        + (-3 * (n : ℚ) ^ 2 + 21 * (n : ℚ) - 32) * (a (n - 2) : ℚ)
        + (8 * (n : ℚ) ^ 2 - 42 * (n : ℚ) + 52) * (a (n - 3) : ℚ)
        + (-4 * (n : ℚ) ^ 2 + 20 * (n : ℚ) - 24) * (a (n - 4) : ℚ) = 0) := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn

end OMA.P_oeis_a191531_c2

open OMA.S_oeis_a191531_c2 OMA.P_oeis_a191531_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191531_c2.main := core_result
