import OMAStatements.S_oeis_a191790_c2
import Mathlib

namespace OMA.P_oeis_a191790_c2

open OMA.S_oeis_a191790_c2 PowerSeries Classical

/-- All step lists of length `n`. -/
def ws : ℕ → Finset (List Step)
  | 0 => {[]}
  | n + 1 => (ws n).image (List.cons .U) ∪ (ws n).image (List.cons .D)

lemma mem_ws : ∀ n p, p ∈ ws n ↔ p.length = n
  | 0, p => by simp [ws]
  | n + 1, [] => by simp [ws]
  | n + 1, x :: q => by cases x <;> simp [ws, mem_ws n q]

/-- The weighted count of the left factors from height `h`, by length. -/
noncomputable def F (h : ℕ) (w : List Step → ℚ) : ℚ⟦X⟧ :=
  mk fun m => ∑ p ∈ ws m, if IsLeftFactor h p then w p else 0

lemma sum_ws (n : ℕ) (f : List Step → ℚ) :
    ∑ p ∈ ws (n + 1), f p = ∑ p ∈ ws n, f (.U :: p) + ∑ p ∈ ws n, f (.D :: p) := by
  rw [ws, Finset.sum_union (by simp [Finset.disjoint_left]), Finset.sum_image (by simp),
    Finset.sum_image (by simp)]

lemma F_zero (w) : F 0 w = C (w []) + X * F 1 fun p => w (.U :: p) := by
  ext (_ | n)
  · simp [F, ws, IsLeftFactor]
  · simp [F, sum_ws, IsLeftFactor]

lemma F_succ (h w) : F (h + 1) w =
    C (w []) + X * (F (h + 2) (fun p => w (.U :: p)) + F h fun p => w (.D :: p)) := by
  ext (_ | n)
  · simp [F, ws, IsLeftFactor]
  · simp [F, sum_ws, IsLeftFactor]
    rfl

lemma F_nil (h) : F h (fun _ => 0) = 0 := by ext; simp [F]

lemma F_add (h v w) : F h (fun p => v p + w p) = F h v + F h w := by
  ext; simp [F, ← Finset.sum_add_distrib, ite_add_ite]

/-- `Asc k p`: `k` steps up from the axis, the steps `p` complete a pyramid. -/
def Asc (k : ℕ) (p : List Step) : Prop :=
  ∃ m, List.replicate m Step.U ++ List.replicate (m + k) Step.D <+: p

lemma asc_U (k p) : Asc (k + 1) (.U :: p) ↔ Asc (k + 2) p := by
  rw [Asc, ← Nat.or_exists_add_one]
  simp [Asc, List.replicate_succ, add_assoc, add_comm 1]

lemma asc_D (k p) : Asc (k + 1) (.D :: p) ↔ List.replicate k Step.D <+: p := by
  rw [Asc, ← Nat.or_exists_add_one]
  simp [List.replicate_succ]

lemma pyr_U (p) : IsPyr (.U :: p) ↔ Asc 1 p := by
  rw [IsPyr, ← Nat.or_exists_add_one]
  simp [Asc, List.prefix_iff_eq_take, Nat.mul_add, List.replicate_succ, ← add_assoc, ← two_mul, eq_comm]

lemma S_sq : S ^ 2 = 1 - 4 * X ^ 2 := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_mul,
    ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat,
    pow_one, map_add, map_one, substAlgHom_X]
  exact add_sub_cancel _ _

lemma S_const : constantCoeff S = 1 := by
  rw [S, ← coeff_zero_eq_constantCoeff_apply,
    coeff_subst' (.of_constantCoeff_zero' (by simp [R])),
    finsum_eq_single _ 0 fun d hd => by simp [R, hd]]
  simp

/-- The root (1 - S)/(2x) of x t^2 - t + x. -/
noncomputable def lam : ℚ⟦X⟧ := mk fun n => -coeff (n + 1) S / 2

lemma S_eq : S = 1 - 2 * X * lam := by
  ext (_ | n)
  · simp [S_const]
  · rw [mul_assoc, ← map_ofNat C 2]
    simp [lam]
    ring

lemma quad : X * lam ^ 2 - lam + X = 0 := by
  have h := S_sq
  rw [S_eq] at h
  refine (mul_eq_zero.1 (?_ : 4 * X * (X * lam ^ 2 - lam + X) = 0)).resolve_left
    (mul_ne_zero (fun e => by simpa [← map_ofNat C] using congrArg constantCoeff e) X_ne_zero)
  linear_combination h

noncomputable def A : ℚ⟦X⟧ := (1 - 2 * X)⁻¹
noncomputable def c : ℚ⟦X⟧ := X * A * (1 - lam) * (1 - X ^ 2)⁻¹

lemma hA : A * (1 - 2 * X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

lemma hc : c * (1 - X ^ 2) = X * A * (1 - lam) := by
  rw [c, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

lemma uniq (b : ℚ⟦X⟧) (f g : ℕ → ℚ⟦X⟧) (h0 : f 0 - g 0 = X * (f 1 - g 1))
    (hs : ∀ h, f (h + 1) - g (h + 1) = X * (f (h + 2) - g (h + 2) + b * (f h - g h))) (h : ℕ) :
    f h = g h := by
  have hd : ∀ n h, X ^ n ∣ f h - g h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rintro (_ | h) <;> [rw [h0]; rw [hs]] <;> rw [pow_succ'] <;> apply mul_dvd_mul_left
      exacts [ih 1, dvd_add (ih _) (dvd_mul_of_dvd_right (ih _) _)]
  refine sub_eq_zero.1 (ext fun n => ?_)
  simpa using X_pow_dvd_iff.1 (hd _ h) n n.lt_succ_self

lemma Φ_eq : ∀ h, F h (fun _ => 1) = A * (1 - lam ^ (h + 1)) := by
  refine uniq 1 _ _ ?_ fun h => ?_
  · simp only [F_zero, map_one]
    linear_combination -hA - A * quad
  · simp only [F_succ h, map_one]
    linear_combination -hA - A * lam ^ (h + 1) * quad

lemma Ξ_eq : ∀ r, F r (fun p => if List.replicate r Step.D <+: p then 1 else 0) =
    X ^ r * (A * (1 - lam))
  | 0 => by simp [Φ_eq]
  | r + 1 => by
    rw [F_succ r]
    simp [List.replicate_succ, F_nil, Ξ_eq r]
    ring

lemma Λ_eq : ∀ k, F (k + 1) (fun p => if Asc (k + 1) p then 1 else 0) = c * X ^ k := by
  have r : ∀ k, F (k + 1) (fun p => if Asc (k + 1) p then 1 else 0) =
      X * (F (k + 2) (fun p => if Asc (k + 2) p then 1 else 0) + X ^ k * (A * (1 - lam))) := by
    intro k
    have : ¬ Asc (k + 1) [] := by simp [Asc]
    rw [F_succ k]
    simp [this, asc_U, asc_D, Ξ_eq]
  refine uniq 0 _ _ ?_ fun h => ?_
  · rw [r 0]
    linear_combination -hc
  · rw [r (h + 1)]
    linear_combination -X ^ (h + 1) * hc

lemma Θ_eq : ∀ h, F h (fun p => basePyramids h p) = c * lam ^ (h + 1) := by
  refine uniq 1 _ _ ?_ fun h => ?_
  · simp [F_zero, basePyramids, pyr_U, F_add]
    rw [Λ_eq 0]
    linear_combination c * quad
  · simp [F_succ h, basePyramids]
    linear_combination c * lam ^ (h + 1) * quad

lemma hG (Y : ℚ⟦X⟧) : Y = G ↔
    Y * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3) = -1 + X + 2 * X ^ 2 + (1 - X) * S :=
  eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])

lemma G_eq : X * c * lam = G :=
  (hG _).2 (by
    rw [S_eq]
    linear_combination 2 * X * lam * (1 - 2 * X) * hc + 2 * X ^ 2 * lam * (1 - lam) * hA
      - 2 * X * quad)

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  rw [← G_eq, mul_assoc, coeff_succ_X_mul, ← pow_one lam, ← Θ_eq 0, a,
    Nat.subtype_card ((((ws n).filter (IsLeftFactor 0)).sigma fun p =>
      Finset.range (basePyramids 0 p)).map (Equiv.sigmaEquivProd _ _).toEmbedding)
      fun q => by simp [mem_ws, and_assoc]]
  simp [F, Finset.sum_filter]

end OMA.P_oeis_a191790_c2

open OMA.P_oeis_a191790_c2 OMA.S_oeis_a191790_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191790_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  -- Mathar's recurrence: the argument of the former edition's prover (the proof on main).
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a_eq_coeff]
  have hS := S_sq
  have h0 := (hG G).1 rfl
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) h0
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (4 - 4 * X - 20 * X ^ 2 + 20 * X ^ 3 + 16 * X ^ 4 - 16 * X ^ 5) * d⁄dX ℚ G
      - (4 + 4 * X ^ 2 - 24 * X ^ 3 + 16 * X ^ 4) * G = 12 * X ^ 2 :=
    mul_left_cancel₀ (right_ne_zero_of_mul_eq_one hA) (by
      linear_combination (2 - 2 * X - 8 * X ^ 2 + 8 * X ^ 3) * h2 + (2 + 8 * X - 16 * X ^ 2) * h0
        + (1 - X) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m + 5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative,
    coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h / 4
