import OMAStatements.S_mo_60829_c2

namespace OMA.S_mo_60829_c2

/-! Finite uniform draws, linearity, and the cost of sequencing. -/

theorem mean_const (t : Trial) (b : ℝ) : mean t (fun _ => b) = b := by
  induction t with
  | ret => rfl
  | draw d h k ih =>
    simp only [mean, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ b (by positivity : (d : ℝ) ≠ 0)

theorem mean_add (t : Trial) (f g : ℕ → ℝ) :
    mean t (fun x => f x + g x) = mean t f + mean t g := by
  induction t with
  | ret => rfl
  | draw d h k ih => simp only [mean, ih, Finset.sum_add_distrib, add_div]

theorem mean_mul (t : Trial) (a : ℝ) (f : ℕ → ℝ) :
    mean t (fun x => a * f x) = a * mean t f := by
  induction t with
  | ret => rfl
  | draw d h k ih => simp only [mean, ih, ← Finset.mul_sum, mul_div_assoc]

theorem mean_bind (t : Trial) (k : ℕ → Trial) (f : ℕ → ℝ) :
    mean (t.bind k) f = mean t (fun x => mean (k x) f) := by
  induction t with
  | ret => rfl
  | draw d h next ih => simp only [Trial.bind, mean, ih]

theorem Within.compare {t : Trial} {D W B : ℕ} (h : Within t D W B)
    {f g : ℕ → ℝ} (le : ∀ x, x ≤ B → f x ≤ g x) : mean t f ≤ mean t g := by
  induction t generalizing D with
  | ret x => exact le x h
  | draw d hd k ih =>
    rw [Within] at h
    rw [mean, mean]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => ih i (h.2.2 i)) (by positivity)

theorem Within.enlarge {t : Trial} {D W B D' W' : ℕ} (h : Within t D W B)
    (hd : D ≤ D') (hw : W ≤ W') : Within t D' W' B := by
  induction t generalizing D D' with
  | ret x => exact h
  | draw d hp k ih =>
    rw [Within] at h ⊢
    exact ⟨h.1.trans_le hd, h.2.1.trans hw,
      fun i => ih i (h.2.2 i) (Nat.sub_le_sub_right hd 1)⟩

theorem Within.bind {t : Trial} {D W B D' B' : ℕ} (h : Within t D W B)
    {f : ℕ → Trial} (hf : ∀ x, x ≤ B → Within (f x) D' W B') :
    Within (t.bind f) (D + D') W B' := by
  induction t generalizing D with
  | ret x => exact (hf x h).enlarge (Nat.le_add_left _ _) le_rfl
  | draw d hd k ih =>
    rw [Within] at h
    rw [Trial.bind, Within]
    obtain ⟨hp, hw, hk⟩ := h
    refine ⟨by omega, hw, fun i => ?_⟩
    rw [show D + D' - 1 = D - 1 + D' by omega]
    exact ih i (hk i)

theorem Within.batch_bound {t : Trial} {D W B : ℕ} (h : Within t D W B) (r : ℕ) :
    Within (batch t r) (r * D) W (r * B) := by
  induction r with
  | zero => simp [batch, Within]
  | succ r ih =>
    rw [batch, Nat.succ_mul, Nat.add_comm (r * D), Nat.succ_mul]
    apply h.bind
    intro x hx
    rw [← Nat.add_zero (r * D)]
    apply ih.bind
    intro y hy
    rw [Within]
    omega

theorem mean_batch_succ (t : Trial) (r : ℕ) (f : ℕ → ℝ) :
    mean (batch t (r+1)) f =
      mean t (fun x => mean (batch t r) (fun y => f (x + y))) := by
  simp only [batch, mean_bind, mean]

/-! The cross term vanishes because the second program uses fresh draws. -/

theorem batch_moments {t : Trial} {c : ℝ}
    (hu : mean t (fun x => (x : ℝ)) = c) (r : ℕ) :
    mean (batch t r) (fun x => (x : ℝ)) = (r : ℝ) * c ∧
    mean (batch t r) (fun x => ((x : ℝ) - r * c)^2) = (r : ℝ) * mse t c := by
  induction r with
  | zero => simp [batch, mean]
  | succ r ih =>
    obtain ⟨hm, hv⟩ := ih
    constructor
    · rw [mean_batch_succ]
      simp only [Nat.cast_add, mean_add, mean_const, hm, hu, Nat.cast_one]
      ring
    · rw [mean_batch_succ]
      have step (x : ℕ) :
          mean (batch t r) (fun y => (((x + y : ℕ) : ℝ) - ((r+1 : ℕ) : ℝ) * c)^2) =
            (r : ℝ) * mse t c + ((x : ℝ) - c)^2 := by
        calc
          _ = mean (batch t r) (fun y =>
              ((y : ℝ) - r*c)^2 + ((2 * ((x : ℝ) - c)) * y +
                (((x : ℝ) - c)^2 - 2 * ((x : ℝ) - c) * (r*c)))) := by
                  apply congrArg (mean (batch t r))
                  funext y
                  push_cast
                  ring
          _ = _ := by rw [mean_add, hv, mean_add, mean_mul, hm, mean_const]; ring
      simp only [step]
      rw [mean_add, mean_const, Nat.cast_add, Nat.cast_one]
      unfold mse
      ring

theorem Within.variance {t : Trial} {D W B : ℕ} {c : ℝ}
    (h : Within t D W B) (hu : mean t (fun x => (x : ℝ)) = c) :
    mse t c ≤ c * ((B : ℝ) - c) := by
  calc
    _ ≤ mean t (fun x => ((B : ℝ) - 2*c) * x + c^2) := by
      unfold mse
      apply h.compare
      intro x hx
      have hxb : (x : ℝ) ≤ B := by exact_mod_cast hx
      nlinarith [mul_le_mul_of_nonneg_left hxb (Nat.cast_nonneg (α := ℝ) x)]
    _ = _ := by rw [mean_add, mean_mul, hu, mean_const]; ring

theorem guarantees_of_mean {t : Trial} {C D W B : ℕ}
    (h : Within t D W B) (hu : mean t (fun x => (x : ℝ)) = C) :
    Guarantees t C D W B := by
  have hv := h.variance hu
  refine ⟨h, hu, hv, ?_⟩
  intro r hr
  have hr' : (r : ℝ) ≠ 0 := by positivity
  obtain ⟨hm, h2⟩ := batch_moments hu r
  have hb := h.batch_bound r
  have err : mean (batch t r) (fun x => ((x : ℝ) / r - C)^2) = mse t C / r := by
    calc
      _ = mean (batch t r) (fun x => ((r : ℝ)^2)⁻¹ * ((x : ℝ) - r * C)^2) := by
        apply congrArg (mean (batch t r))
        funext x
        field_simp
      _ = _ := by rw [mean_mul, h2]; field_simp
  refine ⟨hb, ?_, err, ?_⟩
  · simp only [div_eq_inv_mul, mean_mul, hm, inv_mul_cancel_left₀ hr']
  intro ε he
  have bound : risk t r C ε ≤ mse t C / ((r : ℝ) * ε^2) := by
    calc
      _ ≤ mean (batch t r) (fun x => (ε^2)⁻¹ * ((x : ℝ) / r - C)^2) := by
        unfold risk
        apply hb.compare
        intro x _
        split
        · rename_i hx
          rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < ε^2), one_mul]
          exact (sq_le_sq.mpr (by rwa [abs_of_pos he]))
        · positivity
      _ = _ := by rw [mean_mul, err]; field_simp
  refine ⟨bound, bound.trans ?_⟩
  calc
    _ ≤ ((B : ℝ)^2 / 4) / (r * ε^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg ((B : ℝ) - 2 * C)]
    _ = _ := by field_simp

/-! Removing a single directed edge. The factorial product pays for
multiplying the current weight by the number of legal choices. -/

variable {n : ℕ} {S G : Graph n} {v w : Fin n}

theorem Simple.degree (h : Simple S) (v : Fin n) : (S v).length ≤ n - 1 := by
  have hs : (S v).toFinset ⊆ Finset.univ.erase v := by
    intro w hw
    have hm := List.mem_toFinset.mp hw
    exact Finset.mem_erase.mpr ⟨fun e => (h v).2 (e ▸ hm), Finset.mem_univ w⟩
  simpa only [List.toFinset_card_of_nodup (h v).1, Finset.card_erase_of_mem
    (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hs

theorem Simple.remove (h : Simple S) (v w : Fin n) : Simple (removeEdge S v w) := by
  intro u
  by_cases hu : u = v
  · subst u
    rw [removeEdge, Function.update_self]
    exact ⟨(h v).1.erase w, fun hm => (h v).2 (List.mem_of_mem_erase hm)⟩
  · rw [removeEdge, Function.update_of_ne hu]
    exact h u

theorem sub_remove (h : ∀ u, S u ⊆ G u) (v w : Fin n) :
    ∀ u, removeEdge S v w u ⊆ G u := by
  intro u
  by_cases hu : u = v
  · subst u
    rw [removeEdge, Function.update_self]
    exact fun _ hm => h v (List.mem_of_mem_erase hm)
  · rw [removeEdge, Function.update_of_ne hu]
    exact h u

theorem edges_remove (hw : w ∈ S v) :
    edges (removeEdge S v w) + 1 = edges S := by
  unfold edges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun u => (S u).length) (Finset.mem_univ v)]
  have hs : ∑ u ∈ Finset.univ.erase v, (removeEdge S v w u).length =
      ∑ u ∈ Finset.univ.erase v, (S u).length := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [removeEdge, Function.update_of_ne (Finset.mem_erase.mp hu).1]
  rw [hs, removeEdge, Function.update_self, List.length_erase_of_mem hw]
  have : 0 < (S v).length := List.length_pos_of_mem hw
  omega

theorem orders_remove (hw : w ∈ S v) :
    (S v).length * orders (removeEdge S v w) = orders S := by
  unfold orders
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun u => (S u).length.factorial) (Finset.mem_univ v)]
  have hs : ∏ u ∈ Finset.univ.erase v, (removeEdge S v w u).length.factorial =
      ∏ u ∈ Finset.univ.erase v, (S u).length.factorial := by
    apply Finset.prod_congr rfl
    intro u hu
    rw [removeEdge, Function.update_of_ne (Finset.mem_erase.mp hu).1]
  rw [hs, removeEdge, Function.update_self, List.length_erase_of_mem hw, ← mul_assoc]
  have hp : 0 < (S v).length := List.length_pos_of_mem hw
  have hf := Nat.factorial_succ ((S v).length - 1)
  rw [Nat.sub_add_cancel hp] at hf
  rw [hf]

theorem one_le_orders (S : Graph n) : 1 ≤ orders S :=
  Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

/-! Match the sampler's indices with the mathematical set of possible heads.
A trail ending immediately is possible only at an original sink. -/

noncomputable def indexEquiv {l : List (Fin n)} (h : l.Nodup) :
    Fin l.length ≃ {w // w ∈ l} :=
  Equiv.ofBijective (fun i => ⟨l.get i, l.get_mem i⟩) (by
    constructor
    · intro i j e
      exact h.get_inj_iff.mp (congrArg Subtype.val e)
    · rintro ⟨w, hw⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hw
      exact ⟨i, Subtype.ext hi⟩)

def stepEquiv (S : Graph n) (hg : G v ≠ []) :
    Trail G S v ≃ (Σ w : {w // w ∈ S v}, Trail G (removeEdge S v w.val) w.val) where
  toFun
    | .stop h => (hg h).elim
    | .step w hw t => ⟨⟨w, hw⟩, t⟩
  invFun p := .step p.1.val p.1.property p.2
  left_inv t := by
    cases t with
    | stop h => exact (hg h).elim
    | step => rfl
  right_inv p := by rcases p with ⟨⟨w, hw⟩, t⟩; rfl

noncomputable def splitEquiv (hs : Simple S) (hg : G v ≠ []) :
    Trail G S v ≃ (Σ i : Fin (S v).length,
      Trail G (removeEdge S v ((S v).get i)) ((S v).get i)) :=
  (stepEquiv S hg).trans (Equiv.sigmaCongrLeft
    (β := fun w : {w // w ∈ S v} => Trail G (removeEdge S v w.val) w.val)
    (indexEquiv (hs v).1)).symm

theorem blocked (G : Graph n) (hv : S v = []) :
    Finite (Trail G S v) ∧ Nat.card (Trail G S v) = if G v = [] then 1 else 0 := by
  by_cases hg : G v = []
  · have h : ∀ t : Trail G S v, t = .stop hg := by
      intro t
      cases t with
      | stop => rfl
      | step w hw => simp [hv] at hw
    let : Subsingleton (Trail G S v) := ⟨fun x y => (h x).trans (h y).symm⟩
    let : Nonempty (Trail G S v) := ⟨.stop hg⟩
    exact ⟨inferInstance, by rw [if_pos hg, Nat.card_unique]⟩
  · let : IsEmpty (Trail G S v) := ⟨by
      intro t
      cases t with
      | stop he => exact hg he
      | step w hw => simp [hv] at hw⟩
    exact ⟨inferInstance, by simp [hg]⟩

/-! A uniform draw averages over the disjoint classes. The extra factor
d in the children's weights cancels the denominator of that average. -/

theorem draw_mean {d : ℕ} (hd : 0 < d) (k : Fin d → Trial)
    (A : Fin d → Type) [∀ i, Finite (A i)] (b : ℕ)
    (h : ∀ i, mean (k i) (fun x => (x : ℝ)) =
      ((b * d : ℕ) : ℝ) * Nat.card (A i)) :
    mean (.draw d hd k) (fun x => (x : ℝ)) =
      (b : ℝ) * Nat.card (Σ i, A i) := by
  rw [mean, Nat.card_sigma, Nat.cast_sum]
  simp only [h, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem walk_spec (G : Graph n) (k : ℕ) (S : Graph n) (v : Fin n) (a : ℕ)
    (hs : Simple S) (sub : ∀ u, S u ⊆ G u) (he : edges S = k) :
    Finite (Trail G S v) ∧
    Within (walk G k S v a) k (n-1) (a * orders S) ∧
    mean (walk G k S v a) (fun x => (x : ℝ)) =
      (a : ℝ) * Nat.card (Trail G S v) := by
  induction k using Nat.strong_induction_on generalizing S v a with
  | h k ih =>
    by_cases hp : 0 < (S v).length
    · have hg : G v ≠ [] := by
        intro hz
        have hx := sub v ((S v).get_mem ⟨0, hp⟩)
        simp [hz] at hx
      have hpos : 0 < k := by
        rw [← he, ← edges_remove ((S v).get_mem ⟨0, hp⟩)]
        omega
      cases k with
      | zero => omega
      | succ k =>
        let w := fun i => (S v).get i
        let R := fun i => removeEdge S v (w i)
        let A := fun i => Trail G (R i) (w i)
        have child (i : Fin (S v).length) :=
          ih k (Nat.lt_succ_self k) (R i) (w i) (a * (S v).length)
            (hs.remove v (w i)) (sub_remove sub v (w i))
            (Nat.succ.inj ((edges_remove ((S v).get_mem i)).trans he))
        let : ∀ i, Finite (A i) := fun i => (child i).1
        have e : Trail G S v ≃ (Σ i, A i) := splitEquiv hs hg
        refine ⟨Finite.of_equiv _ e.symm, ?_⟩
        rw [walk, dif_pos hp, Nat.card_congr e]
        constructor
        · rw [Within]
          refine ⟨hpos, hs.degree v, fun i => ?_⟩
          have hw := (child i).2.1
          have ho : (S v).length * orders (R i) = orders S :=
            orders_remove ((S v).get_mem i)
          rw [mul_assoc, ho] at hw
          exact hw
        · exact draw_mean hp _ A a (fun i => (child i).2.2)
    · have hz : S v = [] := List.length_eq_zero_iff.mp (by omega)
      obtain ⟨hf, hc⟩ := blocked G hz
      have ht : walk G k S v a = .ret (if G v = [] then a else 0) := by
        cases k <;> simp [walk, hp]
      rw [ht, Within, mean, hc]
      have hle := Nat.le_mul_of_pos_right a (one_le_orders S)
      by_cases hg : G v = [] <;> simp [hg, hf, hle]

theorem all_spec (G : Graph n) (hs : Simple G) :
    edges G ≤ n * (n - 1) ∧ Finite (AllTrails G) ∧
    (∀ v, Guarantees (fromVertex G v) (Nat.card (Trail G G v))
      (edges G) (n - 1) (orders G)) ∧
    Guarantees (fromAll G) (Nat.card (AllTrails G))
      (edges G + 1) n (n * orders G) := by
  have root (v : Fin n) (a : ℕ) :=
    walk_spec G (edges G) G v a hs (fun _ => List.Subset.refl _) rfl
  let : ∀ v, Finite (Trail G G v) := fun v => (root v 1).1
  refine ⟨?_, inferInstance, ?_, ?_⟩
  · calc
      edges G ≤ ∑ _v : Fin n, (n - 1) := Finset.sum_le_sum (fun v _ => hs.degree v)
      _ = n * (n - 1) := by simp
  · intro v
    obtain ⟨_, hc, hu⟩ := root v 1
    apply guarantees_of_mean
    · simpa [fromVertex] using hc
    · simpa [fromVertex] using hu
  · apply guarantees_of_mean
    · unfold fromAll
      split
      · rw [Within]
        exact ⟨Nat.succ_pos _, le_rfl,
          fun v => (root v n).2.1.enlarge le_rfl (Nat.sub_le n 1)⟩
      · rw [Within]
        exact Nat.zero_le _
    · unfold fromAll
      split
      · rename_i hn
        have h := draw_mean hn (fun v => walk G (edges G) G v n)
          (fun v => Trail G G v) 1 (by
            intro v
            rw [one_mul]
            exact (root v n).2.2)
        simpa [AllTrails] using h
      · rename_i hn
        have hz : n = 0 := by omega
        subst n
        simp [mean, AllTrails]

end OMA.S_mo_60829_c2

theorem OMA.solution : type_of% @OMA.S_mo_60829_c2.main :=
  fun _ G hs => OMA.S_mo_60829_c2.all_spec G hs
