import OMAStatements.S_mo_368450_c2

open Finset Polynomial OMA.S_mo_368450_c2

private theorem countWords {q : ℕ} (d : Fin q → ℕ) (n t : ℕ) :
    #{w : Fin n → Fin q | total d w = t} = (tickets d ^ n).coeff t := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n => Fin q)
    (fun _ j => (X : ℕ[X]) ^ d j)
  simp only [prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum] at h
  unfold tickets total
  rw [h, finsetSum_coeff]
  simp only [coeff_X_pow, sum_boole, Nat.cast_id]
  simp [eq_comm]

private theorem headCount {q n : ℕ} (d : Fin q → ℕ) (t : ℕ) (j : Fin q) :
    #{w : Fin (n + 1) → Fin q | total d w = t ∧ w 0 = j} =
      if d j ≤ t then (tickets d ^ n).coeff (t - d j) else 0 := by
  let e := Fin.consEquiv (n := n) (fun _ => Fin q)
  have h := e.sum_comp (fun w => if total d w = t ∧ w 0 = j then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type] at h
  simp only [sum_boole, Nat.cast_id] at h
  rw [← h, sum_eq_single j]
  · change #{w : Fin n → Fin q | total d (Fin.cons j w) = t ∧
        (Fin.cons j w : Fin (n+1) → Fin q) 0 = j} = _
    have ht (w : Fin n → Fin q) :
        total d (Fin.cons j w) = d j + total d w := by
      unfold total
      rw [Fin.sum_univ_succ]
      simp
    split_ifs with hj
    · rw [← countWords]
      congr 1
      ext w
      simp [ht]
      omega
    · have hn (w : Fin n → Fin q) : d j + total d w ≠ t := by omega
      simp [ht, hn]
  · intro i _ hi
    simp [e, Fin.consEquiv, hi]
  · simp

private theorem graphLaw {n m : ℕ} {a : Fin n → ℕ} (s : Wiring m a) :
    degree (endpoint s) = a ∧
    (∑ b, (X : ℕ[X]) ^ (degree (endpoint s) (endpoint s b) - 1)) =
      derivative (∑ i, (X : ℕ[X]) ^ a i) := by
  have hd : degree (endpoint s) = a := by
    funext i
    have h := s.sum_comp (fun z => if z.1 = i then (1 : ℕ) else 0)
    rw [Fintype.sum_sigma] at h
    have hsum (k : Fin n) :
        (∑ _ : Fin (a k), if k = i then (1 : ℕ) else 0) =
          if k = i then a k else 0 := by
      by_cases hk : k = i <;> simp [hk]
    change (∑ b, if (s b).1 = i then (1 : ℕ) else 0) =
      ∑ k, ∑ _ : Fin (a k), if k = i then (1 : ℕ) else 0 at h
    simp only [hsum, sum_ite_eq', mem_univ, if_true] at h
    rw [sum_boole, Nat.cast_id] at h
    refine Eq.trans ?_ h
    apply congrArg Finset.card
    ext b
    constructor <;> intro hb <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
  refine ⟨hd, ?_⟩
  rw [hd]
  change (∑ b, (X : ℕ[X]) ^ (a (s b).1 - 1)) = _
  rw [s.sum_comp (fun z => (X : ℕ[X]) ^ (a z.1 - 1)), Fintype.sum_sigma, map_sum]
  simp [derivative_X_pow, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_368450_c2.main := by
  intro q n m d hp good Z
  have hc : #{w | good w} = Z := countWords d (n+1) (2*m)
  refine ⟨hc, ?_, headCount d (2*m), ?_, ?_⟩
  · intro r
    let bad : Finset (Fin (n+1) → Fin q) := {w | ¬ good w}
    have hb : bad.card = q ^ (n+1) - Z := by
      have h := card_filter_add_card_filter_not (s := univ) good
      rw [hc, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
      change Z + bad.card = _ at h
      omega
    have he : (univ.filter fun u : Fin r → Fin (n+1) → Fin q => ∀ i, ¬ good (u i)) =
        Fintype.piFinset (fun _ : Fin r => bad) := by
      ext u
      simp [Fintype.mem_piFinset, bad]
    rw [he, Fintype.card_piFinset]
    simp [hb]
  · have h : 0 < #{w | good w} := hc.symm ▸ (show 0 < Z from hp)
    obtain ⟨w, hw⟩ := card_pos.mp h
    exact ⟨w, (mem_filter.mp hw).2⟩
  · intro w hw
    have he : Fintype.card (Fin m × Bool) = Fintype.card (Σ i, Fin (d (w i))) := by
      change (∑ i, d (w i)) = 2 * m at hw
      simp [Fintype.card_sigma, hw, mul_comm]
    refine ⟨?_, fun s => graphLaw s⟩
    exact (Fintype.card_equiv (Fintype.equivOfCardEq he)).trans (by simp [mul_comm])
