import OMAStatements.S_mse_4934709_c2

open OMA.S_mse_4934709_c2

theorem OMA.solution : type_of% @OMA.S_mse_4934709_c2.main := by
  classical
  have coord (v : Fin 3 → ℝ) (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have eq_of_coord (p v : Fin 3 → ℝ) (i : Fin 3) (hi : v i ≠ 0)
      (q r : Fin 3 → Fin 3) (hq : OnLine p v q) (hr : OnLine p v r)
      (h : q i = r i) : q = r := by
    obtain ⟨t, ht⟩ := hq
    obtain ⟨s, hs⟩ := hr
    have hp : p i + t * v i = p i + s * v i := by
      rw [← ht i, ← hs i, h]
    have hts : t = s := mul_right_cancel₀ hi (add_left_cancel hp)
    funext j
    have hj : ((q j : ℕ) : ℝ) = ((r j : ℕ) : ℝ) := by
      rw [ht j, hs j, hts]
    apply Fin.ext
    exact_mod_cast hj
  constructor
  · intro p v hv
    obtain ⟨i, hi⟩ := coord v hv
    have h := Nat.card_le_card_of_injective
      (fun q : {q : Fin 3 → Fin 3 // OnLine p v q} => q.val i)
      (fun a b hab => Subtype.ext (eq_of_coord p v i hi a.val b.val a.property b.property hab))
    simpa [Nat.card_eq_fintype_card] using h
  · intro m p v hv hc
    choose k hk using hc
    choose i hi using fun j => coord (v j) (hv j)
    let f (q : Fin 3 → Fin 3) : Fin m × Fin 3 := (k q, q (i (k q)))
    have hf : Function.Injective f := by
      intro a b hab
      have h₁ : k a = k b := congrArg Prod.fst hab
      have h₂ : a (i (k a)) = b (i (k b)) := congrArg Prod.snd hab
      exact eq_of_coord (p (k a)) (v (k a)) (i (k a)) (hi (k a)) a b
        (hk a) (by rw [h₁]; exact hk b) (by rw [h₂, h₁])
    have h := Nat.card_le_card_of_injective f hf
    have h' : 27 ≤ m * 3 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using h
    omega
