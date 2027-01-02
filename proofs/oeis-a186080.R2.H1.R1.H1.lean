import OMAReductions.R_oeis_a186080_R2_H1_R1

open Nat
private theorem carry_identity (A B : List ℕ) (c : ℕ) (hl : A.length = B.length)
    (hb : ∀ b ∈ B, b < 10) (he : c + ofDigits 10 A = ofDigits 10 B) :
    ∃ u t : ℕ, 10 * ofDigits 10 A.reverse + 10 ^ A.length * c =
      10 * ofDigits 10 B.reverse + 990 * t ∧
      A.sum + c = B.sum + 9*u ∧ u ≤ t ∧ (u = 0 → t = 0) := by
  induction A generalizing B c with
  | nil =>
    cases B with
    | nil => simp at he; exact ⟨0,0, by simp [he], by simp [he]⟩
    | cons => simp at hl
  | cons a A ih =>
    cases B with
    | nil => simp at hl
    | cons b B =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have h := hb b (by simp)
      rw [ofDigits_cons, ofDigits_cons] at he
      let q := (c+a)/10
      have hq : c+a = b+10*q := by dsimp [q]; omega
      have htail : q + ofDigits 10 A = ofDigits 10 B := by omega
      obtain ⟨u, t, ht, hu, hle, hz⟩ := ih B q hl (fun x hx => hb x (by simp [hx])) htail
      have haux : ∃ w, 10^A.length*q = 10*w ∧ q ≤ w ∧ (q = 0 → w = 0) := by
        cases A with
        | nil =>
          have hzB := List.length_eq_zero_iff.mp hl.symm
          simp [hzB] at htail
          exact ⟨0, by simp [htail]⟩
        | cons x xs =>
          refine ⟨10^xs.length*q, by rw [List.length_cons, pow_succ]; ring, ?_, by intro h; simp [h]⟩
          exact Nat.le_mul_of_pos_left _ (by positivity)
      obtain ⟨w,hw,hwq,hw0⟩ := haux
      refine ⟨u+q, t+w, ?_, ?_, by omega, ?_⟩
      · rw [ofDigits_reverse_cons, ofDigits_reverse_cons, List.length_cons, ← hl, pow_succ]
        linear_combination ht + (10 * 10^A.length) * hq + 99 * hw
      · rw [List.sum_cons, List.sum_cons]; omega
      · intro hzero; rw [hz (by omega), hw0 (by omega), Nat.zero_add]

-- Adapt the fourfold convolution in the parent to arbitrary bases and reversed input.
private theorem value_ofFn {m : ℕ} (a : Fin m → ℕ) (b : ℕ) :
    Nat.ofDigits b (List.ofFn a) = ∑ i, a i * b ^ i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring


private theorem fourfold {d : ℕ} (a : Fin (d+1) → ℕ) :
    ∃ L : List ℕ, L.length = 4*d+1 ∧
    ofDigits 10 L = (ofDigits 10 (List.ofFn a))^4 ∧
    ofDigits 10 L.reverse = (ofDigits 10 (List.ofFn a).reverse)^4 ∧
    L.sum = (List.ofFn a).sum^4 := by
  let Q := Fin (d+1) × Fin (d+1) × Fin (d+1) × Fin (d+1)
  let idx (t : Q) : ℕ := t.1.val+t.2.1.val+t.2.2.1.val+t.2.2.2.val
  let w (t : Q) : ℕ := a t.1*a t.2.1*a t.2.2.1*a t.2.2.2
  let C (j : ℕ) : ℕ := ∑ t : Q, if idx t = j then w t else 0
  have bound (t : Q) : idx t < 4*d+1 := by
    have := t.1.isLt
    have := t.2.1.isLt
    have := t.2.2.1.isLt
    have := t.2.2.2.isLt
    dsimp [idx]; omega
  let c : Fin (4*d+1) → ℕ := fun j => C j.val
  have eval (b : ℕ) (f : Fin (d+1) → ℕ) (g : Fin (4*d+1) → ℕ)
      (hg : ∀ j, g j = ∑ t : Q, if idx t=j.val then f t.1*f t.2.1*f t.2.2.1*f t.2.2.2 else 0) :
      ofDigits b (List.ofFn g) = (ofDigits b (List.ofFn f))^4 := by
    let W (t : Q) := f t.1*f t.2.1*f t.2.2.1*f t.2.2.2
    rw [value_ofFn, value_ofFn]
    simp_rw [hg]
    change (∑ j : Fin (4*d+1), (∑ t : Q, if idx t=j.val then W t else 0)*b^j.val) = _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t : Q, W t*b^(idx t) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single (⟨idx t, bound t⟩ : Fin (4*d+1))]
        · simp
        · intro i _ hi
          have hij : idx t ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [hij]
        · simp
      _ = (∑ i, f i*b^i.val)^4 := by
        simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
          Fintype.sum_prod_type, Q, idx, W, pow_add]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro m _
        ring
  have rev {n : ℕ} (f : Fin n → ℕ) : (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  have one (L : List ℕ) : ofDigits 1 L = L.sum := by
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih]
  refine ⟨List.ofFn c, by simp, eval 10 a c (fun _ => rfl), ?_, ?_⟩
  · rw [rev, rev]
    apply eval
    intro j
    let e : Q ≃ Q := Fin.revPerm.prodCongr (Fin.revPerm.prodCongr (Fin.revPerm.prodCongr Fin.revPerm))
    apply Fintype.sum_equiv e
    rintro ⟨i₀,i₁,i₂,i₃⟩
    change (if _ = j.rev.val then _ else 0) =
      (if i₀.rev.val+i₁.rev.val+i₂.rev.val+i₃.rev.val=j.val then
        a i₀.rev.rev*a i₁.rev.rev*a i₂.rev.rev*a i₃.rev.rev else 0)
    simp only [Fin.val_rev, Fin.rev_rev]
    dsimp [idx,w]
    split <;> split <;> first | rfl | omega
  · rw [← one, ← one (List.ofFn a)]
    exact eval 1 a c (fun _ => rfl)

theorem OMA.solution : OMA.R_oeis_a186080_R2_H1_R1.H1 := by
  intro k d s hl hm
  let a : Fin (d+1) → ℕ := fun i => (digits 10 k)[i.val]'(by omega)
  have ha : List.ofFn a = digits 10 k := by
    apply List.ext_getElem (by simpa using hl.symm)
    intro i _ _
    simp only [List.getElem_ofFn, a]
  obtain ⟨L,hlen,hv,hr,hs⟩ := fourfold a
  rw [ha, ofDigits_digits] at hv
  rw [ha] at hr hs
  let A := L ++ List.replicate s 0
  have hA : ofDigits 10 A = k^4 := by simp [A,hv]
  have hR : ofDigits 10 A.reverse = 10^s * (ofDigits 10 (digits 10 k).reverse)^4 := by
    simp [A,List.reverse_append, ofDigits_append, hr]
  have hS : A.sum = (digits 10 k).sum^4 := by simp [A, List.sum_replicate, hs]
  obtain ⟨u,t,h,h',hle,hz⟩ := carry_identity A (digits 10 (k^4)) 0
    (by simp [A,hlen,hm]) (fun _ hx => digits_lt_base (by decide) hx)
    (by rw [zero_add,hA,ofDigits_digits])
  rw [hR] at h
  rw [hS] at h'
  exact ⟨u,t, by omega, by omega, hle,hz⟩

