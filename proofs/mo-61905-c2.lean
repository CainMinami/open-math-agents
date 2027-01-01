import OMAStatements.S_mo_61905_c2

open OMA.S_mo_61905_c2 Finset
namespace Dance61905

variable {n : ℕ}

private lemma persists {L : List (Frame n)} {i j : Fin n} (h : meet L i j)
    (p : Frame n) : meet (p :: L) i j := by
  obtain ⟨q,hq,e⟩ := h
  exact ⟨q, by simp_all only [List.mem_cons]; tauto, e⟩

private lemma step (L : List (Frame n)) (q : Frame n) (a b : Fin n)
    (hd : ∀ x, Nat.dist (q x).val (current L x).val ≤
      (if x = a then 1 else 0) + (if x = b then 1 else 0)) :
    cost (q :: L) ≤ cost L + 2 := by
  unfold cost
  simp only [travel, sum_add_distrib]
  have h := sum_le_sum (s := univ) (fun x _ => hd x)
  rw [sum_add_distrib] at h
  simp at h
  omega

private lemma tour (i : Fin n) (d : ℕ) (L : List (Frame n))
    (hi : (current L i).val + d < n)
    (hu : ∀ j : Fin n, (current L i).val < j.val → current L j = j) :
    ∃ D : List (Frame n), current D = current L ∧ cost D ≤ cost L + 4*d ∧
      (∀ a b, meet L a b → meet D a b) ∧
      ∀ j : Fin n, (current L i).val < j.val →
        j.val ≤ (current L i).val + d + 1 → meet D i j := by
  have now (j : Fin n) (hj : (current L i).val < j.val)
      (he : j.val ≤ (current L i).val + 1) : meet L i j := by
    refine ⟨current L, ?_, ?_⟩
    · cases L <;> simp [current]
    · rw [hu j hj]; unfold Nat.dist; omega
  induction d generalizing L with
  | zero => exact ⟨L,rfl,by simp,fun _ _ h => h,now⟩
  | succ d ih =>
    let b : Fin n := ⟨(current L i).val + 1, by omega⟩
    have eb : b.val = (current L i).val + 1 := rfl
    have hb := hu b (by omega)
    let q : Frame n := current L * Equiv.swap i b
    have qi : q i = b := by simp [q,hb]
    have qb : q b = current L i := by simp [q]
    have same (x : Fin n) (ha : x ≠ i) (hc : x ≠ b) : q x = current L x := by
      simp [q, Equiv.swap_apply_of_ne_of_ne ha hc]
    have bound (x : Fin n) : Nat.dist (q x).val (current L x).val ≤
        (if x = i then 1 else 0) + (if x = b then 1 else 0) := by
      by_cases a : x = i
      · rw [a,qi]; unfold Nat.dist; split_ifs <;> omega
      by_cases c : x = b
      · rw [c,qb,hb]; unfold Nat.dist; split_ifs <;> omega
      rw [same x a c]; simp
    have tailQ : ∀ j : Fin n, (q i).val < j.val → q j = j := by
      intro j hj
      rw [qi] at hj
      have hj' := hu j (by omega)
      have ji : j ≠ i := by
        intro e
        rw [e] at hj' hj
        omega
      exact (same j ji (by omega)).trans hj'
    obtain ⟨D,hD,hc,hkeep,hm⟩ := ih (q :: L)
      (by simp only [current,qi]; omega) tailQ (by
        intro j hj he
        refine ⟨q, by simp, ?_⟩
        simp only [current] at hj he
        rw [tailQ j hj]; unfold Nat.dist; omega)
    change current D = q at hD
    simp only [current] at hm
    have back := step D (current L) i b (by
      intro x
      rw [hD,Nat.dist_comm]
      exact bound x)
    have forward := step L q i b bound
    refine ⟨current L :: D,rfl,by omega,fun a b h => persists (hkeep a b (persists h q)) _,?_⟩
    intro j hj hj'
    apply persists
    by_cases e : j.val ≤ (current L i).val + 1
    · exact hkeep i j (persists (now j hj e) q)
    · rw [qi] at hm
      exact hm j (by omega) (by omega)

private def up (i : Fin n) : List (Frame n) → ℕ
  | [] => 0
  | p :: L => ((p i).val - (current L i).val) + up i L

private def down (i : Fin n) : List (Frame n) → ℕ
  | [] => 0
  | p :: L => ((current L i).val - (p i).val) + down i L

private lemma limits (i : Fin n) (L : List (Frame n)) :
    up i L + down i L = travel i L ∧
    ∀ p ∈ (1 : Frame n) :: L, (p i).val ≤ i.val + up i L ∧
      i.val ≤ (p i).val + down i L := by
  induction L with
  | nil => simp [up,down,travel]
  | cons q L ih =>
    have h := ih.2 (current L) (by cases L <;> simp [current])
    simp only [up,down,travel,Nat.dist]
    refine ⟨by have := ih.1; omega, ?_⟩
    intro p hp
    by_cases e : p = q
    · subst p; omega
    have := ih.2 p (by simp only [List.mem_cons] at hp ⊢; tauto)
    omega

private lemma sub_sum {m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (g : Fin n → ℕ) : ∑ i, g (f i) ≤ ∑ j, g j := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

private lemma lower (r : ℕ) (D : List (Frame n)) (h : feasible r D) :
    (n - 1) * (min r (n - 1) - 1) ≤ 4 * cost D := by
  let s := min r (n - 1)
  change (n - 1) * (s - 1) ≤ _
  by_cases hs : s ≤ 1
  · simp [Nat.sub_eq_zero_of_le hs]
  let k := s / 2 + 1
  have sk : k ≤ r := by unfold k s at *; omega
  have nk : n - 1 ≤ 2 * (n - k) := by unfold k s at *; omega
  have ks : s - 1 ≤ 2 * (k - 1) := by unfold k; omega
  let a : Fin (n-k) → Fin n := fun i => ⟨i.val,by omega⟩
  let b : Fin (n-k) → Fin n := fun i => ⟨i.val+k,by omega⟩
  have ha : Function.Injective a := by intro i j e; simpa [a,Fin.ext_iff] using e
  have hb : Function.Injective b := by intro i j e; simpa [b,Fin.ext_iff] using e
  have each (i : Fin (n-k)) : k - 1 ≤ up (a i) D + down (b i) D := by
    have e : (b i).val = (a i).val + k := rfl
    have pos : 0 < k := Nat.succ_pos _
    obtain ⟨p,hp,eq⟩ := h (a i) (b i) (by omega) (by omega)
    have x := ((limits (a i) D).2 p hp).1
    have y := ((limits (b i) D).2 p hp).2
    unfold Nat.dist at eq
    omega
  have total := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
  have t := total.trans (Nat.add_le_add (sub_sum a ha (fun i => up i D))
    (sub_sum b hb (fun i => down i D)))
  rw [← sum_add_distrib] at t
  simp_rw [(fun i => (limits i D).1)] at t
  calc
    _ ≤ (2 * (n-k)) * (2 * (k-1)) := Nat.mul_le_mul nk ks
    _ = 4 * ((n-k) * (k-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 t

private lemma build (r m : ℕ) (hm : m ≤ n - 1) :
    ∃ L : List (Frame n), current L = 1 ∧
      cost L ≤ 4 * m * (min r (n - 1) - 1) ∧
      ∀ i j : Fin n, i.val < m → i < j → j.val - i.val ≤ r → meet L i j := by
  induction m with
  | zero => exact ⟨[],rfl,by simp [cost,travel],by intros; omega⟩
  | succ m ih =>
    obtain ⟨L,hL,hc,hmL⟩ := ih (by omega)
    let i : Fin n := ⟨m,by omega⟩
    let d := min (min r (n-1) - 1) (n-1-m)
    have ei : (current L i).val = m := by rw [hL]; rfl
    obtain ⟨D,hD,hd,hkeep,hmeet⟩ := tour i d L (by unfold d; omega)
      (by intro j _; rw [hL]; rfl)
    refine ⟨D,hD.trans hL,?_,?_⟩
    · rw [Nat.mul_succ,Nat.add_mul]
      unfold d at hd
      omega
    intro a b ha ab hr
    by_cases h : a.val < m
    · exact hkeep a b (hmL a b h ab hr)
    have e : a = i := Fin.ext (show a.val = m by omega)
    subst a
    have hi : i.val = m := rfl
    apply hmeet b
    · omega
    · unfold d; omega

end Dance61905

open Dance61905

theorem OMA.solution : type_of% @OMA.S_mo_61905_c2.main := by
  intro n r
  obtain ⟨L,_,hc,h⟩ := build (n := n) r (n-1) le_rfl
  refine ⟨L,fun i j ij hr => h i j (by omega) ij hr,hc,?_⟩
  intro D hf
  have lo := lower r D hf
  rw [Nat.mul_assoc] at hc
  exact ⟨lo,by omega⟩
