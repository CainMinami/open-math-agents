import OMAStatements.S_oeis_a126237_c2
open OMA.S_oeis_a126237_c2

private theorem bounds {s : Multiset (ℕ × ℕ)} (h : Huffman s) :
    ∀ m : ℕ, 0 < m → (∀ p ∈ s, m ≤ p.1) →
    ∀ x ∈ s, ∀ y ∈ s, (x.1 < y.1 → y.2 ≤ x.2) ∧
      (y.1 < x.1 + m → x.2 ≤ y.2 + 1) ∧ (y.1 ≤ x.1 + m → x.2 ≤ y.2 + 2) := by
  induction h with
  | root w => simp
  | merge a b d s hab least next ih =>
    intro m pos hm x hx y hy
    have ma : m ≤ a := hm _ (Multiset.mem_cons_self _ _)
    have lower : ∀ p ∈ ((a+b,d) ::ₘ s), b ≤ p.1 := by
      intro p hp
      rcases Multiset.mem_cons.mp hp with rfl | hp
      · simp
      · exact least p hp
    specialize ih b (by omega) lower
    have step : ∀ z ∈ s, ∀ t : ℕ, a ≤ t → t ≤ b → (t < z.1 → z.2 ≤ d+1) ∧ (z.1 < t+m → d+1 ≤ z.2+1) ∧
        (z.1 ≤ t+m → d+1 ≤ z.2+2) ∧ z.2 ≤ d+2 := by
      intro z hz t hat htb
      have := least z hz
      have hz' : z ∈ (a+b,d) ::ₘ s := Multiset.mem_cons_of_mem hz
      have hp := Multiset.mem_cons_self (a+b,d) s
      have f := ih z hz' _ hp
      have g := ih _ hp z hz'
      dsimp at f g
      omega
    simp only [Multiset.mem_cons] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy <;>
      try dsimp
    · omega
    · omega
    · have := step y hy a le_rfl hab
      omega
    · omega
    · omega
    · have := step y hy b hab le_rfl
      omega
    · have hx1 := least x hx
      have := step x hx b hab le_rfl
      omega
    · have hx1 := least x hx
      have := step x hx b hab le_rfl
      omega
    · have := ih x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy)
      omega

private theorem adjacent {n : ℕ} {b : ℕ → ℕ} (hc : Code n b)
    (i : ℕ) (lo : 1 ≤ i) (hi : i < n) :
    b (i+1) ≤ b i ∧ b i ≤ b (i+1)+1 := by
  obtain ⟨d,h1,h2,h3,h⟩ := hc
  let s := (Finset.Icc 4 n).val.map fun k => (k,b k)
  have low : ∀ p ∈ ((6,d) ::ₘ s), 4 ≤ p.1 := by
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · norm_num
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp
    exact (Finset.mem_Icc.mp (Finset.mem_val.mp hj)).1
  have mem : ∀ j, 4 ≤ j → j ≤ n → (j,b j) ∈ ((6,d) ::ₘ s) := by
    intro j hj hjn
    exact Multiset.mem_cons_of_mem (Multiset.mem_map.mpr
      ⟨j, Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hj,hjn⟩), rfl⟩)
  have H := bounds h 4 (by decide) low
  by_cases small : i ≤ 2
  · interval_cases i <;> norm_num <;> omega
  by_cases eq : i = 3
  · subst i
    have t := H _ (mem 4 le_rfl hi) _ (Multiset.mem_cons_self _ _)
    norm_num at t ⊢
    omega
  have t := H _ (mem i (by omega) (by omega)) _ (mem (i+1) (by omega) hi)
  dsimp at t
  omega

private theorem full {n : ℕ} {b : ℕ → ℕ} (hc : Code n b)
    (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) :
    lengths j b = Finset.Icc (b j) (b 1) := by
  induction j, hj using Nat.le_induction with
  | base => simp [lengths]
  | succ j hj ih =>
    have step := adjacent hc j hj hn
    have prev := ih (by omega)
    have top : b j ≤ b 1 := by
      have h : b j ∈ lengths j b := Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj,le_rfl⟩)
      rw [prev] at h
      exact (Finset.mem_Icc.mp h).2
    have e : Finset.Icc 1 (j+1) = insert (j+1) (Finset.Icc 1 j) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    unfold lengths at prev ⊢
    rw [e, Finset.image_insert, prev]
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a126237_c2.main := by
  intro n b hn hc
  have h := full hc n (by omega) le_rfl
  have r : rowLength n b = b 1 - b n := by
    unfold rowLength
    rw [h, Nat.card_Icc]
    omega
  refine ⟨h,r,?_⟩
  intro hmin hmax
  rw [r,hmin,hmax]
  split
  · next he =>
      obtain ⟨k,hk⟩ := he
      have pos : 0 < 2^k := by positivity
      have large : 2 ≤ 2^k := by omega
      have a : Nat.log 2 (2*n/3) = k := by
        apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num only [pow_succ] <;> omega
      have c : Nat.log 2 (2*(n+1)/3) = k+1 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num only [pow_succ] <;> omega
      omega
  · next he =>
      let k := Nat.log 2 (2*n/3)
      have hl : 2^k ≤ 2*n/3 := Nat.pow_log_le_self 2 (by omega)
      have hu : 2*n/3 < 2^(k+1) := Nat.lt_pow_succ_log_self (by norm_num) _
      rw [pow_succ] at hu
      have ne : n ≠ 3*2^k-1 := fun (eq : n = 3*2^k-1) => he ⟨k,eq⟩
      have c : Nat.log 2 (2*(n+1)/3) = k := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · omega
        · rw [pow_succ]
          omega
      rw [c]
      exact Nat.add_sub_cancel _ _
