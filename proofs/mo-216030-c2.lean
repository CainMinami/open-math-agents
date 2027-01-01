import OMAStatements.S_mo_216030_c2
open Filter Finset Topology OMA.S_mo_216030_c2
open scoped Classical

namespace Odds

private def residue (m a t : ℕ) (i : Bool) (b : ℕ) : Prop :=
  if i then (a * t) * b ≡ 1 [MOD m] else a * t ≡ b [MOD m]

private noncomputable def remB (m a t : ℕ) (i : Bool) : ℕ :=
  if h : ∃ b, residue m a t i b then h.choose % m else 0

private lemma recover {m a t b : ℕ} {i : Bool} (h : residue m a t i b) :
    remB m a t i = b % m := by
  have e : ∃ x, residue m a t i x := ⟨b,h⟩
  rw [remB, dif_pos e]
  have g := e.choose_spec
  change e.choose ≡ b [MOD m]
  cases i <;> simp [residue] at g h
  · exact g.symm.trans h
  · exact Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_of_mul_modEq_one b h).symm (g.trans h.symm)

private lemma lower (r : Bool) (n : ℕ) (hn : 16 ≤ n) :
    (n / 4)^3 ≤ (sample r n).card := by
  let d := n / 4
  have hd : 4 ≤ d := by unfold d; omega
  have hu : 4*d ≤ n := by unfold d; omega
  let s := Icc (3*d+1) (4*d) ×ˢ Icc (d+1) (2*d) ×ˢ Icc (d+1) (2*d)
  have hs : s ⊆ sample r n := by
    rintro ⟨m,a,b⟩ h
    simp only [s, mem_product, mem_Icc] at h
    simp only [sample, mem_filter, mem_product, mem_Icc]
    have hp := Nat.mul_le_mul h.2.1.1 h.2.2.1
    have : 4*d < a*b := by nlinarith
    grind
  have hcard : s.card = d^3 := by
    have h1 : 4*d+1-(3*d+1) = d := by omega
    have h2 : 2*d+1-(d+1) = d := by omega
    simp only [s, card_product, Nat.card_Icc, h1, h2]
    ring
  exact hcard ▸ card_le_card hs

private lemma upper (r : Bool) {c : ℝ} (hc : 1 ≤ c) (n k : ℕ) (hk : 0 < k) :
    ((sample r n).filter fun (m,a,b) => hit c m a b).card ≤
      n / k * (n*n) + n * (n * (⌈Real.log n ^ c⌉₊ * (k * 2))) := by
  let L := ⌈Real.log n ^ c⌉₊
  let small := Icc 1 (n/k) ×ˢ Icc 1 n ×ˢ Icc 1 n
  let codes := Icc 1 n ×ˢ Icc 1 n ×ˢ range L ×ˢ range k ×ˢ (univ : Finset Bool)
  let f : ℕ × ℕ × ℕ × ℕ × Bool → ℕ × ℕ × ℕ :=
    fun (m,a,t,q,i) => (m,a,remB m a t i + m*q)
  have sub : ((sample r n).filter fun (m,a,b) => hit c m a b) ⊆
      small ∪ codes.image f := by
    rintro ⟨m,a,b⟩ h
    simp only [sample, mem_filter, mem_product, mem_Icc, hit] at h
    obtain ⟨⟨⟨hm,ha,hb⟩,_⟩,_,t,_,ht,hor⟩ := h
    apply mem_union.mpr
    by_cases hsm : m ≤ n/k
    · exact Or.inl (mem_product.mpr ⟨mem_Icc.mpr ⟨hm.1,hsm⟩,
        mem_product.mpr ⟨mem_Icc.mpr ha,mem_Icc.mpr hb⟩⟩)
    right
    have hq : b/m < k := by
      apply (Nat.div_lt_iff_lt_mul hm.1).mpr
      rw [mul_comm]
      exact lt_of_le_of_lt hb.2 ((Nat.div_lt_iff_lt_mul hk).mp (lt_of_not_ge hsm))
    have hl : t < L := by
      apply Nat.lt_ceil.mpr
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
      exact ht.trans_le (Real.rpow_le_rpow (Real.log_nonneg hm')
        (Real.log_le_log (by linarith) (by exact_mod_cast hm.2)) (by linarith))
    obtain ⟨i,hi⟩ : ∃ i, residue m a t i b := by
      rcases hor with h | h
      · exact ⟨true, by simpa [residue, mul_right_comm a b t] using h⟩
      · exact ⟨false, by simpa [residue] using h.2⟩
    refine mem_image.mpr ⟨(m,a,t,b/m,i), ?_, ?_⟩
    · simp [codes,hm,ha,hl,hq]
    · simp only [f, recover hi, Nat.mod_add_div]
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans ?_))
  simp [small,codes,L,Nat.card_Icc]

private lemma slow (c : ℝ) (D : ℕ) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, D * ⌈Real.log n ^ c⌉₊ ≤ n := by
  have hlog : (fun x : ℝ => Real.log x ^ c) =o[atTop] (fun x => x) := by
    simpa using isLittleO_log_rpow_rpow_atTop c (show (0 : ℝ) < 1 by norm_num)
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have he := (hlog.def (show 0 < 1 / (2 * (D : ℝ)) by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop (2*D)]
    with n h hn
  have hn' : 2 * (D : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := Real.rpow_nonneg (Real.log_nonneg h1) c
  simp only [Real.norm_eq_abs, abs_of_nonneg hp, Nat.abs_cast] at h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
  have ht := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hp).le hd'.le
  exact_mod_cast (show (D : ℝ) * ↑⌈Real.log n ^ c⌉₊ ≤ n by linarith)

private lemma bound (r : Bool) {c : ℝ} (hc : 1 ≤ c) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) * probability c r n ≤ 1024 := by
  filter_upwards [slow c (2*k*k) (by positivity), eventually_ge_atTop 16] with n hl hn
  let L := ⌈Real.log n ^ c⌉₊
  let s := sample r n
  let u := s.filter fun (m,a,b) => hit c m a b
  have hs : 0 < s.card := lt_of_lt_of_le (pow_pos (show 0 < n/4 by omega) _) (lower r n hn)
  have hu : k * u.card ≤ 1024 * s.card := by
    calc
      _ ≤ k * (n/k * (n*n) + n * (n * (L * (k*2)))) :=
        Nat.mul_le_mul_left k (upper r hc n k hk)
      _ = (n/k*k)*(n*n) + (2*k*k*L)*(n*n) := by ring
      _ ≤ n*(n*n) + n*(n*n) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self n k))
          (Nat.mul_le_mul_right _ hl)
      _ = 2*n^3 := by ring
      _ ≤ 2*(8*(n/4))^3 := by gcongr; omega
      _ = 1024*(n/4)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (lower r n hn)
  change (k : ℝ) * ((u.card : ℝ) / s.card) ≤ 1024
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast hu

lemma limit (r : Bool) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (probability c r) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt (1024 / ε)
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  filter_upwards [bound r hc k (by exact_mod_cast hk')] with n h
  have hp : 0 ≤ probability c r n := by unfold probability; dsimp; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact lt_of_mul_lt_mul_left (h.trans_lt ((div_lt_iff₀ hε).mp hk)) hk'.le

end Odds

theorem OMA.solution : type_of% @OMA.S_mo_216030_c2.main := by
  intro c hc
  exact ⟨Odds.limit true hc, Odds.limit false hc⟩
