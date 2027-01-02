import OMAStatements.S_oeis_a140427_c2

open OMA.S_oeis_a140427_c2
open Finset Complex
namespace BinaryCodes

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
variable {n : ℕ}

def bits (n : ℕ) := ∑ i ∈ range n, digit 23 i

lemma bits_add (n : ℕ) : bits (n + 8) = bits n + 4 := by
  unfold bits
  rw [Nat.add_comm, sum_range_add]
  have h : ∀ i, digit 23 (8 + i) = digit 23 i := by
    intro i
    unfold digit
    rw [show (8 + i) % 8 = i % 8 by omega]
  simp_rw [h]
  rw [show (∑ i ∈ range 8, digit 23 i) = 4 by decide, Nat.add_comm]

lemma earliest : (List.range 256).find? isDeBruijn = some 23 := by
  decide +kernel

noncomputable section

/- 在双偶码的各个频率上计算函数 1 + Re(i^weight) 的 Walsh 变换。 -/
lemma binary : ∀ a : F, a = 0 ∨ a = 1 := by decide

def sgn (a b : F) : ℝ := if a = 1 ∧ b = 1 then -1 else 1

def walsh (x c : V n) : ℝ := ∏ j, sgn (x j) (c j)

def phase (x : V n) : ℂ := I ^ weight x

lemma sgn_add (a b c : F) : sgn a (b + c) = sgn a b * sgn a c := by
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    rcases binary c with rfl | rfl <;> simp only [show (1 : F) + 1 = 0 by decide, zero_add, add_zero] <;> norm_num [sgn]

lemma walsh_add (x c d : V n) : walsh x (c+d) = walsh x c * walsh x d := by
  simp [walsh, sgn_add, prod_mul_distrib]

lemma phase_prod (x : V n) : phase x = ∏ j, I ^ (x j).val := by
  rw [phase, weight, ← prod_pow_eq_pow_sum]

lemma phase_bit (a b : F) :
    I ^ (a+b).val = (sgn a b : ℂ) * I ^ a.val * I ^ b.val := by
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    simp only [show (1 : F) + 1 = 0 by decide, zero_add, add_zero,
      show (0 : F).val = 0 by rfl, show (1 : F).val = 1 by rfl] <;>
      norm_num [sgn, Complex.I_mul_I]

lemma phase_add (x c : V n) :
    phase (x+c) = (walsh x c : ℂ) * phase x * phase c := by
  simp only [phase_prod, Pi.add_apply, phase_bit, prod_mul_distrib, walsh, ofReal_prod]

lemma phase_one {c : V n} (hc : 4 ∣ weight c) : phase c = 1 := by
  obtain ⟨k,h⟩ := hc
  rw [phase, h, pow_mul, I_pow_four, one_pow]

lemma phase_sum (n : ℕ) : (∑ x : V n, phase x) = (1 + I)^n := by
  have h : (∑ a : F, I ^ a.val) = 1 + I := by
    change (∑ a : Fin 2, I ^ (ZMod.val (n := 2) a)) = _
    rw [Fin.sum_univ_two]
    change I ^ 0 + I ^ 1 = _
    simp
  rw [← h, Fintype.sum_pow]
  exact sum_congr rfl fun x _ => phase_prod x

lemma walsh_sum (c : V n) :
    (∑ x : V n, walsh x c) = if c = 0 then (2 : ℝ)^n else 0 := by
  split_ifs with h
  · subst c
    simp [walsh, sgn, V, F, ZMod.card]
  · obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! H
      exact h (funext H)
    unfold walsh
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => F) (fun j a => sgn a (c j))]
    apply prod_eq_zero (mem_univ i)
    rw [(binary _).resolve_left hi]
    change (∑ a : Fin 2, sgn a 1) = 0
    rw [Fin.sum_univ_two]
    change sgn 0 1 + sgn 1 1 = 0
    norm_num [sgn]

/- 码字 c 满足 i^weight(c) = 1，因此乘以相应的字符等价于将相位函数平移 c。 -/
lemma transform (c : V n) (hc : 4 ∣ weight c) :
    (∑ x : V n, (1 + (phase x).re) * walsh x c) =
    (if c = 0 then (2 : ℝ)^n else 0) + ((1 + I)^n).re := by
  simp only [add_mul, one_mul, sum_add_distrib, walsh_sum]
  rw [← phase_sum n, ← Equiv.sum_comp (Equiv.addRight c) phase, re_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  change _ = (phase (x+c)).re
  simp [phase_add, phase_one hc, mul_comm]

variable (C : Submodule F (V n)) [Fintype C]

lemma positive_sum (x : V n) : 0 ≤ ∑ c : C, walsh x c := by
  by_cases h : ∀ c : C, walsh x c = 1
  · simp [h]
  push Not at h
  obtain ⟨d,hd⟩ := h
  have he := Equiv.sum_comp (Equiv.addRight d) (fun c : C => walsh x c)
  change (∑ c : C, walsh x ((c : V n) + d)) = ∑ c : C, walsh x c at he
  simp_rw [walsh_add, ← sum_mul] at he
  by_contra! hn
  exact hd ((mul_eq_left₀ hn.ne).mp he)

omit [Fintype C] in
lemma on_code (hC : DoublyEven C) (x c : C) : walsh (x : V n) c = 1 := by
  have h := phase_add (x : V n) c
  rw [phase_one (hC _ (C.add_mem x.property c.property)), phase_one (hC _ x.property),
    phase_one (hC _ c.property), mul_one, mul_one] at h
  exact_mod_cast h.symm

/- 对所有 x 求和时，g 非负。限制到码上，每个码字贡献 2|C|。
交换求和次序后，常数项只有在零频率贡献 2^n，其余部分由相位和给出。 -/
lemma bound (hC : DoublyEven C) :
    2 * (Fintype.card C : ℝ)^2 ≤ 2^n + Fintype.card C * ((1 + I)^n).re := by
  classical
  let g (x : V n) := (1 + (phase x).re) * ∑ c : C, walsh x c
  have hg (x : V n) : 0 ≤ g x := by
    apply mul_nonneg _ (positive_sum C x)
    have h := (abs_le.mp (abs_re_le_norm (phase x))).1
    simp [phase] at h ⊢
    linarith
  have hgC (x : C) : g x = 2 * Fintype.card C := by
    unfold g
    simp only [phase_one (hC _ x.property), one_re, on_code C hC]
    simp
    ring
  calc
    _ = ∑ x : C, g x := by simp_rw [hgC]; simp; ring
    _ ≤ ∑ x : V n, g x := by
      have inj : Set.InjOn (fun x : C => (x : V n)) (↑(univ : Finset C)) :=
        Subtype.val_injective.injOn
      rw [← Finset.sum_image (f := g) inj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)
    _ = _ := by
      unfold g
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [fun c : C => transform (c : V n) (hC _ c.property)]
      simp [sum_add_distrib, show ∀ c : C, (c : V n) = 0 ↔ c = 0 from
        fun c => ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩]

/- 若维数再增加一维，码的大小就会违反上界。长度增加 8 时，将 t 除以 16 即可归纳。 -/
lemma strict (n : ℕ) (t : ℝ) (ht : 2^(bits n + 1) ≤ t) :
    2^n + t * ((1 + I)^n).re < 2 * t^2 := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases h : n < 8
    · interval_cases n <;>
        norm_num [bits, sum_range_succ, digit, pow_succ, Complex.mul_re, Complex.mul_im] at ht ⊢ <;>
        nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n-8, by omega⟩
      rw [bits_add, show bits m + 4 + 1 = bits m + 1 + 4 by omega, pow_add] at ht
      have H := ih m (by omega) (t/16) (by norm_num at ht; linarith)
      have hi : (1 + I)^8 = (16 : ℂ) := by
        apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
      rw [pow_add, pow_add, hi]
      norm_num [Complex.mul_re]
      linarith

lemma dimension_le (hC : DoublyEven C) : Module.finrank F C ≤ bits n := by
  by_contra! h
  apply (strict n (Fintype.card C) _).not_ge (bound C hC)
  rw [Module.card_eq_pow_finrank (K := F), show Fintype.card F = 2 by exact ZMod.card 2,
    Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) h

end

/- 构造单射的加性编码器。每个小码块的前几位保留原始信息位。
在 F₂ 上，加性蕴含线性。 -/
def Encoder (n k : ℕ) : Prop :=
  ∃ f : V k → V n, Function.Injective f ∧
    (∀ x y, f (x + y) = f x + f y) ∧ ∀ x, 4 ∣ weight (f x)

lemma realize {n k : ℕ} (h : Encoder n k) :
    ∃ C : Submodule F (V n), DoublyEven C ∧ Module.finrank F C = k := by
  obtain ⟨f,hi,ha,hw⟩ := h
  have hz : f 0 = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    exact (add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← h, add_zero]))
  let L : V k →ₗ[F] V n :=
    { toFun := f
      map_add' := ha
      map_smul' := by
        intro a x
        rcases binary a with rfl | rfl <;> simp [hz] }
  refine ⟨L.range, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hw x
  · rw [LinearMap.finrank_range_of_inj (f := L) hi, Module.finrank_pi, Fintype.card_fin]

lemma empty (n : ℕ) : Encoder n 0 := by
  refine ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
  · simp
  · simp [weight]

lemma join {m n k l : ℕ} (h : Encoder m k) (h' : Encoder n l) :
    Encoder (m+n) (k+l) := by
  obtain ⟨f,fi,fa,fw⟩ := h
  obtain ⟨g,gi,ga,gw⟩ := h'
  let split := (Fin.appendEquiv (α := F) k l).symm
  let pack := Fin.appendEquiv (α := F) m n
  refine ⟨fun x => pack (f (split x).1, g (split x).2), ?_, ?_, ?_⟩
  · intro x y hxy
    have he := pack.injective hxy
    exact split.injective (Prod.ext (fi (congrArg Prod.fst he)) (gi (congrArg Prod.snd he)))
  · intro x y
    have hs : split (x+y) = split x + split y := rfl
    simp only [hs, Prod.fst_add, Prod.snd_add, fa, ga]
    apply pack.symm.injective
    rw [pack.symm_apply_apply]
    have hp (a b : V (m+n)) : pack.symm (a+b) = pack.symm a + pack.symm b := rfl
    simp only [hp, pack.symm_apply_apply]
    rfl
  · intro x
    unfold weight
    rw [Fin.sum_univ_add]
    simp only [pack, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
    exact dvd_add (fw _) (gw _)

lemma systematic {n k : ℕ} (h : k ≤ n) (f : V k → V n)
    (hf : ∀ x i, f x (Fin.castLE h i) = x i)
    (ha : ∀ x y, f (x + y) = f x + f y)
    (hw : ∀ x, 4 ∣ weight (f x)) : Encoder n k := by
  refine ⟨f, ?_, ha, hw⟩
  intro x y he
  funext i
  rw [← hf x i, ← hf y i, he]

lemma block4 : Encoder 4 1 := by
  apply systematic (by decide) (fun x => ![x 0, x 0, x 0, x 0])
  · intro x i; fin_cases i; rfl
  · intro x y; funext i; fin_cases i <;> rfl
  · exact fun x => (show ∀ a : F, 4 ∣ weight ![a,a,a,a] by decide +kernel) (x 0)

lemma block6 : Encoder 6 2 := by
  apply systematic (by decide) (fun x => ![x 0, x 1, x 0, x 1, x 0+x 1, x 0+x 1])
  · intro x i; fin_cases i <;> rfl
  · intro x y; funext i; fin_cases i <;> simp <;> abel
  · have ht : ∀ a b : F, 4 ∣ weight ![a,b,a,b,a+b,a+b] := by decide +kernel
    exact fun x => ht (x 0) (x 1)

lemma block7 : Encoder 7 3 := by
  apply systematic (by decide) (fun x =>
    ![x 0, x 1, x 2, x 0+x 1, x 0+x 2, x 1+x 2, x 0+x 1+x 2])
  · intro x i; fin_cases i <;> rfl
  · intro x y; funext i; fin_cases i <;> simp <;> abel
  · have ht : ∀ a b c : F, 4 ∣ weight ![a,b,c,a+b,a+c,b+c,a+b+c] := by decide +kernel
    exact fun x => ht (x 0) (x 1) (x 2)

lemma block8 : Encoder 8 4 := by
  apply systematic (by decide) (fun x =>
    ![x 0, x 1, x 2, x 3, x 0+x 1+x 2, x 0+x 1+x 3, x 0+x 2+x 3, x 1+x 2+x 3])
  · intro x i; fin_cases i <;> rfl
  · intro x y; funext i; fin_cases i <;> simp <;> abel
  · have ht : ∀ a b c d : F, 4 ∣ weight ![a,b,c,d,a+b+c,a+b+d,a+c+d,b+c+d] := by
      decide +kernel
    exact fun x => ht (x 0) (x 1) (x 2) (x 3)

lemma construct (n : ℕ) : Encoder n (bits n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 8
    · interval_cases n
      · exact empty 0
      · exact empty 1
      · exact empty 2
      · exact empty 3
      · exact block4
      · exact join block4 (empty 1)
      · exact block6
      · exact block7
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n-8, by omega⟩
      rw [bits_add]
      exact join (ih m (by omega)) block8

end BinaryCodes

open BinaryCodes

theorem OMA.solution : type_of% @OMA.S_oeis_a140427_c2.main := by
  classical
  refine ⟨23, earliest, fun n => ⟨realize (construct n), ?_⟩⟩
  rintro k ⟨C, hC, rfl⟩
  exact dimension_le C hC
