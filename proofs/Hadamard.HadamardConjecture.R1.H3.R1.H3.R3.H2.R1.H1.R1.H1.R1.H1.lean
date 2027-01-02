-- Credit: @Qwert-ly
import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H1_R1_H1_R1

open Matrix
open scoped BigOperators Matrix

-- Goethals-Seidel over a finite abelian group, from the Spence construction in H1.R1.
private lemma isHadamard'_of_real_row_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℝ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℝ) • (1 : Matrix ι ι ℝ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin n) (Fin n) ℝ := (H.submatrix e e)ᵀ
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases hpm (e j) (e i) with h | h <;> simp [M, h]
  · change (H.submatrix e e) * (H.submatrix e e)ᵀ = (n : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hgram]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff, Matrix.natCast_apply]

private lemma gs_abelian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hcardG : Fintype.card G = n) (seq : Fin 4 → G → ℝ)
    (hpm : ∀ j : Fin 4, ∀ g : G, seq j g = 1 ∨ seq j g = -1)
    (hauto : ∀ d : G, (∑ j : Fin 4, ∑ g : G, seq j g * seq j (g + d)) =
      if d = 0 then (4 * (n : ℝ)) else 0) :
    ∃ M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, Hadamard.IsHadamard' M := by
  let circ : (G → ℝ) → Matrix G G ℝ := fun x => Matrix.of fun i j => x (j - i)
  let R : Matrix G G ℝ := Matrix.of fun i j => if i + j = 0 then 1 else 0
  have hneg_pm : ∀ {x : ℝ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
    intro x hx; rcases hx with rfl | rfl <;> [right; left] <;> norm_num
  have hcirc_T : ∀ x : G → ℝ, (circ x)ᵀ = circ (fun t => x (-t)) := by
    intro x; ext i j; simp [circ, neg_sub]
  have hcirc_neg_T : ∀ x : G → ℝ, (circ (fun t => x (-t)))ᵀ = circ x := by
    intro x; rw [← hcirc_T x, Matrix.transpose_transpose]
  have hcirc_comm : ∀ x y : G → ℝ, circ x * circ y = circ y * circ x := by
    intro x y; ext i j
    simp only [Matrix.mul_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => i + j - k
        invFun := fun k => i + j - k
        left_inv := fun k => by dsimp; abel
        right_inv := fun k => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k - i = j - k := by change (i + j - k) - i = j - k; abel
    have h2 : j - e k = k - i := by change j - (i + j - k) = k - i; abel
    rw [h1, h2, mul_comm]
  have hcirc_T_mul : ∀ x : G → ℝ, circ (fun t => x (-t)) * circ x = circ x * (circ x)ᵀ := by
    intro x; rw [hcirc_comm (fun t => x (-t)) x, ← hcirc_T x]
  have hRT : Rᵀ = R := by
    ext i j; simp [R, add_comm]
  have hmul_R : ∀ (M : Matrix G G ℝ) (i j : G), (M * R) i j = M i (-j) := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
    · simp [R]
    · intro k _ hk
      have hne : k + j ≠ 0 := fun h => hk (by
        calc k = (k + j) - j := by abel
          _ = 0 - j := by rw [h]
          _ = -j := zero_sub j)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-j)) h
  have hR_mul : ∀ (M : Matrix G G ℝ) (i j : G), (R * M) i j = M (-i) j := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
    · simp [R]
    · intro k _ hk
      have hne : i + k ≠ 0 := fun h => hk (by
        calc k = (i + k) - i := by abel
          _ = 0 - i := by rw [h]
          _ = -i := zero_sub i)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-i)) h
  have hRR : R * R = 1 := by
    ext i j
    rw [hR_mul, Matrix.one_apply]
    simp only [R, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : -i + j ≠ 0 := fun h => hij (by
        calc i = i + (-i + j) := by rw [h, add_zero]
          _ = j := by abel)
      rw [if_neg hne, if_neg hij]
  have hR_circ_R : ∀ x : G → ℝ, R * circ x * R = (circ x)ᵀ := by
    intro x; ext i j
    rw [hmul_R, hR_mul]
    simp only [Matrix.transpose_apply, circ, Matrix.of_apply]
    congr 1; abel
  have hcirc_R_T : ∀ x : G → ℝ, (circ x * R)ᵀ = circ x * R := by
    intro x
    rw [Matrix.transpose_mul, hRT, ← hR_circ_R x, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hRR, Matrix.one_mul]
  have hcirc_R_mul : ∀ x y : G → ℝ, (circ x * R) * (circ y * R) = circ x * (circ y)ᵀ := by
    intro x y
    calc (circ x * R) * (circ y * R)
        = circ x * (R * circ y * R) := by simp only [Matrix.mul_assoc]
      _ = circ x * (circ y)ᵀ := by rw [hR_circ_R]
  have hcirc_R_mul_T : ∀ x y : G → ℝ, (circ x * R) * (circ y)ᵀ = circ y * (circ x * R) := by
    intro x y
    calc (circ x * R) * (circ y)ᵀ
        = (circ x * R) * (R * circ y * R) := by rw [hR_circ_R]
      _ = circ x * (R * R) * circ y * R := by simp only [Matrix.mul_assoc]
      _ = (circ x * circ y) * R := by rw [hRR, Matrix.mul_one]
      _ = (circ y * circ x) * R := by rw [hcirc_comm]
      _ = circ y * (circ x * R) := by rw [Matrix.mul_assoc]
  have hcirc_mul_T_apply : ∀ (x : G → ℝ) (i j : G),
      (circ x * (circ x)ᵀ) i j = ∑ t : G, x t * x (t + (i - j)) := by
    intro x i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => k - i
        invFun := fun t => t + i
        left_inv := fun k => by dsimp; abel
        right_inv := fun t => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k + (i - j) = k - j := by change (k - i) + (i - j) = k - j; abel
    rw [h1]; rfl
  let a := seq 0
  let b := seq 1
  let c := seq 2
  let d := seq 3
  let block : Fin 4 → Fin 4 → Matrix G G ℝ := fun r s =>
    match r, s with
    | 0, 0 => circ a
    | 0, 1 => circ b * R
    | 0, 2 => circ c * R
    | 0, 3 => circ d * R
    | 1, 0 => -(circ b * R)
    | 1, 1 => circ a
    | 1, 2 => -(circ (fun t => d (-t)) * R)
    | 1, 3 => circ (fun t => c (-t)) * R
    | 2, 0 => -(circ c * R)
    | 2, 1 => circ (fun t => d (-t)) * R
    | 2, 2 => circ a
    | 2, 3 => -(circ (fun t => b (-t)) * R)
    | 3, 0 => -(circ d * R)
    | 3, 1 => -(circ (fun t => c (-t)) * R)
    | 3, 2 => circ (fun t => b (-t)) * R
    | 3, 3 => circ a
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℝ := Matrix.of fun p q => block p.1 q.1 p.2 q.2
  have hcard : Fintype.card (Fin 4 × G) = 4 * n := by
    simp [Fintype.card_prod, hcardG]
  refine isHadamard'_of_real_row_orth hcard H ?_ ?_
  · rintro ⟨r, i⟩ ⟨s, j⟩
    simp only [H, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;>
      simp only [block, Matrix.neg_apply, hmul_R, circ, Matrix.of_apply]
    · exact hpm 0 _
    · exact hpm 1 _
    · exact hpm 2 _
    · exact hpm 3 _
    · exact hneg_pm (hpm 1 _)
    · exact hpm 0 _
    · exact hneg_pm (hpm 3 _)
    · exact hpm 2 _
    · exact hneg_pm (hpm 2 _)
    · exact hpm 3 _
    · exact hpm 0 _
    · exact hneg_pm (hpm 1 _)
    · exact hneg_pm (hpm 3 _)
    · exact hneg_pm (hpm 2 _)
    · exact hpm 1 _
    · exact hpm 0 _
  · have hsum_block : ∀ r s : Fin 4,
        block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
        block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ =
          if r = s then
            circ a * (circ a)ᵀ + circ b * (circ b)ᵀ +
            circ c * (circ c)ᵀ + circ d * (circ d)ᵀ
          else 0 := by
      intro r s
      fin_cases r <;> fin_cases s <;>
        simp only [block, Matrix.transpose_neg, neg_mul, mul_neg, neg_neg,
          hcirc_R_T, hcirc_R_mul, hcirc_R_mul_T, hcirc_neg_T, hcirc_T_mul]
      · rfl
      · rw [if_neg (by decide), hcirc_comm c d]; abel
      · rw [if_neg (by decide), hcirc_comm b d]; abel
      · rw [if_neg (by decide), hcirc_comm b c]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm b (fun t => c (-t))]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm b (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm c (fun t => b (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm c (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T c,
          hcirc_comm (fun t => c (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm d (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm d (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
    ext ⟨r, i⟩ ⟨s, j⟩
    have hmul_eq : (H * Hᵀ) (r, i) (s, j) =
        (block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
         block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply]
    rw [hmul_eq, hsum_block r s]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      simp only [Matrix.add_apply, hcirc_mul_T_apply]
      have htot := hauto (i - j)
      rw [Fin.sum_univ_four] at htot
      change (∑ t : G, seq 0 t * seq 0 (t + (i - j))) +
        (∑ t : G, seq 1 t * seq 1 (t + (i - j))) +
        (∑ t : G, seq 2 t * seq 2 (t + (i - j))) +
        (∑ t : G, seq 3 t * seq 3 (t + (i - j))) = _
      rw [htot]
      by_cases hij : i = j
      · subst hij; simp
      · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
        have hpair : (r, i) ≠ (r, j) := fun h => hij (Prod.mk.inj h).2
        rw [if_neg hsub, if_neg hpair, mul_zero]
    · have hpair : (r, i) ≠ (s, j) := fun h => hrs (Prod.mk.inj h).1
      rw [if_neg hrs, if_neg hpair, Matrix.zero_apply, mul_zero]

-- Encode correlations as base-B digits of products of two sign masks.
private def encHorner (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * encHorner B l

private lemma encHorner_eq_sum (B : ℕ) (l : List ℕ) :
    encHorner B l = ∑ i : Fin l.length, l[i] * B ^ i.val := by
  induction l with
  | nil => simp [encHorner]
  | cons a l ih =>
    simp only [encHorner, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, ih, Finset.mul_sum, Fin.getElem_fin, List.getElem_cons_zero,
      List.getElem_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring

private lemma sum_digits_lt (B : ℕ) (_hB : 0 < B) :
    ∀ (N : ℕ) (c : Fin N → ℕ), (∀ i, c i < B) →
      (∑ i : Fin N, c i * B ^ i.val) < B ^ N := by
  intro N
  induction N with
  | zero => intro _ _; simp
  | succ m ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc]
    have hlo : (∑ i : Fin m, c i.castSucc * B ^ i.val) < B ^ m :=
      ih (fun i => c i.castSucc) (fun i => hc i.castSucc)
    have hhi : c (Fin.last m) + 1 ≤ B := hc (Fin.last m)
    calc (∑ i : Fin m, c i.castSucc * B ^ i.val) + c (Fin.last m) * B ^ m
        < B ^ m + c (Fin.last m) * B ^ m := by omega
      _ = (c (Fin.last m) + 1) * B ^ m := by ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hhi
      _ = B ^ (m + 1) := by rw [pow_succ']

private lemma base_digit_extract {B N : ℕ} (hB : 0 < B) (c : Fin N → ℕ)
    (hc : ∀ i, c i < B) (d : Fin N) :
    ((∑ i : Fin N, c i * B ^ i.val) / B ^ d.val) % B = c d := by
  let lo : Finset (Fin N) := Finset.univ.filter (fun i => i.val < d.val)
  let hi : Finset (Fin N) := Finset.univ.filter (fun i => d.val < i.val)
  have hsplit : (∑ i : Fin N, c i * B ^ i.val) =
      (∑ i ∈ lo, c i * B ^ i.val) + c d * B ^ d.val + (∑ i ∈ hi, c i * B ^ i.val) := by
    have hu1 : Finset.univ = insert d (lo ∪ hi) := by
      ext i; simp only [lo, hi, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i.val d.val with h | h | h
      · right; left; exact h
      · left; exact Fin.ext h
      · right; right; exact h
    have hd_not : d ∉ lo ∪ hi := by simp [lo, hi]
    have hdisj : Disjoint lo hi := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    conv_lhs => rw [hu1, Finset.sum_insert hd_not, Finset.sum_union hdisj]
    ring
  have hlo_lt : (∑ i ∈ lo, c i * B ^ i.val) < B ^ d.val := by
    let c' : Fin d.val → ℕ := fun j => c ⟨j.val, lt_trans j.isLt d.isLt⟩
    have hbij : (∑ i ∈ lo, c i * B ^ i.val) = ∑ j : Fin d.val, c' j * B ^ j.val := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d.val → ℕ) h))
        (fun j _ => ⟨⟨j.val, lt_trans j.isLt d.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact sum_digits_lt B hB d.val c' (fun j => hc _)
  have hhi_dvd : B ^ (d.val + 1) ∣ ∑ i ∈ hi, c i * B ^ i.val := by
    refine Finset.dvd_sum fun i hi_mem => ?_
    have hlt : d.val + 1 ≤ i.val := (Finset.mem_filter.mp hi_mem).2
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow B hlt) _
  rcases hhi_dvd with ⟨Q, hQ⟩
  rw [hsplit, hQ]
  have hdiv : ((∑ i ∈ lo, c i * B ^ i.val) + c d * B ^ d.val + B ^ (d.val + 1) * Q) / B ^ d.val =
      c d + B * Q := by
    have hrew : (∑ i ∈ lo, c i * B ^ i.val) + c d * B ^ d.val + B ^ (d.val + 1) * Q =
        (∑ i ∈ lo, c i * B ^ i.val) + B ^ d.val * (c d + B * Q) := by
      rw [pow_succ]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (pow_pos hB d.val), Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc d)]

private lemma nat_div_mod_extract {B m k x : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (((x / B ^ m) % B ^ (m - 1)) / B ^ (k - 1)) % B = (x / B ^ (m - 1 + k)) % B := by
  have h1 : B ^ (m - 1) = B ^ (k - 1) * B ^ (m - k) := by
    rw [← pow_add]; congr 1; omega
  have h2 : B ^ (m - k) = B * B ^ (m - k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (x / B ^ m) % (B ^ (k - 1) * (B * B ^ (m - k - 1))) / B ^ (k - 1) % B =
      (x / B ^ m) / B ^ (k - 1) % B := by
    have hA : ∀ n a b : ℕ, (n % (a * b)) / a = (n / a) % b := fun n a b => by
      by_cases ha : a = 0
      · subst ha; simp
      · have := Nat.mod_mul_right_div_self n a b; simpa [mul_comm] using this
    rw [hA, Nat.mod_mul_right_mod]
  rw [h1, h2, h3, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

private lemma kronecker_expand {m B : ℕ} (hm : 1 ≤ m)
    (p q : List ℕ) (hp : p.length = m) (hq : q.length = m)
    (hp1 : ∀ x ∈ p, x ≤ 1) (hq1 : ∀ x ∈ q, x ≤ 1) :
    ∃ c : Fin (3 * m - 1) → ℕ,
      (∀ d, c d ≤ m) ∧
      encHorner B p * (1 + B ^ m) * encHorner B q.reverse = ∑ d : Fin (3 * m - 1), c d * B ^ d.val ∧
      ∀ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
        c ⟨m - 1 + k, by omega⟩ =
          ∑ j : Fin m, p[(j.val + k) % m]'(by rw [hp]; exact Nat.mod_lt _ (by omega)) *
            q[j.val]'(by rw [hq]; exact j.isLt) := by
  let N := 3 * m - 1
  let c : Fin N → ℕ := fun d =>
    ∑ j : Fin m,
      ((if h1 : d.val + j.val ≥ m - 1 ∧ d.val + j.val - (m - 1) < m then
        p[d.val + j.val - (m - 1)]'(by omega) * q[j.val]'(by omega) else 0) +
       (if h2 : d.val + j.val ≥ 2 * m - 1 ∧ d.val + j.val - (2 * m - 1) < m then
        p[d.val + j.val - (2 * m - 1)]'(by omega) * q[j.val]'(by omega) else 0))
  refine ⟨c, ?_, ?_, ?_⟩
  · intro d
    calc c d ≤ ∑ _j : Fin m, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hqle : q[j.val]'(by omega) ≤ 1 := hq1 _ (List.getElem_mem ..)
          split_ifs with h1 h2 h2
          · omega
          · have hple : p[d.val + j.val - (m - 1)]'(by omega) ≤ 1 := hp1 _ (List.getElem_mem ..)
            simpa using Nat.mul_le_mul hple hqle
          · have hple : p[d.val + j.val - (2 * m - 1)]'(by omega) ≤ 1 := hp1 _ (List.getElem_mem ..)
            simpa using Nat.mul_le_mul hple hqle
          · omega
      _ = m := by simp
  · rw [encHorner_eq_sum, encHorner_eq_sum]
    have hp_sum : (∑ i : Fin p.length, p[i] * B ^ i.val) =
        ∑ i : Fin m, p[i.val]'(by omega) * B ^ i.val := by
      subst hp; rfl
    have hq_sum : (∑ j : Fin q.reverse.length, q.reverse[j] * B ^ j.val) =
        ∑ j : Fin m, q[j.val]'(by omega) * B ^ (m - 1 - j.val) := by
      have hlen : q.reverse.length = m := by rw [List.length_reverse, hq]
      refine Finset.sum_bij (fun j _ => ⟨m - 1 - j.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j _ => ⟨⟨m - 1 - j.val, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only; omega)⟩)
        ?_
      intro j _
      simp only [Fin.getElem_fin, List.getElem_reverse]
      congr 1
      · congr 1; omega
      · congr 1; omega
    rw [hp_sum, hq_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hlhs :
        (∑ i : Fin m, ∑ j : Fin m,
          p[i.val]'(by omega) * B ^ i.val * (1 + B ^ m) *
            (q[j.val]'(by omega) * B ^ (m - 1 - j.val))) =
        (∑ i : Fin m, ∑ j : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + (m - 1 - j.val))) +
        (∑ i : Fin m, ∑ j : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + m + (m - 1 - j.val))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pow_add]; ring
    rw [hlhs]
    simp only [c, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ i : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + (m - 1 - j.val)) =
          ∑ d : Fin N, if d.val = i.val + (m - 1 - j.val) then
            p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ d.val else 0 := by
        intro i
        rw [Finset.sum_eq_single ⟨i.val + (m - 1 - j.val), by dsimp [N]; omega⟩]
        · simp
        · intro d _ hd; rw [if_neg]; intro heq; exact hd (Fin.ext heq)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [Finset.sum_eq_single ⟨d.val + j.val - (m - 1), by omega⟩]
        · dsimp only; rw [if_pos (by omega)]
        · intro i _ hi; rw [if_neg]; intro heq; exact hi (Fin.ext (by dsimp only; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [zero_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; intro heq; exact hd ⟨by omega, by omega⟩
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ i : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + m + (m - 1 - j.val)) =
          ∑ d : Fin N, if d.val = i.val + m + (m - 1 - j.val) then
            p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ d.val else 0 := by
        intro i
        rw [Finset.sum_eq_single ⟨i.val + m + (m - 1 - j.val), by dsimp [N]; omega⟩]
        · simp
        · intro d _ hd; rw [if_neg]; intro heq; exact hd (Fin.ext heq)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [Finset.sum_eq_single ⟨d.val + j.val - (2 * m - 1), by omega⟩]
        · dsimp only; rw [if_pos (by omega)]
        · intro i _ hi; rw [if_neg]; intro heq; exact hi (Fin.ext (by dsimp only; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [zero_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; intro heq; exact hd ⟨by omega, by omega⟩
  · intro k hk1 hkm
    dsimp [c]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val + k < m
    · have hmod : (j.val + k) % m = j.val + k := Nat.mod_eq_of_lt hj
      have h1 : m - 1 + k + j.val ≥ m - 1 ∧ m - 1 + k + j.val - (m - 1) < m := by omega
      have h2 : ¬ (m - 1 + k + j.val ≥ 2 * m - 1 ∧ m - 1 + k + j.val - (2 * m - 1) < m) := by omega
      rw [dif_pos h1, dif_neg h2, add_zero]
      congr 2; omega
    · have hmod : (j.val + k) % m = j.val + k - m := by
        have : j.val + k = m + (j.val + k - m) := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h1 : ¬ (m - 1 + k + j.val ≥ m - 1 ∧ m - 1 + k + j.val - (m - 1) < m) := by omega
      have h2 : m - 1 + k + j.val ≥ 2 * m - 1 ∧ m - 1 + k + j.val - (2 * m - 1) < m := by omega
      rw [dif_neg h1, dif_pos h2, zero_add]
      congr 2; omega

private lemma kronecker_paf_of_nat_eq {m B : ℕ} (hm : 1 ≤ m) (hB : 8 * m < B)
    (lA lB lC lD : List ℤ)
    (hlenA : lA.length = m) (hlenB : lB.length = m)
    (hlenC : lC.length = m) (hlenD : lD.length = m)
    (hpmA : ∀ x ∈ lA, x = 0 ∨ x = 1 ∨ x = -1)
    (hpmB : ∀ x ∈ lB, x = 0 ∨ x = 1 ∨ x = -1)
    (hpmC : ∀ x ∈ lC, x = 0 ∨ x = 1 ∨ x = -1)
    (hpmD : ∀ x ∈ lD, x = 0 ∨ x = 1 ∨ x = -1)
    (hnat :
      let posOf (l : List ℤ) : List ℕ := l.map (fun x => if x = 1 then 1 else 0)
      let negOf (l : List ℤ) : List ℕ := l.map (fun x => if x = -1 then 1 else 0)
      let posPair (l : List ℤ) : ℕ :=
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse +
        encHorner B (negOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse
      let negPair (l : List ℤ) : ℕ :=
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse +
        encHorner B (negOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse
      ((posPair lA + posPair lB + posPair lC + posPair lD) / B ^ m) % B ^ (m - 1) =
      ((negPair lA + negPair lB + negPair lC + negPair lD) / B ^ m) % B ^ (m - 1)) :
    have : NeZero m := ⟨by omega⟩
    let toFn (l : List ℤ) (hl : l.length = m) : ZMod m → ℤ :=
      fun x => l[x.val]'(by rw [hl]; exact x.val_lt)
    ∀ k : ZMod m, k ≠ 0 →
      (∑ x : ZMod m,
        (toFn lA hlenA x * toFn lA hlenA (x + k) +
         toFn lB hlenB x * toFn lB hlenB (x + k) +
         toFn lC hlenC x * toFn lC hlenC (x + k) +
         toFn lD hlenD x * toFn lD hlenD (x + k))) = 0 := by
  intro _ toFn
  have hB_pos : 0 < B := by omega
  let N := 3 * m - 1
  let posOf (l : List ℤ) : List ℕ := l.map (fun x => if x = 1 then 1 else 0)
  let negOf (l : List ℤ) : List ℕ := l.map (fun x => if x = -1 then 1 else 0)
  have hpair : ∀ (l : List ℤ) (hl : l.length = m) (hpm : ∀ x ∈ l, x = 0 ∨ x = 1 ∨ x = -1),
      ∃ cp cn : Fin N → ℕ,
        (∀ d, cp d ≤ 2 * m ∧ cn d ≤ 2 * m) ∧
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse +
          encHorner B (negOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse =
          ∑ d : Fin N, cp d * B ^ d.val ∧
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse +
          encHorner B (negOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse =
          ∑ d : Fin N, cn d * B ^ d.val ∧
        ∀ k : ZMod m, k ≠ 0 →
          ((cp ⟨m - 1 + k.val, by have := k.val_lt; dsimp [N]; omega⟩ : ℤ) -
           (cn ⟨m - 1 + k.val, by have := k.val_lt; dsimp [N]; omega⟩ : ℤ)) =
          ∑ x : ZMod m, toFn l hl x * toFn l hl (x + k) := by
    intro l hl hpm
    have hlp : (posOf l).length = m := by simp [posOf, hl]
    have hln : (negOf l).length = m := by simp [negOf, hl]
    have h1p : ∀ x ∈ posOf l, x ≤ 1 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; split_ifs <;> omega
    have h1n : ∀ x ∈ negOf l, x ≤ 1 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; split_ifs <;> omega
    obtain ⟨cpp, hcpp_le, hcpp_eq, hcpp_k⟩ :=
      kronecker_expand (B := B) hm (posOf l) (posOf l) hlp hlp h1p h1p
    obtain ⟨cnn, hcnn_le, hcnn_eq, hcnn_k⟩ :=
      kronecker_expand (B := B) hm (negOf l) (negOf l) hln hln h1n h1n
    obtain ⟨cpn, hcpn_le, hcpn_eq, hcpn_k⟩ :=
      kronecker_expand (B := B) hm (posOf l) (negOf l) hlp hln h1p h1n
    obtain ⟨cnp, hcnp_le, hcnp_eq, hcnp_k⟩ :=
      kronecker_expand (B := B) hm (negOf l) (posOf l) hln hlp h1n h1p
    refine ⟨fun d => cpp d + cnn d, fun d => cpn d + cnp d, ?_, ?_, ?_, ?_⟩
    · intro d; exact ⟨by have := hcpp_le d; have := hcnn_le d; dsimp only; omega,
        by have := hcpn_le d; have := hcnp_le d; dsimp only; omega⟩
    · rw [hcpp_eq, hcnn_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    · rw [hcpn_eq, hcnp_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    · intro k hk
      have hk1 : 1 ≤ k.val :=
        Nat.pos_of_ne_zero (fun h => hk (by rw [← ZMod.natCast_zmod_val k, h]; simp))
      have hkm : k.val < m := k.val_lt
      dsimp only
      rw [hcpp_k k.val hk1 hkm, hcnn_k k.val hk1 hkm, hcpn_k k.val hk1 hkm, hcnp_k k.val hk1 hkm]
      push_cast
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_bij (fun j _ => (j.val : ZMod m))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at this))
        (fun x _ => ⟨⟨x.val, x.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩)
        ?_
      intro j _
      have hjv : ((j.val : ZMod m)).val = j.val := ZMod.val_natCast_of_lt j.isLt
      have hjk : ((j.val : ZMod m) + k).val = (j.val + k.val) % m := by
        rw [ZMod.val_add, hjv]
      simp only [toFn, hjv, hjk, posOf, negOf, List.getElem_map]
      have h1 := hpm _ (List.getElem_mem (l := l) (n := j.val) (by omega))
      have h2 := hpm _ (List.getElem_mem (l := l) (n := (j.val + k.val) % m)
        (by rw [hl]; exact Nat.mod_lt _ (by omega)))
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
  obtain ⟨cpA, cnA, hleA, hpA, hnA, hkA⟩ := hpair lA hlenA hpmA
  obtain ⟨cpB, cnB, hleB, hpB, hnB, hkB⟩ := hpair lB hlenB hpmB
  obtain ⟨cpC, cnC, hleC, hpC, hnC, hkC⟩ := hpair lC hlenC hpmC
  obtain ⟨cpD, cnD, hleD, hpD, hnD, hkD⟩ := hpair lD hlenD hpmD
  let cpTot : Fin N → ℕ := fun d => cpA d + cpB d + cpC d + cpD d
  let cnTot : Fin N → ℕ := fun d => cnA d + cnB d + cnC d + cnD d
  have hcp_lt : ∀ d, cpTot d < B := fun d => by
    have := (hleA d).1; have := (hleB d).1; have := (hleC d).1; have := (hleD d).1
    dsimp only [cpTot]; omega
  have hcn_lt : ∀ d, cnTot d < B := fun d => by
    have := (hleA d).2; have := (hleB d).2; have := (hleC d).2; have := (hleD d).2
    dsimp only [cnTot]; omega
  have hpos_eq :
      (encHorner B (posOf lA) * (1 + B ^ m) * encHorner B (posOf lA).reverse +
        encHorner B (negOf lA) * (1 + B ^ m) * encHorner B (negOf lA).reverse) +
      (encHorner B (posOf lB) * (1 + B ^ m) * encHorner B (posOf lB).reverse +
        encHorner B (negOf lB) * (1 + B ^ m) * encHorner B (negOf lB).reverse) +
      (encHorner B (posOf lC) * (1 + B ^ m) * encHorner B (posOf lC).reverse +
        encHorner B (negOf lC) * (1 + B ^ m) * encHorner B (negOf lC).reverse) +
      (encHorner B (posOf lD) * (1 + B ^ m) * encHorner B (posOf lD).reverse +
        encHorner B (negOf lD) * (1 + B ^ m) * encHorner B (negOf lD).reverse) =
      ∑ d : Fin N, cpTot d * B ^ d.val := by
    rw [hpA, hpB, hpC, hpD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by dsimp [cpTot]; ring
  have hneg_eq :
      (encHorner B (posOf lA) * (1 + B ^ m) * encHorner B (negOf lA).reverse +
        encHorner B (negOf lA) * (1 + B ^ m) * encHorner B (posOf lA).reverse) +
      (encHorner B (posOf lB) * (1 + B ^ m) * encHorner B (negOf lB).reverse +
        encHorner B (negOf lB) * (1 + B ^ m) * encHorner B (posOf lB).reverse) +
      (encHorner B (posOf lC) * (1 + B ^ m) * encHorner B (negOf lC).reverse +
        encHorner B (negOf lC) * (1 + B ^ m) * encHorner B (posOf lC).reverse) +
      (encHorner B (posOf lD) * (1 + B ^ m) * encHorner B (negOf lD).reverse +
        encHorner B (negOf lD) * (1 + B ^ m) * encHorner B (posOf lD).reverse) =
      ∑ d : Fin N, cnTot d * B ^ d.val := by
    rw [hnA, hnB, hnC, hnD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by dsimp [cnTot]; ring
  dsimp only at hnat
  rw [hpos_eq, hneg_eq] at hnat
  intro k hk
  have hk1 : 1 ≤ k.val :=
    Nat.pos_of_ne_zero (fun h => hk (by rw [← ZMod.natCast_zmod_val k, h]; simp))
  have hkm : k.val < m := k.val_lt
  let dk : Fin N := ⟨m - 1 + k.val, by dsimp [N]; omega⟩
  have hdigit_eq : cpTot dk = cnTot dk := by
    rw [← base_digit_extract hB_pos cpTot hcp_lt dk,
        ← base_digit_extract hB_pos cnTot hcn_lt dk]
    dsimp [dk]
    rw [← nat_div_mod_extract hk1 hkm, ← nat_div_mod_extract hk1 hkm, hnat]
  simp only [Finset.sum_add_distrib, ← hkA k hk, ← hkB k hk, ← hkC k hk, ← hkD k hk]
  have hZ : (cpTot dk : ℤ) = (cnTot dk : ℤ) := by exact_mod_cast hdigit_eq
  dsimp [cpTot, cnTot, dk] at hZ
  linarith

-- The four cyclic rows of length 67, in increasing order of residue.
private def rowA : List ℤ :=
  [1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1,
   1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1,
   -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1]

private def rowB : List ℤ :=
  [-1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1,
   1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1,
   1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1]

private def rowC : List ℤ :=
  [-1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1,
   -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1,
   1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1]

private def rowD : List ℤ :=
  [-1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1,
   -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1,
   1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1]

private lemma cyclic67_nat_eq :
    let B := 1024
    let m := 67
    let posOf (l : List ℤ) : List ℕ := l.map (fun x => if x = 1 then 1 else 0)
    let negOf (l : List ℤ) : List ℕ := l.map (fun x => if x = -1 then 1 else 0)
    let posPair (l : List ℤ) : ℕ :=
      encHorner B (posOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse +
      encHorner B (negOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse
    let negPair (l : List ℤ) : ℕ :=
      encHorner B (posOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse +
      encHorner B (negOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse
    ((posPair rowA + posPair rowB + posPair rowC + posPair rowD) / B ^ m) % B ^ (m - 1) =
    ((negPair rowA + negPair rowB + negPair rowC + negPair rowD) / B ^ m) % B ^ (m - 1) := by
  rfl

private lemma order_of_rows67 (a b c d : ZMod 67 → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hpaf : ∀ k : ZMod 67, k ≠ 0 →
      (∑ x : ZMod 67, (a x * a (x + k) + b x * b (x + k) +
        c x * c (x + k) + d x * d (x + k))) = 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * 67) M := by
  let s : Fin 4 → ZMod 67 → ℤ := ![a, b, c, d]
  have hs : ∀ j x, s j x = 1 ∨ s j x = -1 := by
    intro j x
    fin_cases j
    · exact ha x
    · exact hb x
    · exact hc x
    · exact hd x
  have hauto : ∀ k : ZMod 67, (∑ j : Fin 4, ∑ x : ZMod 67, s j x * s j (x + k)) =
      if k = 0 then (4 * 67 : ℤ) else 0 := by
    intro k
    by_cases hk : k = 0
    · subst k
      have hsq : ∀ j x, s j x * s j x = 1 := by
        intro j x
        rcases hs j x with h | h <;> simp [h]
      rw [if_pos rfl]
      simp only [add_zero, hsq, Finset.sum_const, Finset.card_univ, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    · rw [if_neg hk, Fin.sum_univ_four]
      have h := hpaf k hk
      simp only [Finset.sum_add_distrib] at h
      exact h
  refine gs_abelian (G := ZMod 67) (ZMod.card 67) (fun j x => (s j x : ℝ)) ?_ ?_
  · intro j x
    rcases hs j x with h | h <;> simp [h]
  · intro k
    have h := congrArg (fun z : ℤ => (z : ℝ)) (hauto k)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_ite] at h
    rw [h]
    norm_num

private lemma order268 : ∃ M, Hadamard.IsHadamard' (n := 4 * 67) M := by
  have lenA : rowA.length = 67 := rfl
  have lenB : rowB.length = 67 := rfl
  have lenC : rowC.length = 67 := rfl
  have lenD : rowD.length = 67 := rfl
  have signs (l : List ℤ) (h : l.all (fun x => decide (x = 1 ∨ x = -1)) = true) :
      ∀ x ∈ l, x = 1 ∨ x = -1 :=
    fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hA := signs rowA rfl
  have hB := signs rowB rfl
  have hC := signs rowC rfl
  have hD := signs rowD rfl
  let readRow (l : List ℤ) (hl : l.length = 67) : ZMod 67 → ℤ :=
    fun x => l[x.val]'(by rw [hl]; exact x.val_lt)
  have hread (l : List ℤ) (hl : l.length = 67) (h : ∀ x ∈ l, x = 1 ∨ x = -1) :
      ∀ x, readRow l hl x = 1 ∨ readRow l hl x = -1 :=
    fun x => h _ (List.getElem_mem (l := l) (n := x.val) (by rw [hl]; exact x.val_lt))
  refine order_of_rows67 (readRow rowA lenA) (readRow rowB lenB)
    (readRow rowC lenC) (readRow rowD lenD)
    (hread rowA lenA hA) (hread rowB lenB hB) (hread rowC lenC hC) (hread rowD lenD hD) ?_
  exact kronecker_paf_of_nat_eq (m := 67) (B := 1024) (by norm_num) (by norm_num)
    rowA rowB rowC rowD lenA lenB lenC lenD
    (fun x hx => Or.inr (hA x hx)) (fun x hx => Or.inr (hB x hx))
    (fun x hx => Or.inr (hC x hx)) (fun x hx => Or.inr (hD x hx)) cyclic67_nat_eq

-- Only these exclusions are needed to reduce the small cases to two orders.
private def remaining (k : ℕ) : Prop :=
  Nat.Prime k ∧ k ≠ 29 ∧ ¬ IsPrimePow (4 * k - 1) ∧ ¬ IsPrimePow (2 * k - 1) ∧
    (¬ ∃ a r : ℕ, IsPrimePow r ∧ (r % 4 = 3 ∨ (r % 4 = 1 ∧ 1 ≤ a)) ∧
      k - 1 = 2 ^ a * (r + 1))

private lemma properFactor {k : ℕ} (hp : Nat.Prime k) (d : ℕ)
    (hd : d ∣ k) (h1 : d ≠ 1) (hk : d ≠ k) : False :=
  (hp.eq_one_or_self_of_dvd d hd).elim h1 hk

private lemma powerCert {q : ℕ} (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e)
    (hq : p ^ e = q) : IsPrimePow q := by
  subst q
  exact (isPrimePow_nat_iff _).mpr ⟨p, e, hp, he, rfl⟩

private lemma range0to7 (t : ℕ) (hu : t ≤ 7)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · norm_num at hp
  · exact (h4 (powerCert 19 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h2 (powerCert 5 2 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (h4 (powerCert 67 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h29 rfl).elim

private lemma range8to15 (t : ℕ) (hl : 8 ≤ t) (hu : t ≤ 15)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h2 (powerCert 73 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (h4 (powerCert 163 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h4 (powerCert 211 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h4 (powerCert 3 5 (by norm_num) (by norm_num) (by norm_num))).elim

private lemma range16to23 (t : ℕ) (hl : 16 ≤ t) (hu : t ≤ 23)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hr ⟨0, 71, powerCert 71 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (properFactor hp 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hr ⟨1, 43, powerCert 43 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim

private lemma range24to31 (t : ℕ) (hl : 24 ≤ t) (hu : t ≤ 31)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (h2 (powerCert 193 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (hr ⟨1, 49, powerCert 7 2 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hr ⟨0, 107, powerCert 107 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (hr ⟨2, 27, powerCert 3 3 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 11 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim

private lemma range32to39 (t : ℕ) (hl : 32 ≤ t) (hu : t ≤ 39)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h4 (powerCert 547 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hr ⟨1, 73, powerCert 73 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h2 (powerCert 313 1 (by norm_num) (by norm_num) (by norm_num))).elim

private lemma range40to47 (t : ℕ) (hl : 40 ≤ t) (hu : t ≤ 47)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (properFactor hp 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 13 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h4 (powerCert 691 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h2 (powerCert 19 2 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim

private lemma range48to55 (t : ℕ) (hl : 48 ≤ t) (hu : t ≤ 55)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (hr ⟨0, 191, powerCert 191 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (h4 (powerCert 787 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 11 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 13 (by norm_num) (by norm_num) (by norm_num)).elim

private lemma range56to63 (t : ℕ) (hl : 56 ≤ t) (hu : t ≤ 63)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h2 (powerCert 457 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact Or.inl rfl
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hr ⟨0, 239, powerCert 239 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 11 (by norm_num) (by norm_num) (by norm_num)).elim

private lemma range64to71 (t : ℕ) (hl : 64 ≤ t) (hu : t ≤ 71)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (hr ⟨1, 127, powerCert 127 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (properFactor hp 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact Or.inr rfl
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hr ⟨1, 137, powerCert 137 1 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩).elim
  · exact (h4 (powerCert 1123 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim

private lemma range72to74 (t : ℕ) (hl : 72 ≤ t) (hu : t ≤ 74)
    (h : remaining (4 * t + 1)) : t = 58 ∨ t = 67 := by
  rcases h with ⟨hp, h29, h4, h2, hr⟩
  interval_cases t
  · exact (properFactor hp 17 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (h4 (powerCert 1171 1 (by norm_num) (by norm_num) (by norm_num))).elim
  · exact (properFactor hp 3 (by norm_num) (by norm_num) (by norm_num)).elim

private lemma remaining_cases (k : ℕ) (hu : k ≤ 300) (hm : k % 4 = 1)
    (h : remaining k) : k = 233 ∨ k = 269 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, t ≤ 74 ∧ k = 4 * t + 1 := ⟨k / 4, by omega, by omega⟩
  clear hu hm
  suffices t = 58 ∨ t = 67 by omega
  by_cases h7 : t ≤ 7
  · exact range0to7 t h7 h
  by_cases h15 : t ≤ 15
  · exact range8to15 t (by omega) h15 h
  by_cases h23 : t ≤ 23
  · exact range16to23 t (by omega) h23 h
  by_cases h31 : t ≤ 31
  · exact range24to31 t (by omega) h31 h
  by_cases h39 : t ≤ 39
  · exact range32to39 t (by omega) h39 h
  by_cases h47 : t ≤ 47
  · exact range40to47 t (by omega) h47 h
  by_cases h55 : t ≤ 55
  · exact range48to55 t (by omega) h55 h
  by_cases h63 : t ≤ 63
  · exact range56to63 t (by omega) h63 h
  by_cases h71 : t ≤ 71
  · exact range64to71 t (by omega) h71 h
  exact range72to74 t (by omega) ht h

open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro k hu _ _ h29 h4 h2 _ hpp hm hr _ _ _ _ hp
  rcases remaining_cases k hu hm ⟨hp, h29, h4, h2, hr⟩ with rfl | rfl
  · have h27 : IsPrimePow 27 := powerCert 3 3 (by norm_num) (by norm_num) (by norm_num)
    have h29p : IsPrimePow 29 := powerCert 29 1 (by norm_num) (by norm_num) (by norm_num)
    exact hadPrime_of_hadOrder (hadOrder_miyamoto_primePow 233 hpp (by norm_num)
      (hadOrder_mul hadOrder_two (hadOrder_miyamoto_primePow 29 h29p (by norm_num)
        (hadOrder_paleyI_primePow 27 h27 (by norm_num)))))
  · exact hadPrime_of_hadOrder (hadOrder_miyamoto_primePow 269 hpp (by norm_num)
      (hadOrder_of_hadPrime order268))
