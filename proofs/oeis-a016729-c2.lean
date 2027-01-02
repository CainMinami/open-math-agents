import OMAStatements.S_oeis_a016729_c2

/-!
用四元码的 Elias 界给出有限反例。对长度 6300、最小距离至少 2096 的码，
半径 1200 的任一球面至多容纳 2751 个码字。若有 2^6300 个码字，
对球心取平均就会超过这个上限。另用七边形的图码验证递推式所需的下界。
-/

open Finset OMA.S_oeis_a016729_c2
namespace A016729

private lemma four : Fintype.card F4 = 4 := by
  simp [F4]

/- 由迹配对的特征标正交关系推导自对偶码的大小。 -/
private def character (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private lemma charSum {n : ℕ} (S : Finset (Word n))
    (ha : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) (x : Word n) :
    ∑ y ∈ S, character (traceHermitian x y) =
      if ∀ y ∈ S, traceHermitian x y = 0 then (S.card : ℤ) else 0 := by
  split_ifs with h
  · rw [sum_congr rfl (g := fun _ => (1 : ℤ))
      (fun y hy => by simp [h y hy, character]), sum_const, nsmul_eq_mul, mul_one]
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    have hinj : Function.Injective (fun y : Word n => y + v) :=
      fun _ _ he => add_right_cancel he
    have perm : S.image (· + v) = S := by
      apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun y hy => ha y hy v hv))
      exact (card_image_of_injective _ hinj).ge
    have flip : ∀ a b : ZMod 2, b ≠ 0 → character (a+b) = -character a := by decide
    have e : (∑ y ∈ S, character (traceHermitian x y)) =
        -(∑ y ∈ S, character (traceHermitian x y)) := by
      calc
        _ = ∑ y ∈ S.image (· + v), character (traceHermitian x y) := by rw [perm]
        _ = _ := by
          rw [sum_image hinj.injOn, ← sum_neg_distrib]
          refine sum_congr rfl fun y _ => ?_
          have add : traceHermitian x (y+v) = traceHermitian x y + traceHermitian x v := by
            unfold traceHermitian
            rw [← sum_add_distrib]
            exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
          rw [add, flip _ _ hne]
    omega

private lemma nondegenerate {n : ℕ} (x : Word n) :
    (∀ y ∈ (univ : Finset (Word n)), traceHermitian x y = 0) ↔ x = 0 := by
  constructor
  · intro h
    funext i
    apply Prod.ext
    · have e := h (fun j => (0, if i = j then 1 else 0)) (mem_univ _)
      simpa [traceHermitian, mul_ite] using e
    · have e := h (fun j => (if i = j then 1 else 0, 0)) (mem_univ _)
      simpa [traceHermitian, mul_ite] using e
  · rintro rfl y _
    simp [traceHermitian]

private lemma codeSize {n : ℕ} {C : Finset (Word n)} (hc : isCode C) : C.card = 2^n := by
  have onCode (x : Word n) : (∑ y ∈ C, character (traceHermitian x y)) =
      if x ∈ C then (C.card : ℤ) else 0 := by
    simp only [charSum C hc.2.1 x, ← hc.2.2 x]
  have allWords (y : Word n) : (∑ x : Word n, character (traceHermitian x y)) =
      if y = 0 then (Fintype.card (Word n) : ℤ) else 0 := by
    have symm (x : Word n) : traceHermitian x y = traceHermitian y x :=
      sum_congr rfl fun i _ => by ring
    simp_rw [symm]
    simp only [charSum univ (fun _ _ _ _ => mem_univ _) y, nondegenerate, card_univ]
  have sqSize : (C.card : ℤ)^2 = (Fintype.card (Word n) : ℤ) := by
    calc
      _ = ∑ x : Word n, ∑ y ∈ C, character (traceHermitian x y) := by
        simp_rw [onCode]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, sq]
      _ = _ := by
        rw [sum_comm]
        simp_rw [allWords]
        rw [sum_ite_eq', if_pos hc.1]
  simp only [Word, Fintype.card_fun, four, Fintype.card_fin] at sqSize
  apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  change C.card^2 = (2^n)^2
  rw [← pow_mul, mul_comm n, pow_mul, show (2 : ℕ)^2 = 4 by rfl]
  exact_mod_cast sqSize

/- 取 (4 + 17)^n 的最大项，得到球面大小的下界。 -/
private def term (n i : ℕ) := 4^i * 17^(n-i) * n.choose i

private lemma adjacent {n i : ℕ} (hi : i < n) :
    term n (i+1) * (17 * (i+1)) = term n i * (4 * (n-i)) := by
  unfold term
  rw [show n - i = n - (i+1) + 1 by omega, pow_succ, pow_succ]
  rw [show n - (i+1) + 1 = n - i by omega]
  calc
    _ = 4^i * 4 * 17^(n-(i+1)) * 17 * (n.choose (i+1) * (i+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private lemma peak {n r : ℕ} (h : 21*r = 4*n) (i : ℕ) (hi : i ≤ n) :
    term n i ≤ term n r := by
  rcases le_total i r with h' | h'
  · induction h' using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right (c := 17*(j+1)) _ (by omega)
      rw [adjacent (by omega : j < n)]
      exact Nat.mul_le_mul_left _ (by omega)
  · induction i, h' using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right (c := 17*(j+1)) _ (by omega)
      rw [adjacent (by omega : j < n)]
      exact Nat.mul_le_mul_left _ (by omega)

private lemma binomial {n r : ℕ} (h : 21*r = 4*n) :
    21^n ≤ (n+1) * (4^r * 17^(n-r)) * n.choose r := by
  calc
    21^n = ∑ i ∈ range (n+1), term n i := by
      simpa only [term, Nat.cast_id] using add_pow (4 : ℕ) 17 n
    _ ≤ ∑ _i ∈ range (n+1), term n r :=
      sum_le_sum fun i hi => peak h i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul, term, ← mul_assoc]

private lemma volume {n r : ℕ} (hn : n = 6300) (hr : r = 1200) :
    2751 * 2^n < n.choose r * 3^r := by
  have b := binomial (n := n) (r := r) (by omega)
  let k := (n+1) * (4^r * 17^(n-r))
  have num : 2751 * 2^n * k < 3^r * 21^n := by
    unfold k
    subst n r
    decide +kernel
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le k)
  calc
    _ < 3^r * 21^n := num
    _ ≤ 3^r * (k * n.choose r) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

/- 按不同坐标的集合划分球面。 -/
private lemma sphere {n : ℕ} (x : Word n) (r : ℕ) :
    #{z : Word n | hammingDist x z = r} = n.choose r * 3^r := by
  let supp := fun z : Word n => univ.filter fun i => x i ≠ z i
  let S := powersetCard r (univ : Finset (Fin n))
  have hc (s : Finset (Fin n)) (hs : s ∈ S) :
      #{z : Word n | supp z = s} = 3^r := by
    let t := fun i => if i ∈ s then univ.erase (x i) else {x i}
    have ht : univ.filter (fun z : Word n => supp z = s) = Fintype.piFinset t := by
      ext z
      rw [mem_filter, and_iff_right (mem_univ z), Fintype.mem_piFinset, Finset.ext_iff]
      refine forall_congr' fun i => ?_
      by_cases h : i ∈ s <;> simp [supp, t, h, eq_comm]
    rw [ht, Fintype.card_piFinset]
    have hti (i : Fin n) : (t i).card = if i ∈ s then 3 else 1 := by
      by_cases h : i ∈ s <;> simp [t, h, card_erase_of_mem]
    simp_rw [hti]
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const,
      (mem_powersetCard.mp hs).2]
  have H := sum_card_fiberwise_eq_card_filter univ S supp
  rw [sum_congr rfl hc, sum_const, smul_eq_mul] at H
  simpa [S, mem_powersetCard, supp, hammingDist] using H.symm

private lemma crowded {n r : ℕ} (hn : n = 6300) (hr : r = 1200)
    (C : Finset (Word n)) (hc : C.card = 2^n) :
    ∃ z : Word n, 2751 < #{x ∈ C | hammingDist x z = r} := by
  by_contra! h
  have ub := sum_le_sum (s := univ) (fun z _ => h z)
  simp only [sum_const, card_univ, Word, Fintype.card_fun, Fintype.card_fin, four,
    smul_eq_mul, card_filter] at ub
  rw [sum_comm] at ub
  have hs (x : Word n) :
      (∑ z : Word n, if hammingDist x z = r then 1 else 0) = n.choose r * 3^r :=
    (card_filter _ _).symm.trans (sphere x r)
  simp_rw [hs] at ub
  rw [sum_const, smul_eq_mul, hc, show (4:ℕ) = 2*2 by rfl, mul_pow] at ub
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left (volume hn hr)
    (by positivity : 0 < 2^n))) (ub.trans_eq (by ac_rfl))


/- 逐坐标把字母频数与 (51,4,4,4)/63 比较。 -/
private def diff (a b : F4) : ℤ := if a ≠ b then 1 else 0

private lemma coord {α : Type} (S : Finset α) (f : α → F4) (u : F4) :
    3969 * (∑ x ∈ S, ∑ y ∈ S, diff (f x) (f y)) ≤
    192 * (S.card : ℤ)^2 + 5922 * S.card * (∑ x ∈ S, diff (f x) u) := by
  let m : ℤ := S.card
  let c := fun b : F4 => (#{x ∈ S | f x = b} : ℤ)
  have total : ∑ b, c b = m := by
    unfold c m
    exact_mod_cast (show ∑ b : F4, #{x ∈ S | f x = b} = S.card by
      rw [sum_card_fiberwise_eq_card_filter]; simp)
  have byLetter (b : F4) : ∑ x ∈ S, diff (f x) b = m - c b := by
    apply eq_sub_of_add_eq
    unfold diff c m
    rw [sum_boole, ← Nat.cast_add]
    exact_mod_cast (by simpa [ne_eq, add_comm] using
      card_filter_add_card_filter_not (s := S) (fun x => f x = b))
  have same : ∑ x ∈ S, c (f x) = ∑ b, (c b)^2 := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun x _ => mem_univ (f x))]
    refine sum_congr rfl fun b _ => ?_
    calc
      _ = ∑ _x ∈ S with f _x = b, c b :=
        sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
  have pairs : (∑ x ∈ S, ∑ y ∈ S, diff (f x) (f y)) =
      m^2 - ∑ b, (c b)^2 := by
    rw [sum_comm]
    simp_rw [byLetter]
    rw [sum_sub_distrib, same, sum_const, nsmul_eq_mul, sq]
  have sqbound : (63 * c u - 4 * m)^2 ≤
      3969 * (∑ b, (c b)^2) - 504 * m * m + 4 * (16 * m^2) := by
    calc
      _ ≤ ∑ b, (63 * c b - 4 * m)^2 :=
        single_le_sum (f := fun b => (63 * c b - 4 * m)^2)
          (fun b _ => sq_nonneg _) (mem_univ u)
      _ = ∑ b, (3969 * (c b)^2 - 504 * m * c b + 16 * m^2) :=
        sum_congr rfl fun b _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, total, sum_const,
          card_univ, four, nsmul_eq_mul]
        norm_num
  rw [pairs, byLetter]
  change _ ≤ 192 * m^2 + 5922 * m * (m - c u)
  nlinarith only [sqbound, sq_nonneg (63 * c u - 51 * m)]

private lemma hamming_sum {n : ℕ} (x y : Word n) :
    (∑ i, diff (x i) (y i)) = (hammingDist x y : ℤ) := by
  unfold diff hammingDist
  rw [sum_boole]

private lemma upper {n r : ℕ} (S : Finset (Word n)) (z : Word n)
    (hs : ∀ x ∈ S, hammingDist x z = r) :
    3969 * (∑ x ∈ S, ∑ y ∈ S, (hammingDist x y : ℤ)) ≤
      (192 * n + 5922 * (r : ℤ)) * (S.card : ℤ)^2 := by
  have H := sum_le_sum (s := univ) (fun i _ => coord S (fun x => x i) (z i))
  rw [← mul_sum, sum_add_distrib, sum_const, ← mul_sum, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at H
  have E : (∑ i, ∑ x ∈ S, diff (x i) (z i)) = S.card * (r : ℤ) := by
    rw [sum_comm]
    simp_rw [hamming_sum]
    rw [sum_congr rfl (g := fun _ => (r : ℤ)) (fun x hx => by rw [hs x hx]),
      sum_const, nsmul_eq_mul]
  rw [E, sum_comm] at H
  have P (x : Word n) :
      (∑ i, ∑ y ∈ S, diff (x i) (y i)) = ∑ y ∈ S, (hammingDist x y : ℤ) := by
    rw [sum_comm]
    simp_rw [hamming_sum]
  simp_rw [P] at H
  exact H.trans_eq (by ring)

private lemma lower {n d : ℕ} (S : Finset (Word n))
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) :
    (S.card : ℤ) * ((S.card : ℤ) - 1) * d ≤
      ∑ x ∈ S, ∑ y ∈ S, (hammingDist x y : ℤ) := by
  calc
    _ = ∑ _x ∈ S, ((S.card : ℤ) * d - d) := by
      rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      calc
        _ = ∑ y ∈ S, ((d : ℤ) - if x = y then (d : ℤ) else 0) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, if_pos hx]
        _ ≤ _ := by
          refine sum_le_sum fun y hy => ?_
          by_cases h : x = y
          · simp [h]
          · rw [if_neg h, sub_zero]
            exact_mod_cast hd x hx y hy h

private lemma bound {n : ℕ} (hn : n = 6300) : a n ≤ 2095 := by
  classical
  unfold a
  apply Finset.sup_le_iff.mpr
  intro d hd
  obtain ⟨_, C, hc, hdist⟩ := mem_filter.mp hd
  obtain ⟨z, hz⟩ := crowded hn rfl C (codeSize hc)
  let S := C.filter fun x => hammingDist x z = 1200
  have U := upper (r := 1200) S z (fun x hx => (mem_filter.mp hx).2)
  change d ≤ 2095
  by_contra! h
  have L := lower (d := 2096) S (fun x hx y hy he =>
    le_trans h (hdist x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 he))
  have hm : 2751 < (S.card : ℤ) := by exact_mod_cast hz
  rw [show (n : ℤ) = 6300 by omega] at U
  norm_num at U L
  nlinarith only [U, L, hm, mul_pos (sub_pos.mpr hm) (show 0 < (S.card : ℤ) by omega)]


/- 七边形图码。第一分量给出顶点的标记，第二分量为两个邻居的标记之和。 -/
private abbrev Bits := Fin 7 → ZMod 2

private def adj (x : Bits) (i : Fin 7) := x (i+6) + x (i+1)

private def encode (x : Bits) : Word 7 := fun i => (x i, adj x i)

private lemma symmetric (x y : Bits) :
    ∑ i, x i * adj y i = ∑ i, adj x i * y i := by
  have shift (j k : Fin 7) (h : j+k = 0) :
      ∑ i, x i * y (i+k) = ∑ i, x (i+j) * y i := by
    rw [← Equiv.sum_comp (Equiv.addRight j) (fun i => x i * y (i+k))]
    simp [add_assoc, h]
  simp only [adj, mul_add, add_mul, sum_add_distrib,
    shift 1 6 (by decide), shift 6 1 (by decide)]
  rw [add_comm]

private lemma pairing (z : Word 7) (y : Bits) :
    traceHermitian z (encode y) =
      ∑ i, (adj (fun j => (z j).1) i + (z i).2) * y i := by
  simp only [traceHermitian, encode, add_mul, sum_add_distrib]
  rw [symmetric (fun j => (z j).1) y]

private lemma graphCode : isCode (univ.image encode) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨0, mem_univ _, by ext i <;> simp [encode, adj]⟩
  · intro x hx y hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨u+v, mem_univ _, ?_⟩
    ext i <;> simp [encode, adj]
    ring
  · intro z
    constructor
    · intro hz w hw
      obtain ⟨u, _, rfl⟩ := mem_image.mp hz
      obtain ⟨v, _, rfl⟩ := mem_image.mp hw
      rw [pairing]
      apply sum_eq_zero
      intro i _
      change (adj u i + adj u i) * v i = 0
      rw [add_eq_zero_iff_eq_neg.mpr (ZMod.neg_eq_self_mod_two _).symm, zero_mul]
    · intro hz
      let u : Bits := fun j => (z j).1
      refine mem_image.mpr ⟨u, mem_univ _, funext fun i => Prod.ext rfl ?_⟩
      let v : Bits := fun j => if i = j then 1 else 0
      have h := hz (encode v) (mem_image_of_mem _ (mem_univ v))
      rw [pairing] at h
      have e : adj u i + (z i).2 = 0 := by simpa [v, mul_ite, u] using h
      exact (add_eq_zero_iff_eq_neg.mp e).trans (ZMod.neg_eq_self_mod_two _)

private lemma graphDist {x y : Bits} (h : x ≠ y) :
    3 ≤ hammingDist (encode x) (encode y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let S := univ.filter (fun j => encode x j ≠ encode y j)
  have mem (k : Fin 7) (hk : x k ≠ y k) : k ∈ S :=
    mem_filter.mpr ⟨mem_univ _, fun he => hk (congrArg Prod.fst he)⟩
  have right : ∃ j : Fin 7, (j = 1 ∨ j = 2) ∧ i+j ∈ S := by
    by_cases h2 : x (i+2) = y (i+2)
    · refine ⟨1, Or.inl rfl, mem_filter.mpr ⟨mem_univ _, fun he => ?_⟩⟩
      have e : adj x (i+1) = adj y (i+1) := congrArg Prod.snd he
      simp only [adj, add_assoc, show (1:Fin 7)+6 = 0 by decide, add_zero,
        show (1:Fin 7)+1 = 2 by decide, h2] at e
      exact hi (add_right_cancel e)
    · exact ⟨2, Or.inr rfl, mem _ h2⟩
  have left : ∃ k : Fin 7, (k = 6 ∨ k = 5) ∧ i+k ∈ S := by
    by_cases h5 : x (i+5) = y (i+5)
    · refine ⟨6, Or.inl rfl, mem_filter.mpr ⟨mem_univ _, fun he => ?_⟩⟩
      have e : adj x (i+6) = adj y (i+6) := congrArg Prod.snd he
      simp only [adj, add_assoc, show (6:Fin 7)+1 = 0 by decide, add_zero,
        show (6:Fin 7)+6 = 5 by decide, h5] at e
      exact hi (add_left_cancel e)
    · exact ⟨5, Or.inr rfl, mem _ h5⟩
  obtain ⟨j, hj, hjS⟩ := right
  obtain ⟨k, hk, hkS⟩ := left
  have sub : ({i, i+j, i+k} : Finset (Fin 7)) ⊆ S := by
    simp [insert_subset_iff, mem i hi, hjS, hkS]
  have three : ({i, i+j, i+k} : Finset (Fin 7)).card = 3 := by
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
      simp [card_insert_of_notMem]
  exact three.ge.trans (card_le_card sub)

private lemma seven : 3 ≤ a 7 := by
  classical
  unfold a
  refine le_sup (f := id) (b := 3) (mem_filter.mpr ⟨by decide, univ.image encode, graphCode, ?_⟩)
  intro x hx y hy h
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hy
  exact graphDist fun he => h (congrArg encode he)


/- 递推式会使每隔六项的增量恒定，且至少为二。 -/
private lemma noRecurrence : ¬ recurrence := by
  intro h
  have one : a 1 ≤ 1 := by
    classical
    unfold a
    exact Finset.sup_le_iff.mpr fun d hd => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)
  have step (n : ℕ) (hn : 1 ≤ n) : a n + 2 ≤ a (n+6) := by
    induction n, hn using Nat.le_induction with
    | base =>
      change a 1 + 2 ≤ a 7
      exact (Nat.add_le_add_right one 2).trans seven
    | succ m hm ih =>
      change a (m+1) + 2 ≤ a (m+7)
      have e := h (m+7) (by omega)
      rw [show m+7-7 = m by omega, show m+7-1 = m+6 by omega,
        show m+7-6 = m+1 by omega] at e
      omega
  have grow (k : ℕ) : 2*k ≤ a (6 + 6*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.mul_succ, ← add_assoc]
      exact (Nat.add_le_add_right ih 2).trans (step _ (by omega))
  have lo : 2098 ≤ a 6300 := grow 1049
  exact (by decide : ¬ 2098 ≤ 2095) (lo.trans (bound rfl))

open PowerSeries

private lemma gfImpliesRecurrence : generatingFunction → recurrence := by
  intro h n hn
  unfold generatingFunction at h
  have pol : (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ) =
      X^6 + X^5 + X^2 + X^1 - (X^7 + X^7) := by ring
  rw [pol, mul_add, mul_sub, mul_sub, mul_one] at h
  have e := congrArg (coeff n) h
  have lin (p : PowerSeries ℤ) : coeff n (p * X) = coeff (n-1) p := by
    simpa only [pow_one, if_pos (by omega : 1 ≤ n)] using coeff_mul_X_pow' p 1 n
  simp only [map_sub, map_add, coeff_mul_X_pow', lin, coeff_mk, coeff_X_pow,
    if_pos (by omega : 7 ≤ n), if_pos (by omega : 6 ≤ n),
    if_neg (by omega : n ≠ 7), if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 5),
    if_neg (by omega : n ≠ 2), if_neg (by omega : n ≠ 1)] at e
  omega

theorem bothFalse : ¬ recurrence ∧ ¬ generatingFunction :=
  ⟨noRecurrence, fun h => noRecurrence (gfImpliesRecurrence h)⟩

end A016729

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a016729_c2.main) := by
  intro h
  exact A016729.bothFalse.1 h.1

