import OMAStatements.S_mo_400612_c2

/-!
把 n 和 m 分别按宽度 W 分段。段内写成 2^n = X aᵢ 和 3^m = Y bᵢ，
其中 X、Y 为公共因子。初始同余为 X aᵢ - 1 ∣ bᵢ Y - 1。

对一般的同余 X aᵢ - 1 ∣ bᵢ Y - cᵢ，选取下标 p 并令
Z = (bₚ Y - cₚ) / (X aₚ - 1)。代回后得到
X aᵢ - 1 ∣ bᵢ (aₚ - aᵢ) Z - aᵢ (bₚ cᵢ - bᵢ cₚ)。
新未知数 Z 的绝对值上界每次缩小 2^N 倍。为防止消元后同余变为恒等式，
先按 m 的余数分组，再用 3 进赋值区分不同的 m。同一 m 的重数另用齐次同余控制。
-/

open Finset
namespace MersenneBlocks

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev v (x : ℤ) := padicValInt 3 x

private lemma vtwo (d : ℕ) : v (2^d) = 0 := by
  change padicValNat 3 (Int.natAbs (2^d)) = 0
  rw [Int.natAbs_pow, padicValNat.pow]
  have h : padicValNat 3 (Int.natAbs 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by decide)
  rw [h, mul_zero]

private lemma vthree (d : ℕ) : v (3^d) = d := by
  change padicValNat 3 (Int.natAbs (3^d)) = d
  rw [Int.natAbs_pow]
  exact padicValNat.prime_pow d

private lemma vdiff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : v a < v b) :
    a - b ≠ 0 ∧ v (a - b) = v a := by
  have hn : a - b ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he] at h; omega)
  have hd : ∀ (n : ℕ) (x : ℤ), x ≠ 0 → ((3:ℤ)^n ∣ x ↔ n ≤ v x) := by
    intro n x hx
    simpa [hx, v] using (padicValInt_dvd_iff (p := 3) n x)
  refine ⟨hn, le_antisymm ?_ ?_⟩
  · by_contra! hh
    have hh' := dvd_add ((hd (v a+1) _ hn).mpr hh) ((hd (v a+1) _ hb).mpr h)
    rw [sub_add_cancel] at hh'
    exact Nat.not_succ_le_self _ ((hd _ _ ha).mp hh')
  · exact (hd _ _ hn).mp (dvd_sub ((hd _ _ ha).mpr le_rfl) ((hd _ _ hb).mpr h.le))

/- 先平方，再对底数 4 使用 LTE，因而无需区分指数差的奇偶性。 -/
private lemma gap_aux {x y L : ℕ} (h : y < x) (hx : x < 3^L) :
    (2:ℤ)^x - 2^y ≠ 0 ∧ v (2^x - 2^y) ≤ L := by
  let d := x - y
  have hd : 0 < d := by unfold d; omega
  have hp : 3 ^ padicValNat 3 d ∣ d :=
    (padicValNat_dvd_iff_le hd.ne').mpr le_rfl
  have hlt : padicValNat 3 d < L :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
      ((Nat.le_of_dvd hd hp).trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) hx))
  have he := padicValNat.pow_sub_pow (p:=3) (by decide : Odd 3)
    (by decide : 1 < 4) (by decide) (by decide) hd.ne'
  rw [one_pow, show 4-1 = (3:ℕ) by rfl, padicValNat.self (by decide : 1 < 3)] at he
  have hpos : 1 < (2:ℤ)^d := one_lt_pow₀ (by decide) hd.ne'
  have hsub : (2:ℤ)^d - 1 ≠ 0 := by omega
  have hf : v ((2^d - 1) * (2^d + 1)) = 1 + padicValNat 3 d := by
    have heq : ((2:ℤ)^d - 1) * (2^d + 1) = ↑((4:ℕ)^d - 1) := by
      rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
      push_cast
      rw [show (4:ℤ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 d, pow_mul]
      ring
    rw [heq, v, padicValInt.of_nat, he]
  rw [v, padicValInt.mul hsub (by omega)] at hf
  have hfac : (2:ℤ)^x - 2^y = 2^y * (2^d - 1) := by
    rw [mul_sub, ← pow_add, show y + d = x by unfold d; omega, mul_one]
  rw [hfac]
  have hy : (2:ℤ)^y ≠ 0 := by positivity
  refine ⟨mul_ne_zero hy hsub, ?_⟩
  rw [v, padicValInt.mul hy hsub, show padicValInt 3 (2^y) = 0 from vtwo y]
  omega

private lemma gap {x y L : ℕ} (hne : x ≠ y) (hx : x < 3^L) (hy : y < 3^L) :
    (2:ℤ)^x - 2^y ≠ 0 ∧ v (2^x - 2^y) ≤ L := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨hn,hv⟩ := gap_aux h hy
    rw [← neg_sub]
    simpa only [v, padicValInt, Int.natAbs_neg, neg_ne_zero] using And.intro hn hv
  · exact gap_aux h hx


/- 齐次情形保持 Y 非零。另一情形保持各个 v₃(bᵢ) - v₃(cᵢ) 之间的距离大于 rL。 -/
private def Good (r L : ℕ) (s : Finset ℕ) (b c : ℕ → ℤ) (Y : ℤ) : Prop :=
  (Y ≠ 0 ∧ ∀ i ∈ s, c i = 0) ∨
  ((∀ i ∈ s, c i ≠ 0) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      v (b i) + v (c j) + r*L < v (b j) + v (c i) ∨
      v (b j) + v (c i) + r*L < v (b i) + v (c j))

private lemma small (L : ℕ) (s : Finset ℕ) (b c : ℕ → ℤ) (Y : ℤ)
    (hb : ∀ i ∈ s, b i ≠ 0) (hg : Good 0 L s b c Y)
    (he : ∀ i ∈ s, b i * Y - c i = 0) : s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have ei := sub_eq_zero.mp (he i hi)
  have ej := sub_eq_zero.mp (he j hj)
  rcases hg with ⟨hy,hz⟩ | ⟨hn,hg⟩
  · exact ((mul_ne_zero (hb i hi) hy) (ei.trans (hz i hi))).elim
  by_contra ne
  have hy : Y ≠ 0 := by intro h; apply hn i hi; rw [← ei,h,mul_zero]
  have h := hg i hi j hj ne
  unfold v at h
  rw [← ei, ← ej, padicValInt.mul (hb i hi) hy,
    padicValInt.mul (hb j hj) hy] at h
  omega


private lemma preserve {r L : ℕ} {s : Finset ℕ} {b c a : ℕ → ℤ} {Y Z : ℤ}
    (hb : ∀ i ∈ s, b i ≠ 0) (hg : Good (r+1) L s b c Y)
    {p : ℕ} (hp : p ∈ s)
    (hmin : ∀ i ∈ s, (v (b p) : ℤ) - v (c p) ≤ (v (b i) : ℤ) - v (c i))
    (hZ : Z = 0 → b p * Y - c p = 0)
    (ha : ∀ i ∈ s, a i ≠ 0 ∧ v (a i) = 0)
    (hd : ∀ i ∈ s.erase p, a p - a i ≠ 0 ∧ v (a p - a i) ≤ L) :
    Good r L (s.erase p) (fun i => b i * (a p - a i))
      (fun i => a i * (b p * c i - b i * c p)) Z := by
  rcases hg with ⟨hy,hc⟩ | ⟨hc,hs⟩
  · left
    constructor
    · intro h
      have e := hZ h
      rw [hc p hp, sub_zero] at e
      exact mul_ne_zero (hb p hp) hy e
    · intro i hi
      simp [hc p hp, hc i (mem_of_mem_erase hi)]
  right
  have changeV : ∀ i ∈ s.erase p,
      a i * (b p * c i - b i * c p) ≠ 0 ∧
      v (a i * (b p * c i - b i * c p)) = v (b p) + v (c i) ∧
      v (b i * (a p - a i)) = v (b i) + v (a p - a i) := by
    intro i hi
    obtain ⟨ne,hi'⟩ := mem_erase.mp hi
    have he := hs p hp i hi' (Ne.symm ne)
    have hm := hmin i hi'
    have eq1 : v (b p * c i) = v (b p) + v (c i) :=
      padicValInt.mul (hb p hp) (hc i hi')
    have eq2 : v (b i * c p) = v (b i) + v (c p) :=
      padicValInt.mul (hb i hi') (hc p hp)
    obtain ⟨hn,hv⟩ := vdiff (mul_ne_zero (hb p hp) (hc i hi'))
      (mul_ne_zero (hb i hi') (hc p hp)) (by omega)
    refine ⟨mul_ne_zero (ha i hi').1 hn, ?_, padicValInt.mul (hb i hi') (hd i hi).1⟩
    exact (padicValInt.mul (ha i hi').1 hn).trans (by
      change v (a i) + v (b p * c i - b i * c p) = _
      rw [(ha i hi').2, zero_add,hv,eq1])
  refine ⟨fun i hi => (changeV i hi).1, ?_⟩
  intro i hi j hj ne
  dsimp
  rw [(changeV i hi).2.1, (changeV j hj).2.1, (changeV i hi).2.2, (changeV j hj).2.2]
  have ho := hs i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) ne
  rw [Nat.succ_mul] at ho
  have h1 := (hd i hi).2
  have h2 := (hd j hj).2
  omega

private lemma transform {X A a B b C c Y Z : ℤ}
    (he : B * Y - C = (X * A - 1) * Z)
    (hd : X * a - 1 ∣ b * Y - c) :
    X * a - 1 ∣ b * (A - a) * Z - a * (B * c - b * C) := by
  obtain ⟨u, hu⟩ := hd
  refine ⟨a * B * u - b * A * Z, ?_⟩
  linear_combination a * B * hu - a * b * he


private lemma bound_sub {b c Y : ℤ} {E t : ℕ}
    (hb : b.natAbs ≤ 2^E) (hc : c.natAbs ≤ 2^E) (hy : Y.natAbs ≤ 2^t) :
    (b*Y-c).natAbs ≤ 2^(E+1+t) := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, pow_add, pow_succ, mul_right_comm, mul_two]
  exact Nat.add_le_add (Nat.mul_le_mul hb hy)
    (hc.trans (Nat.le_mul_of_pos_right _ (by positivity)))

private lemma bound_step {A a B b C c : ℤ} {E W : ℕ}
    (ha : a.natAbs ≤ 2^W) (hA : A.natAbs ≤ 2^W)
    (hb : b.natAbs ≤ 2^E) (hB : B.natAbs ≤ 2^E)
    (hc : c.natAbs ≤ 2^E) (hC : C.natAbs ≤ 2^E) :
    (b * (A-a)).natAbs ≤ 2^(2*E+W+1) ∧
    (a * (B*c-b*C)).natAbs ≤ 2^(2*E+W+1) := by
  constructor
  · rw [Int.natAbs_mul]
    calc
      _ ≤ 2^E * (2^W + 2^W) :=
        Nat.mul_le_mul hb ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add hA ha))
      _ = 2^(E+(W+1)) := by rw [pow_add, pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Int.natAbs_mul]
    calc
      _ ≤ 2^W * (2^E * 2^E + 2^E * 2^E) := by
        refine Nat.mul_le_mul ha ((Int.natAbs_sub_le _ _).trans ?_)
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact Nat.add_le_add (Nat.mul_le_mul hB hc) (Nat.mul_le_mul hb hC)
      _ = 2^(2*E+W+1) := by
        rw [← mul_two, ← pow_add, ← pow_succ, ← pow_add]
        congr 1
        omega


/- 每次消元后，系数上界的指数由 E 变成 2E+W+1，故 E+W+1 恰好翻倍。 -/
private lemma count_system {N W L : ℕ} {X : ℤ} {a : ℕ → ℤ}
    (r : ℕ) (E : ℕ) (s : Finset ℕ) (b c : ℕ → ℤ) (Y : ℤ)
    (budget : 2^r * (E+W+1) + 3 ≤ N)
    (hy : Y.natAbs ≤ 2^(r*N))
    (ha : ∀ i ∈ s, (a i).natAbs ≤ 2^W ∧ a i ≠ 0 ∧ v (a i) = 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ≠ 0 ∧ v (a i - a j) ≤ L)
    (hm : ∀ i ∈ s, 2^(2*N) ≤ (X * a i - 1).natAbs + 1)
    (hb : ∀ i ∈ s, (b i).natAbs ≤ 2^E ∧ b i ≠ 0)
    (hc : ∀ i ∈ s, (c i).natAbs ≤ 2^E)
    (hs : ∀ i ∈ s, X * a i - 1 ∣ b i * Y - c i)
    (hg : Good r L s b c Y) : s.card ≤ r+1 := by
  induction r generalizing E s b c Y with
  | zero =>
    apply small L s b c Y (fun i hi => (hb i hi).2) hg
    intro i hi
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hs i hi)
    have ht := bound_sub (hb i hi).1 (hc i hi) hy
    simp only [pow_zero, one_mul] at budget
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show E+1+0*N+1 < 2*N by omega)
    have := hm i hi
    rw [pow_succ] at hlt
    have : 0 < 2^(E+1+0*N) := by positivity
    omega
  | succ r ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨p,hp,hmin⟩ := exists_min_image s (fun i => (v (b i) : ℤ) - v (c i)) hne
    obtain ⟨Z,hz⟩ := hs p hp
    have hE : E+1+N < 2*N := by
      have := Nat.le_mul_of_pos_left (E+W+1) (by positivity : 0 < 2^(r+1))
      omega
    have hY : Z.natAbs ≤ 2^(r*N) := by
      have hD : 2^(E+1+N) ≤ (X*a p-1).natAbs := by
        have := hm p hp
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) hE
        omega
      apply Nat.le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) hD)
      rw [← Int.natAbs_mul, ← hz]
      refine (bound_sub (hb p hp).1 (hc p hp) hy).trans ?_
      rw [Nat.succ_mul, show E+1+(r*N+N) = E+1+N+r*N by omega, pow_add _ (E+1+N)]
      exact Nat.mul_le_mul_right _ hD
    have hbudget : 2^r * (2*E+W+1+W+1) + 3 ≤ N := by
      rw [show 2*E+W+1+W+1 = 2*(E+W+1) by omega, ← mul_assoc, ← pow_succ]
      exact budget
    have hpairs : ∀ i ∈ s.erase p, a p - a i ≠ 0 ∧ v (a p - a i) ≤ L :=
      fun i hi => hd p hp i (mem_of_mem_erase hi) (Ne.symm (mem_erase.mp hi).1)
    have hgood := preserve (fun i hi => (hb i hi).2) hg hp hmin
      (Z := Z) (fun h => by rw [hz,h,mul_zero]) (fun i hi => (ha i hi).2) hpairs
    have hcard : (s.erase p).card ≤ r+1 := by
      refine ih _ _ _ _ Z hbudget hY (fun i hi => ha i (mem_of_mem_erase hi))
        (fun i hi j hj => hd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
        (fun i hi => hm i (mem_of_mem_erase hi)) ?_ ?_ ?_ hgood
      · intro i hi
        have hi' := mem_of_mem_erase hi
        exact ⟨(bound_step (ha i hi').1 (ha p hp).1 (hb i hi').1 (hb p hp).1
          (hc i hi') (hc p hp)).1, mul_ne_zero (hb i hi').2 (hpairs i hi).1⟩
      · intro i hi
        have hi' := mem_of_mem_erase hi
        exact (bound_step (ha i hi').1 (ha p hp).1 (hb i hi').1 (hb p hp).1
          (hc i hi') (hc p hp)).2
      · exact fun i hi => transform hz (hs i (mem_of_mem_erase hi))
    rw [card_erase_of_mem hp] at hcard
    omega


private lemma three_size (d : ℕ) : 3^d ≤ (2:ℕ)^(2*d) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) d

private lemma int_div {n m : ℕ} (h : (2^n-1) ∣ (3^m-1)) :
    (2:ℤ)^n-1 ∣ 3^m-1 := by
  have h2 : 1 ≤ (2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  have h3 : 1 ≤ (3:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  have e := Int.natCast_dvd_natCast.mpr h
  rw [Nat.cast_sub h2, Nat.cast_sub h3] at e
  push_cast at e
  exact e

private lemma residue_gap {u w H : ℕ} (hne : u ≠ w) (he : u % (H+1) = w % (H+1)) :
    u + H < w ∨ w + H < u := by
  have hu := Nat.mod_add_div u (H+1)
  have hw := Nat.mod_add_div w (H+1)
  rcases lt_trichotomy (u/(H+1)) (w/(H+1)) with h|h|h
  · have hf := Nat.mul_le_mul_left (H+1) h
    rw [Nat.mul_succ] at hf
    omega
  · rw [h] at hu
    omega
  · have hf := Nat.mul_le_mul_left (H+1) h
    rw [Nat.mul_succ] at hf
    omega

/- 固定一个矩形内 m 的一个余数类，同时估计不同的 m 的数量及每个 m 对应的 n 的数量。 -/
private lemma box {k N W L A T : ℕ} (s : Finset ℕ) (m : ℕ → ℕ)
    (budget : 2^(2*k) * (2*W+W+1) + 3 ≤ N)
    (hw : W < 3^L)
    (hn : ∀ i ∈ s, 2*N ≤ i ∧ A ≤ i ∧ i < A+W)
    (hm : ∀ i ∈ s, 1 ≤ m i ∧ m i ≤ k*N ∧ T ≤ m i ∧ m i < T+W)
    (hs : ∀ i ∈ s, 2^i-1 ∣ 3^(m i)-1)
    (hr : ∀ i ∈ s, ∀ j ∈ s, m i % (2*k*L+1) = m j % (2*k*L+1))
    (kind : (∃ d, 1 ≤ d ∧ d ≤ k*N ∧ ∀ i ∈ s, m i = d) ∨ Set.InjOn m s) :
    s.card ≤ 2*k+1 := by
  rcases s.eq_empty_or_nonempty with he|hne
  · simp [he]
  let a := fun i : ℕ => (2:ℤ)^(i-A)
  let X : ℤ := 2^A
  have hX : ∀ i ∈ s, X * a i = (2:ℤ)^i := by
    intro i hi
    dsimp [X,a]
    rw [← pow_add, Nat.add_sub_of_le (hn i hi).2.1]
  have ha : ∀ i ∈ s, (a i).natAbs ≤ 2^W ∧ a i ≠ 0 ∧ v (a i) = 0 := by
    intro i hi
    have := hn i hi
    refine ⟨?_, by unfold a; positivity, vtwo _⟩
    dsimp [a]
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega)
  have hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ≠ 0 ∧ v (a i - a j) ≤ L := by
    intro i hi j hj hij
    have := hn i hi
    have := hn j hj
    exact gap (x:=i-A) (y:=j-A) (by omega) (by omega) (by omega)
  have hD : ∀ i ∈ s, 2^(2*N) ≤ (X * a i - 1).natAbs + 1 := by
    intro i hi
    rw [hX i hi]
    have hj : (2:ℤ)^(2*N) ≤ 2^i := by
      exact_mod_cast Nat.pow_le_pow_right (n:=2) (by decide) (hn i hi).1
    have hh : ((2:ℤ)^(2*N)) ≤ ↑((2^i-1 : ℤ).natAbs + 1 : ℕ) := by
      push_cast
      have := le_abs_self ((2:ℤ)^i-1)
      omega
    exact_mod_cast hh
  have hdiv : ∀ i ∈ s, X * a i - 1 ∣ 3^(m i)-1 := by
    intro i hi
    rw [hX i hi]
    exact int_div (hs i hi)
  have hy : ∀ d ≤ k*N, (3:ℕ)^d ≤ 2^(2*k*N) := by
    intro d h
    rw [mul_assoc]
    exact (three_size d).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rcases kind with ⟨d,hpos,hd',hh⟩ | hinj
  · refine count_system (2*k) (2*W) s (fun _ => 1) (fun _ => 0)
      (3^d-1) budget ?_ ha hd hD ?_ ?_ ?_ (Or.inl ⟨?_, fun _ _ => rfl⟩)
    · have ht : 1 < (3:ℤ)^d := one_lt_pow₀ (by decide) (by omega)
      have ht' : (3:ℤ)^d ≤ 2^(2*k*N) := by exact_mod_cast hy d hd'
      have he : (((3:ℤ)^d-1).natAbs:ℤ) ≤ 2^(2*k*N) := by omega
      exact_mod_cast he
    · exact fun i _ => ⟨Nat.one_le_pow _ _ (by decide), one_ne_zero⟩
    · simp
    · intro i hi
      simpa only [one_mul,sub_zero,hh i hi] using hdiv i hi
    · have : 1 < (3:ℤ)^d := one_lt_pow₀ (by decide) (by omega)
      omega
  · refine count_system (2*k) (2*W) s (fun i => 3^(m i-T)) (fun _ => 1)
      (3^T) budget ?_ ha hd hD ?_ ?_ ?_ (Or.inr ⟨fun _ _ => one_ne_zero, ?_⟩)
    · obtain ⟨i,hi⟩ := hne
      rw [Int.natAbs_pow]
      exact hy T ((hm i hi).2.2.1.trans (hm i hi).2.1)
    · intro i hi
      have := hm i hi
      refine ⟨?_, by positivity⟩
      rw [Int.natAbs_pow]
      exact (three_size (m i-T)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact fun _ _ => Nat.one_le_pow _ _ (by decide)
    · intro i hi
      rw [← pow_add (3:ℤ), Nat.sub_add_cancel (hm i hi).2.2.1]
      exact hdiv i hi
    · intro i hi j hj ne
      have hn' : m i ≠ m j := fun h => ne (hinj hi hj h)
      have := residue_gap hn' (hr i hi j hj)
      have := hm i hi
      have := hm j hj
      dsimp
      rw [vthree, vthree]
      omega


private lemma fibers (s : Finset ℕ) (m : ℕ → ℕ) (R U : ℕ)
    (hm : ∀ i ∈ s, 1 ≤ m i ∧ m i ≤ U)
    (hc : ∀ t ⊆ s, ((∃ d, 1 ≤ d ∧ d ≤ U ∧ ∀ i ∈ t, m i = d) ∨
      Set.InjOn m t) → t.card ≤ R) :
    s.card ≤ R * R := by
  have him : (s.image m).card ≤ R := by
    have hex : ∀ y ∈ s.image m, ∃ i ∈ s, m i = y := fun y hy => mem_image.mp hy
    choose! g hg he using hex
    have sub : (s.image m).image g ⊆ s := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact hg y hy
    have inj : Set.InjOn m ((s.image m).image g) := by
      intro i hi j hj h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
      rw [he y hy, he z hz] at h
      rw [h]
    have h := hc _ sub (Or.inr inj)
    rwa [card_image_of_injOn (show Set.InjOn g (s.image m) from
      fun y hy z hz eq => (he y hy).symm.trans ((congrArg m eq).trans (he z hz)))] at h
  refine (card_le_mul_card_image (f:=m) s R ?_).trans (Nat.mul_le_mul_left R him)
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact hc _ (filter_subset _ _) (Or.inl ⟨m i,(hm i hi).1,(hm i hi).2,
    fun j hj => (mem_filter.mp hj).2⟩)


private lemma in_bin {i q W : ℕ} (hw : 0 < W) (he : i / W = q) :
    q*W ≤ i ∧ i < q*W + W := by
  subst q
  exact ⟨Nat.div_mul_le_self _ _, by
    simpa only [mul_add, mul_one, mul_comm W (i/W)] using Nat.lt_mul_div_succ i hw⟩

private lemma total {k N B W L : ℕ} (s : Finset ℕ) (m : ℕ → ℕ)
    (hN : N = B*W) (hW : 0 < W) (hw : W < 3^L)
    (budget : 2^(2*k) * (2*W+W+1) + 3 ≤ N)
    (hn : ∀ i ∈ s, 2*N ≤ i ∧ i < 128*N)
    (hm : ∀ i ∈ s, 1 ≤ m i ∧ m i ≤ k*N)
    (hs : ∀ i ∈ s, 2^i-1 ∣ 3^(m i)-1) :
    s.card ≤ (128*B) * (k*B+1) * (2*k+1) * (2*k*L+1) * (2*k+1) := by
  let G := 2*k*L+1
  let f := fun i => (i / W, m i / W, m i % G)
  let t := range (128*B) ×ˢ (range (k*B+1) ×ˢ range G)
  have hf : ∀ i ∈ s, f i ∈ t := by
    intro i hi
    simp only [f,t,mem_product,mem_range]
    refine ⟨(Nat.div_lt_iff_lt_mul hW).mpr ?_,
      (Nat.div_lt_iff_lt_mul hW).mpr ?_, Nat.mod_lt _ (Nat.succ_pos _)⟩
    · rw [mul_assoc, ← hN]
      exact (hn i hi).2
    · rw [add_mul, one_mul, mul_assoc, ← hN]
      exact lt_of_le_of_lt (hm i hi).2 (Nat.lt_add_of_pos_right hW)
  refine (card_le_mul_card_image_of_maps_to hf ((2*k+1)*(2*k+1)) ?_).trans ?_
  · rintro ⟨q,u,z⟩ _
    apply fibers _ m (2*k+1) (k*N) (fun i hi => hm i (mem_filter.mp hi).1)
    intro e he kind
    have hin : ∀ i ∈ e, i ∈ s ∧ i/W = q ∧ m i/W = u ∧ m i % G = z := by
      intro i hi
      simpa only [mem_filter,f,Prod.mk.injEq] using he hi
    refine box (A:=q*W) (T:=u*W) e m budget hw ?_ ?_ ?_ ?_ kind
    · intro i hi
      exact ⟨(hn i (hin i hi).1).1,in_bin hW (hin i hi).2.1⟩
    · intro i hi
      have h := hm i (hin i hi).1
      exact ⟨h.1,h.2,in_bin hW (hin i hi).2.2.1⟩
    · exact fun i hi => hs i (hin i hi).1
    · exact fun i hi j hj => (hin i hi).2.2.2.trans (hin j hj).2.2.2.symm
  · simp only [t,card_product,card_range,G]
    exact le_of_eq (by ring)

end MersenneBlocks

open MersenneBlocks

theorem OMA.solution : type_of% @OMA.S_mo_400612_c2.main := by
  intro k hk
  let N : ℕ := 2^(6*k+10)
  let B : ℕ := 2^(2*k+6)
  let W : ℕ := 2^(4*k+4)
  let L : ℕ := 6*k+20
  let s := (Ico (2*N) (128*N)).filter fun n =>
    ∃ m ∈ Icc 1 (k*N), (2^n-1) ∣ (3^m-1)
  have hN : N = B * W := by
    unfold N B W
    rw [← pow_add, show 2*k+6+(4*k+4) = 6*k+10 by omega]
  have hW : 0 < W := by unfold W; positivity
  have hw : W < 3^L :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 4*k+4 < L by unfold L; omega)).trans_le
      (Nat.pow_le_pow_left (by decide) _)
  have budget : 2^(2*k) * (2*W+W+1) + 3 ≤ N := by
    rw [hN, show B = 2^(2*k)*64 by unfold B; rw [pow_add]; rfl, mul_assoc]
    have h1 : 1 ≤ 2^(2*k) := Nat.one_le_pow _ _ (by decide)
    have h2 := Nat.mul_le_mul_left (2^(2*k)) (show 2*W+W+1+3 ≤ 64*W by omega)
    rw [mul_add _ _ 3] at h2
    omega
  have hs : ∀ n ∈ s, ∃ m ∈ Icc 1 (k*N), (2^n-1) ∣ (3^m-1) :=
    fun n hn => (mem_filter.mp hn).2
  choose! m hm hd using hs
  exact total s m hN hW hw budget (fun i hi => mem_Ico.mp (mem_filter.mp hi).1)
    (fun i hi => mem_Icc.mp (hm i hi)) hd

