import OMAStatements.S_mo_232651_c2

open OMA.S_mo_232651_c2 Finset Filter

namespace TwistProof

noncomputable section

variable {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {G : DGLA A} {H : DGLA B} {f t : List A → B} {w : A}
  {u v : ℕ → B} {b c : B}

def shift (u : ℕ → B) : ℕ → B
  | 0 => 0
  | j+1 => u j

def cauchy (H : DGLA B) (u v : ℕ → B) (j : ℕ) :=
  ∑ k ∈ range (j+1), H.q (u k) (v (j-k))

/- 逐阶截断与求和。 -/
def Bound (H : DGLA B) (u : ℕ → B) (b : B) : Prop :=
  ∀ n, b - ∑ j ∈ range n, u j ∈ H.fil n

lemma toSum (h : Bound H u b) : Sums H u b := by
  intro p
  filter_upwards [eventually_ge_atTop p] with n hn
  exact H.down hn (h n)

lemma eqSum (h : Sums H u b) (h' : Sums H v c) (e : ∀ j, u j = v j) : b = c := by
  have : u = v := funext e
  subst v
  apply sub_eq_zero.mp
  apply H.sep
  intro p
  obtain ⟨n, hn, hn'⟩ := ((h p).and (h' p)).exists
  simpa only [sub_sub_sub_cancel_right] using (H.fil p).sub_mem hn hn'

lemma plusSum (h : Sums H u b) (h' : Sums H v c) :
    Sums H (fun j => u j + v j) (b+c) := by
  intro p
  filter_upwards [h p, h' p] with n hn hn'
  rw [sum_add_distrib, add_sub_add_comm]
  exact (H.fil p).add_mem hn hn'

lemma scaleSum (r : ℚ) (h : Sums H u b) :
    Sums H (fun j => r • u j) (r • b) := by
  intro p
  filter_upwards [h p] with n hn
  rw [← Finset.smul_sum, ← smul_sub]
  exact (H.fil p).smul_mem r hn

lemma diffSum (h : Sums H u b) : Sums H (fun j => H.d (u j)) (H.d b) := by
  intro p
  filter_upwards [h p] with n hn
  simpa only [map_sub, map_sum] using H.df hn

lemma shiftSum (h : Sums H u b) : Sums H (shift u) b := by
  intro p
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h p)
  apply eventually_atTop.2
  refine ⟨n+1, ?_⟩
  rintro (_ | m) hm
  · omega
  rw [sum_range_succ']
  simpa only [shift, add_zero] using hn m (by omega)

lemma listSum {ι : Type} (l : List ι) (s : ι → ℕ → B) (z : ι → B)
    (h : ∀ x, Sums H (s x) (z x)) :
    Sums H (fun j => (l.map (fun x => s x j)).sum) (l.map z).sum := by
  induction l with
  | nil => intro p; simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact plusSum (h x) ih

lemma allFil (G : DGLA A) (a : A) : a ∈ G.fil 0 := by rw [G.full]; trivial

lemma productSum (hu : Bound H u b) (hv : Bound H v c)
    (ord : ∀ k, u k ∈ H.fil k) : Sums H (cauchy H u v) (H.q b c) := by
  apply toSum
  intro n
  unfold cauchy
  rw [sum_range_diag_flip n (fun i j => H.q (u i) (v j))]
  have h := H.qf (hu n) (allFil H c)
  rw [Nat.add_zero, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply] at h
  rw [← sub_add_sub_cancel (H.q b c) (∑ i ∈ range n, H.q (u i) c) _]
  apply (H.fil n).add_mem h
  rw [← sum_sub_distrib]
  apply (H.fil n).sum_mem
  intro i hi
  rw [← map_sum, ← map_sub]
  exact H.down (by have := mem_range.mp hi; show n ≤ i + (n-i); omega)
    (H.qf (ord i) (hv (n-i)))

lemma allDepth (G : DGLA A) (xs : List A) : depth G xs 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨0, 0, rfl, allFil G x, ih⟩

lemma termFil (hf : Taylor G H f) (hw : w ∈ G.fil 1)
    {xs p} (hx : depth G xs p) (j : ℕ) : coeff f w xs j ∈ H.fil (j+p) := by
  apply (H.fil _).smul_mem
  apply hf.filt
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨1, j+p, by omega, hw, ih⟩

lemma orderTerm (hf : Taylor G H f) (hw : w ∈ G.fil 1)
    (xs : List A) (j : ℕ) : coeff f w xs j ∈ H.fil j :=
  termFil hf hw (allDepth G xs) j

lemma makeTaylor (hf : Taylor G H f) (hw : MC G w) :
    ∃ t : List A → B, ∀ xs, Bound H (coeff f w xs) (t xs) := by
  have h : ∀ xs, ∃ b, Bound H (coeff f w xs) b := by
    intro xs
    apply H.complete (fun n => ∑ j ∈ range n, coeff f w xs j)
    intro n
    rw [sum_range_succ, add_sub_cancel_left]
    exact orderTerm hf hw.2.1 xs n
  exact Classical.axiomOfChoice h

lemma sumFil (h : Sums H u b) {p} (hu : ∀ j, u j ∈ H.fil p) : b ∈ H.fil p := by
  obtain ⟨n, hn⟩ := (h p).exists
  simpa only [sub_add_cancel] using (H.fil p).add_mem hn
    ((H.fil p).sum_mem (t := range n) (f := u) fun j _ => hu j)

omit [AddCommGroup A] [Module ℚ A] in
lemma zeroCoeff (f : List A → B) (w : A) (xs : List A) : coeff f w xs 0 = f xs := by
  simp [coeff]

lemma congrFil (hf : Taylor G H f) (hw : MC G w)
    (ht : ∀ xs, Sums H (coeff f w xs) (t xs)) {xs p} (hx : depth G xs p) :
    t xs - f xs ∈ H.fil (p+1) := by
  obtain ⟨n, hn, hn'⟩ := ((ht xs (p+1)).and (eventually_ge_atTop 1)).exists
  cases n with
  | zero => omega
  | succ m =>
    rw [sum_range_succ', zeroCoeff] at hn
    have hr : ∑ j ∈ range m, coeff f w xs (j+1) ∈ H.fil (p+1) := by
      apply (H.fil _).sum_mem
      intro j _
      exact H.down (show p+1 ≤ j+1+p by omega) (termFil hf hw.2.1 hx _)
    convert (H.fil _).add_mem hn hr using 1
    abel

lemma properties (hf : Taylor G H f) (hw : MC G w)
    (ht : ∀ xs, Sums H (coeff f w xs) (t xs)) : Taylor G H t := by
  constructor
  · intro l r x y
    apply eqSum (ht _) (plusSum (ht _) (ht _))
    intro j
    simp only [coeff, ← List.append_assoc, hf.add, smul_add]
  · intro l r c x
    apply eqSum (ht _) (scaleSum c (ht _))
    intro j
    simp only [coeff, ← List.append_assoc, hf.smul]
    apply smul_comm
  · intro l r i j x y hx hy
    apply eqSum (ht _) (scaleSum _ (ht _))
    intro k
    simp only [coeff, ← List.append_assoc, hf.swap _ _ hx hy]
    apply smul_comm
  · intro xs hx
    apply H.closed
    intro p
    obtain ⟨n, hn⟩ := (ht (vals xs) p).exists
    refine ⟨_, ?_, hn⟩
    apply (H.gr _).sum_mem
    intro j _
    apply (H.gr _).smul_mem
    have aux : ∀ k, f (List.replicate k w ++ vals xs) ∈ H.gr (wt xs) := by
      intro k
      have hg : homogeneous G (List.replicate k (0,w) ++ xs) := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · have he := (List.mem_replicate.mp hz).2
          subst z
          exact hw.1
        exact hx _ hz
      simpa [wt, vals] using hf.graded _ hg
    exact aux j
  · intro xs p hx
    apply sumFil (ht _)
    intro j
    exact H.down (show p ≤ j+p by omega) (termFil hf hw.2.1 hx j)

/- 扭曲的态射恒等式。 -/
lemma vanishes (hf : Taylor G H f) (xs : List A) : f (0 :: xs) = 0 := by
  simpa using hf.smul [] xs 0 0

lemma killCurvature (hw : MC G w) (ht : Taylor G H t) (xs : List A) :
    t (G.d w :: xs) + t (((1/2 : ℚ) • G.q w w) :: xs) = 0 := by
  have h := ht.add [] xs (G.d w) ((1/2 : ℚ) • G.q w w)
  rw [hw.2.2] at h
  exact h.symm.trans (vanishes ht xs)

lemma sumCurvature (hw : MC G w) (ht : Taylor G H t)
    (hs : ∀ xs, Sums H (coeff f w xs) (t xs)) (xs : List A) :
    Sums H (fun j => shift (coeff f w (G.d w :: xs)) j +
      shift (shift (coeff f w (((1/2 : ℚ) • G.q w w) :: xs))) j) 0 := by
  rw [← killCurvature hw ht xs]
  exact plusSum (shiftSum (hs _)) (shiftSum (shiftSum (hs _)))

lemma twistChain {d : A →ₗ[ℚ] A} {e : B →ₗ[ℚ] B}
    (ht : Taylor G H t) (he : Intertwines G H d e t)
    {i x} (hx : x ∈ G.gr i) : e (t [x]) = t [d x] := by
  have hn : homogeneous G [(i,x)] := by simpa [homogeneous] using hx
  have h := he [(i,x)] (by simp) hn
  simpa [proper, splits, src, wt, vals, sign, vanishes ht] using h

/- 分离二分中的两个端点。 -/
section Combinatorics
omit [AddCommGroup A] [Module ℚ A]

def block (xs : Args A) (k : Args A → Args A → B) :=
  ((splits xs).map (fun s => s.1 • k s.2.1 s.2.2)).sum

omit [Module ℚ B] in
lemma endsL (xs : Args A) (k : Split A → B) :
    ((splits xs).map (fun s => if s.2.1.isEmpty then k s else 0)).sum =
      k (1, [], xs) := by
  induction xs generalizing k with
  | nil => simp [splits]
  | cons x xs ih =>
    simp only [splits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    simpa [wt, sign] using ih (fun s => k
      (s.1 * sign (x.1 * wt s.2.1), s.2.1, x :: s.2.2))

omit [Module ℚ B] in
lemma endsR (xs : Args A) (k : Split A → B) :
    ((splits xs).map (fun s => if s.2.2.isEmpty then k s else 0)).sum =
      k (1, xs, []) := by
  induction xs generalizing k with
  | nil => simp [splits]
  | cons x xs ih =>
    simp only [splits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    simpa using ih (fun s => k (s.1, x :: s.2.1, s.2.2))

omit [Module ℚ B] in
lemma partitionSum (l : List (Split A)) (k : Split A → B)
    (hk : ∀ r, (r, [], []) ∉ l) :
    (l.map k).sum =
      (l.map (fun s => if s.2.1.isEmpty then k s else 0)).sum +
      (l.map (fun s => if s.2.2.isEmpty then k s else 0)).sum +
      ((l.filter (fun s => !s.2.1.isEmpty && !s.2.2.isEmpty)).map k).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    specialize ih (fun r h => hk r (List.mem_cons_of_mem _ h))
    rcases s with ⟨r, _ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩
    · exact (hk r List.mem_cons_self).elim
    all_goals simp [ih]
    all_goals abel

lemma endpoints {xs : Args A} (hne : xs ≠ []) (k : Args A → Args A → B) :
    block xs k = k [] xs + k xs [] +
      ((proper xs).map (fun s => s.1 • k s.2.1 s.2.2)).sum := by
  have hk : ∀ r, (r, [], []) ∉ splits xs := by
    cases xs with
    | nil => contradiction
    | cons => simp [splits]
  unfold block
  rw [partitionSum _ _ hk, endsL, endsR, one_smul, one_smul]
  rfl

lemma splitZero (x : A) (xs : Args A) (k : Args A → Args A → B) :
    block ((0,x) :: xs) k =
    block xs (fun l r => k ((0,x) :: l) r) +
    block xs (fun l r => k l ((0,x) :: r)) := by
  simp [block, splits, Function.comp_def, sign]

lemma blockDeriv (xs : Args A) (q : ℚ) (k l r : Args A → Args A → B)
    (h : ∀ s ∈ splits xs, q • k s.2.1 s.2.2 = l s.2.1 s.2.2 + r s.2.1 s.2.2) :
    q • block xs k = block xs l + block xs r := by
  unfold block
  rw [List.smul_sum, List.map_map, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  simp only [Function.comp_apply, smul_comm q s.1, h s hs, smul_add]

lemma dCoeff (f : List A → B) (a : A) (xs : List A) (j : ℕ) :
    (j+1 : ℚ) • coeff f a xs (j+1) = coeff f a (a :: xs) j := by
  unfold coeff
  rw [List.replicate_succ', List.append_assoc, List.singleton_append, smul_smul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev,
    mul_left_comm, mul_inv_cancel₀ (by positivity : (j:ℚ) + 1 ≠ 0), mul_one]

end Combinatorics

lemma leftHom {xs : Args A} (hx : homogeneous G xs) {s} (hs : s ∈ splits xs) :
    homogeneous G s.2.1 := by
  induction xs generalizing s with
  | nil =>
    simp [splits] at hs
    subst s
    simp [homogeneous]
  | cons x xs ih =>
    have hh : homogeneous G xs := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    simp only [splits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx _ List.mem_cons_self
      exact ih hh ha _ hz
    · exact ih hh (s := a) ha

/- Cauchy 乘积满足 Leibniz 法则。 -/
def diff (s : ℕ → B) (j : ℕ) := (j+1 : ℚ) • s (j+1)

lemma diffProduct (H : DGLA B) (u v : ℕ → B) (j : ℕ) :
    diff (cauchy H u v) j = cauchy H (diff u) v j + cauchy H u (diff v) j := by
  let a (k : ℕ) := (k : ℚ) • H.q (u k) (v (j+1-k))
  let b (k : ℕ) := ((j+1-k : ℕ) : ℚ) • H.q (u k) (v (j+1-k))
  have e : diff (cauchy H u v) j = ∑ k ∈ range (j+1+1), (a k + b k) := by
    rw [diff, cauchy, Finset.smul_sum]
    apply sum_congr rfl
    intro k hk
    have h : k ≤ j+1 := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold a b
    rw [← add_smul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one, add_sub_cancel]
  rw [e, sum_add_distrib, sum_range_succ' a, sum_range_succ b]
  have ha : a 0 = 0 := by simp [a]
  have hb : b (j+1) = 0 := by simp [b]
  rw [ha, hb, add_zero, add_zero]
  congr 1
  · apply sum_congr rfl
    intro k hk
    simp [a, diff]
  · apply sum_congr rfl
    intro k hk
    have h : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
    simp [b, diff, show j+1-k = j-k+1 by omega]

/- 对源端选取的子列，按消耗的标记数组织系数。 -/
def insertQ (G : DGLA A) (f : List A → B) (a : A) (l : Args A)
    (r : List A) (j : ℕ) : B :=
  match l with
  | [] => shift (coeff f a (G.d a :: r)) j +
          shift (shift (coeff f a (((1/2 : ℚ) • G.q a a) :: r))) j
  | [x] => coeff f a (G.d x.2 :: r) j + shift (coeff f a (G.q a x.2 :: r)) j
  | [x,y] => coeff f a (G.q x.2 y.2 :: r) j
  | _ => 0

lemma diffShift (u : ℕ → B) (j : ℕ) :
    diff (shift u) j = u j + shift (diff u) j := by
  cases j with
  | zero => simp [diff, shift]
  | succ k => simp [diff, shift, add_smul, add_comm]

lemma diffShiftTwo (u : ℕ → B) (j : ℕ) :
    diff (shift (shift u)) j = (2:ℚ) • shift u j + shift (shift (diff u)) j := by
  cases j with
  | zero => simp [diff, shift]
  | succ k => simp only [diffShift, shift, two_smul, add_assoc]

lemma diffAfter (hf : Taylor G H f) (hw : w ∈ G.gr 0)
    {x i} (hx : x ∈ G.gr i) (r : List A) :
    diff (coeff f w (x :: r)) = coeff f w (x :: w :: r) := by
  funext j
  rw [diff, dCoeff]
  simp only [coeff, hf.swap _ _ hw hx, sign, zero_mul, zpow_zero, one_smul]

lemma doubleHalf (hf : Taylor G H f) (r : List A) (j : ℕ) :
    (2:ℚ) • shift (coeff f w (((1/2:ℚ) • G.q w w) :: r)) j =
      shift (coeff f w (G.q w w :: r)) j := by
  cases j with
  | zero => simp [shift]
  | succ k =>
    simp only [shift, coeff, hf.smul]
    rw [smul_comm (2:ℚ), smul_smul (2:ℚ)]
    norm_num

lemma diffInsert (hf : Taylor G H f) (hw : w ∈ G.gr 0)
    {l : Args A} (hl : homogeneous G l) (r : List A) (j : ℕ) :
    (j+1 : ℚ) • insertQ G f w l r (j+1) =
      insertQ G f w ((0,w) :: l) r j + insertQ G f w l (w :: r) j := by
  have hs : ∀ u : ℕ → B, (j+1:ℚ) • shift u (j+1) = u j + shift (diff u) j :=
    fun u => diffShift u j
  have hs' : ∀ u : ℕ → B, (j+1:ℚ) • shift (shift u) (j+1) =
      (2:ℚ) • shift u j + shift (shift (diff u)) j := fun u => diffShiftTwo u j
  cases l with
  | nil =>
    have hh := (G.gr _).smul_mem (1/2:ℚ) (G.qg hw hw)
    simp only [insertQ, smul_add, hs', hs, doubleHalf hf,
      diffAfter hf hw (G.dg hw), diffAfter hf hw hh]
    abel
  | cons x xs =>
    have hx := hl x List.mem_cons_self
    cases xs with
    | nil =>
      simp only [insertQ, smul_add, hs, diffAfter hf hw (G.qg hw hx)]
      rw [← diff, diffAfter hf hw (G.dg hx)]
      abel
    | cons y ys =>
      have hy := hl y (by simp)
      cases ys with
      | nil =>
        simp only [insertQ, zero_add]
        rw [← diff, diffAfter hf hw (G.qg hx hy)]
      | cons => simp [insertQ]

def targetCoeff (H : DGLA B) (f : List A → B) (w : A) (xs : Args A) (j : ℕ) :=
  H.d (coeff f w (vals xs) j) + (1/2 : ℚ) • block xs (fun l r =>
    cauchy H (coeff f w (vals l)) (coeff f w (vals r)) j)

def sourceCoeff (G : DGLA A) (f : List A → B) (w : A) (xs : Args A) (j : ℕ) :=
  block xs (fun l r => insertQ G f w l (vals r) j)

omit [AddCommGroup A] [Module ℚ A] in
lemma diffTarget (H : DGLA B) (f : List A → B) (w : A) (xs : Args A) (j : ℕ) :
    (j+1:ℚ) • targetCoeff H f w xs (j+1) = targetCoeff H f w ((0,w) :: xs) j := by
  have hd : ∀ ys, diff (coeff f w ys) = coeff f w (w :: ys) :=
    fun ys => funext (dCoeff f w ys)
  unfold targetCoeff
  rw [smul_add, ← map_smul, dCoeff, smul_comm _ (1/2:ℚ), splitZero]
  congr 2
  apply blockDeriv
  intro s _
  rw [← diff, diffProduct, hd, hd]
  rfl

lemma diffSource (hf : Taylor G H f) (hw : w ∈ G.gr 0)
    {xs : Args A} (hx : homogeneous G xs) (j : ℕ) :
    (j+1:ℚ) • sourceCoeff G f w xs (j+1) = sourceCoeff G f w ((0,w) :: xs) j := by
  unfold sourceCoeff
  rw [splitZero]
  apply blockDeriv
  intro s hs
  exact diffInsert hf hw (leftHom hx hs) _ _

lemma insertZero (hf : Taylor G H f) (w : A) (l : Args A) (r : List A) :
    insertQ G f w l r 0 = f (src G G.d l :: r) := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
    simp [insertQ, zeroCoeff, src, shift, vanishes hf]

lemma initial (h0 : f [] = 0) (hf : Taylor G H f)
    (he : Intertwines G H G.d H.d f) (w : A) {xs : Args A} (hx : homogeneous G xs) :
    targetCoeff H f w xs 0 = sourceCoeff G f w xs 0 := by
  by_cases hne : xs = []
  · subst xs
    simp [targetCoeff, sourceCoeff, insertZero hf, block, splits, vals, src,
      cauchy, zeroCoeff, h0, vanishes hf]
  have hc : ∀ l r, cauchy H (coeff f w l) (coeff f w r) 0 = H.q (f l) (f r) := by
    intro l r
    simp [cauchy, zeroCoeff]
  simp only [targetCoeff, sourceCoeff, zeroCoeff, hc, insertZero hf]
  rw [endpoints hne]
  simpa only [vals, List.map_nil, h0, map_zero, LinearMap.zero_apply, zero_add, block]
    using he xs hne hx

/-- 逐次插入零次自变量。两端形式导数的第 j 项都等于再插入一个参数后的第 j 项。 -/
lemma coefficientEq (h0 : f [] = 0) (hf : Taylor G H f)
    (he : Intertwines G H G.d H.d f) (hw : w ∈ G.gr 0)
    {xs : Args A} (hx : homogeneous G xs) (j : ℕ) :
    targetCoeff H f w xs j = sourceCoeff G f w xs j := by
  induction j generalizing xs with
  | zero => exact initial h0 hf he w hx
  | succ j ih =>
    have h : homogeneous G ((0,w) :: xs) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hw
      exact hx z hz
    apply (smul_right_inj (show (j+1 : ℚ) ≠ 0 by positivity)).mp
    rw [diffTarget, diffSource hf hw hx, ih h]

lemma sumInsert (hw : MC G w) (ht : Taylor G H t)
    (hs : ∀ xs, Sums H (coeff f w xs) (t xs)) (l : Args A) (r : List A) :
    Sums H (insertQ G f w l r) (t (src G (twist G w) l :: r)) := by
  cases l with
  | nil =>
    simp only [src, vanishes ht]
    exact sumCurvature hw ht hs r
  | cons x xs =>
    cases xs with
    | nil =>
      rw [src, twist, LinearMap.add_apply,
        show ∀ a b, t ((a+b) :: r) = t (a :: r) + t (b :: r) from
          fun a b => ht.add [] r a b]
      exact plusSum (hs _) (shiftSum (hs _))
    | cons y ys =>
      cases ys with
      | nil => exact hs _
      | cons =>
        simp only [src, vanishes ht]
        intro p
        simp [insertQ]

def Balance (G : DGLA A) (H : DGLA B) (w : A) (t : List A → B) : Prop :=
  ∀ xs : Args A, homogeneous G xs →
    H.d (t (vals xs)) +
      (1/2 : ℚ) • block xs (fun l r => H.q (t (vals l)) (t (vals r))) =
    block xs (fun l r => t (src G (twist G w) l :: vals r))

lemma balance (h0 : f [] = 0) (hf : Taylor G H f) (he : Intertwines G H G.d H.d f)
    (hw : MC G w) (ht : Taylor G H t) (hb : ∀ xs, Bound H (coeff f w xs) (t xs)) :
    Balance G H w t := by
  intro xs hx
  have hs := fun ys => toSum (hb ys)
  have prod := fun ys zs => productSum (hb ys) (hb zs) (orderTerm hf hw.2.1 ys)
  have hl := plusSum (diffSum (hs (vals xs)))
    (scaleSum (1/2) (listSum (splits xs) _ _
      (fun s => scaleSum s.1 (prod (vals s.2.1) (vals s.2.2)))))
  have hr := listSum (splits xs) _ _
    (fun s => scaleSum s.1 (sumInsert hw ht hs s.2.1 (vals s.2.2)))
  exact eqSum hl hr (coefficientEq h0 hf he hw.1 hx)

lemma imageMC (h0 : f [] = 0) (hf : Taylor G H f) (hw : MC G w)
    (ht : Taylor G H t) (hs : ∀ xs, Sums H (coeff f w xs) (t xs))
    (he : Balance G H w t) : MC H (t []) := by
  refine ⟨ht.graded [] (by simp [homogeneous]), ?_, ?_⟩
  · simpa [h0] using congrFil hf hw hs (allDepth G [])
  · simpa [block, splits, src, vals, vanishes ht] using he [] (by simp [homogeneous])

lemma twistedHom (ht : Taylor G H t) (he : Balance G H w t) :
    Intertwines G H (twist G w) (twist H (t [])) t := by
  intro xs hne hx
  have h := he xs hx
  rw [endpoints hne] at h
  have hs : H.q (t (vals xs)) (t (vals [])) = H.q (t (vals [])) (t (vals xs)) := by
    simpa [wt, sign] using H.symm (ht.graded xs hx) (ht.graded [] (by simp [homogeneous]))
  rw [hs] at h
  rw [show twist H (t []) = H.d + H.q (t []) from rfl, LinearMap.add_apply]
  refine Eq.trans ?_ h
  change H.d (t (vals xs)) + H.q (t (vals [])) (t (vals xs)) + _ = _
  module

lemma twistSq (hw : MC G w) {i x} (hx : x ∈ G.gr i) :
    twist G w (twist G w x) = 0 := by
  have h1 := G.deriv hw.1 hx
  have h2 := G.jac hw.1 hw.1 hx
  have h3 := congrArg (fun y => G.q y x) hw.2.2
  simp only [sign, zero_add, mul_zero, zpow_zero, one_smul] at h1 h2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    map_zero, LinearMap.zero_apply] at h3
  simp only [twist, LinearMap.add_apply, map_add, G.dd]
  linear_combination (norm := module) h1 + (1/2 : ℚ) • h2 - h3

/- 映射锥上的滤过微分。 -/
structure Differential (G : DGLA A) (d : A →ₗ[ℚ] A) : Prop where
  deg : ∀ {i x}, x ∈ G.gr i → d x ∈ G.gr (i+1)
  filt : ∀ {p x}, x ∈ G.fil p → d x ∈ G.fil p
  sq : ∀ {i x}, x ∈ G.gr i → d (d x) = 0

lemma ordinary (G : DGLA A) : Differential G G.d :=
  ⟨G.dg, G.df, fun {_ x} _ => G.dd x⟩

lemma deeper (hw : MC G w) {x p} (hx : x ∈ G.fil p) : G.q w x ∈ G.fil (p+1) := by
  rw [add_comm p 1]
  exact G.qf hw.2.1 hx

lemma twisted (hw : MC G w) : Differential G (twist G w) := by
  constructor
  · intro i x hx
    apply (G.gr _).add_mem (G.dg hx)
    simpa using G.qg hw.1 hx
  · intro p x hx
    exact (G.fil p).add_mem (G.df hx) (G.down (Nat.le_succ p) (deeper hw hx))
  · exact twistSq hw

structure OnCone (G : DGLA A) (H : DGLA B) (D : A × B → A × B) : Prop where
  add : ∀ x y, D (x+y) = D x + D y
  move : ∀ {i p z}, z ∈ layer G H i p → D z ∈ layer G H (i+1) p
  sq : ∀ {i p z}, z ∈ layer G H i p → D (D z) = 0

variable {D E : A × B → A × B}

lemma coneDiff {d : A →ₗ[ℚ] A} {e : B →ₗ[ℚ] B}
    (hd : Differential G d) (he : Differential H e) (hf : Taylor G H f)
    (chain : ∀ {i x}, x ∈ G.gr i → e (f [x]) = f [d x]) :
    OnCone G H (cone d e f) := by
  constructor
  · intro x y
    have h : f [x.1 + y.1] = f [x.1] + f [y.1] := hf.add [] [] _ _
    simp only [cone, Prod.fst_add, Prod.snd_add, map_add, h, add_sub_add_comm]
    rfl
  · intro i p z hz
    rcases hz with ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    refine ⟨⟨hd.deg hx, hd.filt hx'⟩, ?_, (H.fil p).sub_mem
      (hf.filt (xs := [z.1]) ⟨p, 0, rfl, hx', rfl⟩) (he.filt hy')⟩
    change f [z.1] - e z.2 ∈ H.gr (i+1-1)
    rw [add_sub_cancel_right]
    apply (H.gr i).sub_mem
    · have hh : homogeneous G [(i,z.1)] := by simpa [homogeneous] using hx
      simpa [vals, wt] using hf.graded _ hh
    · simpa using he.deg hy
  · intro i p z hz
    rcases hz with ⟨⟨hx, _⟩, ⟨hy, _⟩⟩
    simp only [cone, hd.sq hx, map_sub, chain hx, he.sq hy, sub_zero, sub_self]
    rfl

lemma OnCone.zero (h : OnCone G H D) : D 0 = 0 := by
  have he := h.add 0 0
  rw [zero_add] at he
  exact add_left_cancel (show D 0 + D 0 = D 0 + 0 by rw [← he, add_zero])

lemma OnCone.sub (h : OnCone G H D) (x y : A × B) : D (x-y) = D x - D y := by
  rw [eq_sub_iff_add_eq, ← h.add, sub_add_cancel]

lemma lower {p r : ℕ} {i : ℤ} (h : p ≤ r) :
    layer G H i r ≤ layer G H i p :=
  fun _ hz => ⟨⟨hz.1.1, G.down h hz.1.2⟩, hz.2.1, H.down h hz.2.2⟩

def Raises (G : DGLA A) (H : DGLA B) (D E : A × B → A × B) : Prop :=
  ∀ {i p z}, z ∈ layer G H i p → E z - D z ∈ layer G H (i+1) (p+1)

lemma perturbation (hf : Taylor G H f) (hw : MC G w) (hw' : MC H (t []))
    (hs : ∀ xs, Sums H (coeff f w xs) (t xs))
    (hD : OnCone G H (cone G.d H.d f))
    (hE : OnCone G H (cone (twist G w) (twist H (t [])) t)) :
    Raises G H (cone G.d H.d f) (cone (twist G w) (twist H (t [])) t) := by
  intro i p z hz
  have h := (layer G H (i+1) p).sub_mem (hE.move hz) (hD.move hz)
  refine ⟨⟨h.1.1, ?_⟩, h.2.1, ?_⟩
  · simp only [cone, twist, LinearMap.add_apply, Prod.fst_sub, add_sub_cancel_left]
    exact deeper hw hz.1.2
  · have ht := congrFil hf hw hs (xs := [z.1]) (p := p) ⟨p, 0, rfl, hz.1.2, rfl⟩
    simp only [Prod.snd_sub, cone, twist, LinearMap.add_apply]
    rw [show t [z.1] - (H.d z.2 + H.q (t []) z.2) - (f [z.1] - H.d z.2) =
      (t [z.1] - f [z.1]) - H.q (t []) z.2 by abel]
    exact (H.fil (p+1)).sub_mem ht (deeper hw' hz.2.2)

/- 先用下一层的正合性消去原微分下的障碍，再在本层求原像。 -/
def ExactAtAll (G : DGLA A) (H : DGLA B) (D : A × B → A × B) : Prop :=
  ∀ i p z, z ∈ layer G H i p → D z = 0 → ∃ u ∈ layer G H (i-1) p, D u = z

lemma improve (hD : OnCone G H D)
    (hr : Raises G H D E) (hq : ExactAtAll G H D)
    {i p z} (hz : z ∈ layer G H i p) (he : E z = 0) :
    ∃ a ∈ layer G H (i-1) p, z - E a ∈ layer G H i (p+1) := by
  have hd : D z ∈ layer G H (i+1) (p+1) := by
    simpa [he] using hr hz
  obtain ⟨b, hb, hb'⟩ := hq _ _ _ hd (hD.sq hz)
  rw [add_sub_cancel_right] at hb
  obtain ⟨a, ha, ha'⟩ := hq _ _ _ ((layer G H i p).sub_mem hz (lower (Nat.le_succ p) hb))
    (by rw [hD.sub, hb', sub_self])
  refine ⟨a, ha, ?_⟩
  have h := hr ha
  rw [sub_add_cancel, ha'] at h
  convert (layer G H i (p+1)).sub_mem hb h using 1
  abel

lemma completeLayer {i : ℤ} (a : ℕ → A × B)
    (ha : ∀ n, a n ∈ layer G H i 0)
    (hs : ∀ n, a (n+1) - a n ∈ layer G H i n) :
    ∃ u, ∀ n, u - a n ∈ layer G H i n := by
  obtain ⟨x, hx⟩ := G.complete (fun n => (a n).1) (fun n => (hs n).1.2)
  obtain ⟨y, hy⟩ := H.complete (fun n => (a n).2) (fun n => (hs n).2.2)
  have gx := G.closed i x (fun n => ⟨_, (ha n).1.1, hx n⟩)
  have gy := H.closed (i-1) y (fun n => ⟨_, (ha n).2.1, hy n⟩)
  exact ⟨(x,y), fun n => ⟨⟨(G.gr i).sub_mem gx (ha n).1.1, hx n⟩,
    (H.gr (i-1)).sub_mem gy (ha n).2.1, hy n⟩⟩

lemma transfer (hD : OnCone G H D) (hE : OnCone G H E)
    (hr : Raises G H D E) (hq : ExactAtAll G H D) : ExactAtAll G H E := by
  intro i p z hz he
  let Approx (n : ℕ) := {a : A × B // a ∈ layer G H (i-1) p ∧
    z - E a ∈ layer G H i (p+n)}
  have step : ∀ n (a : Approx n), ∃ b : Approx (n+1),
      b.val - a.val ∈ layer G H (i-1) n := by
    intro n a
    have hclosed : E (z - E a.val) = 0 := by
      rw [hE.sub, he, hE.sq a.property.1, sub_self]
    obtain ⟨b, hb, hb'⟩ := improve hD hr hq a.property.2 hclosed
    have mem : a.val + b ∈ layer G H (i-1) p :=
      (layer G H (i-1) p).add_mem a.property.1 (lower (Nat.le_add_right p n) hb)
    have err : z - E (a.val + b) ∈ layer G H i (p+(n+1)) := by
      rw [hE.add, ← sub_sub, ← Nat.add_assoc]
      exact hb'
    refine ⟨⟨a.val+b, mem, err⟩, ?_⟩
    change a.val + b - a.val ∈ _
    rw [add_sub_cancel_left]
    exact lower (Nat.le_add_left n p) hb
  let start : Approx 0 := ⟨0, (layer G H (i-1) p).zero_mem,
    by rw [hE.zero, sub_zero, Nat.add_zero]; exact hz⟩
  let seq : ∀ n, Approx n := Nat.rec (motive := Approx) start
    (fun n a => (step n a).choose)
  obtain ⟨a, ha⟩ := completeLayer (G := G) (H := H) (i := i-1)
    (fun n => (seq n).val) (fun n => lower (Nat.zero_le p) (seq n).property.1)
    (fun n => (step n (seq n)).choose_spec)
  have hmem : a ∈ layer G H (i-1) p := by
    have hh := (layer G H (i-1) p).add_mem (ha p) (seq p).property.1
    rwa [sub_add_cancel] at hh
  have err : ∀ n, z - E a ∈ layer G H i n := by
    intro n
    have h := hE.move (ha n)
    rw [sub_add_cancel, hE.sub] at h
    have h' := (layer G H i n).sub_mem
      (lower (Nat.le_add_left n p) (seq n).property.2) h
    rwa [sub_sub_sub_cancel_right] at h'
  refine ⟨a, hmem, Eq.symm (sub_eq_zero.mp ?_)⟩
  exact Prod.ext (G.sep _ (fun n => (err n).1.2)) (H.sep _ (fun n => (err n).2.2))

end
end TwistProof

open TwistProof

theorem OMA.solution : type_of% @OMA.S_mo_232651_c2.main := by
  intro A B _ _ _ _ G H f h0 hf he hq w hw
  obtain ⟨t, hb⟩ := makeTaylor hf hw
  have hs := fun xs => toSum (hb xs)
  have ht := properties hf hw hs
  have h := balance h0 hf he hw ht hb
  have hw' := imageMC h0 hf hw ht hs h
  have hm := twistedHom ht h
  refine ⟨t, hs, hw', ht, hm, ?_⟩
  have hD := coneDiff (ordinary G) (ordinary H) hf (twistChain hf he)
  have hE := coneDiff (twisted hw) (twisted hw') ht (twistChain ht hm)
  exact transfer hD hE (perturbation hf hw hw' hs hD hE) hq


