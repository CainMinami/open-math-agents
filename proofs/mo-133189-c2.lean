import OMAStatements.S_mo_133189_c2

namespace OMA.S_mo_133189_c2
variable {n : ℕ} {G : Diagram n} {T : Finset (Fin n)} {x : Fin n → ℤ}
  {i j : Fin n} {m : ℕ}

@[simp] private lemma self (G : Diagram n) (i : Fin n) (x : Fin n → ℤ) :
    refl G i x i = -x i := by simp [refl, G.diag]; ring

@[simp] private lemma inv (G : Diagram n) (i : Fin n) (x : Fin n → ℤ) :
    refl G i (refl G i x) = x := by
  funext k
  change refl G i x k - G.a k i * refl G i x i = _
  rw [self]
  unfold refl
  ring

/- 在 T 内反射负坐标。Good G T m x 表示任意选择都在恰好 m 步后到达严格正区域，
   沿途没有零坐标。下文证明反射正坐标使 m 增加 1。对于两个负坐标，若对应的
   非对角元乘积至少为 4，则交替反射不会终止。其余六种有序情形分别由
   长度 2、3、4、6 的编织关系将两条路径接到同一终点。 -/
private def Good (G : Diagram n) (T : Finset (Fin n)) : ℕ → (Fin n → ℤ) → Prop
  | 0, x => ∀ i ∈ T, 0 < x i
  | m+1, x => (∃ i ∈ T, x i < 0) ∧
      ∀ i ∈ T, x i ≤ 0 → x i < 0 ∧ Good G T m (refl G i x)

private lemma down (h : Good G T m x) (hi : i ∈ T) (e : x i ≤ 0) :
    x i < 0 ∧ 0 < m ∧ Good G T (m-1) (refl G i x) := by
  cases m with
  | zero => exact False.elim ((not_lt.mpr e) (h i hi))
  | succ m => exact ⟨(h.2 i hi e).1, Nat.succ_pos _, (h.2 i hi e).2⟩

private lemma infinitePair (h : Good G T m x) (hi : i ∈ T) (hj : j ∈ T)
    (p : 0 < -G.a i j) (q : 0 < -G.a j i) (pq : 4 ≤ (-G.a i j) * (-G.a j i))
    (e : x i < 0) (b : 2 * x j ≤ (-G.a j i) * (-x i)) : False := by
  induction m generalizing x i j with
  | zero => exact (not_lt.mpr e.le) (h i hi)
  | succ m ih =>
    have f : refl G i x j < 0 := by
      unfold refl
      nlinarith [mul_pos q (neg_pos.mpr e)]
    apply ih (h.2 i hi e.le).2 hj hi q p (by rwa [mul_comm]) f
    rw [self]
    unfold refl
    nlinarith [mul_le_mul_of_nonneg_left b p.le,
      mul_le_mul_of_nonneg_right pq (neg_pos.mpr e).le]


private def Lift (G : Diagram n) (T : Finset (Fin n)) (m : ℕ) :=
  ∀ {r : ℕ} {z : Fin n → ℤ} {k : Fin n}, r < m → k ∈ T → z k < 0 →
    Good G T r (refl G k z) → Good G T (r+1) z

private lemma fork00 (h : Good G T m (refl G i x)) (hi : i ∈ T) (hj : j ∈ T)
    (a : x i < 0) (b : x j ≤ 0) (p : G.a i j = -0) (q : G.a j i = -0)
    (ih : Lift G T m) : x j < 0 ∧ Good G T m (refl G j x) := by
  have e1 : (refl G i x) j ≤ 0 := by
    simp only [refl, q]; linarith
  obtain ⟨a1, m1, h1⟩ := down h hj e1
  have bj : x j < 0 := by
    simp only [refl, q] at a1
    linarith
  refine ⟨bj, ?_⟩
  have braid : (refl G j (refl G i x)) = (refl G i (refl G j x)) := by
    funext t
    simp only [refl, p, q]
    ring
  rw [braid] at h1
  have f1 : (refl G j x) i < 0 := by
    simp only [refl, p]; linarith only [a, bj]
  have g1 := ih (r := (m - 1)) (by omega) hi f1 h1
  convert g1 using 1; omega

private lemma fork11 (h : Good G T m (refl G i x)) (hi : i ∈ T) (hj : j ∈ T)
    (a : x i < 0) (b : x j ≤ 0) (p : G.a i j = -1) (q : G.a j i = -1)
    (ih : Lift G T m) : x j < 0 ∧ Good G T m (refl G j x) := by
  have e1 : (refl G i x) j ≤ 0 := by
    simp only [refl, q]; linarith
  obtain ⟨a1, m1, h1⟩ := down h hj e1
  have e2 : (refl G j (refl G i x)) i ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a2, m2, h2⟩ := down h1 hi e2
  have bj : x j < 0 := by
    simp only [refl, G.diag, p, q] at a2
    linarith
  refine ⟨bj, ?_⟩
  have braid : (refl G i (refl G j (refl G i x))) = (refl G j (refl G i (refl G j x))) := by
    funext t
    simp only [refl, G.diag, p, q]
    ring
  rw [braid] at h2
  have f2 : (refl G i (refl G j x)) j < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g2 := ih (r := (m - 1 - 1)) (by omega) hj f2 h2
  have f1 : (refl G j x) i < 0 := by
    simp only [refl, p]; linarith only [a, bj]
  have g1 := ih (r := (m - 1 - 1) + 1) (by omega) hi f1 g2
  convert g1 using 1; omega

set_option maxHeartbeats 2000000 in
private lemma fork12 (h : Good G T m (refl G i x)) (hi : i ∈ T) (hj : j ∈ T)
    (a : x i < 0) (b : x j ≤ 0) (p : G.a i j = -1) (q : G.a j i = -2)
    (ih : Lift G T m) : x j < 0 ∧ Good G T m (refl G j x) := by
  have e1 : (refl G i x) j ≤ 0 := by
    simp only [refl, q]; linarith
  obtain ⟨a1, m1, h1⟩ := down h hj e1
  have e2 : (refl G j (refl G i x)) i ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a2, m2, h2⟩ := down h1 hi e2
  have e3 : (refl G i (refl G j (refl G i x))) j ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a3, m3, h3⟩ := down h2 hj e3
  have bj : x j < 0 := by
    simp only [refl, G.diag, p, q] at a3
    linarith
  refine ⟨bj, ?_⟩
  have braid : (refl G j (refl G i (refl G j (refl G i x)))) = (refl G i (refl G j (refl G i (refl G j x)))) := by
    funext t
    simp only [refl, G.diag, p, q]
    ring
  rw [braid] at h3
  have f3 : (refl G j (refl G i (refl G j x))) i < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g3 := ih (r := (m - 1 - 1 - 1)) (by omega) hi f3 h3
  have f2 : (refl G i (refl G j x)) j < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g2 := ih (r := (m - 1 - 1 - 1) + 1) (by omega) hj f2 g3
  have f1 : (refl G j x) i < 0 := by
    simp only [refl, p]; linarith only [a, bj]
  have g1 := ih (r := (m - 1 - 1 - 1) + 1 + 1) (by omega) hi f1 g2
  convert g1 using 1; omega

set_option maxHeartbeats 2000000 in
private lemma fork21 (h : Good G T m (refl G i x)) (hi : i ∈ T) (hj : j ∈ T)
    (a : x i < 0) (b : x j ≤ 0) (p : G.a i j = -2) (q : G.a j i = -1)
    (ih : Lift G T m) : x j < 0 ∧ Good G T m (refl G j x) := by
  have e1 : (refl G i x) j ≤ 0 := by
    simp only [refl, q]; linarith
  obtain ⟨a1, m1, h1⟩ := down h hj e1
  have e2 : (refl G j (refl G i x)) i ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a2, m2, h2⟩ := down h1 hi e2
  have e3 : (refl G i (refl G j (refl G i x))) j ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a3, m3, h3⟩ := down h2 hj e3
  have bj : x j < 0 := by
    simp only [refl, G.diag, p, q] at a3
    linarith
  refine ⟨bj, ?_⟩
  have braid : (refl G j (refl G i (refl G j (refl G i x)))) = (refl G i (refl G j (refl G i (refl G j x)))) := by
    funext t
    simp only [refl, G.diag, p, q]
    ring
  rw [braid] at h3
  have f3 : (refl G j (refl G i (refl G j x))) i < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g3 := ih (r := (m - 1 - 1 - 1)) (by omega) hi f3 h3
  have f2 : (refl G i (refl G j x)) j < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g2 := ih (r := (m - 1 - 1 - 1) + 1) (by omega) hj f2 g3
  have f1 : (refl G j x) i < 0 := by
    simp only [refl, p]; linarith only [a, bj]
  have g1 := ih (r := (m - 1 - 1 - 1) + 1 + 1) (by omega) hi f1 g2
  convert g1 using 1; omega

set_option maxHeartbeats 2000000 in
private lemma fork13 (h : Good G T m (refl G i x)) (hi : i ∈ T) (hj : j ∈ T)
    (a : x i < 0) (b : x j ≤ 0) (p : G.a i j = -1) (q : G.a j i = -3)
    (ih : Lift G T m) : x j < 0 ∧ Good G T m (refl G j x) := by
  have e1 : (refl G i x) j ≤ 0 := by
    simp only [refl, q]; linarith
  obtain ⟨a1, m1, h1⟩ := down h hj e1
  have e2 : (refl G j (refl G i x)) i ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a2, m2, h2⟩ := down h1 hi e2
  have e3 : (refl G i (refl G j (refl G i x))) j ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a3, m3, h3⟩ := down h2 hj e3
  have e4 : (refl G j (refl G i (refl G j (refl G i x)))) i ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a4, m4, h4⟩ := down h3 hi e4
  have e5 : (refl G i (refl G j (refl G i (refl G j (refl G i x))))) j ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a5, m5, h5⟩ := down h4 hj e5
  have bj : x j < 0 := by
    simp only [refl, G.diag, p, q] at a5
    linarith
  refine ⟨bj, ?_⟩
  have braid : (refl G j (refl G i (refl G j (refl G i (refl G j (refl G i x)))))) = (refl G i (refl G j (refl G i (refl G j (refl G i (refl G j x)))))) := by
    funext t
    simp only [refl, G.diag, p, q]
    ring
  rw [braid] at h5
  have f5 : (refl G j (refl G i (refl G j (refl G i (refl G j x))))) i < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g5 := ih (r := (m - 1 - 1 - 1 - 1 - 1)) (by omega) hi f5 h5
  have f4 : (refl G i (refl G j (refl G i (refl G j x)))) j < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g4 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1) (by omega) hj f4 g5
  have f3 : (refl G j (refl G i (refl G j x))) i < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g3 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1 + 1) (by omega) hi f3 g4
  have f2 : (refl G i (refl G j x)) j < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g2 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1 + 1 + 1) (by omega) hj f2 g3
  have f1 : (refl G j x) i < 0 := by
    simp only [refl, p]; linarith only [a, bj]
  have g1 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1 + 1 + 1 + 1) (by omega) hi f1 g2
  convert g1 using 1; omega

set_option maxHeartbeats 2000000 in
private lemma fork31 (h : Good G T m (refl G i x)) (hi : i ∈ T) (hj : j ∈ T)
    (a : x i < 0) (b : x j ≤ 0) (p : G.a i j = -3) (q : G.a j i = -1)
    (ih : Lift G T m) : x j < 0 ∧ Good G T m (refl G j x) := by
  have e1 : (refl G i x) j ≤ 0 := by
    simp only [refl, q]; linarith
  obtain ⟨a1, m1, h1⟩ := down h hj e1
  have e2 : (refl G j (refl G i x)) i ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a2, m2, h2⟩ := down h1 hi e2
  have e3 : (refl G i (refl G j (refl G i x))) j ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a3, m3, h3⟩ := down h2 hj e3
  have e4 : (refl G j (refl G i (refl G j (refl G i x)))) i ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a4, m4, h4⟩ := down h3 hi e4
  have e5 : (refl G i (refl G j (refl G i (refl G j (refl G i x))))) j ≤ 0 := by
    simp only [refl, G.diag, p, q]; linarith
  obtain ⟨a5, m5, h5⟩ := down h4 hj e5
  have bj : x j < 0 := by
    simp only [refl, G.diag, p, q] at a5
    linarith
  refine ⟨bj, ?_⟩
  have braid : (refl G j (refl G i (refl G j (refl G i (refl G j (refl G i x)))))) = (refl G i (refl G j (refl G i (refl G j (refl G i (refl G j x)))))) := by
    funext t
    simp only [refl, G.diag, p, q]
    ring
  rw [braid] at h5
  have f5 : (refl G j (refl G i (refl G j (refl G i (refl G j x))))) i < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g5 := ih (r := (m - 1 - 1 - 1 - 1 - 1)) (by omega) hi f5 h5
  have f4 : (refl G i (refl G j (refl G i (refl G j x)))) j < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g4 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1) (by omega) hj f4 g5
  have f3 : (refl G j (refl G i (refl G j x))) i < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g3 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1 + 1) (by omega) hi f3 g4
  have f2 : (refl G i (refl G j x)) j < 0 := by
    simp only [refl, G.diag, p, q]; linarith only [a, bj]
  have g2 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1 + 1 + 1) (by omega) hj f2 g3
  have f1 : (refl G j x) i < 0 := by
    simp only [refl, p]; linarith only [a, bj]
  have g1 := ih (r := (m - 1 - 1 - 1 - 1 - 1) + 1 + 1 + 1 + 1) (by omega) hi f1 g2
  convert g1 using 1; omega

set_option maxHeartbeats 2000000 in
private lemma up (h : Good G T m x) (hi : i ∈ T) (a : 0 < x i) :
    Good G T (m+1) (refl G i x) := by
  induction m using Nat.strong_induction_on generalizing i x with
  | h m ih =>
    have lift : Lift G T m := by
      intro r z k hr hk ek g
      simpa using ih r hr g hk (by simpa using ek)
    have e : refl G i x i < 0 := by simpa
    refine ⟨⟨i, hi, e⟩, ?_⟩
    intro j hj b
    by_cases ij : i = j
    · subst j
      exact ⟨e, by simpa⟩
    have h' : Good G T m (refl G i (refl G i x)) := by simpa
    have p := G.off i j ij
    have q := G.off j i (Ne.symm ij)
    by_cases z : G.a i j = 0
    · exact fork00 h' hi hj e b (by omega) (by simpa using G.zeros i j z) lift
    have z' : G.a j i ≠ 0 := fun v => z (G.zeros j i v)
    by_cases big : 4 ≤ (-G.a j i) * (-G.a i j)
    · have v : x j < 0 := by
        unfold refl at b
        nlinarith [mul_neg_of_neg_of_pos (show G.a j i < 0 by omega) a]
      apply False.elim
      apply infinitePair h hj hi (by omega) (by omega) big v
      unfold refl at b
      nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ -G.a i j by omega),
        mul_le_mul_of_nonneg_right big a.le]
    have cases : (G.a i j = -1 ∧ G.a j i = -1) ∨
        (G.a i j = -1 ∧ G.a j i = -2) ∨ (G.a i j = -2 ∧ G.a j i = -1) ∨
        (G.a i j = -1 ∧ G.a j i = -3) ∨ (G.a i j = -3 ∧ G.a j i = -1) := by
      have := mul_nonneg (show 0 ≤ -G.a j i - 1 by omega) (show 0 ≤ -G.a i j - 1 by omega)
      have aux : -G.a i j + -G.a j i ≤ 4 := by nlinarith
      have ex : G.a i j = -1 ∨ G.a j i = -1 := by
        by_contra! he
        exact big (by nlinarith [mul_le_mul (show 2 ≤ -G.a j i by omega) (show 2 ≤ -G.a i j by omega) (by norm_num) (by omega)])
      omega
    rcases cases with ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩
    · exact fork11 h' hi hj e b r s lift
    · exact fork12 h' hi hj e b r s lift
    · exact fork21 h' hi hj e b r s lift
    · exact fork13 h' hi hj e b r s lift
    · exact fork31 h' hi hj e b r s lift

private lemma orbitGood (G : Diagram n) (w : List (Fin n)) (hw : ∀ k ∈ w, k ∈ T)
    (hx : ∀ k ∈ T, 0 < x k) : ∃ m, Good G T m (act G w x) := by
  induction w with
  | nil => exact ⟨0, hx⟩
  | cons k w ih =>
    obtain ⟨r, hr⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    have hk := hw k (by simp)
    by_cases e : 0 < act G w x k
    · exact ⟨_, up hr hk e⟩
    · exact ⟨_, (down hr hk (le_of_not_gt e)).2.2⟩

private lemma regular (G : Diagram n) (w : List (Fin n)) (hw : ∀ k ∈ w, k ∈ T)
    (hx : ∀ k ∈ T, 0 < x k) (hi : i ∈ T) : act G w x i ≠ 0 := by
  obtain ⟨m, h⟩ := orbitGood G w hw hx
  intro e
  exact (down h hi e.le).1.ne e

private lemma lin (G : Diagram n) (w : List (Fin n)) (x y : Fin n → ℤ) (a b : ℤ) :
    act G w (fun k => a * x k + b * y k) =
    fun k => a * act G w x k + b * act G w y k := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    simp only [act, List.foldr_cons] at *
    rw [ih]
    funext t
    simp only [refl]
    ring

private lemma undo (G : Diagram n) (w : List (Fin n)) (x : Fin n → ℤ) :
    act G w.reverse (act G w x) = x := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    simpa only [act, List.reverse_cons, List.foldr_append, List.foldr_cons,
      List.foldr_nil, inv] using (show act G w.reverse (act G w x) = x from ih)

/- 若一个词把 ρ 送到 T 上同号的点，则这些坐标恰为 ±1。
   对逆词使用整线性组合，否则会有严格正的整点被送到某面墙上。 -/
set_option maxHeartbeats 2000000 in
private lemma uniform (G : Diagram n) (w : List (Fin n)) (hw : ∀ k ∈ w, k ∈ T)
    (s : ℤ) (hs : s * s = 1) (h : ∀ k ∈ T, 0 < s * act G w (rho n) k) :
    ∀ k ∈ T, s * act G w (rho n) k = 1 := by
  let y := act G w (rho n)
  have rev : ∀ k ∈ w.reverse, k ∈ T := by simpa
  have eq : ∀ k ∈ T, act G w.reverse (rho n) k = s := by
    intro k hk
    let b := act G w.reverse (rho n) k
    have u : 0 < s * b := by
      by_contra! hb
      have pos : ∀ t ∈ T, 0 < (-b) * y t + 1 * rho n t := by
        intro t ht
        have v : 0 ≤ -(s*b) * (s*y t) := mul_nonneg (by omega) (h t ht).le
        rw [show -(s*b) * (s*y t) = -b * y t by linear_combination -b * y t * hs] at v
        unfold rho
        omega
      apply regular G _ rev pos hk
      rw [lin, show act G w.reverse y = rho n from undo G w _]
      change -b * 1 + 1 * b = 0
      ring
    have v : s * b ≤ 1 := by
      by_contra! hb
      have pos : ∀ t ∈ T, 0 < b * y t + (-1) * rho n t := by
        intro t ht
        have v := mul_le_mul hb (show 1 ≤ s * y t from h t ht) (by decide) u.le
        rw [show s*b * (s*y t) = b * y t by linear_combination b * y t * hs] at v
        unfold rho
        linarith
      apply regular G _ rev pos hk
      rw [lin, show act G w.reverse y = rho n from undo G w _]
      change b * 1 + -1 * b = 0
      ring
    change b = s
    have sb : s * b = 1 := by omega
    linear_combination s * sb - b * hs
  have congr : ∀ (l : List (Fin n)), (∀ k ∈ l, k ∈ T) →
      ∀ k ∈ T, act G l (act G w.reverse (rho n)) k = s * act G l (rho n) k := by
    intro l hl
    induction l with
    | nil => simpa [act, rho] using eq
    | cons a l ih =>
      intro k hk
      specialize ih (fun t ht => hl t (by simp [ht]))
      change refl G a (act G l _) k = s * refl G a (act G l _) k
      unfold refl
      rw [ih k hk, ih a (hl a (by simp))]
      ring
  intro k hk
  have e := congr w hw k hk
  rw [show act G w (act G w.reverse (rho n)) = rho n by
    simpa using undo G w.reverse (rho n)] at e
  exact e.symm

private def row (G : Diagram n) (T : Finset (Fin n)) (d : Fin n → ℤ) (i : Fin n) :=
  ∑ k ∈ T, G.a i k * d k

private lemma changeRow (G : Diagram n) (hi : i ∈ T) (d : Fin n → ℤ) (a b : ℤ)
    (j : Fin n) :
    row G T (fun k => a * d k + if k = i then b else 0) j =
    a * row G T d j + G.a j i * b := by
  simp only [row, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', if_pos hi, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

/- 只反射选定顶点中的负坐标。逐点累计反射前坐标的绝对值，
   得到非负向量 d，坐标的总变化为 A_T d。 -/
private lemma recover (h : Good G Finset.univ m x) (T : Finset (Fin n)) :
    ∃ d : Fin n → ℤ, (∀ j ∈ T, 0 ≤ d j) ∧ ∀ j ∈ T, 0 < x j + row G T d j := by
  induction m generalizing x with
  | zero =>
    refine ⟨fun _ => 0, by simp, fun j hj => ?_⟩
    simpa [row] using h j (Finset.mem_univ j)
  | succ m ih =>
    by_cases pos : ∀ j ∈ T, 0 < x j
    · exact ⟨fun _ => 0, by simp, by simpa [row]⟩
    push Not at pos
    obtain ⟨k, hk, e⟩ := pos
    obtain ⟨d, hd, f⟩ := ih (h.2 k (Finset.mem_univ _) e).2
    refine ⟨fun j => 1 * d j + if j = k then -x k else 0, ?_, ?_⟩
    · intro j hj
      specialize hd j hj
      dsimp only
      split <;> omega
    · intro j hj
      rw [changeRow G hk]
      specialize f j hj
      unfold refl at f
      linarith

private lemma posEntry {d : Fin n → ℤ} (hd : ∀ k ∈ T, 0 ≤ d k)
    (_hi : i ∈ T) (e : 0 < row G T d i) : 0 < d i := by
  by_contra! h
  apply (not_le.mpr e)
  apply Finset.sum_nonpos
  intro k hk
  by_cases ik : i = k
  · subst k
    rw [G.diag]
    omega
  exact mul_nonpos_of_nonpos_of_nonneg (G.off _ _ ik) (hd k hk)

private lemma restrictRow {U : Finset (Fin n)} {d : Fin n → ℤ} (sub : U ⊆ T)
    (hd : ∀ k ∈ T, 0 ≤ d k) (hi : i ∈ U) :
    row G T d i ≤ row G U d i := by
  unfold row
  rw [← Finset.sum_sdiff sub]
  apply add_le_of_nonpos_left
  apply Finset.sum_nonpos
  intro k hk
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hk
  exact mul_nonpos_of_nonpos_of_nonneg (G.off i k (by rintro rfl; contradiction)) (hd k h1)

/- 选取严格不等式成立行数最多的向量。在严格为正的第 k 行，
   用 3d − eₖ 代替 d 可使相邻行也严格为正。 -/
set_option maxHeartbeats 2000000 in
private lemma extractFinite (hi : i ∈ T) (d : Fin n → ℤ)
    (hd : ∀ k ∈ T, 0 ≤ d k) (he : ∀ k ∈ T, 0 ≤ row G T d k) (hi' : 0 < row G T d i) :
    ∃ U ⊆ T, i ∈ U ∧ (∀ j ∈ T, j ∉ U → ∀ k ∈ U, G.a j k = 0) ∧ FiniteType G U := by
  classical
  let P := fun U : Finset (Fin n) => i ∈ U ∧ ∃ v : Fin n → ℤ,
    (∀ k ∈ T, 0 ≤ v k) ∧ (∀ k ∈ T, 0 ≤ row G T v k) ∧ ∀ k ∈ U, 0 < row G T v k
  let F := T.powerset.filter P
  have init : ({i} : Finset (Fin n)) ∈ F := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa),
      by simp, d, hd, he, by simpa⟩
  obtain ⟨U, hu, hmax⟩ := Finset.exists_max_image F Finset.card ⟨_, init⟩
  obtain ⟨sub, iu, v, hv, hnon, hpos⟩ := Finset.mem_filter.mp hu
  replace sub := Finset.mem_powerset.mp sub
  refine ⟨U, sub, iu, ?_, v, fun k hk => posEntry hv (sub hk) (hpos k hk),
    fun k hk => lt_of_lt_of_le (hpos k hk) (restrictRow sub hv hk)⟩
  intro j hj out k hk
  by_contra ne
  have vk := posEntry hv (sub hk) (hpos k hk)
  have jk : j ≠ k := by rintro rfl; contradiction
  have alt : insert j U ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj sub),
      Finset.mem_insert_of_mem iu, fun l => 3 * v l + if l = k then -1 else 0, ?_, ?_, ?_⟩
    · intro l hl
      specialize hv l hl
      dsimp only
      split <;> grind
    · intro l hl
      rw [changeRow G (sub hk)]
      by_cases lk : l = k
      · subst l
        rw [G.diag]
        have := hpos k hk
        omega
      have := G.off l k lk
      specialize hnon l hl
      omega
    · intro l hl
      rw [changeRow G (sub hk)]
      rcases Finset.mem_insert.mp hl with rfl | hl
      · have := G.off _ _ jk
        specialize hnon _ hj
        omega
      specialize hpos l hl
      by_cases lk : l = k
      · subst l
        rw [G.diag]
        omega
      have := G.off _ _ lk
      omega
  specialize hmax _ alt
  rw [Finset.card_insert_of_notMem out] at hmax
  omega

private lemma subfinite {U : Finset (Fin n)} (h : FiniteType G T) (s : U ⊆ T) :
    FiniteType G U := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, fun k hk => hd k (s hk), fun k hk =>
    lt_of_lt_of_le (he k (s hk)) (restrictRow s (fun j hj => (hd j hj).le) hk)⟩

/- 正向量取最小值的顶点至多有一个邻点。逐个删去这样的顶点，
   即可在有限型子图上构造对称化因子，无须假设整张图可对称化。 -/
private lemma leaf (h : FiniteType G T) (hne : T.Nonempty) :
    ∃ i ∈ T, ∀ j ∈ T.erase i, G.a i j ≠ 0 →
      ∀ k ∈ T.erase i, G.a i k ≠ 0 → j = k := by
  obtain ⟨d, hd, he⟩ := h
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image T d hne
  refine ⟨l, hl, ?_⟩
  intro j hj ej k hk ek
  obtain ⟨jl, jt⟩ := Finset.mem_erase.mp hj
  obtain ⟨kl, kt⟩ := Finset.mem_erase.mp hk
  by_contra jk
  have s : ({l,j,k} : Finset (Fin n)) ⊆ T :=
    Finset.insert_subset hl (Finset.insert_subset jt (Finset.singleton_subset_iff.mpr kt))
  have v := lt_of_lt_of_le (he l hl)
    (restrictRow s (fun a ha => (hd a ha).le) (show l ∈ ({l,j,k} : Finset _) by simp))
  simp [row, Ne.symm jl, Ne.symm kl, jk, G.diag] at v
  have e1 := G.off _ _ jl.symm
  have e2 := G.off _ _ kl.symm
  have p := mul_le_mul_of_nonneg_right (show G.a l j ≤ -1 by omega) (hd j jt).le
  have q := mul_le_mul_of_nonneg_right (show G.a l k ≤ -1 by omega) (hd k kt).le
  linarith [hmin _ jt, hmin _ kt]

private def Sym (G : Diagram n) (T : Finset (Fin n)) (w : Fin n → ℤ) :=
  ∀ i ∈ T, ∀ j ∈ T, w i * G.a i j = w j * G.a j i

set_option maxHeartbeats 2000000 in
private lemma symmetrize (h : FiniteType G T) :
    ∃ w : Fin n → ℤ, (∀ i ∈ T, 0 < w i) ∧ Sym G T w := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · exact ⟨fun _ => 1, by simp, by simp [Sym]⟩
    obtain ⟨k, hk, uniq⟩ := leaf h ht
    obtain ⟨w, hw, sw⟩ := ih _ (Finset.erase_ssubset hk)
      (subfinite h (Finset.erase_subset k T))
    have ratios : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
        ∀ j ∈ T.erase k, a * G.a k j = b * w j * G.a j k := by
      by_cases ex : ∃ j ∈ T.erase k, G.a k j ≠ 0
      · obtain ⟨j, hj, ne⟩ := ex
        have jk := (Finset.mem_erase.mp hj).1
        have z : G.a j k ≠ 0 := fun e => ne (G.zeros j k e)
        have p := G.off _ _ jk
        have q := G.off _ _ jk.symm
        refine ⟨-G.a j k * w j, -G.a k j, mul_pos (by omega) (hw _ hj), by omega, ?_⟩
        intro l hl
        by_cases e : G.a k l = 0
        · rw [e, G.zeros k l e]
          ring
        rw [uniq j hj ne l hl e]
        ring
      push Not at ex
      refine ⟨1, 1, by decide, by decide, fun j hj => ?_⟩
      rw [ex j hj, G.zeros _ _ (ex j hj)]
      ring
    obtain ⟨a,b,ha,hb,ratio⟩ := ratios
    refine ⟨fun i => if i = k then a else b * w i, ?_, ?_⟩
    · intro i hi
      by_cases e : i = k
      · simpa [e]
      simpa [e] using mul_pos hb (hw i (Finset.mem_erase.mpr ⟨e,hi⟩))
    intro i hi j hj
    by_cases e : i = k
    · subst i
      by_cases f : j = k
      · rw [f]
      simpa [f] using ratio j (Finset.mem_erase.mpr ⟨f,hj⟩)
    have ie := Finset.mem_erase.mpr ⟨e,hi⟩
    by_cases f : j = k
    · subst j
      simpa [e] using (ratio i ie).symm
    simpa only [if_neg e, if_neg f, mul_assoc] using
      congrArg (b * ·) (sw i ie j (Finset.mem_erase.mpr ⟨f,hj⟩))

private def mass (T : Finset (Fin n)) (w c : Fin n → ℤ) := ∑ i ∈ T, w i * c i
private def energy (G : Diagram n) (T : Finset (Fin n)) (w c : Fin n → ℤ) :=
  ∑ i ∈ T, w i * c i * row G T c i

variable {w d : Fin n → ℤ}

private lemma massStep (hi : i ∈ T) (w c : Fin n → ℤ) (b : ℤ) :
    mass T w (fun k => 1 * c k + if k = i then b else 0) =
      mass T w c + w i * b := by
  simp [mass, mul_add, Finset.sum_add_distrib, mul_ite, hi]

set_option maxHeartbeats 2000000 in
private lemma energyStep (sw : Sym G T w) (hi : i ∈ T) (c : Fin n → ℤ) (b : ℤ) :
    energy G T w (fun k => 1 * c k + if k = i then b else 0) =
      energy G T w c + 2 * w i * b * (row G T c i + b) := by
  let v := fun k => 1 * c k + if k = i then b else 0
  have expand : energy G T w v =
      (∑ j ∈ T, ((w j * c j * row G T c j + w i * b * (G.a i j * c j)) +
        if j = i then w i * b * (row G T c i + 2 * b) else 0)) := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold v
    rw [changeRow G hi]
    by_cases ji : j = i
    · subst j
      simp [G.diag]
      ring
    simp only [if_neg ji]
    linear_combination c j * b * sw j hj i hi
  rw [expand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos hi, ← Finset.mul_sum]
  unfold energy row
  ring

/- 缩放后的二次型减去按行和加权的平方和，等于沿边对 (z i − z j)²
   作非负加权求和。由此得到二次型下界。 -/
set_option maxHeartbeats 2000000 in
private lemma lower (sw : Sym G T w) (hw : ∀ i ∈ T, 0 < w i)
    (hd : ∀ i ∈ T, 0 < d i) (he : ∀ i ∈ T, 0 < row G T d i) (z : Fin n → ℤ) :
    (∑ i ∈ T, w i * d i * z i ^ 2) ≤ energy G T w (fun i => d i * z i) := by
  let f := fun i j => w i * d i * z i ^ 2 * (G.a i j * d j)
  let c := fun i => d i * z i
  have cmp : (∑ i ∈ T, ∑ j ∈ T, (f i j + f j i)) ≤
      ∑ i ∈ T, ∑ j ∈ T, 2 * (w i * c i * (G.a i j * c j)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    unfold f c
    by_cases e : i = j
    · subst j
      exact le_of_eq (by ring)
    have neg := mul_nonpos_of_nonpos_of_nonneg (G.off i j e)
      (show 0 ≤ w i * d i * d j * (z i - z j)^2 from
        mul_nonneg (mul_nonneg (mul_nonneg (hw i hi).le (hd i hi).le) (hd j hj).le)
          (sq_nonneg _))
    linear_combination neg + d i * d j * z j ^ 2 * sw j hj i hi
  have diag : (∑ i ∈ T, w i * d i * z i ^ 2) ≤ ∑ i ∈ T, ∑ j ∈ T, f i j := by
    apply Finset.sum_le_sum
    intro i hi
    unfold f
    rw [← Finset.mul_sum]
    exact le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (hw i hi).le (hd i hi).le) (sq_nonneg _)) (he i hi)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at cmp
  rw [Finset.sum_comm (f := fun i j => f j i)] at cmp
  change _ ≤ energy G T w c
  unfold energy row
  linarith only [cmp, diag]

set_option maxHeartbeats 2000000 in
private lemma bounded (sw : Sym G T w) (hw : ∀ i ∈ T, 0 < w i)
    (hd : ∀ i ∈ T, 0 < d i) (he : ∀ i ∈ T, 0 < row G T d i)
    (L : ℤ) (hL : 0 < L) (c : Fin n → ℤ) (div : ∀ i ∈ T, d i ∣ c i)
    (en : energy G T w c = 2 * L * mass T w c) :
    mass T w c ≤ 9 * L * mass T w d := by
  let z := fun i => c i / d i
  have eq : ∀ i ∈ T, d i * z i = c i := fun i hi => Int.mul_ediv_cancel' (div i hi)
  have lo := lower sw hw hd he z
  have replaceC : energy G T w (fun i => d i * z i) = energy G T w c := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [eq i hi]
    have r : row G T (fun i => d i * z i) i = row G T c i := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only
      rw [eq j hj]
    rw [r]
  rw [replaceC, en] at lo
  have aux : 3 * L * mass T w c - 9 * L ^ 2 * mass T w d ≤
      ∑ i ∈ T, w i * d i * z i ^ 2 := by
    unfold mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← eq i hi]
    have q : 3 * L * z i - 9 * L ^ 2 ≤ z i ^ 2 := by
      nlinarith [sq_nonneg (z i - 3 * L), sq_nonneg (z i)]
    linear_combination mul_le_mul_of_nonneg_left q (mul_pos (hw i hi) (hd i hi)).le
  apply le_of_mul_le_mul_left _ hL
  linarith only [aux, lo]

/- 从 ρ 开始反射正坐标，用公倍数 L 放大累计量 c，保持 d i 整除 c i。
   每步的加权总量至少增加 1，而二次型恒等式给出了统一上界，故过程终止。 -/
set_option maxHeartbeats 2000000 in
private lemma longest (h : FiniteType G T) :
    ∃ u : List (Fin n), (∀ k ∈ u, k ∈ T) ∧
      (∀ i ∈ T, act G u (rho n) i = -1) ∧ (∀ i ∉ T, 1 ≤ act G u (rho n) i) := by
  obtain ⟨w, hw, sw⟩ := symmetrize h
  obtain ⟨d, hd, he⟩ := h
  let L := ∏ i ∈ T, d i
  have hL : 0 < L := Finset.prod_pos hd
  have dvd : ∀ i ∈ T, d i ∣ L := fun i hi => Finset.dvd_prod_of_mem d hi
  by_contra fail
  have path (m : ℕ) : ∃ (u : List (Fin n)) (c : Fin n → ℤ),
      (∀ k ∈ u, k ∈ T) ∧ (∀ i ∉ T, 1 ≤ act G u (rho n) i) ∧
      (∀ i ∈ T, L * act G u (rho n) i = L - row G T c i) ∧
      (∀ i ∈ T, d i ∣ c i) ∧ energy G T w c = 2 * L * mass T w c ∧
      (m : ℤ) ≤ mass T w c := by
    induction m with
    | zero =>
      refine ⟨[], fun _ => 0, ?_⟩
      simp [act, rho, row, energy, mass]
    | succ m ih =>
      obtain ⟨u,c,hu,out,rel,div,en,mass0⟩ := ih
      have step : ∃ i ∈ T, 0 < act G u (rho n) i := by
        by_contra! stop
        have neg : ∀ j ∈ T, 0 < -1 * act G u (rho n) j := by
          intro j hj
          have nz := regular G u hu (x := rho n) (by simp [rho]) hj
          specialize stop j hj
          omega
        have uni := uniform G u hu (-1) (by decide) neg
        exact fail ⟨u,hu,fun j hj => by specialize uni j hj; omega,out⟩
      obtain ⟨k,hk,pos⟩ := step
      let b := L * act G u (rho n) k
      have bp : 0 < b := mul_pos hL pos
      refine ⟨k :: u, fun j => 1 * c j + if j = k then b else 0,
        fun t ht => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact hk
        exact hu _ ht
      · intro j hj
        have jk : j ≠ k := by rintro rfl; contradiction
        change 1 ≤ act G u (rho n) j - G.a j k * act G u (rho n) k
        linarith only [out j hj, mul_nonpos_of_nonpos_of_nonneg (G.off _ _ jk) pos.le]
      · intro j hj
        change L * (act G u (rho n) j - G.a j k * act G u (rho n) k) = _
        rw [changeRow G hk]
        unfold b
        linear_combination rel j hj
      · intro j hj
        dsimp only
        rw [one_mul]
        apply dvd_add (div j hj)
        split
        · subst j
          exact dvd_mul_of_dvd_left (dvd k hk) _
        exact dvd_zero _
      · rw [energyStep sw hk, massStep hk, en]
        have r : row G T c k + b = L := by unfold b; linarith [rel k hk]
        rw [r]
        ring
      · rw [massStep hk]
        have := mul_pos (hw k hk) bp
        omega
  obtain ⟨u,c,_,_,_,div,en,hm⟩ := path ((9 * L * mass T w d).toNat + 1)
  have le := bounded sw hw hd he L hL c div en
  omega

private lemma agree (G : Diagram n) (l : List (Fin n)) (hl : ∀ k ∈ l, k ∈ T)
    {y : Fin n → ℤ} (eq : ∀ j ∈ T, x j = y j) :
    ∀ j ∈ T, act G l x j = act G l y j := by
  induction l with
  | nil => exact eq
  | cons k l ih =>
    intro j hj
    specialize ih (fun t ht => hl t (by simp [ht]))
    change refl G k (act G l x) j = refl G k (act G l y) j
    unfold refl
    rw [ih j hj, ih k (hl k (by simp))]

private lemma untouched (G : Diagram n) (l : List (Fin n)) (x : Fin n → ℤ)
    (e : ∀ k ∈ l, G.a j k = 0) : act G l x j = x j := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change act G l x j - G.a j k * act G l x k = x j
    rw [e _ (by simp), ih (fun t ht => e t (by simp [ht]))]
    ring

/- 在左侧乘以删去新增顶点后的子图最长元的逆。
   所得轨道点在 S 上的坐标全为 1，且与 ρ 不同。 -/
private lemma obstruction {S U : Finset (Fin n)} (hi : i ∉ S) (iu : i ∈ U)
    (closed : ∀ j ∈ S, j ∉ U → ∀ k ∈ U, G.a j k = 0) (ft : FiniteType G U) :
    ¬ BGGVanishing G S := by
  obtain ⟨u, hu, negU, _⟩ := longest ft
  obtain ⟨v, hv, negV, out⟩ := longest (subfinite ft (Finset.erase_subset i U))
  let l := v.reverse ++ u
  have comp : act G l (rho n) = act G v.reverse (act G u (rho n)) := by
    simp [l, act]
  have ne : act G l (rho n) ≠ rho n := by
    intro e
    rw [comp] at e
    have eq := congrArg (act G v) e
    rw [show act G v (act G v.reverse (act G u (rho n))) = act G u (rho n) by
      simpa using undo G v.reverse (act G u (rho n))] at eq
    have lt := negU i iu
    rw [eq] at lt
    have := out i (by simp)
    omega
  have same : ∀ j ∈ S, act G l (rho n) j = 1 := by
    intro j hj
    by_cases ju : j ∈ U
    · have jv : j ∈ U.erase i := Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, ju⟩
      have e : ∀ t ∈ U.erase i, act G u (rho n) t = act G v (rho n) t :=
        fun t ht => (negU _ (Finset.mem_of_mem_erase ht)).trans (negV _ ht).symm
      rw [comp, agree G v.reverse (by simpa using hv) e j jv, undo]
      rfl
    have e : ∀ k ∈ l, G.a j k = 0 := by
      intro k hk
      apply closed j hj ju
      rcases List.mem_append.mp hk with h | h
      · exact Finset.mem_of_mem_erase (hv _ (List.mem_reverse.mp h))
      exact hu _ h
    exact untouched G l (rho n) e
  intro h
  obtain ⟨j,hj,bad⟩ := h l ne (fun j hj => by rw [same j hj]; decide)
  exact bad (sub_eq_zero.mpr (same j hj))

set_option maxHeartbeats 2000000 in
private lemma classify (G : Diagram n) (S : Finset (Fin n))
    (no : ∀ i ∉ S, ∀ U : Finset (Fin n), i ∈ U → U ⊆ insert i S →
      (∀ j ∈ S, j ∉ U → ∀ k ∈ U, G.a j k = 0) → ¬ FiniteType G U) :
    BGGVanishing G S := by
  intro u ne pos
  by_contra! zero
  have hu : ∀ k ∈ u, k ∈ (Finset.univ : Finset (Fin n)) := by simp
  obtain ⟨m, h⟩ := orbitGood G u hu (x := rho n) (by simp [rho])
  have descent : ∃ i, act G u (rho n) i < 0 := by
    cases m with
    | zero =>
      have e := uniform G u hu 1 (by decide) (by
        intro j hj
        rw [one_mul]
        exact h j hj)
      apply False.elim
      apply ne
      funext j
      simpa [rho] using e j (Finset.mem_univ _)
    | succ m =>
      obtain ⟨k,_,hk⟩ := h.1
      exact ⟨k,hk⟩
  obtain ⟨k, hk⟩ := descent
  have ks : k ∉ S := fun e => (pos k e).not_ge hk.le
  obtain ⟨c,hc,rel⟩ := recover h (insert k S)
  have mem : k ∈ insert k S := Finset.mem_insert_self _ _
  have strict : 0 < row G (insert k S) c k := by
    have := rel _ mem
    omega
  have weak : ∀ j ∈ insert k S, 0 ≤ row G (insert k S) c j := by
    intro j hj
    specialize rel j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact strict.le
    specialize zero j hj
    omega
  obtain ⟨U,sub,ku,closed,ft⟩ := extractFinite mem c hc weak strict
  exact no k ks U ku sub (fun j hj => closed j (Finset.mem_insert_of_mem hj)) ft

end OMA.S_mo_133189_c2

open OMA.S_mo_133189_c2

theorem OMA.solution : type_of% @OMA.S_mo_133189_c2.main := by
  intro n G S
  constructor
  · intro h i hi U iu _ closed ft
    exact obstruction hi iu closed ft h
  exact classify G S
