import OMAStatements.S_erdos_122_c2

open OMA.S_erdos_122_c2
namespace E122

variable {f F : ℕ → ℝ}

private theorem smaller {x n : ℕ} {h w : ℝ} (a : h ≤ w) (b : Hit f x h n) :
    Hit f x w n := ⟨b.1, b.2.1, b.2.2.trans_le (add_le_add_right a _)⟩

private theorem many {x : ℕ} (r : RightLimit f x) (k : ℕ) :
    ∀ h : ℝ, 0 < h → ∃ s : Finset ℕ, (∀ n ∈ s, Hit f x h n) ∧ k ≤ s.card := by
  induction k with
  | zero => exact fun _ _ => ⟨∅, by simp, by simp⟩
  | succ k ih =>
    intro h hh
    obtain ⟨n, hn⟩ := r h hh
    obtain ⟨s, hs, hc⟩ := ih (n + f n - x) (sub_pos.mpr hn.2.1)
    have hn' : n ∉ s := by
      intro a
      linarith [(hs n a).2.2]
    refine ⟨insert n s, ?_, by rw [Finset.card_insert_of_notMem hn']; omega⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hn
    · exact smaller (by linarith [hn.2.2]) (hs i hi)

private theorem tailSparse {P S : ℕ → Prop} {N : ℕ} (hs : Sparse S)
    (a : ∀ x ≥ N, P x → S x) : Sparse P := by
  classical
  intro m
  obtain ⟨M, hM⟩ := hs (2*m)
  refine ⟨max M (2*m*N), fun n hn s h => ?_⟩
  let t := s.filter (fun x => N ≤ x)
  have b := hM n (le_max_left _ _ |>.trans hn) t (by
    intro x hx
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hx
    exact ⟨(h x u).1, a x v (h x u).2⟩)
  have sub : s ⊆ Finset.range N ∪ t := by
    intro x hx
    simp only [t, Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    exact or_iff_not_imp_left.mpr fun h' => ⟨hx, le_of_not_gt h'⟩
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at c
  have d := Nat.mul_le_mul_left m c
  rw [Nat.mul_add] at d
  rw [Nat.mul_assoc] at b
  have e := (le_max_right _ _).trans hn
  rw [Nat.mul_assoc] at e
  omega

private theorem literal : Clusters f (fun _ => True) ↔
    (¬ Sparse (fun x => f x = 0)) ∨ (∀ N : ℕ, ∃ x ≥ N, RightLimit f x) := by
  constructor
  · intro H
    by_contra! bad
    obtain ⟨hz, N, hN⟩ := bad
    have gap : ∀ x, ∃ h : ℝ, 0 < h ∧ (N ≤ x → ∀ n, ¬ Hit f x h n) := by
      intro x
      by_cases hx : N ≤ x
      · have b := hN x hx
        unfold RightLimit at b
        push Not at b
        obtain ⟨h,p,q⟩ := b
        exact ⟨h,p,fun _ => q⟩
      · exact ⟨1,one_pos,fun a => (hx a).elim⟩
    choose w hw using gap
    let G := fun x => if f x = 0 then w x else min (w x) (|f x| / (x + 1 : ℝ))
    have pos : ∀ x, 0 < G x := by
      intro x
      dsimp [G]
      split
      · exact (hw x).1
      · exact lt_min (hw x).1 (div_pos (abs_pos.mpr ‹_›) (by positivity))
    have sm : Small f G := by
      refine ⟨_,hz,fun m => ⟨m,fun x hx ne => ?_⟩⟩
      have l : (m : ℝ) ≤ x + (1 : ℝ) := by exact_mod_cast (show m ≤ x + 1 by omega)
      calc
        _ ≤ (x + 1 : ℝ) * G x := mul_le_mul_of_nonneg_right l (pos x).le
        _ ≤ _ := by
          rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < x + 1)]
          simp [G, ne]
    obtain ⟨x,hx,s,hs,c⟩ := H G pos sm trivial 1 one_pos N
    have z : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun n hn => (hw x).2 hx n (smaller (by simp [G]; split <;> simp) (hs n hn))
    rw [z, Finset.card_empty, Nat.cast_zero, one_mul] at c
    exact (pos x).not_ge c.le
  · rintro h G pos ⟨S,hs,small⟩ _ C _ N
    rcases h with h | h
    · obtain ⟨M,b⟩ := small 1
      exfalso
      apply h
      apply tailSparse (N := M) hs
      intro x hx z
      by_contra ns
      have a := b x hx ns
      simp [z] at a
      exact (pos x).not_ge a
    · obtain ⟨x,hx,r⟩ := h N
      obtain ⟨k,hk⟩ := exists_nat_gt (C * G x)
      obtain ⟨s,hs',hc⟩ := many r k _ (pos x)
      exact ⟨x,hx,s,hs',hk.trans_le (by exact_mod_cast hc)⟩

private theorem band_mono {x k l : ℕ} {C : ℝ} (h : k ≤ l)
    (a : Band f C k x) : Band f C l x := by
  intro j hj b
  exact a j (h.trans hj) ((mul_le_mul_of_nonneg_right
    (show (k : ℝ) ≤ l by exact_mod_cast h) (Nat.cast_nonneg j)).trans b)

private theorem of_test (t : ScaleTest f) : Clusters f Grows := by
  rintro G pos ⟨S,hs,sm⟩ gr C hC N
  obtain ⟨k,hk,alt⟩ := t (2*C) (by positivity)
  obtain ⟨L,hL⟩ := gr k
  obtain ⟨M,hM⟩ := sm k
  have step : ∀ x ≥ L, Crowded f x ⌊G x⌋₊ (2*C) → Crowded f x (G x) C := by
    rintro x hx ⟨s,h,c⟩
    have a := Nat.floor_le (pos x).le
    have b : (1 : ℝ) ≤ (⌊G x⌋₊ : ℝ) := by
      exact_mod_cast (show 1 ≤ ⌊G x⌋₊ from (show 1 ≤ k from hk).trans (Nat.le_floor (hL x hx)))
    refine ⟨s,fun n hn => smaller a (h n hn), lt_of_le_of_lt ?_ c⟩
    have d : G x ≤ 2 * (⌊G x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (G x)]
    linarith [mul_le_mul_of_nonneg_left d hC.le]
  rcases alt with a | a
  · obtain ⟨x,hx,b⟩ := a (max N L)
    exact ⟨x,by omega,step x (by omega) (b _ (Nat.le_floor (hL x (by omega))))⟩
  · by_contra! fail
    apply a
    apply tailSparse (N := max N (max L M)) hs
    intro x hx band
    by_contra ns
    apply fail x (by omega)
    apply step x (by omega)
    apply band _ (Nat.le_floor (hL x (by omega)))
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (pos x).le)
      (Nat.cast_nonneg k)).trans (hM x (by omega) ns)

/- Increase the scale only once the density bound for that scale holds
on every subsequent initial segment. Monotonicity of Band then controls
all earlier exceptional points by the single scale at the endpoint. -/
private theorem to_test (H : Clusters f Grows) : ScaleTest f := by
  classical
  intro C hc
  by_contra! bad
  have cutoff : ∀ k : ℕ, ∃ N : ℕ, 0 < k →
      (∀ x ≥ N, ∃ j : ℕ, k ≤ j ∧ ¬ Crowded f x j C) ∧
      (∀ n ≥ N, ∀ s : Finset ℕ, (∀ x ∈ s, x < n ∧ Band f C k x) → k*s.card ≤ n) := by
    intro k
    by_cases hk : 0 < k
    · obtain ⟨⟨L,hL⟩,sp⟩ := bad k hk
      obtain ⟨M,hM⟩ := sp k
      exact ⟨max L M,fun _ => ⟨fun x hx => hL x (by omega),fun n hn => hM n (by omega)⟩⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose T ht using cutoff
  let A := fun x : ℕ => insert 0 ((Finset.range (x+1)).filter fun i => T i ≤ x)
  have ne : ∀ x, (A x).Nonempty := fun x => ⟨0,Finset.mem_insert_self ..⟩
  let k := fun x => (A x).max' (ne x)
  have mem : ∀ x, k x = 0 ∨ (k x < x+1 ∧ T (k x) ≤ x) := by
    intro x
    simpa only [A, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] using
      (show k x ∈ A x from Finset.max'_mem _ _)
  have bound : ∀ i x : ℕ, i ≤ x → T i ≤ x → i ≤ k x := by
    intro i x a b
    apply Finset.le_max'
    simp only [A, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    exact Or.inr ⟨by omega,b⟩
  have mono : Monotone k := by
    intro x y h
    rcases mem x with z | ⟨a,b⟩
    · exact z.le.trans (Nat.zero_le _)
    · exact bound _ _ (by omega) (b.trans h)
  have grow : ∀ i : ℕ, ∃ N : ℕ, ∀ x ≥ N, i ≤ k x :=
    fun i => ⟨max i (T i),fun x hx => bound i x (by omega) (by omega)⟩
  let S := fun x => Band f C (k x) x
  have sp : Sparse S := by
    intro m
    obtain ⟨N,hN⟩ := grow (m+1)
    refine ⟨N,fun n hn s hs => ?_⟩
    have p := hN n hn
    have q := (mem n).resolve_left (by omega)
    apply (Nat.mul_le_mul_right s.card (show m ≤ k n by omega)).trans
    apply (ht (k n) (by omega)).2 n q.2 s
    exact fun x hx => ⟨(hs x hx).1,band_mono (mono (hs x hx).1.le) (hs x hx).2⟩
  have pick : ∀ x, ∃ j : ℕ, 0 < j ∧ k x ≤ j ∧ (0 < k x →
      ¬ Crowded f x j C ∧ (¬ S x → (k x : ℝ) * j ≤ |f x|)) := by
    intro x
    by_cases p : 0 < k x
    · by_cases a : S x
      · obtain ⟨j,hj,b⟩ := (ht (k x) p).1 x ((mem x).resolve_left p.ne').2
        exact ⟨j,p.trans_le hj,hj,fun _ => ⟨b,fun h => (h a).elim⟩⟩
      · change ¬ Band f C (k x) x at a
        unfold Band at a
        push Not at a
        obtain ⟨j,hj,b,d⟩ := a
        exact ⟨j,p.trans_le hj,hj,fun _ => ⟨d,fun _ => b⟩⟩
    · exact ⟨1,by omega,by omega,fun h => (p h).elim⟩
  choose j hj using pick
  let G := fun x => (j x : ℝ)
  have pos : ∀ x, 0 < G x := fun x => Nat.cast_pos.mpr (hj x).1
  have sm : Small f G := by
    refine ⟨S,sp,fun m => ?_⟩
    obtain ⟨N,hN⟩ := grow (m+1)
    refine ⟨N,fun x hx ns => ?_⟩
    have a := hN x hx
    have b : m ≤ k x := by omega
    exact (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ k x by exact_mod_cast b)
      (pos x).le).trans (((hj x).2.2 (by omega)).2 ns)
  have gr : Grows G := by
    intro m
    obtain ⟨N,hN⟩ := grow m
    exact ⟨N,fun x hx => Nat.cast_le.mpr ((hN x hx).trans (hj x).2.1)⟩
  obtain ⟨N,hN⟩ := grow 1
  obtain ⟨x,hx,b⟩ := H G pos sm gr C hc N
  exact ((hj x).2.2 (hN x hx)).1 b

end E122

theorem OMA.solution : type_of% @OMA.S_erdos_122_c2.main := by
  intro f
  exact ⟨E122.literal, E122.to_test, E122.of_test⟩
