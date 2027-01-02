import OMAStatements.S_mo_385079_c2

/-!
Work in the product of a matrix group with ℤ/3. Both sets contain the whole
layer 0. On layer 1 take matrices with a zero row for A and a zero column
for B. Their sums on layer 2 have a zero entry at the intersection, a rare
event for a sufficiently large alphabet.

In exponent six, each coset progression splits into at most 6^d cosets.
For any matrix x let y i be its i-th row extended by zeros. Color each
ordered pair i ≠ j by a coset covering x - y i + y j on layer 1. On a
monochromatic triangle, subtracting the second point from the first and
adding the third gives x in the same coset. Thus any structured cover
of A fills layer 1, forcing the enlarged sumset to be the entire group.
-/

open OMA.S_mo_385079_c2 Finset

namespace GridCover

-- A finite triangle bound for directed edges with possibly overlapping colors.
def bound : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * bound n + 1

lemma triangle {I D : Type} (R : D → I → I → Prop) (n : ℕ)
    (s : Finset I) (t : Finset D) (ht : t.card = n) (hs : bound n < s.card)
    (cover : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ c ∈ t, R c i j) :
    ∃ c i j k, R c i j ∧ R c i k ∧ R c j k := by
  classical
  induction n generalizing s t with
  | zero =>
    rw [bound] at hs
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs
    obtain ⟨c, hc, _⟩ := cover i hi j hj hij
    simp [card_eq_zero.mp ht] at hc
  | succ n ih =>
    rw [bound] at hs
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < s.card by omega)
    let U := fun c => s.filter (R c i)
    have hbig : ∃ c ∈ t, bound n < (U c).card := by
      by_contra! h
      have sub : s.erase i ⊆ t.biUnion U := by
        intro j hj
        obtain ⟨hne, hj⟩ := mem_erase.mp hj
        obtain ⟨c, hc, hr⟩ := cover i hi j hj hne.symm
        exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hj, hr⟩⟩
      have e := (card_le_card sub).trans (card_biUnion_le.trans
        (sum_le_card_nsmul t (fun c => (U c).card) (bound n) h))
      rw [card_erase_of_mem hi, ht, smul_eq_mul] at e
      omega
    obtain ⟨c, hc, hu⟩ := hbig
    by_contra h
    apply h
    apply ih (U c) (t.erase c) (by rw [card_erase_of_mem hc, ht]; omega) hu
    intro j hj k hk hjk
    obtain ⟨sj, rj⟩ := mem_filter.mp hj
    obtain ⟨sk, rk⟩ := mem_filter.mp hk
    obtain ⟨b, hb, rb⟩ := cover j sj k sk hjk
    refine ⟨b, mem_erase.mpr ⟨?_, hb⟩, rb⟩
    rintro rfl
    exact h ⟨b, i, j, k, rj, rk, rb⟩

abbrev Color (d : ℕ) := Fin d × (Fin d → Fin 6)

lemma fill {G I : Type} [AddCommGroup G] [Fintype I] {d : ℕ}
    (size : bound (Fintype.card (Color d)) < Fintype.card I)
    (six : ∀ g : G, (6 : ℕ) • g = 0)
    {S : Set G} (str : IsStructured d S) (x : G) (y : I → G)
    (hy : ∀ i j, i ≠ j → x - y i + y j ∈ S) : x ∈ S := by
  classical
  obtain ⟨P, hP, rfl⟩ := str
  unfold IsCosetGAP at hP
  choose H _hf a v N hp using hP
  let base := fun (l : Fin d) (k : Fin d → ℕ) => a l + ∑ r, k r • v l r
  let R := fun (c : Color d) (i j : I) => ∃ k : Fin d → ℕ,
    (∀ r, k r < N c.1 r) ∧ (∀ r, k r % 6 = (c.2 r).val) ∧
      x - y i + y j - base c.1 k ∈ H c.1
  have cov : ∀ i ∈ (univ : Finset I), ∀ j ∈ (univ : Finset I), i ≠ j →
      ∃ c ∈ (univ : Finset (Color d)), R c i j := by
    intro i _ j _ hij
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hy i j hij)
    rw [hp] at hl
    obtain ⟨k, hk, hm⟩ := hl
    exact ⟨(l, fun r => ⟨k r % 6, by omega⟩), mem_univ _, k, hk, fun _ => rfl, hm⟩
  obtain ⟨c, i, j, k, ⟨u, hu, _, h₁⟩, ⟨w, _, hw, h₂⟩, ⟨z, _, hz, h₃⟩⟩ :=
    triangle R _ univ univ card_univ (by rw [card_univ]; exact size) cov
  have reduce (g : G) (m : ℕ) : (m % 6) • g = m • g := by
    calc
      _ = (m % 6 + m / 6 * 6) • g := by rw [add_smul, mul_smul, six, smul_zero, add_zero]
      _ = _ := by rw [Nat.mul_comm, Nat.mod_add_div]
  have eq : base c.1 w = base c.1 z := by
    unfold base
    congr 1
    apply sum_congr rfl
    intro r _
    rw [← reduce _ (w r), ← reduce _ (z r), hw, hz]
  rw [eq] at h₂
  apply Set.mem_iUnion.mpr
  refine ⟨c.1, ?_⟩
  rw [hp]
  refine ⟨u, hu, ?_⟩
  change x - base c.1 u ∈ H c.1
  convert (H c.1).add_mem ((H c.1).sub_mem h₁ h₂) h₃ using 1
  abel


variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [AddCommGroup W]

abbrev Mat (I W : Type) := I × I → W
abbrev Ambient (I W : Type) := Mat I W × ZMod 3

def sparse (I W : Type) [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [AddCommGroup W] : Finset (Mat I W) :=
  univ.biUnion fun p => univ.filter fun x => x p = 0

lemma mem_sparse (x : Mat I W) : x ∈ sparse I W ↔ ∃ p, x p = 0 := by
  simp [sparse]

lemma small (large : 8 * Fintype.card (I × I) ≤ Fintype.card W) :
    8 * (sparse I W).card ≤ Fintype.card (Mat I W) := by
  let U := fun p : I × I => (univ : Finset (Mat I W)).filter fun x => x p = 0
  have cell (p : I × I) : (U p).card * Fintype.card W ≤ Fintype.card (Mat I W) := by
    let f : Mat I W × W → Mat I W := fun z => Function.update z.1 p z.2
    have inj : Set.InjOn f ↑(U p ×ˢ (univ : Finset W)) := by
      rintro ⟨x,a⟩ hx ⟨y,b⟩ hy e
      have ex : x p = 0 := (mem_filter.mp (mem_product.mp hx).1).2
      have ey : y p = 0 := (mem_filter.mp (mem_product.mp hy).1).2
      change Function.update x p a = Function.update y p b at e
      apply Prod.ext
      · funext q
        change x q = y q
        by_cases h : q = p
        · rw [h, ex, ey]
        · simpa [Function.update_of_ne h] using congrFun e q
      · simpa using congrFun e p
    simpa only [card_product, card_univ] using
      card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) inj
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := W))
  have b : (sparse I W).card ≤ ∑ p, (U p).card := card_biUnion_le (s := univ) (t := U)
  calc
    _ ≤ 8 * (∑ p, (U p).card) * Fintype.card W := by gcongr
    _ = 8 * ∑ p, (U p).card * Fintype.card W := by rw [mul_assoc, sum_mul]
    _ ≤ 8 * ∑ _p : I × I, Fintype.card (Mat I W) := by
      exact Nat.mul_le_mul_left _ (sum_le_sum fun p _ => cell p)
    _ = 8 * Fintype.card (I × I) * Fintype.card (Mat I W) := by
      rw [sum_const, card_univ, smul_eq_mul, mul_assoc]
    _ ≤ _ := by rw [Nat.mul_comm (Fintype.card (Mat I W))]; gcongr

def rows (I W : Type) [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [AddCommGroup W] : Finset (Mat I W) :=
  univ.filter fun x => ∃ i : I, ∀ j : I, x (i,j) = 0

def tr (x : Mat I W) : Mat I W := fun p => x p.swap

def layers (s : Finset (Mat I W)) : Finset (Ambient I W) :=
  (univ ×ˢ {0}) ∪ (s ×ˢ {1})

omit [AddCommGroup W] in
lemma count (s : Finset (Mat I W)) :
    (layers s).card = Fintype.card (Mat I W) + s.card := by
  unfold layers
  rw [card_union_of_disjoint]
  · simp
  · simp [disjoint_left]

lemma upper :
    (image₂ (· + ·) (layers (rows I W)) (layers ((rows I W).image tr))).card ≤
      2 * Fintype.card (Mat I W) + (sparse I W).card := by
  let T : Finset (Ambient I W) := (univ ×ˢ {0,1}) ∪ (sparse I W ×ˢ {2})
  have sub : image₂ (· + ·) (layers (rows I W)) (layers ((rows I W).image tr)) ⊆ T := by
    intro z hz
    obtain ⟨⟨x,a⟩, hx, ⟨y,b⟩, hy, rfl⟩ := mem_image₂.mp hz
    simp only [layers, mem_union, mem_product, mem_univ, true_and, mem_singleton] at hx hy
    rcases hx with rfl | ⟨hx,rfl⟩ <;> rcases hy with rfl | ⟨hy,rfl⟩
    · simp [T]
    · simp [T]
    · simp [T]
    · obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      obtain ⟨j, hj⟩ := (mem_filter.mp hu).2
      apply mem_union_right
      refine mem_product.mpr ⟨(mem_sparse _).mpr ⟨(i,j), ?_⟩, mem_singleton.mpr ?_⟩
      · change x (i,j) + u (j,i) = 0
        rw [hi, hj, zero_add]
      · change (1 : ZMod 3) + 1 = 2
        norm_num
  apply (card_le_card sub).trans
  unfold T
  apply (card_union_le _ _).trans
  simp [mul_comm]

lemma force {d : ℕ} (size : bound (Fintype.card (Color d)) < Fintype.card I)
    (six : ∀ w : W, (6 : ℕ) • w = 0)
    {S : Finset (Ambient I W)} (sub : layers (rows I W) ⊆ S)
    (str : IsStructured d (S : Set (Ambient I W))) (x : Mat I W) : (x,1) ∈ S := by
  let y : I → Ambient I W := fun i => (fun p => if p.1 = i then x p else 0, 0)
  have exp6 : ∀ g : Ambient I W, (6 : ℕ) • g = 0 := by
    rintro ⟨u,a⟩
    rw [Prod.smul_mk]
    apply Prod.ext
    · funext p
      exact (Pi.smul_apply _ u p).trans (six _)
    · change (6 : ℕ) • a = 0
      rw [nsmul_eq_mul]
      norm_num
      decide +revert
  apply fill size exp6 str (x,1) y
  intro i j hij
  apply sub
  apply mem_union_right
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, i, ?_⟩, ?_⟩
  · intro k
    simp [y, hij]
  · simp [y]

lemma full [Nonempty I] {d : ℕ} (size : bound (Fintype.card (Color d)) < Fintype.card I)
    (six : ∀ w : W, (6 : ℕ) • w = 0)
    {S T : Finset (Ambient I W)} (sub : layers (rows I W) ⊆ S)
    (sub' : layers ((rows I W).image tr) ⊆ T)
    (str : IsStructured d (S : Set (Ambient I W))) :
    (image₂ (· + ·) S T).card = 3 * Fintype.card (Mat I W) := by
  have h0 : ((0,0) : Ambient I W) ∈ T := sub' (by simp [layers])
  have h1 : ((0,1) : Ambient I W) ∈ T := by
    apply sub'
    apply mem_union_right
    refine mem_product.mpr ⟨mem_image.mpr ⟨0, ?_, rfl⟩, mem_singleton_self _⟩
    exact mem_filter.mpr ⟨mem_univ _, Classical.arbitrary I, fun _ => rfl⟩
  have all : image₂ (· + ·) S T = univ := by
    apply eq_univ_of_forall
    rintro ⟨x,a⟩
    have s0 : (x,0) ∈ S := sub (by simp [layers])
    have s1 := force size six sub str x
    have cases3 : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    apply mem_image₂.mpr
    rcases cases3 with rfl | rfl | rfl
    · exact ⟨_, s0, _, h0, by simp⟩
    · exact ⟨_, s1, _, h0, by simp⟩
    · exact ⟨_, s1, _, h1, by simp [Prod.mk_add_mk, one_add_one_eq_two]⟩
  rw [all, card_univ, Fintype.card_prod, ZMod.card, mul_comm]

lemma refute [Nonempty I] {d : ℕ} (size : bound (Fintype.card (Color d)) < Fintype.card I)
    (six : ∀ w : W, (6 : ℕ) • w = 0)
    (large : 8 * Fintype.card (I × I) ≤ Fintype.card W)
    (claim : ∀ A B : Finset (Ambient I W), A.card = B.card →
      ((image₂ (· + ·) A B).card : ℝ) ≤ 9 / 4 * (A.card : ℝ) →
      ∃ S T : Finset (Ambient I W), A ⊆ S ∧ B ⊆ T ∧ IsStructured d (S : Set (Ambient I W)) ∧
        IsStructured d (T : Set (Ambient I W)) ∧
        ((image₂ (· + ·) S T).card : ℝ) ≤ (9 / 4 + 1 / 4) * (A.card : ℝ)) : False := by
  have hr : rows I W ⊆ sparse I W := by
    intro x hx
    obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
    exact (mem_sparse _).mpr ⟨(i,i), hi i⟩
  have rs : ((rows I W).card : ℝ) ≤ (sparse I W).card := by exact_mod_cast card_le_card hr
  have sm : 8 * ((sparse I W).card : ℝ) ≤ Fintype.card (Mat I W) := by
    exact_mod_cast small large
  have pos : (0 : ℝ) < Fintype.card (Mat I W) := by positivity
  have eq : (layers (rows I W)).card = (layers ((rows I W).image tr)).card := by
    have inv : Function.Involutive (tr : Mat I W → Mat I W) := fun _ => rfl
    rw [count, count, card_image_of_injective _ inv.injective]
  have up : ((image₂ (· + ·) (layers (rows I W)) (layers ((rows I W).image tr))).card : ℝ) ≤
      2 * Fintype.card (Mat I W) + (sparse I W).card := by
    exact_mod_cast upper (I := I) (W := W)
  obtain ⟨S,T,hS,hT,str,_,le⟩ := claim _ _ eq (by rw [count]; push_cast; linarith)
  rw [full size six hS hT str, count] at le
  push_cast at le
  linarith

end GridCover

open GridCover

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385079_c2.main) := by
  intro h
  obtain ⟨d, hd⟩ := h (9/4) (1/4) (by norm_num) (by norm_num)
  let I := Fin (bound (Fintype.card (Color d)) + 1)
  let m := 8 * Fintype.card (I × I)
  let W := Fin m → ZMod 2
  have size : bound (Fintype.card (Color d)) < Fintype.card I := by
    rw [Fintype.card_fin]; omega
  have six : ∀ w : W, (6 : ℕ) • w = 0 := by
    intro w
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    rfl
  have large : 8 * Fintype.card (I × I) ≤ Fintype.card W := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact (Nat.lt_two_pow_self (n := m)).le
  exact refute size six large (hd (Ambient I W))
