import OMAStatements.S_mo_266367_c2
import Mathlib

open OMA.S_mo_266367_c2

namespace Couples

/-- permutations sending the pair `a` to the pair `b` -/
def T {n : ℕ} (a b : Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => p a.1 = b.1 ∧ p a.2 = b.2

lemma trans2 {n : ℕ} (b c : Fin n × Fin n) (hb : b.1 ≠ b.2) (hc : c.1 ≠ c.2) :
    ∃ q : Equiv.Perm (Fin n), q b.1 = c.1 ∧ q b.2 = c.2 := by
  refine ⟨(Equiv.swap b.1 c.1).trans (Equiv.swap (Equiv.swap b.1 c.1 b.2) c.2), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hc
    intro h
    have : Equiv.swap b.1 c.1 b.1 = Equiv.swap b.1 c.1 b.2 := by rw [← h, Equiv.swap_apply_left]
    exact hb ((Equiv.swap b.1 c.1).injective this)
  · simp

lemma T_le {n : ℕ} (a b c : Fin n × Fin n) (hb : b.1 ≠ b.2) (hc : c.1 ≠ c.2) :
    (T a b).card ≤ (T a c).card := by
  obtain ⟨q, h1, h2⟩ := trans2 b c hb hc
  refine Finset.card_le_card_of_injOn (fun p => q * p) ?_ ?_
  · intro p hp
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
    simp [hp.1, hp.2, h1, h2]
  · intro p _ p' _ h
    exact mul_left_cancel h

lemma T_card {n : ℕ} (a b : Fin n × Fin n) (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) :
    n * (n - 1) * (T a b).card = n.factorial := by
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ c ∈ (Finset.univ : Finset (Fin n)).offDiag, (T a c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin n) => (p a.1, p a.2))
      (t := (Finset.univ : Finset (Fin n)).offDiag)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      ext p
      simp [T, Prod.ext_iff]
    · intro p _
      simp [ha]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  rw [h1, Finset.sum_congr rfl (g := fun _ => (T a b).card)]
  · simp [Finset.offDiag_card, Nat.mul_sub]
  · intro c hc
    have hc' : c.1 ≠ c.2 := by simpa using hc
    exact le_antisymm (T_le a c b hc' hb) (T_le a b c hb hc')

lemma lower {n : ℕ} (S : Finset (Fin n × Fin n)) (h : Covering S) :
    n * (n - 1) ≤ S.card ^ 2 := by
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆ (S ×ˢ S).biUnion fun x => T x.1 x.2 := by
    intro p _
    obtain ⟨a, ha, b, hb, h1, h2⟩ := h.2 p
    exact Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, by simp [T, h1, h2]⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h2
  have h3 : n * (n - 1) * ∑ x ∈ S ×ˢ S, (T x.1 x.2).card = S.card ^ 2 * n.factorial := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun _ => n.factorial)]
    · simp [sq]
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.1 hx
      exact T_card _ _ (h.1 _ hx1) (h.1 _ hx2)
  have h4 := Nat.mul_le_mul_left (n * (n - 1)) h2
  rw [h3] at h4
  exact Nat.le_of_mul_le_mul_right h4 n.factorial_pos

lemma upper (n : ℕ) (hn : 4 ≤ n) :
    ∃ S : Finset (Fin n × Fin n), Covering S ∧ S.card = 2 * n - 3 := by
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨o, ho⟩ : ∃ z : Fin n, z.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ z : Fin n, z.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ z : Fin n, z.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  have zo : z ≠ o := by intro h; rw [h] at hz; omega
  have zt : z ≠ t := by intro h; rw [h] at hz; omega
  have zl : z ≠ l := by intro h; rw [h] at hz; omega
  have ot : o ≠ t := by intro h; rw [h] at ho; omega
  have ol : o ≠ l := by intro h; rw [h] at ho; omega
  have tl : t ≠ l := by intro h; rw [h] at ht; omega
  clear hz ho ht hl
  let M : Finset (Fin n) := Finset.univ \ {z, l}
  have hM : ∀ i, i ∈ M ↔ i ≠ z ∧ i ≠ l := by intro i; simp [M]
  have hMc : M.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair zl]; simp
  let S : Finset (Fin n × Fin n) :=
    (M.image (fun i => (z, i)) ∪ M.image (fun i => (i, l))) ∪ {(o, z)}
  have m1 : ∀ i, i ≠ z → i ≠ l → (z, i) ∈ S := fun i h1 h2 => by
    simp [S, hM, h1, h2]
  have m2 : ∀ i, i ≠ z → i ≠ l → (i, l) ∈ S := fun i h1 h2 => by
    simp [S, hM, h1, h2]
  have m3 : (o, z) ∈ S := by simp [S]
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, hM] at hx
    rcases hx with (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩) | rfl
    · exact h.1.symm
    · exact h.2
    · exact zo.symm
  · intro p
    have inj : ∀ {x y}, x ≠ y → p x ≠ p y := fun h h' => h (p.injective h')
    by_cases h0 : p z = z
    · by_cases h1 : p o = l
      · exact ⟨_, m1 t zt.symm tl, _, m1 (p t) (h0 ▸ inj zt.symm) (h1 ▸ inj ot.symm), h0, rfl⟩
      · exact ⟨_, m1 o zo.symm ol, _, m1 (p o) (h0 ▸ inj zo.symm) h1, h0, rfl⟩
    by_cases h0' : p z = l
    · by_cases h1 : p l = z
      · exact ⟨_, m3, _, m2 (p o) (h1 ▸ inj ol) (h0' ▸ inj zo.symm), rfl, h0'⟩
      · have h2 : p (p.symm z) = z := p.apply_symm_apply z
        refine ⟨_, m2 (p.symm z) ?_ ?_, _, m1 (p l) h1 (fun h => zl (p.injective (h0'.trans h.symm))), h2, rfl⟩
        · intro h; rw [h] at h2; exact h0 h2
        · intro h; rw [h] at h2; exact h1 h2
    by_cases h1 : p l = l
    · by_cases h2 : p o = z
      · exact ⟨_, m2 t zt.symm tl, _, m2 (p t) (h2 ▸ inj ot.symm) (h1 ▸ inj tl), rfl, h1⟩
      · exact ⟨_, m2 o zo.symm ol, _, m2 (p o) h2 (h1 ▸ inj ol), rfl, h1⟩
    · have h2 : p (p.symm l) = l := p.apply_symm_apply l
      refine ⟨_, m1 (p.symm l) ?_ ?_, _, m2 (p z) h0 h0', rfl, h2⟩
      · intro h; rw [h] at h2; exact h0' h2
      · intro h; rw [h] at h2; exact h1 h2
  · have c1 : (M.image (fun i => (z, i))).card = n - 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), hMc]
    have c2 : (M.image (fun i => (i, l))).card = n - 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hMc]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, c1, c2, Finset.card_singleton]
    · omega
    · rw [Finset.disjoint_left]
      rintro x hx hy
      simp only [Finset.mem_image, hM] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, h⟩ := hy
      exact hj.1 (Prod.mk.inj h).1
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_union, Finset.mem_image, hM, not_or]
      constructor
      · rintro ⟨i, hi, h⟩; exact zo (Prod.mk.inj h).1
      · rintro ⟨i, hi, h⟩; exact zl (Prod.mk.inj h).2.symm

/-- a family of sets closed upwards: a small covering set extends to one of size `k` -/
lemma extend {n k : ℕ} (S : Finset (Fin n × Fin n)) (h : Covering S) (hk : S.card ≤ k)
    (hk' : k ≤ (Finset.univ : Finset (Fin n)).offDiag.card) :
    ∃ S' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)).offDiag, Covering S' := by
  have hs : S ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro x hx; simpa using h.1 x hx
  obtain ⟨S', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hs hk hk'
  refine ⟨S', Finset.mem_powersetCard.2 ⟨h2, h3⟩, fun x hx => by simpa using h2 hx, fun p => ?_⟩
  obtain ⟨a, ha, b, hb, h⟩ := h.2 p
  exact ⟨a, h1 ha, b, h1 hb, h⟩

lemma small3 : ∀ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)).offDiag,
    ∃ p : Equiv.Perm (Fin 3), ∀ a ∈ S, ∀ b ∈ S, ¬ (p a.1 = b.1 ∧ p a.2 = b.2) := by
  decide +kernel

/-- the permutation of `{0,1,2,3}` with base-4 code `g` -/
def ap (g i : ℕ) : ℕ := g / 4 ^ i % 4

def gs : List ℕ := [177, 78, 57, 30, 141, 27]

def L4 : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]

def chk (l : List (ℕ × ℕ)) : Bool :=
  gs.any fun g => l.all fun a => l.all fun b => !(ap g a.1 == b.1 && ap g a.2 == b.2)

lemma chk_all : (L4.sublistsLen 4).all chk = true := by decide +kernel

lemma gs_perm : ∀ g ∈ gs, ∀ i j : Fin 4, ap g i = ap g j → i = j := by decide +kernel

lemma small4 (S : Finset (Fin 4 × Fin 4)) (hS : S ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)).offDiag) :
    ∃ p : Equiv.Perm (Fin 4), ∀ a ∈ S, ∀ b ∈ S, ¬ (p a.1 = b.1 ∧ p a.2 = b.2) := by
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hS
  let c : Fin 4 × Fin 4 → ℕ × ℕ := fun x => (x.1.val, x.2.val)
  have hc : Function.Injective c := by
    intro x y h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hL : ∀ x ∈ S, c x ∈ L4 := by
    intro x hx
    have h3 : x.1 ≠ x.2 := by simpa using h1 hx
    revert h3
    revert x
    have : ∀ x : Fin 4 × Fin 4, x.1 ≠ x.2 → c x ∈ L4 := by decide +kernel
    exact fun x _ => this x
  set l := L4.filter (fun y => y ∈ S.image c) with hl
  have hlm : ∀ x ∈ S, c x ∈ l := fun x hx =>
    List.mem_filter.2 ⟨hL x hx, by simpa using Finset.mem_image_of_mem c hx⟩
  have hnd : l.Nodup := List.Nodup.filter _ (by decide +kernel)
  have hlen : l.length = 4 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : l.toFinset = S.image c := by
      ext y
      simp only [hl, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact hL x hx
    rw [this, Finset.card_image_of_injective _ hc, h2]
  have h3 := List.all_eq_true.1 chk_all l (List.mem_sublistsLen.2 ⟨List.filter_sublist, hlen⟩)
  obtain ⟨g, hg, h4⟩ := List.any_eq_true.1 h3
  have hinj : Function.Injective (fun i : Fin 4 => (⟨ap g i, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)) := by
    intro i j h
    exact gs_perm g hg i j (congrArg Fin.val h)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ?_⟩
  rintro a ha b hb ⟨e1, e2⟩
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 h4 _ (hlm a ha)) _ (hlm b hb)
  have e1' : ap g a.1 = b.1 := congrArg Fin.val e1
  have e2' : ap g a.2 = b.2 := congrArg Fin.val e2
  simp [c, e1', e2'] at h5

lemma ex3 : ∀ p : Equiv.Perm (Fin 3),
    ∃ a ∈ ({(0, 1), (1, 0), (2, 1), (0, 2)} : Finset (Fin 3 × Fin 3)),
    ∃ b ∈ ({(0, 1), (1, 0), (2, 1), (0, 2)} : Finset (Fin 3 × Fin 3)), p a.1 = b.1 ∧ p a.2 = b.2 := by
  decide +kernel

end Couples

open Couples in
theorem OMA.solution : type_of% @OMA.S_mo_266367_c2.main := by
  refine ⟨fun n S h => lower S h, ?_, upper, ⟨?_, ?_⟩, ⟨upper 4 le_rfl, ?_⟩⟩
  · intro n hn S h
    have h1 := lower S h
    by_contra hc
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h2 : S.card ≤ k + 1 := by omega
    have h3 := Nat.pow_le_pow_left h2 2
    have h4 : k + 2 - 1 = k + 1 := rfl
    rw [h4] at h1
    nlinarith
  · exact ⟨{(0, 1), (1, 0), (2, 1), (0, 2)}, ⟨by decide, ex3⟩, by decide⟩
  · rintro k ⟨S, hS, rfl⟩
    by_contra hc
    obtain ⟨S', h1, h2⟩ := extend (k := 3) S hS (by omega) (by decide)
    obtain ⟨p, hp⟩ := small3 S' h1
    obtain ⟨a, ha, b, hb, h⟩ := h2.2 p
    exact hp a ha b hb h
  · rintro k ⟨S, hS, rfl⟩
    by_contra hc
    obtain ⟨S', h1, h2⟩ := extend (k := 4) S hS (by omega) (by decide)
    obtain ⟨p, hp⟩ := small4 S' h1
    obtain ⟨a, ha, b, hb, h⟩ := h2.2 p
    exact hp a ha b hb h
